// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Terms: docs/glossary.md.

// Writes a sub-proof's arrays from GPU memory into the main tables of the oracle messages of a
// segment (`link` in identifiers): the GPU form of req_tables_host() in blocks/iop/req_arrays.h.
// A sub-proof is the argument for one part of the forward pass; its arrays are the named matrices
// that it commits to; a segment is its part of a request's proof. An oracle message is rows that
// are encoded and sent as Merkle roots: main rows (its main table), mask rows of random values, or
// both. array_element() defines an element's value, laid_element() its row and `place` (index in
// the row); all other entries are zero, so the same proof results. Draws no private randomness.
//
// These tables are most of what a request holds in GPU memory, so each row gets the narrowest kind
// of cell (`Cell`, prover/engine/encode.cuh) that holds every array with a block in it, or 64-bit
// words (WORD); any other kind is narrow. A block (`LaidBlock`, blocks/iop/laid.h) is an aligned
// rectangle of an array; a band is a run of rows of one kind. The pad is the random element that
// masks the answer to an out-of-domain sample; a sampled message without mask rows has it in its
// main table. Only SEND, the step that sends the message, draws it: send_prove()
// (blocks/iop/send.h) ends the process unless the pad's entries are zero, then writes fresh random
// values there by Engine::set_entries(), which on the GPU requires WORD cells.
#pragma once
#include <vector>

#include "engine/device.cuh"
#include "engine/engine_gpu.cuh"
#include "engine/lay_plan_cache.h"
#include "iop/req_arrays.h"

namespace blk {

// Shared device helper writing one element of a LaidBlock into its band cell.
static __device__ __forceinline__ void lay_write_element(const void *at, const ArraySource &source, const LaidBlock &block,
                                                         u64 x, unsigned deg, const CardBands &table) {
  const LaidElement e = laid_element(block, x);
  const unsigned band = table.band_of(e.row);
  const u64 cell = (e.row - table.first_row[band]) * table.row_cells + e.place * deg;
  void *cells = const_cast<void *>(table.cells[band]);
  if (table.cell[band] == Cell::S24) { // SYMBOLS at S24_BITS (`cell_for`): three digits, unchanged
    for (unsigned k = 0; k < 3; k++) ((signed char *)cells)[3 * cell + k] = (signed char)array_symbol(at, source, e.i, e.c, k);
    return;
  }
  F out[3];
  array_element(at, source, e.i, e.c, out);
  // A narrow cell stores the integer, which fits (cell_for()). A negative integer n is the element
  // P + n: subtracting P in 64 bits leaves n in two's complement, whose low bits are the cell.
  switch (table.cell[band]) {
  case Cell::WORD:
    for (unsigned d = 0; d < deg; d++) ((u64 *)cells)[cell + d] = out[d].v;
    break;
  case Cell::U8: ((u8 *)cells)[cell] = (u8)out[0].v; break;
  case Cell::U16: ((unsigned short *)cells)[cell] = (unsigned short)out[0].v; break;
  default: ((short *)cells)[cell] = (short)(unsigned short)(out[0].v > P / 2 ? out[0].v - P : out[0].v); break;
  }
}

// One thread per element of a `LaidBlock`, written in its row's kind of cell. at: the base address
// for `source`. deg: cells per entry (`main_deg`): 1 over the field F, 3 over its extension E.
static __global__ void k_lay_block(const void *at, ArraySource source, LaidBlock block, unsigned deg, CardBands table) {
  const u64 x = (u64)blockIdx.x * blockDim.x + threadIdx.x;
  if (x >> (block.bits_i + block.bits_c)) return;
  lay_write_element(at, source, block, x, deg, table);
}

// Bet 8: Fused single-launch kernel for all LaidBlocks of one oracle message.
// Each thread maps its flat index `tid` via O(log N_blocks) binary search to its LayBlockDesc,
// writing the exact same (row, place) cell as separate k_lay_block launches (bit-for-bit identical).
static __global__ void k_lay_blocks_fused(const LayBlockDesc *descs, u32 desc_count, u64 total_elements,
                                          unsigned deg, CardBands table) {
  const u64 tid = (u64)blockIdx.x * blockDim.x + threadIdx.x;
  if (tid >= total_elements) return;
  const LayBlockDesc &d = descs[lay_find_block(descs, desc_count, tid)];
  lay_write_element(d.at, d.source, d.block, tid - d.elem_begin, deg, table);
}

// Makes the tables in GPU memory (`Card` in identifiers) and owns their bands: EngineGpu::adopt()
// does not copy them, and they stay allocated until give_back() or this object's destruction.
class CardTables {
public:
  CardTables(EngineGpu &engine, cudaStream_t stream = 0, LayPlanCache *plan_cache = nullptr)
      : engine_(engine), stream_(stream), plan_cache_(plan_cache ? plan_cache : &own_plan_cache_) {}
  // Returns the main table of each oracle message of commit point `moment` (a numbered prover
  // message of the segment), in order; NO_ID for a message without main rows. As req_tables_host(),
  // with `at` and the sources' `marks` pointing into GPU memory. A test that is not part of this
  // repository compares the proofs made with the two, byte for byte, on
  // small synthetic requests. Waits for no kernel, so `stream` must keep order with the default
  // stream, the engine's, and the work that wrote the arrays: not checked. Of the layout only the
  // blocks' rows are checked: it must have passed req_layout_fault() (blocks/iop/req_rows.h), or
  // k_lay_block() can write outside a band.
  std::vector<TableId> lay(const Codes &codes, const ReqShape &shape, const ReqLayout &layout, const ArraySources &sources, size_t link, unsigned moment,
                           const std::vector<const void *> &at) {
    const std::vector<LayPlannedMessage> &planned = plan_cache_->get(codes, shape, layout, sources, link, moment);
    if (held_.size() <= link) held_.resize(link + 1);
    std::vector<TableId> main;
    main.reserve(planned.size());
    for (const LayPlannedMessage &pm : planned) {
      if (!pm.has_main) {
        main.push_back(NO_ID);
        continue;
      }
      const std::vector<Band> bands = take_runs(link, pm.bands, pm.len * pm.main_deg);
      const CardBands table = card_bands(bands, pm.len * pm.main_deg);
      if (pm.blocks.size() == 1) {
        const LayPlannedBlock &pb = pm.blocks[0];
        BLK_REQUIRE(pb.pointer < at.size(), "request: an array is read at a pointer that the moment does not pass");
        const u64 elements = pb.elem_end - pb.elem_begin;
        k_lay_block<<<blocks_for(elements, 256), 256, 0, stream_>>>(at[pb.pointer], pb.source, pb.block, pm.main_deg, table);
        ENGINE_CK(cudaGetLastError());
      } else if (pm.blocks.size() > 1 && pm.total_elements > 0) {
        std::vector<LayBlockDesc> descs;
        descs.reserve(pm.blocks.size());
        for (const LayPlannedBlock &pb : pm.blocks) {
          BLK_REQUIRE(pb.pointer < at.size(), "request: an array is read at a pointer that the moment does not pass");
          descs.push_back(LayBlockDesc{at[pb.pointer], pb.source, pb.block, pb.elem_begin, pb.elem_end});
        }
        if (held_descs_.size() <= link) held_descs_.resize(link + 1);
        held_descs_[link].emplace_back(descs.size());
        Card<LayBlockDesc> &dev_descs = held_descs_[link].back();
        ENGINE_CK(cudaMemcpyAsync(dev_descs.get(), descs.data(), descs.size() * sizeof(LayBlockDesc), cudaMemcpyHostToDevice, stream_));
        k_lay_blocks_fused<<<blocks_for(pm.total_elements, 256), 256, 0, stream_>>>(
            dev_descs.get(), (u32)descs.size(), pm.total_elements, pm.main_deg, table);
        ENGINE_CK(cudaGetLastError());
      }
      main.push_back(engine_.adopt(bands, pm.main_deg, pm.main_rows, pm.len)); // the pad's entries are zero: SEND draws the pad (see the top of this file)
    }
    return main;
  }
  // Frees the segment's tables. Call it only after Engine::drop() of each of them: not checked.
  void give_back(size_t link) {
    if (link < held_.size()) held_[link].clear();
    if (link < held_descs_.size()) held_descs_[link].clear();
  }
  // The kind of cell in which lay() writes each row of message m of a segment.
  static std::vector<Cell> row_kinds(const Codes &codes, const ReqShape &shape, const ReqLayout &layout, const ArraySources &sources, size_t link, size_t m) {
    const OracleShape &o = shape.link[link].messages[m].shape;
    return lay_row_kinds(layout, sources, link, m, o, o.mask_rows ? std::vector<PadPlace>() : Send::pad(codes, o), ceil_log2(o.main_rows));
  }
  // Bytes of GPU memory that lay() allocates for the main table of message m of a segment.
  static size_t table_bytes(const Codes &codes, const ReqShape &shape, const ReqLayout &layout, const ArraySources &sources, size_t link, size_t m) {
    const OracleShape &o = shape.link[link].messages[m].shape;
    if (!o.main_rows) return 0;
    size_t sum = 0;
    for (Cell kind : row_kinds(codes, shape, layout, sources, link, m)) sum += codes.base[o.code].ell * o.main_deg * cell_bytes(kind);
    return sum;
  }
  // Bytes of GPU memory that the segment's tables occupy now.
  size_t bytes(size_t link) const {
    size_t sum = 0;
    if (link < held_.size())
      for (const Card<u8> &band : held_[link]) sum += band.size();
    return sum;
  }

private:
  // Allocates and zeroes GPU memory for the rows: one band for each precomputed run of rows.
  std::vector<Band> take_runs(size_t link, const std::vector<LayBandRun> &runs, u64 row_cells) {
    std::vector<Band> bands;
    bands.reserve(runs.size());
    for (const LayBandRun &r : runs) {
      const size_t bytes = r.rows * row_cells * cell_bytes(r.cell);
      held_[link].emplace_back();
      held_[link].back().resize(bytes);
      ENGINE_CK(cudaMemsetAsync(held_[link].back().get(), 0, bytes, stream_));
      bands.push_back(Band{held_[link].back().get(), r.cell, r.rows});
    }
    return bands;
  }

  EngineGpu &engine_;
  cudaStream_t stream_;
  LayPlanCache own_plan_cache_;
  LayPlanCache *plan_cache_ = nullptr;
  std::vector<std::vector<Card<u8>>> held_; // by link: the bands of its tables
  std::vector<std::vector<Card<LayBlockDesc>>> held_descs_; // by link: fused block descriptors
};

} // namespace blk

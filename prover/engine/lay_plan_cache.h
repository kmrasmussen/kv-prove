// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Bet 8: Static CardTables layout plan cache and fused block-descriptor dispatcher.
// Pure C++17 / CUDA dual-compiled header (zero protocol change; bit-for-bit identical tables).
//
// In cp_prove's -spool daemon mode, ChainShape (codes, ReqShape, ReqLayout, ArraySources) is
// fixed once in chain_make() and never mutates across turns. Previously CardTables::lay()
// re-ran O(links * arrays) req_sources_fault() validation, Send::pad() lookup, row-kind band
// planning (kinds() + widen_to_bands()), and launched one separate k_lay_block kernel per
// LaidBlock (dozens to hundreds of tiny launches per commit point across 17 links).
//
// LayPlanCache validates (codes, shape, layout, sources) once per shape identity and caches
// the exact band runs and flat block element-offset spans per (link, moment), enabling a single
// fused k_lay_blocks_fused launch per message with O(log N_blocks) binary search per thread.
#pragma once

#include <cstddef>
#include <cstdint>
#include <map>
#include <utility>
#include <vector>

#include "base.h"
#include "iop/req_arrays.h"

namespace blk {

#ifndef BLK_CELL_ENUM_DEFINED
#define BLK_CELL_ENUM_DEFINED
// How a message's entries are stored in GPU memory.
// S24 is `SYMBOLS` of blocks/iop/req_arrays.h at 20 bits (`S24_BITS`).
enum class Cell : u32 {
  WORD = 0, // canonical words of F, 8 bytes
  U8 = 1,   // integers 0 .. 255
  U16 = 2,  // integers 0 .. 65,535
  I16 = 3,  // integers -32,768 .. 32,767
  S24 = 4,  // three neighbouring signed bytes b0, b1, b2: the integer b0 + 2^20 b1 + 2^40 b2
};
constexpr unsigned S24_BITS = 20;
BLK_HD inline size_t cell_bytes(Cell c) { return c == Cell::WORD ? 8 : c == Cell::U8 ? 1 : c == Cell::S24 ? 3 : 2; }
constexpr unsigned MOST_BANDS = 8;
#endif

// The narrowest cell that holds every element of an array.
inline Cell cell_for(const ArraySource &s) {
  if (s.marks) return Cell::WORD; // marked rows have 2^15 subtracted: values from -2^15 to 2^16 - 1
  switch (s.cells) {
  case ArrayCells::BITS:
  case ArrayCells::UBYTES: return Cell::U8;
  case ArrayCells::BYTES:
  case ArrayCells::INT16: return Cell::I16;
  case ArrayCells::UINT16: return Cell::U16;
  case ArrayCells::SYMBOLS: return s.symbol_bits == S24_BITS ? Cell::S24 : Cell::WORD;
  default: return Cell::WORD;
  }
}

// The narrowest cell that holds what either holds.
inline Cell cell_for_both(Cell a, Cell b) {
  if (a == b) return a;
  if (a == Cell::U8 && (b == Cell::U16 || b == Cell::I16)) return b;
  if (b == Cell::U8 && (a == Cell::U16 || a == Cell::I16)) return a;
  return Cell::WORD;
}

// Limits a table to `most` bands: card_bands() and EngineGpu::adopt() end the process on more than
// MOST_BANDS. While it has more runs of rows of one kind, the shortest run of narrow rows is
// widened to WORD, which holds whatever a narrow cell holds.
inline void widen_to_bands(std::vector<Cell> &kind, size_t most = MOST_BANDS) {
  BLK_REQUIRE(most >= 1, "table: at least one band");
  for (;;) {
    size_t runs = kind.empty() ? 0 : 1;
    for (size_t row = 1; row < kind.size(); row++) runs += kind[row] != kind[row - 1];
    if (runs <= most) return; // in the end all rows are words: one run
    size_t shortest = 0, shortest_rows = kind.size() + 1;
    for (size_t row = 0; row < kind.size();) {
      size_t end = row;
      while (end < kind.size() && kind[end] == kind[row]) end++;
      if (kind[row] != Cell::WORD && end - row < shortest_rows) shortest = row, shortest_rows = end - row;
      row = end;
    }
    for (size_t row = shortest; row < shortest + shortest_rows; row++) kind[row] = Cell::WORD;
  }
}

// Device-visible descriptor for one LaidBlock inside a fused k_lay_blocks_fused launch.
struct LayBlockDesc {
  const void *at = nullptr;
  ArraySource source{};
  LaidBlock block{};
  u64 elem_begin = 0;
  u64 elem_end = 0;
};

// Binary search over strictly increasing [elem_begin, elem_end) spans.
// Precondition: count > 0 and tid < descs[count - 1].elem_end.
BLK_HD inline u32 lay_find_block(const LayBlockDesc *descs, u32 count, u64 tid) {
  u32 lo = 0, hi = count - 1;
  while (lo < hi) {
    const u32 mid = lo + ((hi - lo) >> 1);
    if (tid < descs[mid].elem_end)
      hi = mid;
    else
      lo = mid + 1;
  }
  return lo;
}

// Run-length encoded band specification: `rows` consecutive rows of cell type `cell`.
struct LayBandRun {
  Cell cell = Cell::WORD;
  size_t rows = 0;
};

// Static per-block layout entry (independent of runtime device pointers `at`).
struct LayPlannedBlock {
  unsigned pointer = 0;
  ArraySource source{};
  LaidBlock block{};
  u64 elem_begin = 0;
  u64 elem_end = 0;
};

// Precomputed layout plan for one oracle message at a given (link, moment).
struct LayPlannedMessage {
  bool has_main = false;
  u64 main_rows = 0;
  unsigned main_deg = 1;
  u64 len = 0;
  std::vector<LayBandRun> bands;
  std::vector<LayPlannedBlock> blocks;
  u64 total_elements = 0;
};

// Computes the exact row-kind vector for message m of `link` (identical to CardTables::kinds).
inline std::vector<Cell> lay_row_kinds(const ReqLayout &layout, const ArraySources &sources, size_t link, size_t m,
                                       const OracleShape &o, const std::vector<PadPlace> &pad, unsigned row_bits) {
  std::vector<Cell> kind(o.main_rows, Cell::WORD);
  std::vector<bool> met(o.main_rows, false);
  for (size_t a = 0; a < layout.link[link].size(); a++) {
    if (layout.link[link][a].message != m) continue;
    const Cell cell = cell_for(sources[link][a]);
    for (const LaidBlock &b : layout.link[link][a].laid.blocks)
      for (u64 row = b.first_row; row < b.first_row + (u64(1) << b.row_bits); row++) {
        BLK_REQUIRE(row < o.main_rows, "request: a block is laid beyond the message's rows");
        kind[row] = met[row] ? cell_for_both(kind[row], cell) : cell;
        met[row] = true;
      }
  }
  if (o.main_deg != 1) return std::vector<Cell>(o.main_rows, Cell::WORD);
  for (const PadPlace &p : pad) {
    const u64 row = p.index & ((u64(1) << row_bits) - 1);
    kind[row] = Cell::WORD, met[row] = true;
  }
  for (size_t row = 1; row < kind.size(); row++)
    if (!met[row] && met[row - 1]) kind[row] = kind[row - 1], met[row] = true;
  for (size_t row = kind.size(); row-- > 1;)
    if (!met[row - 1] && met[row]) kind[row - 1] = kind[row], met[row - 1] = true;
  widen_to_bands(kind);
  return kind;
}

// Caches validated layout plans per (link, moment) across -spool turns for a fixed ChainShape.
class LayPlanCache {
public:
  const std::vector<LayPlannedMessage> &get(const Codes &codes, const ReqShape &shape, const ReqLayout &layout,
                                            const ArraySources &sources, size_t link, unsigned moment) {
    const bool same_key = validated_ && key_codes_ == &codes && key_shape_ == &shape && key_layout_ == &layout &&
                          key_sources_ == &sources;
    if (!same_key) {
      const char *fault = req_sources_fault(shape, layout, sources);
      BLK_REQUIRE(!fault, fault ? fault : "");
      plans_.clear();
      key_codes_ = &codes;
      key_shape_ = &shape;
      key_layout_ = &layout;
      key_sources_ = &sources;
      validated_ = true;
      validations_++;
    }
    const std::pair<size_t, unsigned> key{link, moment};
    auto it = plans_.find(key);
    if (it != plans_.end()) {
      hits_++;
      return it->second;
    }
    misses_++;
    std::vector<LayPlannedMessage> plan;
    const std::vector<ReqMessage> &messages = shape.link[link].messages;
    for (size_t m = 0; m < messages.size(); m++) {
      if (messages[m].moment != moment) continue;
      const OracleShape &o = messages[m].shape;
      LayPlannedMessage pm;
      pm.has_main = (o.main_rows != 0);
      pm.main_rows = o.main_rows;
      pm.main_deg = o.main_deg;
      if (!pm.has_main) {
        plan.push_back(std::move(pm));
        continue;
      }
      pm.len = codes.base[o.code].ell;
      const std::vector<PadPlace> pad = o.mask_rows ? std::vector<PadPlace>() : Send::pad(codes, o);
      const unsigned row_bits = ceil_log2(o.main_rows);
      const std::vector<Cell> kind = lay_row_kinds(layout, sources, link, m, o, pad, row_bits);
      for (size_t row = 0; row < kind.size();) {
        size_t end = row;
        while (end < kind.size() && kind[end] == kind[row]) end++;
        pm.bands.push_back(LayBandRun{kind[row], end - row});
        row = end;
      }
      u64 offset = 0;
      for (size_t a = 0; a < layout.link[link].size(); a++) {
        const ReqArray &array = layout.link[link][a];
        if (array.message != m) continue;
        const ArraySource &s = sources[link][a];
        for (const LaidBlock &b : array.laid.blocks) {
          const u64 elements = u64(1) << (b.bits_i + b.bits_c);
          pm.blocks.push_back(LayPlannedBlock{s.pointer, s, b, offset, offset + elements});
          offset += elements;
        }
      }
      pm.total_elements = offset;
      plan.push_back(std::move(pm));
    }
    auto res = plans_.emplace(key, std::move(plan));
    return res.first->second;
  }

  void clear() {
    plans_.clear();
    validated_ = false;
    key_codes_ = nullptr;
    key_shape_ = nullptr;
    key_layout_ = nullptr;
    key_sources_ = nullptr;
  }

  u64 hits() const { return hits_; }
  u64 misses() const { return misses_; }
  u64 validations() const { return validations_; }

private:
  const Codes *key_codes_ = nullptr;
  const ReqShape *key_shape_ = nullptr;
  const ReqLayout *key_layout_ = nullptr;
  const ArraySources *key_sources_ = nullptr;
  bool validated_ = false;
  std::map<std::pair<size_t, unsigned>, std::vector<LayPlannedMessage>> plans_;
  u64 hits_ = 0;
  u64 misses_ = 0;
  u64 validations_ = 0;
};

// Pure helper for Bet 8 CardTree::finish() top-level kernel fusion:
// returns how many top levels [0 .. top_levels - 1] are fused into one single-block k_tree_top launch.
constexpr inline unsigned tree_top_fused_levels(unsigned cut, unsigned max_lower_levels) {
  return cut < max_lower_levels ? cut : max_lower_levels;
}

} // namespace blk

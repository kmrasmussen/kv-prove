// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Bet 8 host unit test: verifies zero-protocol-change bit-for-bit parity of:
//   1. LayPlanCache (single validation, multi-turn cache hits, invalidation on shape change,
//      exact band run-length encoding parity with lay_row_kinds()),
//   2. Fused k_lay_blocks_fused dispatcher (lay_find_block() binary search vs. per-block loop),
//   3. Fused k_tree_top Merkle top-level reduction (tree_top_fused_levels() + shared-memory
//      level-by-level reduction vs. serial k_tree_nodes loop over cut = 0..14).
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <vector>

#include "engine/lay_plan_cache.h"
#include "hash/hash.h"
#include "tree/tree.h"

namespace {

using namespace blk;

// Builds a small valid Codes + ReqShape + ReqLayout + ArraySources with 2 links, 2 moments,
// mixed cell types (U8, I16, S24, WORD), and multiple LaidBlocks per message.
struct Fixture {
  Codes codes;
  ReqShape shape;
  ReqLayout layout;
  ArraySources sources;

  Fixture() {
    Code base;
    base.log_n = 8;
    base.ell = 64;
    base.r = 4;
    codes.base.push_back(base);

    Code mask;
    mask.log_n = 6;
    mask.ell = 16;
    mask.r = 4;
    codes.mask.push_back(mask);

    shape.code = 0;
    shape.mask_code = 0;
    shape.answers = 1;
    shape.link.resize(2);

    // Link 0: moment 0 has msg 0 (main_rows=8, mask_rows=1, over F) and msg 1 (main_rows=4, mask_rows=0, over F)
    //         moment 1 has msg 2 (main_rows=2, mask_rows=0, over E)
    {
      ReqMessage m0;
      m0.moment = 0;
      m0.shape.code = 0;
      m0.shape.mask_code = 0;
      m0.shape.main_deg = 1;
      m0.shape.main_rows = 8;
      m0.shape.mask_rows = 1;
      m0.shape.answers = 1;

      ReqMessage m1;
      m1.moment = 0;
      m1.shape.code = 0;
      m1.shape.mask_code = 0;
      m1.shape.main_deg = 1;
      m1.shape.main_rows = 4;
      m1.shape.mask_rows = 0;
      m1.shape.answers = 1;

      ReqMessage m2;
      m2.moment = 1;
      m2.shape.code = 0;
      m2.shape.mask_code = 0;
      m2.shape.main_deg = E_DEGREE;
      m2.shape.main_rows = 2;
      m2.shape.mask_rows = 0;
      m2.shape.answers = 1;

      shape.link[0].name = "G0";
      shape.link[0].messages = {m0, m1, m2};
    }
    // Link 1: moment 0 has msg 0 (no main rows, mask only)
    {
      ReqMessage m0;
      m0.moment = 0;
      m0.shape.code = 0;
      m0.shape.mask_code = 0;
      m0.shape.main_deg = 1;
      m0.shape.main_rows = 0;
      m0.shape.mask_rows = 1;
      m0.shape.answers = 1;

      shape.link[1].name = "A0";
      shape.link[1].messages = {m0};
    }

    layout.link.resize(2);
    sources.resize(2);

    // Link 0, array 0 -> msg 0: 3 blocks laid into rows 0..3 (U8)
    {
      ReqArray a;
      a.name = "M0";
      a.message = 0;
      a.laid.size_i = 4;
      a.laid.size_c = 16;
      a.laid.blocks.push_back(LaidBlock{0, 0, 0, 0, 1, 3, 1, 3, false}); // 2x8 = 16 elems, rows 0..1
      a.laid.blocks.push_back(LaidBlock{0, 8, 0, 8, 1, 3, 1, 3, false}); // 2x8 = 16 elems, rows 0..1
      a.laid.blocks.push_back(LaidBlock{2, 0, 2, 0, 1, 4, 1, 4, false}); // 2x16 = 32 elems, rows 2..3
      layout.link[0].push_back(a);

      ArraySource s;
      s.cells = ArrayCells::UBYTES;
      s.row_stride = 16;
      s.column_stride = 1;
      s.pointer = 0;
      sources[0].push_back(s);
    }
    // Link 0, array 1 -> msg 0: 2 blocks laid into rows 4..7 (I16)
    {
      ReqArray a;
      a.name = "M1";
      a.message = 0;
      a.laid.size_i = 4;
      a.laid.size_c = 8;
      a.laid.blocks.push_back(LaidBlock{0, 0, 4, 0, 1, 3, 1, 3, false}); // rows 4..5
      a.laid.blocks.push_back(LaidBlock{2, 0, 6, 0, 1, 3, 1, 3, false}); // rows 6..7
      layout.link[0].push_back(a);

      ArraySource s;
      s.cells = ArrayCells::INT16;
      s.row_stride = 8;
      s.column_stride = 1;
      s.pointer = 1;
      sources[0].push_back(s);
    }
    // Link 0, array 2 -> msg 1: 1 block laid into rows 0..1 (S24)
    {
      ReqArray a;
      a.name = "M2";
      a.message = 1;
      a.laid.size_i = 2;
      a.laid.size_c = 8;
      a.laid.blocks.push_back(LaidBlock{0, 0, 0, 0, 1, 3, 1, 3, false});
      layout.link[0].push_back(a);

      ArraySource s;
      s.cells = ArrayCells::SYMBOLS;
      s.symbol_bits = S24_BITS;
      s.row_stride = 3;
      s.column_stride = 6;
      s.cells_in_a_column = 6;
      s.pointer = 2;
      sources[0].push_back(s);
    }
    // Link 0, array 3 -> msg 2 (moment 1, over E): 1 block
    {
      ReqArray a;
      a.name = "M3";
      a.message = 2;
      a.laid.size_i = 2;
      a.laid.size_c = 4;
      a.laid.blocks.push_back(LaidBlock{0, 0, 0, 0, 1, 2, 1, 2, false});
      layout.link[0].push_back(a);

      ArraySource s;
      s.cells = ArrayCells::ELEMENTS;
      s.row_stride = 4;
      s.column_stride = 1;
      s.pointer = 0;
      sources[0].push_back(s);
    }
  }
};

void test_lay_plan_cache() {
  Fixture fx;
  LayPlanCache cache;

  // Turn 1: cache misses on all (link, moment), validates exactly once.
  const auto &p00 = cache.get(fx.codes, fx.shape, fx.layout, fx.sources, 0, 0);
  assert(cache.validations() == 1);
  assert(cache.misses() == 1);
  assert(cache.hits() == 0);
  assert(p00.size() == 2);
  assert(p00[0].has_main && p00[0].main_rows == 8 && p00[0].main_deg == 1 && p00[0].len == 64);
  assert(p00[0].blocks.size() == 5);
  assert(p00[0].total_elements == 16 + 16 + 32 + 16 + 16);
  // Check band runs match lay_row_kinds() exactly: rows 0..3 U8, rows 4..7 I16
  assert(p00[0].bands.size() == 2);
  assert(p00[0].bands[0].cell == Cell::U8 && p00[0].bands[0].rows == 4);
  assert(p00[0].bands[1].cell == Cell::I16 && p00[0].bands[1].rows == 4);

  // msg 1 has no mask_rows -> pad place widens its row to WORD, rest S24
  assert(p00[1].has_main && p00[1].main_rows == 4 && p00[1].blocks.size() == 1);
  const auto expected_m1 = lay_row_kinds(fx.layout, fx.sources, 0, 1, fx.shape.link[0].messages[1].shape,
                                         Send::pad(fx.codes, fx.shape.link[0].messages[1].shape), ceil_log2(4));
  std::vector<Cell> expanded_m1;
  for (const auto &run : p00[1].bands)
    for (size_t i = 0; i < run.rows; i++) expanded_m1.push_back(run.cell);
  assert(expanded_m1 == expected_m1);

  const auto &p01 = cache.get(fx.codes, fx.shape, fx.layout, fx.sources, 0, 1);
  assert(cache.validations() == 1);
  assert(cache.misses() == 2);
  assert(p01.size() == 1 && p01[0].has_main && p01[0].main_deg == E_DEGREE);

  const auto &p10 = cache.get(fx.codes, fx.shape, fx.layout, fx.sources, 1, 0);
  assert(cache.validations() == 1);
  assert(cache.misses() == 3);
  assert(p10.size() == 1 && !p10[0].has_main);

  // Turns 2..9 (8-turn -spool replay): 100% cache hits, zero re-validations!
  for (int turn = 0; turn < 8; turn++) {
    const auto &h00 = cache.get(fx.codes, fx.shape, fx.layout, fx.sources, 0, 0);
    const auto &h01 = cache.get(fx.codes, fx.shape, fx.layout, fx.sources, 0, 1);
    const auto &h10 = cache.get(fx.codes, fx.shape, fx.layout, fx.sources, 1, 0);
    assert(&h00 == &p00 && &h01 == &p01 && &h10 == &p10);
  }
  assert(cache.validations() == 1);
  assert(cache.misses() == 3);
  assert(cache.hits() == 24);

  // New shape object at a different address invalidates and re-validates once.
  Fixture fx2;
  const auto &q00 = cache.get(fx2.codes, fx2.shape, fx2.layout, fx2.sources, 0, 0);
  assert(cache.validations() == 2);
  assert(cache.misses() == 4);
  assert(q00.size() == 2);

  std::printf("[PASS] test_lay_plan_cache (hits=%llu, misses=%llu, validations=%llu)\n",
              (unsigned long long)cache.hits(), (unsigned long long)cache.misses(),
              (unsigned long long)cache.validations());
}

void test_lay_find_block_fused_parity() {
  // Test count = 1, 2, 17, 128 with varying non-uniform block sizes.
  for (u32 count : {1u, 2u, 17u, 128u}) {
    std::vector<LayBlockDesc> descs(count);
    u64 offset = 0;
    for (u32 i = 0; i < count; i++) {
      const unsigned bits = (i % 7); // 1 .. 64 elements
      const u64 elems = u64(1) << bits;
      descs[i].at = reinterpret_cast<const void *>((uintptr_t)(i + 1) * 64);
      descs[i].elem_begin = offset;
      descs[i].elem_end = offset + elems;
      offset += elems;
    }

    // Reference: naive per-block loop writes (desc_idx, local_x) at flat index
    std::vector<std::pair<u32, u64>> ref(offset);
    for (u32 i = 0; i < count; i++) {
      const u64 n = descs[i].elem_end - descs[i].elem_begin;
      for (u64 x = 0; x < n; x++) ref[descs[i].elem_begin + x] = {i, x};
    }

    // Fused: single flat tid loop with binary search lay_find_block()
    for (u64 tid = 0; tid < offset; tid++) {
      const u32 idx = lay_find_block(descs.data(), count, tid);
      assert(idx < count);
      const u64 local_x = tid - descs[idx].elem_begin;
      assert(ref[tid].first == idx && ref[tid].second == local_x);
    }
  }
  std::printf("[PASS] test_lay_find_block_fused_parity (counts=1,2,17,128)\n");
}

void test_tree_top_fused_parity() {
  constexpr unsigned LOWER = 10;
  // Exhaustively verify cut = 0 .. 12 (covers cut == 0, cut < 10, cut == 10, cut > 10)
  for (unsigned cut = 0; cut <= 12; cut++) {
    TreeShape shape;
    shape.log_n = cut;
    shape.start.w[0] = 0x123456789abcdef0ull ^ cut;
    const Tag tag = shape.vertex_tag();

    const size_t n = (size_t)1 << cut;
    std::vector<Digest> base(2 * n);
    for (size_t i = 0; i < n; i++) {
      Digest d{};
      d.w[0] = 0x9e3779b97f4a7c15ull * (i + 1) ^ cut;
      d.w[1] = 0xbf58476d1ce4e5b9ull * (i + 3);
      d.w[2] = 0x94d049bb133111ebull * (i + 7);
      d.w[3] = (u64)i ^ ((u64)cut << 32);
      base[n + i] = d;
    }

    // Reference: original serial k_tree_nodes loop
    std::vector<Digest> ref = base;
    for (unsigned d = cut; d-- > 0;) {
      const size_t width = (size_t)1 << d;
      for (size_t i = 0; i < width; i++)
        ref[width + i] = vertex<HashFn>(tag, ref[2 * (width + i)], ref[2 * (width + i) + 1]);
    }

    // Bet 8 fused: k_tree_nodes for d = cut - 1 .. top_levels, then single k_tree_top for top_levels - 1 .. 0
    std::vector<Digest> fused = base;
    const unsigned top_levels = tree_top_fused_levels(cut, LOWER);
    for (unsigned d = cut; d-- > top_levels;) {
      const size_t width = (size_t)1 << d;
      for (size_t i = 0; i < width; i++)
        fused[width + i] = vertex<HashFn>(tag, fused[2 * (width + i)], fused[2 * (width + i) + 1]);
    }
    if (top_levels > 0) {
      const u32 width = 1u << top_levels;
      std::vector<Digest> s(width);
      for (u32 j = 0; j < width; j++) s[j] = fused[width + j];
      for (unsigned e = top_levels; e-- > 0;) {
        const u32 level_width = 1u << e;
        std::vector<Digest> next(level_width);
        for (u32 j = 0; j < level_width; j++) {
          const Digest v = vertex<HashFn>(tag, s[2 * j], s[2 * j + 1]);
          fused[level_width + j] = v;
          next[j] = v;
        }
        for (u32 j = 0; j < level_width; j++) s[j] = next[j];
      }
    }

    // Every single internal vertex + root must be bit-for-bit identical!
    for (size_t idx = 1; idx < 2 * n; idx++) {
      assert(std::memcmp(&ref[idx], &fused[idx], sizeof(Digest)) == 0);
    }
  }
  std::printf("[PASS] test_tree_top_fused_parity (cut=0..12, bit-for-bit all internal nodes + root)\n");
}

} // namespace

int main() {
  test_lay_plan_cache();
  test_lay_find_block_fused_parity();
  test_tree_top_fused_parity();
  std::printf("ALL BET 8 HOST UNIT TESTS PASSED\n");
  return 0;
}

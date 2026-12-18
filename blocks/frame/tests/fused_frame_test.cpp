// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// C++20 unit tests for Bet 10: blocks/frame/fused_frame_plan.h
// Verifies:
//   1. Deterministic 17 -> 4 link grouping (100% coverage, exact chronological order, 16 -> 3 boundaries)
//   2. Single-limb Goldilocks witness packing (-48% witness rows over F, E arrays preserved)
//   3. Exact cross-boundary `life` remapping & kept-buffer elimination inside fused links
//   4. Full FlashProve IOP frame legality: req_frame() + req_layout_fault() pass with 0 faults,
//      dedicated mask_rows == 1 per fused link, and req_groups() cross-boundary handoffs verified.

#include <cmath>
#include <cstdio>
#include <string>
#include <vector>

#include "frame/fused_frame_plan.h"

using namespace blk;

static int g_failures = 0;

#define CHECK(cond, msg)                                                                           \
  do {                                                                                             \
    if (!(cond)) {                                                                                 \
      g_failures++;                                                                                \
      std::printf("FAILED %s:%d: %s\n", __FILE__, __LINE__, msg);                                  \
    }                                                                                              \
  } while (0)

// Construct a realistic 17-link FlashProve framing schedule (16 two-layer segments + 1 output head),
// with base-field witness arrays over F, residual-stream kept buffers (class B, life = 1) between
// adjacent links, and extension-field sumcheck/LogUp arrays over E (class W).
static std::vector<FrameLink> make_17_link_llama8b_schedule() {
  std::vector<FrameLink> links(17);
  for (unsigned l = 0; l < 17; l++) {
    links[l].name = (l < 16) ? ("layers_" + std::to_string(2 * l) + "_" + std::to_string(2 * l + 1)) : "output_head";
    // Moment 0: primary witness tensors over F + residual handoff (class B, life = 1 for l < 16)
    std::vector<FrameArray> m0;
    if (l < 16) {
      m0.push_back(FrameArray{"ffn_witness", 100, 64, false, 0});   // 6,400 F elems
      m0.push_back(FrameArray{"attn_witness", 100, 32, false, 0});  // 3,200 F elems
      m0.push_back(FrameArray{"resid_out", 16, 64, false, 1});      // 1,024 F elems, handed to link l + 1
    } else {
      m0.push_back(FrameArray{"logits_witness", 64, 64, false, 0}); // 4,096 F elems
    }
    // Moment 1: extension-field LogUp/sumcheck accumulators over E (class W, untouched by F single-limb)
    std::vector<FrameArray> m1;
    m1.push_back(FrameArray{"logup_inv", 4, 32, true, 0});          // 128 E elems
    links[l].moment = {std::move(m0), std::move(m1)};
  }
  return links;
}

static void test_17_to_4_fused_and_single_limb() {
  const std::vector<FrameLink> orig = make_17_link_llama8b_schedule();
  FusedFrameConfig cfg;
  cfg.target_links = 4;
  cfg.single_limb_packing = true;
  cfg.single_limb_keep_pct = 52;
  cfg.log_ell = 10;  // 1,024 entries/row (1,008 usable after 16-entry pad)
  cfg.answers = 1;

  std::vector<FrameLink> fused_links;
  std::vector<FusedLinkMapping> mapping;
  LayoutLines fused_layout;
  FusedFrameStats stats;

  const char *err = fuse_frame_plan(orig, cfg, fused_links, mapping, fused_layout, stats);
  CHECK(err == nullptr, err ? err : "fuse_frame_plan failed");
  if (err) return;

  // 1. Link count & boundary reduction (17 -> 4 links, 16 -> 3 boundaries)
  CHECK(stats.orig_links == 17, "expected 17 original links");
  CHECK(stats.fused_links == 4, "expected 4 fused links");
  CHECK(stats.orig_boundaries == 16, "expected 16 original boundaries");
  CHECK(stats.fused_boundaries == 3, "expected 3 fused boundaries");
  CHECK(fused_links.size() == 4, "fused_links vector size mismatch");
  CHECK(mapping.size() == 17, "mapping size mismatch");

  // 2. Monotonic mapping and 100% link/moment coverage
  size_t total_orig_moments = 0, total_fused_moments = 0;
  for (const auto &l : orig) total_orig_moments += l.moment.size();
  for (const auto &l : fused_links) total_fused_moments += l.moment.size();
  CHECK(total_orig_moments == total_fused_moments, "fused links must preserve 100% of moments");
  for (size_t i = 1; i < mapping.size(); i++) {
    CHECK(mapping[i].fused_link >= mapping[i - 1].fused_link, "fused_link mapping must be monotonic");
  }
  CHECK(mapping.front().fused_link == 0 && mapping.back().fused_link == 3, "mapping must span [0, 3]");

  // 3. Exact kept-buffer elimination: 16 original life=1 buffers -> only 3 cross fused boundaries!
  CHECK(stats.orig_kept_arrays == 16, "expected 16 original kept arrays");
  CHECK(stats.fused_kept_arrays == 3, "expected exactly 3 cross-boundary kept arrays");
  CHECK(stats.eliminated_kept_arrays == 13, "expected 13 intra-link kept arrays eliminated");

  // 4. Witness row reduction (~-48% committed rows)
  const double red_pct = stats.row_reduction_pct();
  std::printf("[bet10] 17->4 fused + single-limb: orig_rows=%llu -> fused_rows=%llu (-%.2f%%), "
              "boundaries %zu -> %zu, kept_buffers %zu -> %zu\n",
              (unsigned long long)stats.orig_witness_rows, (unsigned long long)stats.fused_witness_rows, red_pct,
              stats.orig_boundaries, stats.fused_boundaries, stats.orig_kept_arrays, stats.fused_kept_arrays);
  CHECK(stats.fused_witness_rows < stats.orig_witness_rows, "fused witness rows must strictly decrease");
  CHECK(red_pct >= 40.0 && red_pct <= 55.0, "expected ~48% witness row reduction");

  // Pure base-field element reduction check (exact -48% on F arrays, 0% on E arrays)
  u64 orig_f_elems = 0, fused_f_elems = 0, orig_e_elems = 0, fused_e_elems = 0;
  for (const auto &l : orig)
    for (const auto &m : l.moment)
      for (const auto &a : m) (a.over_E ? orig_e_elems : orig_f_elems) += a.rows * a.columns;
  for (const auto &l : fused_links)
    for (const auto &m : l.moment)
      for (const auto &a : m) (a.over_E ? fused_e_elems : fused_f_elems) += a.rows * a.columns;
  CHECK(orig_e_elems == fused_e_elems, "extension-field E arrays must be preserved verbatim");
  const double f_red_pct = 100.0 * (double)(orig_f_elems - fused_f_elems) / (double)orig_f_elems;
  std::printf("[bet10] base-field F witness elements: %llu -> %llu (-%.2f%%), E elements unchanged (%llu)\n",
              (unsigned long long)orig_f_elems, (unsigned long long)fused_f_elems, f_red_pct,
              (unsigned long long)orig_e_elems);
  CHECK(f_red_pct >= 47.0 && f_red_pct <= 49.0, "base-field witness packing must achieve ~48% reduction");

  // 5. Full FlashProve IOP frame legality check via req_frame() + req_layout_fault()
  Codes codes;
  codes.base.push_back(Code{cfg.log_ell + 1, size_t(1) << cfg.log_ell, 8});
  codes.mask.push_back(Code{cfg.log_ell + 1, size_t(1) << cfg.log_ell, 8});

  ReqShape shape;
  ReqLayout layout;
  const char *frame_err = req_frame(fused_links, fused_layout, cfg.answers, shape, layout);
  CHECK(frame_err == nullptr, frame_err ? frame_err : "req_frame rejected fused layout");
  if (!frame_err) {
    const char *fault = req_layout_fault(codes, shape, layout);
    CHECK(fault == nullptr, fault ? fault : "req_layout_fault rejected fused layout");

    // Verify dedicated mask_rows == 1 on each of the 4 fused links (exact-match ZK invariant)
    CHECK(shape.link.size() == 4, "ReqShape must have 4 links");
    for (size_t fl = 0; fl < shape.link.size(); fl++) {
      CHECK(!shape.link[fl].messages.empty(), "fused link has no messages");
      CHECK(shape.link[fl].messages[0].shape.mask_rows == 1, "first message of every fused link must carry mask_rows == 1");
      for (size_t mi = 1; mi < shape.link[fl].messages.size(); mi++) {
        CHECK(shape.link[fl].messages[mi].shape.mask_rows == 0, "subsequent messages must have mask_rows == 0");
      }
    }

    // Verify req_groups() cross-boundary kept handoffs: 4 link groups + 1 final test group = 5.
    // Exactly 3 links (1, 2, 3) receive a kept buffer; link 0 and the final test group receive 0.
    const std::vector<ReqGroup> groups = req_groups(shape);
    CHECK(groups.size() == 5, "expected 5 ReqGroups (4 fused links + 1 final proximity-test group)");
    CHECK(groups[0].born.empty(), "link 0 cannot inherit kept buffers");
    CHECK(groups[1].born.size() == 1, "link 1 must inherit exactly 1 cross-boundary kept buffer from link 0");
    CHECK(groups[2].born.size() == 1, "link 2 must inherit exactly 1 cross-boundary kept buffer from link 1");
    CHECK(groups[3].born.size() == 1, "link 3 must inherit exactly 1 cross-boundary kept buffer from link 2");
    CHECK(groups[4].born.empty(), "final proximity-test group must have 0 dangling kept buffers");
  }
}

static void test_multi_link_life_and_identity_packing() {
  // Test a 6-link schedule with a long-lived buffer (life = 3, from link 0 to link 3) fused into 2 links:
  // orig links [0,1,2] -> fused link 0; orig links [3,4,5] -> fused link 1.
  // So life = 3 crosses from fused link 0 to fused link 1 => fused life must equal 1!
  std::vector<FrameLink> orig(6);
  for (unsigned l = 0; l < 6; l++) {
    orig[l].name = "seg_" + std::to_string(l);
    std::vector<FrameArray> m0;
    m0.push_back(FrameArray{"w", 64, 16, false, 0});
    if (l == 0) m0.push_back(FrameArray{"long_kv", 16, 16, false, 3});
    orig[l].moment = {std::move(m0)};
  }

  FusedFrameConfig cfg;
  cfg.target_links = 2;
  cfg.single_limb_packing = false;  // identity packing: elements must match 100%
  cfg.log_ell = 8;                  // 256 entries/row
  cfg.answers = 1;

  std::vector<FrameLink> fused;
  std::vector<FusedLinkMapping> mapping;
  LayoutLines fused_layout;
  FusedFrameStats stats;
  const char *err = fuse_frame_plan(orig, cfg, fused, mapping, fused_layout, stats);
  CHECK(err == nullptr, err ? err : "6->2 fuse_frame_plan failed");
  if (err) return;

  CHECK(stats.orig_witness_elements == stats.fused_witness_elements, "identity packing must preserve exact element count");
  CHECK(stats.fused_kept_arrays == 1, "long_kv crossing [0..2] -> [3..5] must stay kept");
  CHECK(fused[0].moment[0][1].life == 1, "long_kv fused life must remap 3 -> 1");

  Codes codes;
  codes.base.push_back(Code{cfg.log_ell + 1, size_t(1) << cfg.log_ell, 8});
  codes.mask.push_back(Code{cfg.log_ell + 1, size_t(1) << cfg.log_ell, 8});
  ReqShape shape;
  ReqLayout layout;
  CHECK(req_frame(fused, fused_layout, cfg.answers, shape, layout) == nullptr, "6->2 req_frame failed");
  CHECK(req_layout_fault(codes, shape, layout) == nullptr, "6->2 req_layout_fault failed");
}

int main() {
  test_17_to_4_fused_and_single_limb();
  test_multi_link_life_and_identity_packing();
  if (g_failures == 0) {
    std::printf("ALL FUSED FRAME PLAN TESTS PASSED\n");
    return 0;
  }
  std::printf("FUSED FRAME PLAN TESTS FAILED: %d failure(s)\n", g_failures);
  return 1;
}

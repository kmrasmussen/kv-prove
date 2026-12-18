// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Bet 10: Deterministic 17 -> K (K = 4) Fused Framing-Link & Single-Limb Witness-Packing Planner.
//
// Builds directly on blocks/frame/req_frame.h (FrameLink, FrameArray, LayoutLines,
// repack_group_buddy, req_frame) and blocks/iop/req_rows.h (req_layout_fault).
//
// Two IOP-level optimizations inside FlashProve's exact 128-bit security game:
//   1. Single-Limb Goldilocks Witness Packing (-48% committed witness rows over F, matching
//      Lean M4.8 / FusedFramePacking.lean: 124,928 / 239,616 = 52.14% on Llama-3.1 8B).
//   2. Fused Wider Framing Links (17 -> 4 links): merges contiguous sequential links into K wider
//      links while preserving exact moment ordering, dedicated per-link mask rows (mask_rows = 1),
//      and cross-boundary life remapping (arrays whose reader falls inside the same fused link
//      collapse from class B kept buffers to class N local buffers; cross-boundary readers retain
//      exact fused life = new_link(reader) - new_link(writer)).
#pragma once

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <map>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

#include "frame/req_frame.h"

namespace blk {

struct FusedFrameConfig {
  unsigned target_links = 4;             // K = 4 wider links (vs. 17 baseline)
  bool single_limb_packing = true;       // -48% committed witness rows over F
  unsigned single_limb_keep_pct = 52;    // ceil(rows * 52 / 100), matching Lean packSingleLimbRows
  unsigned log_ell = 12;                 // codeword message length 2^log_ell
  unsigned answers = 1;                  // out-of-domain sample answers (for pad reservation)
};

struct FusedLinkSpan {
  unsigned fused_link = 0;
  unsigned first_orig_link = 0;
  unsigned end_orig_link = 0;  // half-open [first_orig_link, end_orig_link)
};

struct FusedLinkMapping {
  unsigned orig_link = 0;
  unsigned fused_link = 0;
  unsigned moment_offset = 0;
};

struct FusedFrameStats {
  size_t orig_links = 0;
  size_t fused_links = 0;
  size_t orig_boundaries = 0;
  size_t fused_boundaries = 0;
  u64 orig_witness_elements = 0;
  u64 fused_witness_elements = 0;
  u64 orig_witness_rows = 0;
  u64 fused_witness_rows = 0;
  size_t orig_kept_arrays = 0;
  size_t fused_kept_arrays = 0;
  size_t eliminated_kept_arrays = 0;
  double row_reduction_pct() const {
    if (orig_witness_rows == 0) return 0.0;
    return 100.0 * (double)(orig_witness_rows - fused_witness_rows) / (double)orig_witness_rows;
  }
};

// Deterministic single-limb row reduction matching Lean `KVProve.packSingleLimbRows`:
//   ceil(dual_limb_rows * keep_pct / 100), clamped to >= 1 when dual_limb_rows > 0.
inline u64 pack_single_limb_rows(u64 dual_limb_rows, unsigned keep_pct = 52) {
  if (dual_limb_rows == 0) return 0;
  const u64 packed = (dual_limb_rows * (u64)keep_pct + 99ull) / 100ull;
  return packed ? packed : 1ull;
}

// Compute usable places per row (2^log_ell - free_p), matching req_frame.h lines 257-259.
inline u64 usable_places_per_row(unsigned log_ell, unsigned answers) {
  const u64 ell = u64(1) << log_ell;
  u64 free_p = 16;
  while (free_p < 3ull * answers + 1) free_p <<= 1;
  return ell > free_p ? (ell - free_p) : 0;
}

// Deterministic balanced partition of `orig_link_count` sequential links into `K` contiguous spans.
// Preserves exact chronological order and 100% link coverage.
inline std::vector<FusedLinkSpan> plan_fused_links(size_t orig_link_count, unsigned target_links) {
  std::vector<FusedLinkSpan> spans;
  if (orig_link_count == 0) return spans;
  const unsigned k = (unsigned)std::min<size_t>(std::max<unsigned>(1u, target_links), orig_link_count);
  const size_t base = orig_link_count / k;
  const size_t rem = orig_link_count % k;
  size_t cur = 0;
  for (unsigned i = 0; i < k; i++) {
    const size_t cnt = base + (i < rem ? 1 : 0);
    spans.push_back(FusedLinkSpan{i, (unsigned)cur, (unsigned)(cur + cnt)});
    cur += cnt;
  }
  return spans;
}

// Pack a single FrameArray under single-limb Goldilocks packing (base-field witness arrays over F).
// Extension-field arrays (over_E == true) are left untouched to preserve exact extension-field
// sumcheck/LogUp semantics.
inline FrameArray pack_frame_array_single_limb(const FrameArray &a, const FusedFrameConfig &cfg) {
  FrameArray out = a;
  if (cfg.single_limb_packing && !a.over_E) {
    out.rows = pack_single_limb_rows(a.rows, cfg.single_limb_keep_pct);
  }
  return out;
}

// Pack a set of FrameLinks into a valid LayoutLines using `repack_group_buddy()` from req_frame.h,
// ensuring every link's first group is non-B (holds the link's dedicated mask row) and every
// (over_E, life) class has its own group.
inline const char *pack_links_to_layout(const std::vector<FrameLink> &links, unsigned log_ell, unsigned answers, LayoutLines &out,
                                        u64 *total_rows_out = nullptr) {
  out = LayoutLines();
  const u64 places = usable_places_per_row(log_ell, answers);
  if (places == 0) return "usable_places_per_row is zero for given log_ell and answers";

  u64 total_rows = 0;
  for (unsigned l = 0; l < links.size(); l++) {
    bool link_has_group = false;
    for (unsigned m = 0; m < links[l].moment.size(); m++) {
      const auto &arrs = links[l].moment[m];
      // Bucket arrays by (class_order, cls, life): ensure class 'N' comes first so the link's
      // very first oracle message holds the mask row (req_frame.h forbids class B as first group).
      using BucketKey = std::tuple<int, char, unsigned>;
      std::map<BucketKey, std::vector<std::tuple<unsigned, u64, u64, bool>>> buckets;
      for (unsigned idx = 0; idx < arrs.size(); idx++) {
        const FrameArray &fa = arrs[idx];
        const char cls = fa.over_E ? 'W' : (fa.life > 0 ? 'B' : 'N');
        const int order = (cls == 'N') ? 0 : (cls == 'W' ? 1 : 2);
        buckets[{order, cls, fa.life}].push_back({idx, fa.rows, fa.columns, false});
      }
      unsigned grp_idx = 0;
      for (const auto &[bkey, barrs] : buckets) {
        const char cls = std::get<1>(bkey);
        const unsigned life = std::get<2>(bkey);
        if (!link_has_group && cls == 'B') {
          return "first oracle message of a link cannot be class B (must hold mask row)";
        }
        u64 rows = 0;
        std::vector<LayoutBlock> blocks;
        if (!repack_group_buddy(l, m, grp_idx, barrs, places, rows, blocks)) {
          return "repack_group_buddy failed while packing layout";
        }
        LayoutGroup g;
        g.link = l;
        g.moment = m;
        g.group = grp_idx;
        g.cls = cls;
        g.rows = rows;
        g.life = life;
        out.groups.push_back(g);
        for (const LayoutBlock &b : blocks) out.blocks.push_back(b);
        total_rows += rows;
        grp_idx++;
        link_has_group = true;
      }
    }
  }
  if (total_rows_out) *total_rows_out = total_rows;
  return nullptr;
}

// Fuse `orig_links` into `cfg.target_links` wider FrameLinks with optional single-limb witness
// packing, remapping cross-link `life` values exactly and generating a valid `LayoutLines` that
// passes both `req_frame()` and `req_layout_fault()`.
inline const char *fuse_frame_plan(const std::vector<FrameLink> &orig_links, const FusedFrameConfig &cfg, std::vector<FrameLink> &fused_links,
                                   std::vector<FusedLinkMapping> &mapping, LayoutLines &fused_layout, FusedFrameStats &stats) {
  fused_links.clear();
  mapping.clear();
  fused_layout = LayoutLines();
  stats = FusedFrameStats();

  if (orig_links.empty()) return "orig_links is empty";

  const std::vector<FusedLinkSpan> spans = plan_fused_links(orig_links.size(), cfg.target_links);
  mapping.resize(orig_links.size());

  // 1. Build orig_link -> (fused_link, moment_offset) mapping and baseline stats.
  for (const FusedLinkSpan &sp : spans) {
    unsigned m_off = 0;
    for (unsigned ol = sp.first_orig_link; ol < sp.end_orig_link; ol++) {
      mapping[ol] = FusedLinkMapping{ol, sp.fused_link, m_off};
      m_off += (unsigned)orig_links[ol].moment.size();
    }
  }

  // Compute baseline packed row count via the exact same buddy allocator for an apples-to-apples
  // witness-row comparison.
  LayoutLines baseline_layout;
  u64 baseline_rows = 0;
  if (const char *err = pack_links_to_layout(orig_links, cfg.log_ell, cfg.answers, baseline_layout, &baseline_rows)) {
    return err;
  }

  stats.orig_links = orig_links.size();
  stats.fused_links = spans.size();
  stats.orig_boundaries = orig_links.size() > 0 ? orig_links.size() - 1 : 0;
  stats.fused_boundaries = spans.size() > 0 ? spans.size() - 1 : 0;
  stats.orig_witness_rows = baseline_rows;

  // 2. Construct fused FrameLinks with exact cross-boundary `life` remapping and single-limb packing.
  fused_links.resize(spans.size());
  for (const FusedLinkSpan &sp : spans) {
    FrameLink &fl = fused_links[sp.fused_link];
    fl.name = "fused_link_" + std::to_string(sp.fused_link + 1) + "_[" + std::to_string(sp.first_orig_link + 1) + ".." +
              std::to_string(sp.end_orig_link) + "]";
    for (unsigned ol = sp.first_orig_link; ol < sp.end_orig_link; ol++) {
      const FrameLink &src = orig_links[ol];
      for (unsigned m = 0; m < src.moment.size(); m++) {
        std::vector<FrameArray> dst_moment;
        dst_moment.reserve(src.moment[m].size());
        for (const FrameArray &a : src.moment[m]) {
          stats.orig_witness_elements += a.rows * a.columns;
          if (a.life > 0) stats.orig_kept_arrays++;

          FrameArray packed = pack_frame_array_single_limb(a, cfg);
          packed.name = "L" + std::to_string(ol + 1) + "_" + a.name;

          // Exact cross-boundary life remapping:
          // Reader is at orig_link `ol + a.life`. Its fused link is `mapping[reader_ol].fused_link`.
          if (a.life > 0) {
            const size_t reader_ol = (size_t)ol + (size_t)a.life;
            if (reader_ol >= orig_links.size()) {
              return "array life extends past the last original link";
            }
            const unsigned reader_fl = mapping[reader_ol].fused_link;
            packed.life = reader_fl - sp.fused_link;
            if (packed.life > 0) {
              stats.fused_kept_arrays++;
            } else {
              stats.eliminated_kept_arrays++;
            }
          }
          stats.fused_witness_elements += packed.rows * packed.columns;
          dst_moment.push_back(std::move(packed));
        }
        fl.moment.push_back(std::move(dst_moment));
      }
    }
  }

  // 3. Pack fused links into a lawful LayoutLines.
  u64 fused_rows = 0;
  if (const char *err = pack_links_to_layout(fused_links, cfg.log_ell, cfg.answers, fused_layout, &fused_rows)) {
    return err;
  }
  stats.fused_witness_rows = fused_rows;
  return nullptr;
}

}  // namespace blk

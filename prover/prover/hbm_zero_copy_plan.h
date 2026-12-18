// Copyright 2026 KV-Prove Contributors
// SPDX-License-Identifier: Apache-2.0
//
// Bet 5: Zero-Copy HBM3 Direct Weight Slab Planner (pure C++17, host-testable).
//
// Computes non-overlapping, 256-byte-aligned permanent HBM3 offsets for every announced
// weight unit so BlockWeights::fill() writes weights directly into their final read-only
// HBM3 addresses. Eliminates the 5 GB read + 5 GB write = 10 GB/pass (30 GB/turn across
// wave + 2 opening walks) HBM3-to-HBM3 D2D staging copies of Bet 1, while keeping the
// staging rooms unmapped (room(r) == {nullptr, 0}) so close_memory.cuh never lends or
// zeroes the resident weight slab.
//
// Zero protocol changes; bit-for-bit identical proofs.
#pragma once

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <map>
#include <utility>
#include <vector>

namespace kvprove {

struct HbmUnitSpec {
  int part_id = 0;  // 0 = rest, 1 = experts
  int number = 0;   // group index or expert/end unit index
  size_t bytes = 0; // unit payload bytes (without slack)
};

struct HbmZeroCopyPlan {
  static constexpr size_t ALIGN = 256;
  static constexpr size_t MAX_AUTO_HEADROOM = (size_t)24 << 30; // 24 GiB on 80 GB H100

  bool fits = false;
  size_t total_bytes = 0;
  size_t headroom_bytes = 0;
  // Maps (part_id, unit_number) -> byte offset inside the contiguous HBM3 slab.
  std::map<std::pair<int, int>, size_t> offsets;

  static size_t align_up(size_t n) { return (n + ALIGN - 1) & ~(ALIGN - 1); }

  // Adaptive default headroom: reserves min(24 GiB, total_vram / 2) so 8B (5 GB) and 70B (38 GB)
  // fit on 80 GB H100, 1B (0.6 GB) fits on 24 GB RTX 4090 / L4, and 400B (232 GB) safely falls back.
  static size_t resolve_headroom(size_t requested_headroom, size_t total_vram) {
    if (requested_headroom > 0) return requested_headroom;
    return std::min(MAX_AUTO_HEADROOM, total_vram / 2);
  }

  // Plans non-overlapping 256-byte-aligned HBM3 offsets for all announced units.
  // Returns true iff zero-copy direct residency is safe to activate.
  bool build(const std::vector<HbmUnitSpec> &units, size_t slack, size_t free_vram, size_t total_vram,
             size_t requested_headroom = 0, bool scribble_test_mode = false) {
    fits = false;
    total_bytes = 0;
    offsets.clear();
    headroom_bytes = resolve_headroom(requested_headroom, total_vram);
    if (scribble_test_mode || units.empty()) return false;

    size_t off = 0;
    for (const HbmUnitSpec &u : units) {
      const size_t span = align_up(u.bytes + slack);
      if (span == 0) continue;
      // Guard against overflow or duplicate (part_id, number) keys.
      if (offsets.count({u.part_id, u.number})) return false;
      if (off > SIZE_MAX - span) return false;
      offsets[{u.part_id, u.number}] = off;
      off += span;
    }
    total_bytes = off;
    if (total_bytes == 0) return false;
    if (free_vram < headroom_bytes || free_vram - headroom_bytes < total_bytes) {
      offsets.clear();
      return false;
    }
    fits = true;
    return true;
  }

  // Returns the permanent device pointer for (part_id, number), or nullptr if absent.
  char *ptr_for(char *slab_base, int part_id, int number) const {
    if (!fits || !slab_base) return nullptr;
    const auto it = offsets.find({part_id, number});
    return it == offsets.end() ? nullptr : slab_base + it->second;
  }
};

} // namespace kvprove

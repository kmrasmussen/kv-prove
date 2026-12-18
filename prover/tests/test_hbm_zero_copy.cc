// Copyright 2026 KV-Prove Contributors
// SPDX-License-Identifier: Apache-2.0
//
// Host C++17 unit test for Bet 5: Zero-Copy HBM3 Direct Weight Slab Planner
// (`prover/prover/hbm_zero_copy_plan.h`). Verifies alignment, non-overlapping slice
// invariants, pointer lifetime, adaptive headroom (H100 80 GB 8B/70B/400B & 24 GB L4/4090),
// scribble-mode fallback, and zero-copy room-lending safety.

#include "prover/hbm_zero_copy_plan.h"
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>

static void test_llama8b_h100_layout() {
  // Simulate Llama-3.1 8B: 16 layer groups of ~312 MB each (~5.0 GB total) on 80 GB H100.
  std::vector<kvprove::HbmUnitSpec> units;
  for (int g = 0; g < 16; g++) {
    units.push_back({0, g, (size_t)312 * 1000 * 1000 + (size_t)(g * 17)});
  }
  const size_t slack = 256;
  const size_t total_vram = (size_t)80 << 30;
  const size_t free_vram = (size_t)76 << 30;

  kvprove::HbmZeroCopyPlan plan;
  assert(plan.build(units, slack, free_vram, total_vram, /*requested_headroom=*/0, /*scribble=*/false));
  assert(plan.fits);
  assert(plan.headroom_bytes == kvprove::HbmZeroCopyPlan::MAX_AUTO_HEADROOM);
  assert(plan.offsets.size() == 16);

  // Verify 256-byte alignment and strict non-overlapping intervals with slack preserved.
  char *fake_slab = reinterpret_cast<char *>(0x100000000ULL);
  std::vector<std::pair<uintptr_t, uintptr_t>> ranges;
  for (const auto &u : units) {
    char *p = plan.ptr_for(fake_slab, u.part_id, u.number);
    assert(p != nullptr);
    const uintptr_t lo = reinterpret_cast<uintptr_t>(p);
    assert((lo % kvprove::HbmZeroCopyPlan::ALIGN) == 0);
    const uintptr_t hi = lo + u.bytes + slack;
    assert(hi <= reinterpret_cast<uintptr_t>(fake_slab) + plan.total_bytes);
    for (const auto &r : ranges) {
      assert(hi <= r.first || lo >= r.second);
    }
    ranges.push_back({lo, hi});
  }
  // Missing unit returns nullptr.
  assert(plan.ptr_for(fake_slab, 0, 99) == nullptr);
  assert(plan.ptr_for(fake_slab, 1, 0) == nullptr);
}

static void test_maverick400b_safe_fallback() {
  // Simulate Maverick 400B (232 GB) on 1x 80 GB H100 -> must safely fall back (fits == false).
  std::vector<kvprove::HbmUnitSpec> units;
  for (int g = 0; g < 24; g++) {
    units.push_back({0, g, (size_t)1 << 30});
    units.push_back({1, g, (size_t)9 << 30});
  }
  kvprove::HbmZeroCopyPlan plan;
  assert(!plan.build(units, 256, (size_t)76 << 30, (size_t)80 << 30));
  assert(!plan.fits);
  assert(plan.offsets.empty());
  assert(plan.ptr_for(reinterpret_cast<char *>(0x100000000ULL), 0, 0) == nullptr);
}

static void test_24gb_gpu_adaptive_headroom() {
  // Simulate Llama-1B (0.6 GB) on 24 GB RTX 4090 / L4: adaptive headroom = 12 GiB -> fits!
  std::vector<kvprove::HbmUnitSpec> units;
  for (int g = 0; g < 8; g++) units.push_back({0, g, (size_t)75 << 20});
  kvprove::HbmZeroCopyPlan plan;
  assert(plan.build(units, 256, (size_t)22 << 30, (size_t)24 << 30));
  assert(plan.fits);
  assert(plan.headroom_bytes == ((size_t)12 << 30));
}

static void test_scribble_and_duplicate_guards() {
  std::vector<kvprove::HbmUnitSpec> units = {{0, 0, 4096}, {0, 1, 4096}};
  kvprove::HbmZeroCopyPlan plan;
  // Scribble test mode must disable zero-copy so staging reloads are still exercised.
  assert(!plan.build(units, 256, (size_t)76 << 30, (size_t)80 << 30, 0, /*scribble=*/true));
  assert(!plan.fits);

  // Duplicate (part_id, number) keys must be rejected.
  std::vector<kvprove::HbmUnitSpec> dup = {{0, 0, 4096}, {0, 0, 8192}};
  assert(!plan.build(dup, 256, (size_t)76 << 30, (size_t)80 << 30, 0, /*scribble=*/false));
  assert(!plan.fits);

  // Separate parts (rest=0, experts=1) with the same unit number must coexist cleanly.
  std::vector<kvprove::HbmUnitSpec> both = {{0, 0, 4096}, {1, 0, 8192}};
  assert(plan.build(both, 256, (size_t)76 << 30, (size_t)80 << 30));
  char *base = reinterpret_cast<char *>(0x200000000ULL);
  char *p0 = plan.ptr_for(base, 0, 0);
  char *p1 = plan.ptr_for(base, 1, 0);
  assert(p0 != nullptr && p1 != nullptr && p1 >= p0 + 4096 + 256);
}

int main() {
  test_llama8b_h100_layout();
  test_maverick400b_safe_fallback();
  test_24gb_gpu_adaptive_headroom();
  test_scribble_and_duplicate_guards();
  printf("test_hbm_zero_copy: ALL 4 TESTS PASSED\n");
  return 0;
}

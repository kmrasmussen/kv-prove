// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Host C++17 unit test for Bet 6 (`hf::NodesCache`, prover/hash_commitment/hf_nodes_cache.h):
// verifies multi-turn reuse of cached leaf-table Merkle nodes (`heap`) across `-spool` batches,
// bit-for-bit identical upper-level digests vs. fresh rebuild, leaf-table rotation invalidation,
// file mutation/truncation/deletion invalidation, in-memory root corruption detection, and zero
// leaks under ASan/UBSan.
//
// Build (from repo root):
//   g++ -std=c++17 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined -Iprover prover/hash_commitment/tests/hf_nodes_cache_test.cpp -o /tmp/hf_nodes_cache_test
//   /tmp/hf_nodes_cache_test

#include "hash_commitment/hf_nodes_cache.h"

#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fcntl.h>
#include <string>
#include <sys/stat.h>
#include <unistd.h>
#include <vector>

namespace {

constexpr size_t kDW = 8;  // 32-byte digest (8 x uint32_t)

// Deterministic toy Merkle fold matching the exact heap layout of `hf::kept_rebuild`:
//   - level `s` (lowest kept level) lives in `heap[half_words .. 2*half_words - 1]`
//   - upper levels `s+1 .. ln` live in `heap[DW .. half_words - 1]`
//   - `heap[DW .. 2*DW - 1]` is the tree root (`kept.root()`)
//   - `heap[0 .. DW - 1]` is zeroed
void toy_kept_rebuild(std::vector<uint32_t> &heap, int ln, int s) {
  for (int l = s + 1; l <= ln; ++l) {
    const size_t count = static_cast<size_t>(1) << (ln - l);
    const size_t out_off = (static_cast<size_t>(1) << (ln - l)) * kDW;
    const size_t in_off = (static_cast<size_t>(1) << (ln - (l - 1))) * kDW;
    for (size_t j = 0; j < count; ++j) {
      const uint32_t *left = heap.data() + in_off + (2 * j) * kDW;
      const uint32_t *right = heap.data() + in_off + (2 * j + 1) * kDW;
      uint32_t *dst = heap.data() + out_off + j * kDW;
      for (size_t w = 0; w < kDW; ++w) {
        uint32_t mix = (left[w] * 2654435761u) ^ (right[(w + 3) % kDW] * 2246822519u) ^
                       static_cast<uint32_t>((l << 16) ^ j ^ (w * 0x9e3779b9u));
        dst[w] = mix ^ (mix >> 13);
      }
    }
  }
  std::memset(heap.data(), 0, kDW * sizeof(uint32_t));
}

bool write_all(const std::string &path, const void *data, size_t bytes) {
  int fd = ::open(path.c_str(), O_WRONLY | O_CREAT | O_TRUNC | O_CLOEXEC, 0600);
  if (fd < 0) return false;
  const char *p = static_cast<const char *>(data);
  size_t off = 0;
  while (off < bytes) {
    ssize_t n = ::write(fd, p + off, bytes - off);
    if (n <= 0) {
      ::close(fd);
      return false;
    }
    off += static_cast<size_t>(n);
  }
  ::close(fd);
  return true;
}

struct SimKeeper {
  int ln = 12;
  int s = 4;  // 2^(12-4) = 256 kept digests in level s, 512 total digests in heap
  std::vector<uint32_t> heap;
  hf::NodesCache cache;
  int rebuild_calls = 0;
  int cache_hits = 0;

  SimKeeper() {
    const size_t total_digests = static_cast<size_t>(2) << (ln - s);
    heap.assign(total_digests * kDW, 0u);
  }

  size_t half_bytes() const { return (heap.size() * sizeof(uint32_t)) / 2; }
  const uint32_t *kept_root() const { return heap.data() + kDW; }

  // Mirrors Unit::leaf_begin() + Unit::load_the_nodes()
  bool leaf_begin(const uint32_t *expected_root, const std::string &nodes_path) {
    const size_t half = half_bytes();
    if (cache.is_hit(expected_root, kDW, nodes_path.c_str(), half, kept_root())) {
      cache_hits++;
      return true;
    }
    cache.invalidate();
    int fd = ::open(nodes_path.c_str(), O_RDONLY | O_CLOEXEC | O_NONBLOCK | O_NOCTTY);
    struct stat st;
    bool ok = fd >= 0 && ::fstat(fd, &st) == 0 && S_ISREG(st.st_mode) &&
              static_cast<size_t>(st.st_size) == half;
    if (ok) {
      char *dst = reinterpret_cast<char *>(heap.data()) + half;
      size_t off = 0;
      while (off < half) {
        ssize_t n = ::read(fd, dst + off, half - off);
        if (n <= 0) {
          ok = false;
          break;
        }
        off += static_cast<size_t>(n);
      }
    }
    if (fd >= 0) ::close(fd);
    if (!ok) return false;
    toy_kept_rebuild(heap, ln, s);
    rebuild_calls++;
    if (std::memcmp(kept_root(), expected_root, kDW * sizeof(uint32_t)) != 0) {
      cache.invalidate();
      return false;
    }
    cache.record(expected_root, kDW, nodes_path.c_str(), half, st);
    return true;
  }
};

std::vector<uint32_t> make_leaf_level(size_t half_words, uint32_t seed) {
  std::vector<uint32_t> level(half_words);
  for (size_t i = 0; i < half_words; ++i) {
    level[i] = static_cast<uint32_t>(i * 1664525u + seed * 1013904223u + 0x5bd1e995u);
  }
  return level;
}

}  // namespace

#define CHECK(cond)                                                                      \
  do {                                                                                   \
    if (!(cond)) {                                                                       \
      std::fprintf(stderr, "FAIL line %d: %s\n", __LINE__, #cond);                       \
      return 1;                                                                          \
    }                                                                                    \
  } while (0)

int main() {
  char tmpl[] = "/tmp/hf_nodes_cache_test_XXXXXX";
  char *dir = ::mkdtemp(tmpl);
  CHECK(dir != nullptr);
  const std::string leaf1_path = std::string(dir) + "/leaf1_hcnodes.bin";
  const std::string leaf2_path = std::string(dir) + "/leaf2_hcnodes.bin";

  SimKeeper keeper;
  const size_t half_bytes = keeper.half_bytes();
  const size_t half_words = half_bytes / sizeof(uint32_t);

  // Build reference heaps for two distinct leaf tables
  const auto level1 = make_leaf_level(half_words, 1);
  const auto level2 = make_leaf_level(half_words, 2);
  CHECK(write_all(leaf1_path, level1.data(), half_bytes));
  CHECK(write_all(leaf2_path, level2.data(), half_bytes));

  std::vector<uint32_t> ref1(2 * half_words, 0u);
  std::memcpy(ref1.data() + half_words, level1.data(), half_bytes);
  toy_kept_rebuild(ref1, keeper.ln, keeper.s);
  const uint32_t *root1 = ref1.data() + kDW;

  std::vector<uint32_t> ref2(2 * half_words, 0u);
  std::memcpy(ref2.data() + half_words, level2.data(), half_bytes);
  toy_kept_rebuild(ref2, keeper.ln, keeper.s);
  const uint32_t *root2 = ref2.data() + kDW;

  // 1. Multi-turn reuse on leaf 1: Turn 1 cold rebuild, Turns 2..64 all O(1) cache hits
  for (int turn = 0; turn < 64; ++turn) {
    CHECK(keeper.leaf_begin(root1, leaf1_path));
    CHECK(keeper.heap == ref1);  // bit-for-bit identical Merkle heap every single turn
  }
  CHECK(keeper.rebuild_calls == 1);
  CHECK(keeper.cache_hits == 63);

  // 2. Leaf-table rotation to leaf 2: forces rebuild once, then hits on subsequent turns
  CHECK(keeper.leaf_begin(root2, leaf2_path));
  CHECK(keeper.heap == ref2);
  CHECK(keeper.rebuild_calls == 2);
  CHECK(keeper.cache_hits == 63);

  for (int turn = 0; turn < 8; ++turn) {
    CHECK(keeper.leaf_begin(root2, leaf2_path));
    CHECK(keeper.heap == ref2);
  }
  CHECK(keeper.rebuild_calls == 2);
  CHECK(keeper.cache_hits == 71);

  // 3. In-memory root corruption must trigger cache miss & full rebuild
  keeper.heap[kDW] ^= 0x1u;
  CHECK(keeper.leaf_begin(root2, leaf2_path));
  CHECK(keeper.heap == ref2);
  CHECK(keeper.rebuild_calls == 3);
  CHECK(keeper.cache_hits == 71);

  // 4. Failed load (wrong root) must NOT poison cache
  uint32_t bad_root[kDW];
  std::memcpy(bad_root, root2, sizeof bad_root);
  bad_root[0] ^= 0xdeadbeefu;
  CHECK(!keeper.leaf_begin(bad_root, leaf2_path));
  CHECK(!keeper.cache.valid);
  // Next valid call must rebuild cleanly
  CHECK(keeper.leaf_begin(root2, leaf2_path));
  CHECK(keeper.heap == ref2);

  // 5. File truncation on disk must invalidate cache and fail load
  CHECK(::truncate(leaf2_path.c_str(), static_cast<off_t>(half_bytes - 4)) == 0);
  CHECK(!keeper.leaf_begin(root2, leaf2_path));
  CHECK(!keeper.cache.valid);

  // 6. File deletion on disk must invalidate cache and fail load
  CHECK(keeper.leaf_begin(root1, leaf1_path));
  CHECK(keeper.cache.valid);
  CHECK(::unlink(leaf1_path.c_str()) == 0);
  CHECK(!keeper.leaf_begin(root1, leaf1_path));
  CHECK(!keeper.cache.valid);

  // 7. Explicit forget()/invalidate() clears cache
  CHECK(write_all(leaf1_path, level1.data(), half_bytes));
  CHECK(keeper.leaf_begin(root1, leaf1_path));
  CHECK(keeper.cache.valid);
  keeper.cache.invalidate();
  CHECK(!keeper.cache.valid);
  int before = keeper.rebuild_calls;
  CHECK(keeper.leaf_begin(root1, leaf1_path));
  CHECK(keeper.rebuild_calls == before + 1);

  // Cleanup temp files
  ::unlink(leaf1_path.c_str());
  ::unlink(leaf2_path.c_str());
  ::rmdir(dir);

  std::printf("hf_nodes_cache_test: ALL PASS (64-turn reuse: 1 rebuild + 63 hits, bit-for-bit identical)\n");
  return 0;
}

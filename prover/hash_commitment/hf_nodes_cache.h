// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Persistent cache metadata for a leaf table's stored Merkle-tree nodes (`heap`) in
// prover/hash_commitment/hf_keeper.cu.
//
// Background (Bet 6):
//   In `-spool` mode, `Unit::setup()` allocates `heap` once in pinned host memory and
//   `Unit::leaf_end()` leaves `heap` intact between batches. Every opening reads `heap` as
//   strictly `const u32 *` (`hf::show_columns()`, `hf::top_layer()`). Without caching, every
//   subsequent batch on the same leaf table re-reads `hcnodes.bin` and re-runs `hf::kept_rebuild()`
//   (~1.20-1.36 s of CPU BLAKE2b hashing on H100) to reconstruct the exact same immutable upper
//   Merkle levels.
//
// Invariants:
//   - A cache hit requires ALL of:
//       1. Previous load succeeded (`valid == true`) and was not invalidated.
//       2. Requested 32-byte Merkle root equals the cached root.
//       3. Requested `nodes_file` path equals the cached path.
//       4. Expected stored-level byte size (`half`) equals the cached file size.
//       5. Current in-memory `heap` root (`kept.root()`) still equals the requested root.
//       6. `::stat(nodes_file)` still resolves to a regular file with identical
//          `(st_dev, st_ino, st_size, st_mtim, st_ctim)`.
//   - Any mismatch (leaf table rotation, model change, file deletion/replacement/truncation,
//     corrupted in-memory root, failed prior load, or `forget()`) forces a full reload +
//     `hf::kept_rebuild()` and root verification.
//   - Zero protocol changes; `heap` contents on cache hit are bit-for-bit identical to a fresh
//     `read_in_pieces()` + `hf::kept_rebuild()`.
#pragma once

#include <cstddef>
#include <cstdint>
#include <cstring>
#include <string>
#include <sys/stat.h>

namespace hf {

struct NodesCache {
  static constexpr size_t MAX_ROOT_WORDS = 16;  // covers DW = 8 (32B) and DW = 12 (48B)

  bool valid = false;
  size_t root_words = 0;
  uint32_t root[MAX_ROOT_WORDS] = {0};
  std::string path;
  dev_t dev = 0;
  ino_t ino = 0;
  size_t size = 0;
  long mtime_sec = 0;
  long mtime_nsec = 0;
  long ctime_sec = 0;
  long ctime_nsec = 0;

  void invalidate() {
    valid = false;
    root_words = 0;
    std::memset(root, 0, sizeof root);
    path.clear();
    dev = 0;
    ino = 0;
    size = 0;
    mtime_sec = 0;
    mtime_nsec = 0;
    ctime_sec = 0;
    ctime_nsec = 0;
  }

  void record(const uint32_t *verified_root, size_t words, const char *verified_path,
              size_t half_bytes, const struct stat &st) {
    if (!verified_root || !verified_path || words == 0 || words > MAX_ROOT_WORDS ||
        !S_ISREG(st.st_mode) || static_cast<size_t>(st.st_size) != half_bytes) {
      invalidate();
      return;
    }
    valid = true;
    root_words = words;
    std::memcpy(root, verified_root, words * sizeof(uint32_t));
    path.assign(verified_path);
    dev = st.st_dev;
    ino = st.st_ino;
    size = half_bytes;
    mtime_sec = static_cast<long>(st.st_mtim.tv_sec);
    mtime_nsec = static_cast<long>(st.st_mtim.tv_nsec);
    ctime_sec = static_cast<long>(st.st_ctim.tv_sec);
    ctime_nsec = static_cast<long>(st.st_ctim.tv_nsec);
  }

  bool is_hit(const uint32_t *wanted_root, size_t words, const char *wanted_path,
              size_t expected_half, const uint32_t *heap_root) const {
    if (!valid || !wanted_root || !wanted_path || !heap_root) return false;
    if (words == 0 || words > MAX_ROOT_WORDS || words != root_words) return false;
    if (size != expected_half) return false;
    if (path != wanted_path) return false;
    if (std::memcmp(root, wanted_root, words * sizeof(uint32_t)) != 0) return false;
    if (std::memcmp(heap_root, wanted_root, words * sizeof(uint32_t)) != 0) return false;

    struct stat st;
    if (::stat(wanted_path, &st) != 0) return false;
    if (!S_ISREG(st.st_mode)) return false;
    if (static_cast<size_t>(st.st_size) != expected_half) return false;
    if (st.st_dev != dev || st.st_ino != ino) return false;
    if (static_cast<long>(st.st_mtim.tv_sec) != mtime_sec ||
        static_cast<long>(st.st_mtim.tv_nsec) != mtime_nsec)
      return false;
    if (static_cast<long>(st.st_ctim.tv_sec) != ctime_sec ||
        static_cast<long>(st.st_ctim.tv_nsec) != ctime_nsec)
      return false;
    return true;
  }
};

}  // namespace hf

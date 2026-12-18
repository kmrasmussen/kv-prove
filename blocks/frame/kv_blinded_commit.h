// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// KVPRV002: Blinded Zero-Knowledge Reed-Solomon (ZK-RS) KV-Cache Commitment,
// Salted BLAKE2b Merkle Tree (blocks/tree/), Blinded Prefix MLE Openings,
// and Algebraic kv_out Trace Binding.
//
// Closes Audit Finding C1: 0 B of clear (K, V) prefix activations ever appear
// in serialized public KVPRV002 checkpoints or proofs. Secret codewords, raw
// (K, V) rows, leaf salts, and Goldilocks mask symbols remain strictly
// prover-side.
//
// Mask budget per binary LSM level l:
//   r_l = (2^l + 2) * q
// accommodating up to 2^l prefix-read turns, 1 algebraic kv_out binding
// opening, and 1 binary LSM re-blinding merge opening with zero exhaustion.
//
// Shared between cp_prove (CUDA host), cp_verify (C++17), and C++20 unit tests.
#pragma once

#include "base.h"
#include "code/code.h"
#include "field/field.h"
#include "frame/kv_checkpoint.h"
#include "hash/hash.h"
#include "tree/positions.h"
#include "tree/tree.h"

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <memory>
#include <string>
#include <utility>
#include <vector>

namespace blk {

static constexpr char KV_BLINDED_MAGIC[8] = {'K', 'V', 'P', 'R', 'V', '0', '0', '2'};
static constexpr char KV_BLINDED_PROOF_MAGIC[8] = {'K', 'V', 'P', 'R', 'F', '0', '0', '2'};
static constexpr int16_t KV_CLAMP_LIMIT = 2047; // Exact 12-bit signed KV clamp [-2047, 2047]
static constexpr size_t KV_LEAF_SALT_BYTES = 40; // >= SALT_FLOOR_BYTES (40)

// Exact 12-bit clamping for KV activations (matches KVProve/Equivalence.lean).
inline int16_t kv_clamp_12bit(int16_t x) {
  if (x > KV_CLAMP_LIMIT) return KV_CLAMP_LIMIT;
  if (x < -KV_CLAMP_LIMIT) return -KV_CLAMP_LIMIT;
  return x;
}

// Level-scaled column-axis ZK-RS mask budget: r_l = (2^l + 2) * q.
inline u64 kv_lsm_mask_budget(u32 level, u32 queries_per_turn) {
  if (level >= 31 || queries_per_turn == 0) return 0;
  return (((u64)1 << level) + (u64)2) * (u64)queries_per_turn;
}

// Construct the Goldilocks ZK-RS Code (rate <= 1/4, blowup rho^-1 >= 4).
inline Code kv_zkrs_code(size_t message_width, u64 mask_budget, unsigned blowup_log2 = 2) {
  const size_t ell = message_width ? message_width : 1;
  const size_t r = (size_t)(mask_budget ? mask_budget : 1);
  const u64 dim = (u64)ell + (u64)r;
  unsigned log_n = ceil_log2(dim) + blowup_log2;
  if (log_n < 2) log_n = 2;
  return Code{log_n, ell, r};
}

// Check whether a checkpoint file starts with the KVPRV002 blinded magic.
inline bool kv_checkpoint_is_blinded(const std::string &path) {
  FILE *f = std::fopen(path.c_str(), "rb");
  if (!f) return false;
  char magic[8] = {0};
  const size_t got = std::fread(magic, 1, 8, f);
  std::fclose(f);
  return got == 8 && std::memcmp(magic, KV_BLINDED_MAGIC, 8) == 0;
}

// Seeded BLAKE2b-256 CSPRNG for prover-side Goldilocks mask symbols and leaf salts.
struct KvPrng {
  u8 seed[32] = {0};
  u64 counter = 0;

  explicit KvPrng(const u8 s[32]) { std::memcpy(seed, s, 32); }

  void next_block(u8 out[32]) {
    static constexpr char DOM[14] = {'k','v','-','p','r','n','g','-','v','2','-','c','t','r'};
    KvBlake2b256 h;
    h.update(DOM, sizeof(DOM));
    h.update(seed, 32);
    u8 ctr_le[8];
    for (int i = 0; i < 8; i++) ctr_le[i] = (u8)((counter >> (8 * i)) & 0xff);
    counter++;
    h.update(ctr_le, 8);
    h.finish(out);
  }

  // Exact uniform Goldilocks F element via rejection sampling (GL64::from_word).
  F uniform_F() {
    for (;;) {
      u8 blk_out[32];
      next_block(blk_out);
      for (int k = 0; k < 4; k++) {
        u64 w = 0;
        for (int b = 0; b < 8; b++) w |= (u64)blk_out[8 * k + b] << (8 * b);
        u64 canon = 0;
        if (BaseField::from_word(w, canon)) return F{canon};
      }
    }
  }

  void fill_salt(u8 salt[KV_LEAF_SALT_BYTES]) {
    u8 b0[32], b1[32];
    next_block(b0);
    next_block(b1);
    std::memcpy(salt, b0, 32);
    std::memcpy(salt + 32, b1, KV_LEAF_SALT_BYTES - 32);
  }
};

// Domain-separated BLAKE2b-256 Fiat-Shamir transcript for KVPRV002 openings & LSM merges.
struct KvTranscript {
  u8 state[32] = {0};

  explicit KvTranscript(const char *domain = "kv-prove-fs-v2") {
    KvBlake2b256 h;
    h.update(domain, std::strlen(domain));
    h.finish(state);
  }

  void absorb_bytes(const char *tag, const void *data, size_t len) {
    KvBlake2b256 h;
    static constexpr u8 SEP = 0x01;
    h.update(&SEP, 1);
    h.update(state, 32);
    const size_t tlen = std::strlen(tag);
    h.update_u32((u32)tlen);
    h.update(tag, tlen);
    h.update_u32((u32)len);
    if (len > 0) h.update(data, len);
    h.finish(state);
  }

  void absorb_u64(const char *tag, u64 v) {
    u8 b[8];
    for (int i = 0; i < 8; i++) b[i] = (u8)((v >> (8 * i)) & 0xff);
    absorb_bytes(tag, b, 8);
  }

  void absorb_digest(const char *tag, const Digest &d) {
    u8 b[32];
    digest_to_bytes(d, b);
    absorb_bytes(tag, b, 32);
  }

  void absorb_E(const char *tag, const E &e) {
    u8 b[24];
    for (int i = 0; i < 3; i++)
      for (int k = 0; k < 8; k++) b[8 * i + k] = (u8)((e.c[i].v >> (8 * k)) & 0xff);
    absorb_bytes(tag, b, 24);
  }

  void absorb_E_vec(const char *tag, const std::vector<E> &v) {
    KvBlake2b256 h;
    static constexpr u8 SEP = 0x02;
    h.update(&SEP, 1);
    h.update(state, 32);
    const size_t tlen = std::strlen(tag);
    h.update_u32((u32)tlen);
    h.update(tag, tlen);
    h.update_u32((u32)v.size());
    for (const E &e : v) {
      u8 b[24];
      for (int i = 0; i < 3; i++)
        for (int k = 0; k < 8; k++) b[8 * i + k] = (u8)((e.c[i].v >> (8 * k)) & 0xff);
      h.update(b, 24);
    }
    h.finish(state);
  }

  F challenge_F(const char *tag) {
    for (u64 ctr = 0;; ctr++) {
      KvBlake2b256 h;
      static constexpr u8 SEP = 0x03;
      h.update(&SEP, 1);
      h.update(state, 32);
      const size_t tlen = std::strlen(tag);
      h.update_u32((u32)tlen);
      h.update(tag, tlen);
      u8 cb[8];
      for (int i = 0; i < 8; i++) cb[i] = (u8)((ctr >> (8 * i)) & 0xff);
      h.update(cb, 8);
      u8 out[32];
      h.finish(out);
      std::memcpy(state, out, 32);
      for (int k = 0; k < 4; k++) {
        u64 w = 0;
        for (int b = 0; b < 8; b++) w |= (u64)out[8 * k + b] << (8 * b);
        u64 canon = 0;
        if (BaseField::from_word(w, canon)) return F{canon};
      }
    }
  }

  E challenge_E(const char *tag) {
    F c0 = challenge_F(tag);
    F c1 = challenge_F(tag);
    F c2 = challenge_F(tag);
    return E::from(c0, c1, c2);
  }

  // Derive q sorted, deduplicated column indices in [0, n).
  std::vector<u64> challenge_cols(const char *tag, u64 n, u32 q) {
    std::vector<u64> cols;
    if (n == 0 || q == 0) return cols;
    cols.reserve(q);
    for (u32 i = 0; i < q; i++) {
      F f = challenge_F(tag);
      cols.push_back(f.v % n);
    }
    std::sort(cols.begin(), cols.end());
    cols.erase(std::unique(cols.begin(), cols.end()), cols.end());
    return cols;
  }
};

// Hash one salted ZK-RS column leaf (mask symbol + real-row symbols + 40-byte salt).
inline Digest kv_hash_column_leaf(const Digest &tree_start, u64 col_idx,
                                  const std::vector<F> &col_syms,
                                  const std::array<u8, KV_LEAF_SALT_BYTES> &salt) {
  static constexpr char DOM[15] = {'k','v','-','z','k','r','s','-','l','e','a','f','-','v','2'};
  KvBlake2b256 h;
  h.update(DOM, sizeof(DOM));
  u8 start_b[32];
  digest_to_bytes(tree_start, start_b);
  h.update(start_b, 32);
  u8 idx_b[8];
  for (int i = 0; i < 8; i++) idx_b[i] = (u8)((col_idx >> (8 * i)) & 0xff);
  h.update(idx_b, 8);
  h.update_u32((u32)col_syms.size());
  for (F sym : col_syms) {
    u8 sb[8];
    for (int i = 0; i < 8; i++) sb[i] = (u8)((sym.v >> (8 * i)) & 0xff);
    h.update(sb, 8);
  }
  h.update(salt.data(), KV_LEAF_SALT_BYTES);
  u8 out_b[32];
  h.finish(out_b);
  Digest d;
  digest_from_bytes(out_b, d);
  return d;
}

// Hash a folded mask row (row 0) for commitment binding.
inline Digest kv_hash_mask_row(const std::vector<F> &mask_msg, const std::vector<F> &mask_tail) {
  static constexpr char DOM[15] = {'k','v','-','m','a','s','k','-','r','o','w','-','v','2','!'};
  KvBlake2b256 h;
  h.update(DOM, sizeof(DOM));
  h.update_u32((u32)mask_msg.size());
  h.update_u32((u32)mask_tail.size());
  for (F f : mask_msg) {
    u8 sb[8];
    for (int i = 0; i < 8; i++) sb[i] = (u8)((f.v >> (8 * i)) & 0xff);
    h.update(sb, 8);
  }
  for (F f : mask_tail) {
    u8 sb[8];
    for (int i = 0; i < 8; i++) sb[i] = (u8)((f.v >> (8 * i)) & 0xff);
    h.update(sb, 8);
  }
  u8 out_b[32];
  h.finish(out_b);
  Digest d;
  digest_from_bytes(out_b, d);
  return d;
}

// Derive a non-zero TreeShape::start digest from a domain tag and block metadata.
inline Digest kv_make_tree_start(u32 level, u32 start_turn, u32 start_pos, u32 num_tokens) {
  static constexpr char DOM[16] = {'k','v','-','t','r','e','e','-','s','t','a','r','t','-','v','2'};
  KvBlake2b256 h;
  h.update(DOM, sizeof(DOM));
  h.update_u32(level);
  h.update_u32(start_turn);
  h.update_u32(start_pos);
  h.update_u32(num_tokens);
  u8 out_b[32];
  h.finish(out_b);
  Digest d;
  digest_from_bytes(out_b, d);
  if (d == Digest{}) d.w[0] = 1u;
  return d;
}

// ============================================================================
// Public Block Descriptor & Public KVPRV002 Checkpoint (0 B clear K/V!)
// ============================================================================

struct KvBlindedBlockDesc {
  u32 level = 0;
  u32 turn_span = 1;        // == 1u << level
  u32 start_turn = 0;
  u32 start_pos = 0;        // Starting prefix token position covered
  u32 num_tokens = 0;       // Number of prefix tokens covered
  u32 num_real_rows = 0;    // == 2 * L * num_tokens (interleaved K, V rows)
  u32 message_width = 0;    // == dkv
  u32 queries_per_turn = 0; // == q
  u64 mask_budget = 0;      // == (2^level + 2) * q
  u64 used_queries = 0;     // Cumulative column openings since creation/re-blinding
  u32 log_n = 0;            // Codeword length n = 1 << log_n
  Digest merkle_root{};     // 32-byte BLAKE2b Merkle root (blocks/tree/)
  Digest tree_start{};      // 32-byte TreeShape::start
  Digest mask_row_commit{}; // 32-byte commitment to row 0 folded mask row

  u64 codeword_width() const { return (u64)1 << log_n; }
  Code code() const { return Code{log_n, (size_t)message_width, (size_t)mask_budget}; }
};

struct KvBlindedCheckpoint {
  u32 L = 0;
  u32 dkv = 0;
  u32 P = 0;
  u32 total_turns = 0;
  u32 queries_per_turn = 0;
  u8 H_kv[32] = {0};
  std::vector<KvBlindedBlockDesc> blocks; // Strictly decreasing level order
};

// Compute H_kv = BLAKE2b-256("kv-prove-blinded-v2" || public header || block descriptors).
// Contains 0 B of clear (K, V) activations.
inline void kv_blinded_state_hash(const KvBlindedCheckpoint &ckpt, u8 out[32]) {
  static constexpr char DOM[19] = {'k','v','-','p','r','o','v','e','-','b','l','i','n','d','e','d','-','v','2'};
  KvBlake2b256 h;
  h.update(DOM, sizeof(DOM));
  h.update_u32(ckpt.L);
  h.update_u32(ckpt.dkv);
  h.update_u32(ckpt.P);
  h.update_u32(ckpt.total_turns);
  h.update_u32(ckpt.queries_per_turn);
  h.update_u32((u32)ckpt.blocks.size());
  for (const KvBlindedBlockDesc &b : ckpt.blocks) {
    h.update_u32(b.level);
    h.update_u32(b.turn_span);
    h.update_u32(b.start_turn);
    h.update_u32(b.start_pos);
    h.update_u32(b.num_tokens);
    h.update_u32(b.num_real_rows);
    h.update_u32(b.message_width);
    h.update_u32(b.queries_per_turn);
    u8 mb[8], uq[8];
    for (int i = 0; i < 8; i++) {
      mb[i] = (u8)((b.mask_budget >> (8 * i)) & 0xff);
      uq[i] = (u8)((b.used_queries >> (8 * i)) & 0xff);
    }
    h.update(mb, 8);
    h.update(uq, 8);
    h.update_u32(b.log_n);
    u8 mr[32], ts[32], mc[32];
    digest_to_bytes(b.merkle_root, mr);
    digest_to_bytes(b.tree_start, ts);
    digest_to_bytes(b.mask_row_commit, mc);
    h.update(mr, 32);
    h.update(ts, 32);
    h.update(mc, 32);
  }
  h.finish(out);
}

// Serialize public KVPRV002 checkpoint (0 B clear K/V).
inline bool kv_blinded_checkpoint_write(const std::string &path, KvBlindedCheckpoint &ckpt, std::string &err) {
  kv_blinded_state_hash(ckpt, ckpt.H_kv);
  FILE *f = std::fopen(path.c_str(), "wb");
  if (!f) {
    err = "cannot open kv-blinded-out file for write: " + path;
    return false;
  }
  u32 hdr[6] = {ckpt.L, ckpt.dkv, ckpt.P, ckpt.total_turns, ckpt.queries_per_turn, (u32)ckpt.blocks.size()};
  bool ok = std::fwrite(KV_BLINDED_MAGIC, 1, 8, f) == 8 &&
            std::fwrite(hdr, 4, 6, f) == 6 &&
            std::fwrite(ckpt.H_kv, 1, 32, f) == 32;
  for (const KvBlindedBlockDesc &b : ckpt.blocks) {
    if (!ok) break;
    u32 u32s[9] = {b.level, b.turn_span, b.start_turn, b.start_pos, b.num_tokens,
                   b.num_real_rows, b.message_width, b.queries_per_turn, b.log_n};
    u64 u64s[2] = {b.mask_budget, b.used_queries};
    u8 mr[32], ts[32], mc[32];
    digest_to_bytes(b.merkle_root, mr);
    digest_to_bytes(b.tree_start, ts);
    digest_to_bytes(b.mask_row_commit, mc);
    ok = std::fwrite(u32s, 4, 9, f) == 9 &&
         std::fwrite(u64s, 8, 2, f) == 2 &&
         std::fwrite(mr, 1, 32, f) == 32 &&
         std::fwrite(ts, 1, 32, f) == 32 &&
         std::fwrite(mc, 1, 32, f) == 32;
  }
  std::fclose(f);
  if (!ok) {
    err = "kv-blinded-out write failed";
    return false;
  }
  return true;
}

// Deserialize and authenticate public KVPRV002 checkpoint (0 B clear K/V).
inline bool kv_blinded_checkpoint_read(const std::string &path, KvBlindedCheckpoint &out, std::string &err) {
  FILE *f = std::fopen(path.c_str(), "rb");
  if (!f) {
    err = "cannot open kv-blinded-in file: " + path;
    return false;
  }
  char magic[8];
  u32 hdr[6];
  u8 file_hash[32];
  if (std::fread(magic, 1, 8, f) != 8 || std::memcmp(magic, KV_BLINDED_MAGIC, 8) != 0) {
    std::fclose(f);
    err = "kv-blinded-in bad magic (expected KVPRV002)";
    return false;
  }
  if (std::fread(hdr, 4, 6, f) != 6 || std::fread(file_hash, 1, 32, f) != 32) {
    std::fclose(f);
    err = "kv-blinded-in truncated header";
    return false;
  }
  out.L = hdr[0];
  out.dkv = hdr[1];
  out.P = hdr[2];
  out.total_turns = hdr[3];
  out.queries_per_turn = hdr[4];
  const u32 nblocks = hdr[5];
  if (nblocks > 64) {
    std::fclose(f);
    err = "kv-blinded-in implausible block count";
    return false;
  }
  out.blocks.clear();
  out.blocks.resize(nblocks);
  for (u32 i = 0; i < nblocks; i++) {
    u32 u32s[9];
    u64 u64s[2];
    u8 mr[32], ts[32], mc[32];
    if (std::fread(u32s, 4, 9, f) != 9 || std::fread(u64s, 8, 2, f) != 2 ||
        std::fread(mr, 1, 32, f) != 32 || std::fread(ts, 1, 32, f) != 32 ||
        std::fread(mc, 1, 32, f) != 32) {
      std::fclose(f);
      err = "kv-blinded-in truncated block descriptor";
      return false;
    }
    KvBlindedBlockDesc &b = out.blocks[i];
    b.level = u32s[0];
    b.turn_span = u32s[1];
    b.start_turn = u32s[2];
    b.start_pos = u32s[3];
    b.num_tokens = u32s[4];
    b.num_real_rows = u32s[5];
    b.message_width = u32s[6];
    b.queries_per_turn = u32s[7];
    b.log_n = u32s[8];
    b.mask_budget = u64s[0];
    b.used_queries = u64s[1];
    digest_from_bytes(mr, b.merkle_root);
    digest_from_bytes(ts, b.tree_start);
    digest_from_bytes(mc, b.mask_row_commit);
  }
  std::fclose(f);
  u8 computed[32];
  kv_blinded_state_hash(out, computed);
  if (std::memcmp(computed, file_hash, 32) != 0) {
    err = "kv-blinded-in BLAKE2b hash mismatch (corrupted or tampered KVPRV002 checkpoint)";
    return false;
  }
  std::memcpy(out.H_kv, file_hash, 32);
  return true;
}

// ============================================================================
// Prover-Side Secret ZK-RS Block & Column Openings
// ============================================================================

struct KvColOpening {
  std::vector<u64> col_indices;
  std::vector<std::vector<F>> col_syms; // [i][0..num_real_rows]
  std::vector<std::array<u8, KV_LEAF_SALT_BYTES>> col_salts;
  std::vector<Digest> auth_path;
};

struct KvBlindedProverBlock {
  KvBlindedBlockDesc desc;
  // Secret prover-side state (NEVER written to public checkpoint or proof):
  std::vector<std::vector<F>> real_rows; // [num_real_rows][dkv]
  std::vector<F> mask_row_msg;           // [dkv]
  std::vector<F> mask_row_tail;          // [mask_budget]
  std::vector<std::vector<F>> real_tails; // [num_real_rows][mask_budget]
  std::vector<std::vector<F>> cols;       // [n][1 + num_real_rows]
  std::vector<std::array<u8, KV_LEAF_SALT_BYTES>> col_salts; // [n]
  std::shared_ptr<Tree> tree;

  KvColOpening open_cols(const std::vector<u64> &sorted_cols) const {
    KvColOpening op;
    op.col_indices = sorted_cols;
    op.col_syms.reserve(sorted_cols.size());
    op.col_salts.reserve(sorted_cols.size());
    for (u64 x : sorted_cols) {
      op.col_syms.push_back(cols[(size_t)x]);
      op.col_salts.push_back(col_salts[(size_t)x]);
    }
    const PositionList plist = PositionList::from_draws(sorted_cols, desc.log_n);
    op.auth_path = tree->open(plist);
    return op;
  }
};

// Verify a salted BLAKE2b Merkle column opening against a public KvBlindedBlockDesc.
inline bool kv_verify_col_opening(const KvBlindedBlockDesc &desc,
                                  const std::vector<u64> &expected_cols,
                                  const KvColOpening &op) {
  if (expected_cols.empty() || op.col_indices != expected_cols) return false;
  if (op.col_syms.size() != expected_cols.size() || op.col_salts.size() != expected_cols.size()) return false;
  const u64 n = desc.codeword_width();
  const size_t expected_rows = (size_t)desc.num_real_rows + 1;
  std::vector<Digest> leaves(expected_cols.size());
  for (size_t i = 0; i < expected_cols.size(); i++) {
    if (expected_cols[i] >= n) return false;
    if (op.col_syms[i].size() != expected_rows) return false;
    for (F s : op.col_syms[i]) {
      if (s.v >= P) return false;
    }
    leaves[i] = kv_hash_column_leaf(desc.tree_start, expected_cols[i], op.col_syms[i], op.col_salts[i]);
  }
  const TreeShape shape = TreeShape::plain(desc.log_n, desc.tree_start);
  if (!shape.valid()) return false;
  const PositionList plist = PositionList::from_draws(expected_cols, desc.log_n);
  return tree_check(desc.merkle_root, shape, plist, leaves, op.auth_path);
}

// Helper: token-major row index for (layer, local_tok, is_v) inside a block with L layers.
// Token-major layout ensures merged.real_rows == left.real_rows ++ right.real_rows on binary LSM merges,
// matching KVProve/LSMReblind.lean exactly.
inline size_t kv_block_row_index(u32 layer, u32 local_tok, u32 num_layers, bool is_v) {
  return ((size_t)local_tok * (size_t)num_layers + (size_t)layer) * 2u + (is_v ? 1u : 0u);
}

// Build a freshly blinded ZK-RS block from raw real_rows (already clamped 12-bit F values).
inline KvBlindedProverBlock kv_blinded_commit_rows(
    std::vector<std::vector<F>> real_rows,
    u32 level, u32 start_turn, u32 start_pos, u32 num_tokens,
    u32 dkv, u32 queries_per_turn, const u8 seed[32]) {
  KvBlindedProverBlock pb;
  const u64 r_l = kv_lsm_mask_budget(level, queries_per_turn);
  const Code code = kv_zkrs_code(dkv, r_l);
  const size_t n = (size_t)code.n();
  const size_t num_real = real_rows.size();

  pb.desc.level = level;
  pb.desc.turn_span = (u32)1 << level;
  pb.desc.start_turn = start_turn;
  pb.desc.start_pos = start_pos;
  pb.desc.num_tokens = num_tokens;
  pb.desc.num_real_rows = (u32)num_real;
  pb.desc.message_width = dkv;
  pb.desc.queries_per_turn = queries_per_turn;
  pb.desc.mask_budget = r_l;
  pb.desc.used_queries = 0;
  pb.desc.log_n = code.log_n;
  pb.desc.tree_start = kv_make_tree_start(level, start_turn, start_pos, num_tokens);

  KvPrng prng(seed);
  pb.mask_row_msg.resize(dkv);
  for (u32 c = 0; c < dkv; c++) pb.mask_row_msg[c] = prng.uniform_F();
  pb.mask_row_tail.resize((size_t)r_l);
  for (size_t j = 0; j < (size_t)r_l; j++) pb.mask_row_tail[j] = prng.uniform_F();
  pb.desc.mask_row_commit = kv_hash_mask_row(pb.mask_row_msg, pb.mask_row_tail);

  pb.real_rows = std::move(real_rows);
  pb.real_tails.resize(num_real);
  for (size_t r = 0; r < num_real; r++) {
    pb.real_tails[r].resize((size_t)r_l);
    for (size_t j = 0; j < (size_t)r_l; j++) pb.real_tails[r][j] = prng.uniform_F();
  }

  Encoder enc(code);
  pb.cols.assign(n, std::vector<F>(1 + num_real, F::zero()));
  std::vector<F> cw(n);
  // Row 0: folded mask row
  enc.encode(pb.mask_row_msg.data(), pb.mask_row_tail.data(), cw.data());
  for (size_t x = 0; x < n; x++) pb.cols[x][0] = cw[x];
  // Rows 1..num_real: blinded real KV rows
  for (size_t r = 0; r < num_real; r++) {
    enc.encode(pb.real_rows[r].data(), pb.real_tails[r].data(), cw.data());
    for (size_t x = 0; x < n; x++) pb.cols[x][1 + r] = cw[x];
  }

  pb.col_salts.resize(n);
  std::vector<Digest> leaves(n);
  for (size_t x = 0; x < n; x++) {
    prng.fill_salt(pb.col_salts[x].data());
    leaves[x] = kv_hash_column_leaf(pb.desc.tree_start, (u64)x, pb.cols[x], pb.col_salts[x]);
  }
  const TreeShape shape = TreeShape::plain(code.log_n, pb.desc.tree_start);
  pb.tree = std::make_shared<Tree>(shape, std::move(leaves));
  pb.desc.merkle_root = pb.tree->root();
  return pb;
}

// Commit one turn's int16_t (K_new, V_new) slab [L][num_tokens][dkv] as a level-0 blinded block.
// Applies exact 12-bit clamping [-2047, 2047] before mapping to Goldilocks F.
inline KvBlindedProverBlock kv_blinded_commit_turn_slab(
    u32 L, u32 dkv, u32 num_tokens,
    const int16_t *K_new, const int16_t *V_new,
    u32 turn_index, u32 start_pos, u32 queries_per_turn, const u8 seed[32]) {
  const size_t num_real = (size_t)2u * (size_t)L * (size_t)num_tokens;
  std::vector<std::vector<F>> rows(num_real, std::vector<F>(dkv, F::zero()));
  for (u32 l = 0; l < L; l++) {
    for (u32 t = 0; t < num_tokens; t++) {
      const size_t src_off = ((size_t)l * (size_t)num_tokens + (size_t)t) * (size_t)dkv;
      const size_t rk = kv_block_row_index(l, t, L, false);
      const size_t rv = kv_block_row_index(l, t, L, true);
      for (u32 c = 0; c < dkv; c++) {
        rows[rk][c] = from_i64((i64)kv_clamp_12bit(K_new[src_off + c]));
        rows[rv][c] = from_i64((i64)kv_clamp_12bit(V_new[src_off + c]));
      }
    }
  }
  return kv_blinded_commit_rows(std::move(rows), 0u, turn_index, start_pos, num_tokens, dkv, queries_per_turn, seed);
}

// ============================================================================
// Blinded Prefix MLE Evaluation Proof (Replaces Clear-Tensor prefEval!)
// ============================================================================

struct KvBlindedBlockEvalProof {
  Digest merkle_root{};
  E mask_eval = E::zero();
  E masked_eval = E::zero();
  std::vector<E> masked_codeword;
  KvColOpening opening;
};

struct KvBlindedPrefEvalProof {
  u32 layer = 0;
  bool is_v = false;
  E claimed_eval = E::zero();
  std::vector<KvBlindedBlockEvalProof> block_proofs;
};

// Prover: evaluate and prove prefix MLE for (is_v, layer, tokW[0..P-1], gcW[0..dkv-1])
// across all active prover blocks without exposing any clear (K, V) values.
inline bool kv_blinded_prove_pref_eval(
    std::vector<KvBlindedProverBlock> &prover_blocks,
    u32 layer, bool is_v,
    const std::vector<E> &tokW, const std::vector<E> &gcW,
    KvBlindedPrefEvalProof &out_proof, std::string &err) {
  out_proof = KvBlindedPrefEvalProof{};
  out_proof.layer = layer;
  out_proof.is_v = is_v;
  out_proof.block_proofs.reserve(prover_blocks.size());

  KvTranscript tr("kv-prove-pref-eval-v2");
  tr.absorb_u64("layer", layer);
  tr.absorb_u64("is_v", is_v ? 1u : 0u);
  tr.absorb_E_vec("tokW", tokW);
  tr.absorb_E_vec("gcW", gcW);

  E total_eval = E::zero();
  for (KvBlindedProverBlock &pb : prover_blocks) {
    const u32 q = pb.desc.queries_per_turn;
    if (pb.desc.used_queries + (u64)q > pb.desc.mask_budget) {
      err = "kv-blinded mask budget exhausted before prefEval opening";
      return false;
    }
    const u32 dkv = pb.desc.message_width;
    const u32 nt = pb.desc.num_tokens;
    const u32 sp = pb.desc.start_pos;
    if (gcW.size() != dkv || (size_t)sp + (size_t)nt > tokW.size()) {
      err = "kv-blinded prefEval shape mismatch";
      return false;
    }
    const size_t n = (size_t)pb.desc.codeword_width();

    E mask_eval = E::zero();
    for (u32 c = 0; c < dkv; c++) mask_eval += gcW[c] * pb.mask_row_msg[c];

    const u32 num_layers = (nt > 0) ? (pb.desc.num_real_rows / (2u * nt)) : 0u;
    E payload_eval = E::zero();
    for (u32 t = 0; t < nt; t++) {
      const size_t r = kv_block_row_index(layer, t, num_layers, is_v);
      E row_dot = E::zero();
      for (u32 c = 0; c < dkv; c++) row_dot += gcW[c] * pb.real_rows[r][c];
      payload_eval += tokW[(size_t)sp + t] * row_dot;
    }

    KvBlindedBlockEvalProof bp;
    bp.merkle_root = pb.desc.merkle_root;
    bp.mask_eval = mask_eval;
    bp.masked_eval = payload_eval + mask_eval;
    bp.masked_codeword.resize(n);
    for (size_t x = 0; x < n; x++) {
      E val = E::from(pb.cols[x][0]);
      for (u32 t = 0; t < nt; t++) {
        const size_t r = kv_block_row_index(layer, t, num_layers, is_v);
        val += tokW[(size_t)sp + t] * pb.cols[x][1 + r];
      }
      bp.masked_codeword[x] = val;
    }

    tr.absorb_digest("blk.root", pb.desc.merkle_root);
    tr.absorb_digest("blk.mask_c", pb.desc.mask_row_commit);
    tr.absorb_E("blk.me", bp.mask_eval);
    tr.absorb_E("blk.mxe", bp.masked_eval);
    tr.absorb_E_vec("blk.cw", bp.masked_codeword);
    const std::vector<u64> q_cols = tr.challenge_cols("blk.q", (u64)n, q);
    bp.opening = pb.open_cols(q_cols);
    pb.desc.used_queries += (u64)q;

    total_eval += payload_eval;
    out_proof.block_proofs.push_back(std::move(bp));
  }
  out_proof.claimed_eval = total_eval;
  return true;
}

// Verifier: verify a blinded prefix MLE evaluation proof against public KVPRV002 blocks ONLY.
// Requires 0 B of clear (K, V) prefix activations!
inline bool kv_blinded_verify_pref_eval(
    std::vector<KvBlindedBlockDesc> &public_blocks,
    u32 layer, bool is_v,
    const std::vector<E> &tokW, const std::vector<E> &gcW,
    const KvBlindedPrefEvalProof &proof,
    E &out_verified_eval, std::string &err) {
  if (proof.layer != layer || proof.is_v != is_v) {
    err = "kv-blinded-pref-eval-tag-mismatch";
    return false;
  }
  if (proof.block_proofs.size() != public_blocks.size()) {
    err = "kv-blinded-pref-eval-block-count";
    return false;
  }

  KvTranscript tr("kv-prove-pref-eval-v2");
  tr.absorb_u64("layer", layer);
  tr.absorb_u64("is_v", is_v ? 1u : 0u);
  tr.absorb_E_vec("tokW", tokW);
  tr.absorb_E_vec("gcW", gcW);

  E total_eval = E::zero();
  for (size_t bi = 0; bi < public_blocks.size(); bi++) {
    KvBlindedBlockDesc &b = public_blocks[bi];
    const KvBlindedBlockEvalProof &bp = proof.block_proofs[bi];
    const u32 q = b.queries_per_turn;
    if (q == 0 || b.used_queries + (u64)q > b.mask_budget) {
      err = "kv-blinded-mask-budget-exceeded";
      return false;
    }
    if (bp.merkle_root != b.merkle_root) {
      err = "kv-blinded-merkle-root-mismatch";
      return false;
    }
    const Code code = b.code();
    if (!code_ok(code)) {
      err = "kv-blinded-invalid-code";
      return false;
    }
    const size_t n = (size_t)code.n();
    const u32 dkv = b.message_width;
    const u32 nt = b.num_tokens;
    const u32 sp = b.start_pos;
    if (gcW.size() != dkv || (size_t)sp + (size_t)nt > tokW.size() || bp.masked_codeword.size() != n) {
      err = "kv-blinded-pref-eval-shape";
      return false;
    }

    // 1. Verify masked_codeword is a valid RS codeword and its message inner product == masked_eval.
    Encoder enc(code);
    std::vector<E> dec_msg(dkv), dec_tail((size_t)b.mask_budget);
    if (!enc.decode(bp.masked_codeword.data(), dec_msg.data(), dec_tail.data())) {
      err = "kv-blinded-not-rs-codeword";
      return false;
    }
    E recomputed_masked = E::zero();
    for (u32 c = 0; c < dkv; c++) recomputed_masked += gcW[c] * dec_msg[c];
    if (recomputed_masked != bp.masked_eval) {
      err = "kv-blinded-eval-mismatch";
      return false;
    }

    // 2. Re-derive Fiat-Shamir query columns and verify BLAKE2b Merkle opening.
    tr.absorb_digest("blk.root", b.merkle_root);
    tr.absorb_digest("blk.mask_c", b.mask_row_commit);
    tr.absorb_E("blk.me", bp.mask_eval);
    tr.absorb_E("blk.mxe", bp.masked_eval);
    tr.absorb_E_vec("blk.cw", bp.masked_codeword);
    const std::vector<u64> q_cols = tr.challenge_cols("blk.q", (u64)n, q);
    if (!kv_verify_col_opening(b, q_cols, bp.opening)) {
      err = "kv-blinded-merkle-opening-failed";
      return false;
    }

    // 3. Verify exact blinded RS codeword fold agreement at every queried column.
    const u32 num_layers = (nt > 0) ? (b.num_real_rows / (2u * nt)) : 0u;
    for (size_t i = 0; i < q_cols.size(); i++) {
      const u64 x = q_cols[i];
      const std::vector<F> &col = bp.opening.col_syms[i];
      E folded = E::from(col[0]);
      for (u32 t = 0; t < nt; t++) {
        const size_t r = kv_block_row_index(layer, t, num_layers, is_v);
        if (1 + r >= col.size()) {
          err = "kv-blinded-row-oob";
          return false;
        }
        folded += tokW[(size_t)sp + t] * col[1 + r];
      }
      if (bp.masked_codeword[(size_t)x] != folded) {
        err = "kv-blinded-codeword-fold-mismatch";
        return false;
      }
    }

    b.used_queries += (u64)q;
    total_eval += (bp.masked_eval - bp.mask_eval);
  }

  if (total_eval != proof.claimed_eval) {
    err = "kv-blinded-claimed-eval-mismatch";
    return false;
  }
  out_verified_eval = total_eval;
  return true;
}

// ============================================================================
// Algebraic kv_out Binding (Ties Turn t's K_new, V_new Trace to Level-0 Root)
// ============================================================================

struct KvOutAlgebraicProof {
  u32 L = 0;
  u32 dkv = 0;
  u32 num_tokens = 0;
  KvBlindedBlockDesc new_block;
  E trace_eval_K = E::zero(); // Batched MLE of Turn t's K_new at Fiat-Shamir (gamma_L, tokW, gcW)
  E trace_eval_V = E::zero(); // Batched MLE of Turn t's V_new at Fiat-Shamir (gamma_L, tokW, gcW)
  E mask_eval = E::zero();
  E masked_eval = E::zero();
  std::vector<E> masked_codeword;
  KvColOpening opening;
};

// Helper: compute batched MLE of a Turn-t (K_new or V_new) int16_t tensor [L][nt][dkv].
inline E kv_eval_batched_slab(u32 L, u32 dkv, u32 nt, const int16_t *X,
                              const E &gamma_L, const std::vector<E> &tokW, const std::vector<E> &gcW) {
  E total = E::zero();
  E g_pow = E::one();
  for (u32 l = 0; l < L; l++) {
    E layer_sum = E::zero();
    for (u32 t = 0; t < nt; t++) {
      const int16_t *row = X + ((size_t)l * (size_t)nt + (size_t)t) * (size_t)dkv;
      E dot = E::zero();
      for (u32 c = 0; c < dkv; c++) {
        const int16_t v = kv_clamp_12bit(row[c]);
        if (v != 0) dot += gcW[c] * from_i64((i64)v);
      }
      layer_sum += tokW[t] * dot;
    }
    total += g_pow * layer_sum;
    g_pow *= gamma_L;
  }
  return total;
}

// Prover: emit algebraic kv_out binding proof tying Turn t's committed (K_new, V_new) trace
// to the freshly committed level-0 KVPRV002 block (consumes 1*q of the block's 3*q budget).
inline bool kv_prove_out_algebraic_binding(
    const u8 H_kv_in[32],
    KvBlindedProverBlock &new_block,
    u32 L, u32 dkv, u32 nt,
    const int16_t *K_new, const int16_t *V_new,
    KvOutAlgebraicProof &out_proof, std::string &err) {
  const u32 q = new_block.desc.queries_per_turn;
  if (new_block.desc.level != 0 || new_block.desc.num_tokens != nt || new_block.desc.message_width != dkv) {
    err = "kv-out-bind-shape";
    return false;
  }
  if (new_block.desc.used_queries + (u64)q > new_block.desc.mask_budget) {
    err = "kv-out-bind-mask-budget";
    return false;
  }

  KvTranscript tr("kv-prove-out-bind-v2");
  tr.absorb_bytes("h_kv_in", H_kv_in, 32);
  tr.absorb_digest("new.root", new_block.desc.merkle_root);
  tr.absorb_digest("new.mask_c", new_block.desc.mask_row_commit);
  tr.absorb_u64("L", L);
  tr.absorb_u64("dkv", dkv);
  tr.absorb_u64("nt", nt);

  const E gamma_L = tr.challenge_E("gamma_L");
  const E alpha_kv = tr.challenge_E("alpha_kv");
  std::vector<E> tokW(nt), gcW(dkv);
  for (u32 t = 0; t < nt; t++) tokW[t] = tr.challenge_E("tokW");
  for (u32 c = 0; c < dkv; c++) gcW[c] = tr.challenge_E("gcW");

  const E eval_K = kv_eval_batched_slab(L, dkv, nt, K_new, gamma_L, tokW, gcW);
  const E eval_V = kv_eval_batched_slab(L, dkv, nt, V_new, gamma_L, tokW, gcW);
  const E combined_payload = eval_K + alpha_kv * eval_V;

  E mask_eval = E::zero();
  for (u32 c = 0; c < dkv; c++) mask_eval += gcW[c] * new_block.mask_row_msg[c];

  const size_t n = (size_t)new_block.desc.codeword_width();
  std::vector<E> masked_cw(n);
  // Precompute per-row folding weight: w_K(l, t) = gamma_L^l * tokW[t], w_V(l, t) = alpha_kv * w_K(l, t)
  std::vector<E> row_weights(new_block.desc.num_real_rows, E::zero());
  E g_pow = E::one();
  for (u32 l = 0; l < L; l++) {
    for (u32 t = 0; t < nt; t++) {
      const E w_k = g_pow * tokW[t];
      row_weights[kv_block_row_index(l, t, L, false)] = w_k;
      row_weights[kv_block_row_index(l, t, L, true)] = alpha_kv * w_k;
    }
    g_pow *= gamma_L;
  }
  for (size_t x = 0; x < n; x++) {
    E val = E::from(new_block.cols[x][0]);
    for (size_t r = 0; r < row_weights.size(); r++) {
      val += row_weights[r] * new_block.cols[x][1 + r];
    }
    masked_cw[x] = val;
  }

  out_proof = KvOutAlgebraicProof{};
  out_proof.L = L;
  out_proof.dkv = dkv;
  out_proof.num_tokens = nt;
  out_proof.new_block = new_block.desc;
  out_proof.trace_eval_K = eval_K;
  out_proof.trace_eval_V = eval_V;
  out_proof.mask_eval = mask_eval;
  out_proof.masked_eval = combined_payload + mask_eval;
  out_proof.masked_codeword = std::move(masked_cw);

  tr.absorb_E("eval_K", out_proof.trace_eval_K);
  tr.absorb_E("eval_V", out_proof.trace_eval_V);
  tr.absorb_E("mask_eval", out_proof.mask_eval);
  tr.absorb_E("masked_eval", out_proof.masked_eval);
  tr.absorb_E_vec("masked_cw", out_proof.masked_codeword);
  const std::vector<u64> q_cols = tr.challenge_cols("q_out", (u64)n, q);
  out_proof.opening = new_block.open_cols(q_cols);
  new_block.desc.used_queries += (u64)q;
  return true;
}

// Verifier: verify algebraic kv_out binding proof against H_kv_in and expected Turn-t trace evaluations.
// If expected_trace_K / expected_trace_V are provided (non-null), verifies exact equality with Turn t's trace.
inline bool kv_verify_out_algebraic_binding(
    const u8 H_kv_in[32],
    KvBlindedBlockDesc &new_block_desc,
    const KvOutAlgebraicProof &proof,
    const E *expected_trace_K,
    const E *expected_trace_V,
    std::string &err) {
  const u32 q = new_block_desc.queries_per_turn;
  if (new_block_desc.level != 0 || new_block_desc.merkle_root != proof.new_block.merkle_root ||
      new_block_desc.num_tokens != proof.num_tokens || new_block_desc.message_width != proof.dkv) {
    err = "kv-out-bind-header-mismatch";
    return false;
  }
  if (q == 0 || new_block_desc.used_queries + (u64)q > new_block_desc.mask_budget) {
    err = "kv-out-bind-mask-budget-exceeded";
    return false;
  }
  if (expected_trace_K && *expected_trace_K != proof.trace_eval_K) {
    err = "kv-out-bind-trace-K-mismatch";
    return false;
  }
  if (expected_trace_V && *expected_trace_V != proof.trace_eval_V) {
    err = "kv-out-bind-trace-V-mismatch";
    return false;
  }

  const Code code = new_block_desc.code();
  if (!code_ok(code)) {
    err = "kv-out-bind-invalid-code";
    return false;
  }
  const size_t n = (size_t)code.n();
  if (proof.masked_codeword.size() != n) {
    err = "kv-out-bind-cw-size";
    return false;
  }

  KvTranscript tr("kv-prove-out-bind-v2");
  tr.absorb_bytes("h_kv_in", H_kv_in, 32);
  tr.absorb_digest("new.root", new_block_desc.merkle_root);
  tr.absorb_digest("new.mask_c", new_block_desc.mask_row_commit);
  tr.absorb_u64("L", proof.L);
  tr.absorb_u64("dkv", proof.dkv);
  tr.absorb_u64("nt", proof.num_tokens);

  const E gamma_L = tr.challenge_E("gamma_L");
  const E alpha_kv = tr.challenge_E("alpha_kv");
  std::vector<E> tokW(proof.num_tokens), gcW(proof.dkv);
  for (u32 t = 0; t < proof.num_tokens; t++) tokW[t] = tr.challenge_E("tokW");
  for (u32 c = 0; c < proof.dkv; c++) gcW[c] = tr.challenge_E("gcW");

  // 1. Check blinded evaluation identity: masked_eval == trace_eval_K + alpha_kv * trace_eval_V + mask_eval
  if (proof.masked_eval != proof.trace_eval_K + alpha_kv * proof.trace_eval_V + proof.mask_eval) {
    err = "kv-out-bind-eval-identity-failed";
    return false;
  }

  // 2. Check masked_codeword is a valid RS codeword and decodes to masked_eval under gcW.
  Encoder enc(code);
  std::vector<E> dec_msg(proof.dkv), dec_tail((size_t)new_block_desc.mask_budget);
  if (!enc.decode(proof.masked_codeword.data(), dec_msg.data(), dec_tail.data())) {
    err = "kv-out-bind-not-rs-codeword";
    return false;
  }
  E recomputed = E::zero();
  for (u32 c = 0; c < proof.dkv; c++) recomputed += gcW[c] * dec_msg[c];
  if (recomputed != proof.masked_eval) {
    err = "kv-out-bind-decoded-eval-mismatch";
    return false;
  }

  // 3. Re-derive Fiat-Shamir query columns and verify Merkle opening + codeword fold agreement.
  tr.absorb_E("eval_K", proof.trace_eval_K);
  tr.absorb_E("eval_V", proof.trace_eval_V);
  tr.absorb_E("mask_eval", proof.mask_eval);
  tr.absorb_E("masked_eval", proof.masked_eval);
  tr.absorb_E_vec("masked_cw", proof.masked_codeword);
  const std::vector<u64> q_cols = tr.challenge_cols("q_out", (u64)n, q);
  if (!kv_verify_col_opening(new_block_desc, q_cols, proof.opening)) {
    err = "kv-out-bind-merkle-failed";
    return false;
  }

  std::vector<E> row_weights(new_block_desc.num_real_rows, E::zero());
  E g_pow = E::one();
  for (u32 l = 0; l < proof.L; l++) {
    for (u32 t = 0; t < proof.num_tokens; t++) {
      const E w_k = g_pow * tokW[t];
      row_weights[kv_block_row_index(l, t, proof.L, false)] = w_k;
      row_weights[kv_block_row_index(l, t, proof.L, true)] = alpha_kv * w_k;
    }
    g_pow *= gamma_L;
  }
  for (size_t i = 0; i < q_cols.size(); i++) {
    const u64 x = q_cols[i];
    const std::vector<F> &col = proof.opening.col_syms[i];
    E folded = E::from(col[0]);
    for (size_t r = 0; r < row_weights.size(); r++) {
      folded += row_weights[r] * col[1 + r];
    }
    if (proof.masked_codeword[(size_t)x] != folded) {
      err = "kv-out-bind-fold-mismatch";
      return false;
    }
  }

  new_block_desc.used_queries += (u64)q;
  return true;
}

} // namespace blk

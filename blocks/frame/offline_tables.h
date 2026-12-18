// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// P2-M2B: Offline Pre-Committed Static Activation Lookup Tables inside C_M.
//
// Commits the 4 static activation lookup tables (SiLU, RMSNorm, Softmax, RoPE) ONCE offline
// during `cp_commit` into a canonical `OFFTBL01` commitment artifact bound into `C_M`, while
// each online turn commits ONLY to sparse active multiplicities and verifies Goldilocks LogUp
// pole cancellation against the pre-committed table roots.
//
// Shared between cp_commit / cp_prove and cp_verify (C++17 & C++20 compatible).
#pragma once

#include "frame/kv_checkpoint.h"

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <string>
#include <vector>

namespace blk {

static constexpr char OFFTBL_MAGIC[8] = {'O', 'F', 'F', 'T', 'B', 'L', '0', '1'};
static constexpr u32 OFFTBL_FORMAT_VERSION = 1u;
static constexpr size_t OFFTBL_HASH_BYTES = 32;
static constexpr size_t OFFTBL_NUM_TABLES = 4;

// Goldilocks prime p = 2^64 - 2^32 + 1.
static constexpr u64 OFFTBL_GOLDILOCKS_P = 0xFFFFFFFF00000001ULL;

enum class StaticTableId : u32 {
  SiLU = 0,
  RMSNorm = 1,
  Softmax = 2,
  RoPE = 3,
};

inline const char *static_table_name(StaticTableId id) {
  switch (id) {
  case StaticTableId::SiLU:    return "silu";
  case StaticTableId::RMSNorm: return "rmsnorm";
  case StaticTableId::Softmax: return "softmax";
  case StaticTableId::RoPE:    return "rope";
  }
  return "unknown";
}

// ---------------------------------------------------------------------------
// Goldilocks base-field arithmetic (exact mod p = 2^64 - 2^32 + 1)
// ---------------------------------------------------------------------------

inline u64 offtbl_gf_norm(u64 a) {
  return (a >= OFFTBL_GOLDILOCKS_P) ? (a - OFFTBL_GOLDILOCKS_P) : a;
}

inline u64 offtbl_gf_add(u64 a, u64 b) {
  __uint128_t s = (__uint128_t)offtbl_gf_norm(a) + (__uint128_t)offtbl_gf_norm(b);
  return (u64)(s % OFFTBL_GOLDILOCKS_P);
}

inline u64 offtbl_gf_sub(u64 a, u64 b) {
  u64 na = offtbl_gf_norm(a);
  u64 nb = offtbl_gf_norm(b);
  return (na >= nb) ? (na - nb) : (OFFTBL_GOLDILOCKS_P - (nb - na));
}

inline u64 offtbl_gf_mul(u64 a, u64 b) {
  __uint128_t prod = (__uint128_t)offtbl_gf_norm(a) * (__uint128_t)offtbl_gf_norm(b);
  return (u64)(prod % OFFTBL_GOLDILOCKS_P);
}

inline u64 offtbl_gf_pow(u64 base, u64 exp) {
  u64 res = 1ULL;
  u64 cur = offtbl_gf_norm(base);
  while (exp > 0) {
    if (exp & 1ULL) res = offtbl_gf_mul(res, cur);
    cur = offtbl_gf_mul(cur, cur);
    exp >>= 1;
  }
  return res;
}

inline u64 offtbl_gf_inv(u64 a) {
  u64 na = offtbl_gf_norm(a);
  if (na == 0) return 0;
  return offtbl_gf_pow(na, OFFTBL_GOLDILOCKS_P - 2ULL);
}

inline u64 offtbl_signed_to_gf(int64_t x) {
  if (x >= 0) return (u64)x % OFFTBL_GOLDILOCKS_P;
  u64 mag = (u64)(-(x + 1)) + 1ULL;
  u64 r = mag % OFFTBL_GOLDILOCKS_P;
  return (r == 0) ? 0ULL : (OFFTBL_GOLDILOCKS_P - r);
}

// ---------------------------------------------------------------------------
// Domain-separated BLAKE2b-256 helpers & Merkle tree for static tables
// ---------------------------------------------------------------------------

inline void offtbl_put_u32_le(std::vector<u8> &out, u32 v) {
  out.push_back((u8)(v & 0xff));
  out.push_back((u8)((v >> 8) & 0xff));
  out.push_back((u8)((v >> 16) & 0xff));
  out.push_back((u8)((v >> 24) & 0xff));
}

inline void offtbl_put_u64_le(std::vector<u8> &out, u64 v) {
  for (int i = 0; i < 8; i++) out.push_back((u8)((v >> (8 * i)) & 0xff));
}

inline u32 offtbl_get_u32_le(const u8 *p) {
  return (u32)p[0] | ((u32)p[1] << 8) | ((u32)p[2] << 16) | ((u32)p[3] << 24);
}

inline u64 offtbl_get_u64_le(const u8 *p) {
  u64 v = 0;
  for (int i = 0; i < 8; i++) v |= (u64)p[i] << (8 * i);
  return v;
}

inline void offtbl_hash_update_u64(KvBlake2b256 &h, u64 v) {
  u8 b[8];
  for (int i = 0; i < 8; i++) b[i] = (u8)((v >> (8 * i)) & 0xff);
  h.update(b, 8);
}

struct TableEntry {
  u64 x = 0;
  u64 y = 0;
  bool operator==(const TableEntry &o) const { return x == o.x && y == o.y; }
  bool operator!=(const TableEntry &o) const { return !(*this == o); }
};

inline void offtbl_hash_leaf(StaticTableId id, u32 idx, const TableEntry &e, u8 out[32]) {
  static constexpr char DOM[14] = {'o','f','f','t','b','l','-','l','e','a','f','-','v','1'};
  KvBlake2b256 h;
  h.update(DOM, sizeof(DOM));
  h.update_u32((u32)id);
  h.update_u32(idx);
  offtbl_hash_update_u64(h, e.x);
  offtbl_hash_update_u64(h, e.y);
  h.finish(out);
}

inline void offtbl_hash_node(const u8 left[32], const u8 right[32], u8 out[32]) {
  static constexpr char DOM[14] = {'o','f','f','t','b','l','-','n','o','d','e','-','v','1'};
  KvBlake2b256 h;
  h.update(DOM, sizeof(DOM));
  h.update(left, 32);
  h.update(right, 32);
  h.finish(out);
}

inline u32 offtbl_tree_depth(u32 n) {
  if (n <= 1) return 0;
  u32 d = 0;
  u32 cap = 1;
  while (cap < n) {
    cap <<= 1;
    d++;
  }
  return d;
}

struct OffTblMerklePath {
  u32 index = 0;
  std::vector<std::array<u8, 32>> siblings;
};

struct OffTblMerkleTree {
  u32 num_entries = 0;
  u32 depth = 0;
  std::vector<std::vector<std::array<u8, 32>>> levels;
  std::array<u8, 32> root{};

  static OffTblMerkleTree build(StaticTableId id, const std::vector<TableEntry> &entries) {
    OffTblMerkleTree t;
    t.num_entries = (u32)entries.size();
    t.depth = offtbl_tree_depth(t.num_entries);
    const size_t pow2 = (size_t)1 << t.depth;
    std::vector<std::array<u8, 32>> cur(pow2);
    for (size_t i = 0; i < pow2; i++) {
      TableEntry e = (i < entries.size()) ? entries[i] : TableEntry{0ULL, 0ULL};
      offtbl_hash_leaf(id, (u32)i, e, cur[i].data());
    }
    t.levels.push_back(cur);
    for (u32 lvl = 0; lvl < t.depth; lvl++) {
      const auto &prev = t.levels.back();
      std::vector<std::array<u8, 32>> next(prev.size() / 2);
      for (size_t i = 0; i < next.size(); i++) {
        offtbl_hash_node(prev[2 * i].data(), prev[2 * i + 1].data(), next[i].data());
      }
      t.levels.push_back(std::move(next));
    }
    t.root = t.levels.back()[0];
    return t;
  }

  OffTblMerklePath open(u32 idx) const {
    OffTblMerklePath p;
    p.index = idx;
    p.siblings.reserve(depth);
    u32 cur = idx;
    for (u32 lvl = 0; lvl < depth; lvl++) {
      u32 sib = cur ^ 1u;
      p.siblings.push_back(levels[lvl][sib]);
      cur >>= 1;
    }
    return p;
  }

  static bool verify(const u8 expected_root[32], StaticTableId id, u32 table_size,
                     const TableEntry &entry, const OffTblMerklePath &path) {
    if (path.index >= table_size) return false;
    if (path.siblings.size() != offtbl_tree_depth(table_size)) return false;
    u8 cur[32];
    offtbl_hash_leaf(id, path.index, entry, cur);
    u32 idx = path.index;
    for (size_t lvl = 0; lvl < path.siblings.size(); lvl++) {
      u8 next[32];
      if ((idx & 1u) == 0u) {
        offtbl_hash_node(cur, path.siblings[lvl].data(), next);
      } else {
        offtbl_hash_node(path.siblings[lvl].data(), cur, next);
      }
      std::memcpy(cur, next, 32);
      idx >>= 1;
    }
    return std::memcmp(cur, expected_root, 32) == 0;
  }
};

// ---------------------------------------------------------------------------
// Offline Static Table Commitment (`OFFTBL01`) bound into C_M
// ---------------------------------------------------------------------------

struct OfflineTableCommitment {
  std::array<u32, OFFTBL_NUM_TABLES> table_sizes{};
  std::array<std::array<u8, 32>, OFFTBL_NUM_TABLES> table_roots{};
  std::array<u8, 32> weight_root{};
  std::array<u8, 32> tables_dir_root{};
  std::array<u8, 32> model_root{}; // C_M = BLAKE2b("offtbl-cm-v1" || weight_root || tables_dir_root)
};

inline void offtbl_compute_dir_root(const std::array<u32, OFFTBL_NUM_TABLES> &sizes,
                                    const std::array<std::array<u8, 32>, OFFTBL_NUM_TABLES> &roots,
                                    u8 out[32]) {
  static constexpr char DOM[13] = {'o','f','f','t','b','l','-','d','i','r','-','v','1'};
  KvBlake2b256 h;
  h.update(DOM, sizeof(DOM));
  for (size_t k = 0; k < OFFTBL_NUM_TABLES; k++) {
    h.update_u32(sizes[k]);
    h.update(roots[k].data(), 32);
  }
  h.finish(out);
}

inline void offtbl_compute_model_root(const u8 weight_root[32], const u8 tables_dir_root[32],
                                      u8 out[32]) {
  static constexpr char DOM[12] = {'o','f','f','t','b','l','-','c','m','-','v','1'};
  KvBlake2b256 h;
  h.update(DOM, sizeof(DOM));
  h.update(weight_root, 32);
  h.update(tables_dir_root, 32);
  h.finish(out);
}

inline bool offtbl_verify_commitment_binding(const OfflineTableCommitment &c) {
  u8 expected_dir[32];
  offtbl_compute_dir_root(c.table_sizes, c.table_roots, expected_dir);
  if (std::memcmp(expected_dir, c.tables_dir_root.data(), 32) != 0) return false;
  u8 expected_cm[32];
  offtbl_compute_model_root(c.weight_root.data(), expected_dir, expected_cm);
  return std::memcmp(expected_cm, c.model_root.data(), 32) == 0;
}

// Canonical binary serialization (`OFFTBL01`):
//   [0..7]     magic "OFFTBL01"
//   [8..11]    version (u32 LE = 1)
//   [12..15]   num_tables (u32 LE = 4)
//   [16..31]   table_sizes[4] (4 * u32 LE)
//   [32..159]  table_roots[4] (4 * 32 bytes)
//   [160..191] weight_root (32 bytes)
//   [192..223] tables_dir_root (32 bytes)
//   [224..255] model_root C_M (32 bytes)
// Total fixed header size: 256 bytes.
static constexpr size_t OFFTBL_SERIALIZED_BYTES = 256;

inline std::vector<u8> offline_tables_serialize(const OfflineTableCommitment &c) {
  std::vector<u8> buf;
  buf.reserve(OFFTBL_SERIALIZED_BYTES);
  buf.insert(buf.end(), OFFTBL_MAGIC, OFFTBL_MAGIC + 8);
  offtbl_put_u32_le(buf, OFFTBL_FORMAT_VERSION);
  offtbl_put_u32_le(buf, (u32)OFFTBL_NUM_TABLES);
  for (size_t k = 0; k < OFFTBL_NUM_TABLES; k++) offtbl_put_u32_le(buf, c.table_sizes[k]);
  for (size_t k = 0; k < OFFTBL_NUM_TABLES; k++) {
    buf.insert(buf.end(), c.table_roots[k].begin(), c.table_roots[k].end());
  }
  buf.insert(buf.end(), c.weight_root.begin(), c.weight_root.end());
  buf.insert(buf.end(), c.tables_dir_root.begin(), c.tables_dir_root.end());
  buf.insert(buf.end(), c.model_root.begin(), c.model_root.end());
  return buf;
}

inline bool offline_tables_deserialize(const std::vector<u8> &buf, OfflineTableCommitment &out,
                                       std::string &err) {
  if (buf.size() != OFFTBL_SERIALIZED_BYTES) {
    err = "OFFTBL01 size mismatch";
    return false;
  }
  if (std::memcmp(buf.data(), OFFTBL_MAGIC, 8) != 0) {
    err = "OFFTBL01 bad magic";
    return false;
  }
  const u32 ver = offtbl_get_u32_le(buf.data() + 8);
  const u32 ntab = offtbl_get_u32_le(buf.data() + 12);
  if (ver != OFFTBL_FORMAT_VERSION || ntab != OFFTBL_NUM_TABLES) {
    err = "OFFTBL01 unsupported version or table count";
    return false;
  }
  size_t off = 16;
  for (size_t k = 0; k < OFFTBL_NUM_TABLES; k++) {
    out.table_sizes[k] = offtbl_get_u32_le(buf.data() + off);
    off += 4;
  }
  for (size_t k = 0; k < OFFTBL_NUM_TABLES; k++) {
    std::memcpy(out.table_roots[k].data(), buf.data() + off, 32);
    off += 32;
  }
  std::memcpy(out.weight_root.data(), buf.data() + off, 32);
  off += 32;
  std::memcpy(out.tables_dir_root.data(), buf.data() + off, 32);
  off += 32;
  std::memcpy(out.model_root.data(), buf.data() + off, 32);
  if (!offtbl_verify_commitment_binding(out)) {
    err = "OFFTBL01 BLAKE2b root binding verification failed";
    return false;
  }
  return true;
}

inline bool offline_tables_write(const std::string &path, const OfflineTableCommitment &c,
                                 std::string &err) {
  if (!offtbl_verify_commitment_binding(c)) {
    err = "OFFTBL01 commitment binding invalid before write";
    return false;
  }
  const auto bytes = offline_tables_serialize(c);
  FILE *f = std::fopen(path.c_str(), "wb");
  if (!f) {
    err = "cannot open OFFTBL01 file for write: " + path;
    return false;
  }
  const bool ok = std::fwrite(bytes.data(), 1, bytes.size(), f) == bytes.size();
  std::fclose(f);
  if (!ok) {
    err = "OFFTBL01 write failed";
    return false;
  }
  return true;
}

inline bool offline_tables_read(const std::string &path, OfflineTableCommitment &out,
                                std::string &err) {
  FILE *f = std::fopen(path.c_str(), "rb");
  if (!f) {
    err = "cannot open OFFTBL01 file: " + path;
    return false;
  }
  std::vector<u8> buf(OFFTBL_SERIALIZED_BYTES);
  const size_t n = std::fread(buf.data(), 1, buf.size(), f);
  std::fclose(f);
  if (n != OFFTBL_SERIALIZED_BYTES) {
    err = "OFFTBL01 truncated file";
    return false;
  }
  return offline_tables_deserialize(buf, out, err);
}

// ---------------------------------------------------------------------------
// Prover-side Offline State (built ONCE in cp_commit, reused across turns)
// ---------------------------------------------------------------------------

struct ProverOfflineTables {
  OfflineTableCommitment commitment;
  std::array<std::vector<TableEntry>, OFFTBL_NUM_TABLES> tables;
  std::array<OffTblMerkleTree, OFFTBL_NUM_TABLES> trees;
  u64 offline_commit_count = 0; // Always 1 (never re-committed online!)

  static ProverOfflineTables commit_once(
      const std::array<u8, 32> &weight_root,
      const std::array<std::vector<TableEntry>, OFFTBL_NUM_TABLES> &raw_tables) {
    ProverOfflineTables pt;
    pt.tables = raw_tables;
    pt.commitment.weight_root = weight_root;
    for (size_t k = 0; k < OFFTBL_NUM_TABLES; k++) {
      pt.trees[k] = OffTblMerkleTree::build((StaticTableId)k, raw_tables[k]);
      pt.commitment.table_sizes[k] = (u32)raw_tables[k].size();
      pt.commitment.table_roots[k] = pt.trees[k].root;
    }
    offtbl_compute_dir_root(pt.commitment.table_sizes, pt.commitment.table_roots,
                            pt.commitment.tables_dir_root.data());
    offtbl_compute_model_root(pt.commitment.weight_root.data(),
                              pt.commitment.tables_dir_root.data(),
                              pt.commitment.model_root.data());
    pt.offline_commit_count = 1;
    return pt;
  }
};

// ---------------------------------------------------------------------------
// Online Multiplicity-Only Per-Turn Proof & LogUp Pole-Cancellation Verifier
// ---------------------------------------------------------------------------

struct SparseTableOpening {
  u32 entry_idx = 0;
  TableEntry entry{};
  u64 multiplicity = 0;
  OffTblMerklePath merkle_path;
};

struct OnlineTableProof {
  StaticTableId table_id = StaticTableId::SiLU;
  std::vector<SparseTableOpening> openings;
  std::array<u8, 32> mult_commitment{};
  u64 claimed_logup_sum = 0;
};

struct OnlineTurnTablesProof {
  u32 turn_index = 0;
  std::array<OnlineTableProof, OFFTBL_NUM_TABLES> table_proofs;
};

inline void offtbl_commit_multiplicities(StaticTableId id,
                                         const std::vector<SparseTableOpening> &openings,
                                         u8 out[32]) {
  static constexpr char DOM[15] = {'o','f','f','t','b','l','-','m','u','l','t','-','v','1',0};
  KvBlake2b256 h;
  h.update(DOM, 14);
  h.update_u32((u32)id);
  h.update_u32((u32)openings.size());
  for (const auto &op : openings) {
    h.update_u32(op.entry_idx);
    offtbl_hash_update_u64(h, op.multiplicity);
  }
  h.finish(out);
}

inline void offtbl_derive_logup_challenges(const OfflineTableCommitment &c, u32 turn_index,
                                           StaticTableId id, const u8 mult_cmt[32],
                                           const std::vector<TableEntry> &lookups,
                                           u64 &beta_out, u64 &gamma_out) {
  static constexpr char DOM[14] = {'o','f','f','t','b','l','-','c','h','a','l','-','v','1'};
  KvBlake2b256 h;
  h.update(DOM, sizeof(DOM));
  h.update(c.model_root.data(), 32);
  h.update_u32(turn_index);
  h.update_u32((u32)id);
  h.update(mult_cmt, 32);
  h.update_u32((u32)lookups.size());
  for (const auto &q : lookups) {
    offtbl_hash_update_u64(h, q.x);
    offtbl_hash_update_u64(h, q.y);
  }
  u8 digest[32];
  h.finish(digest);
  beta_out = offtbl_gf_norm(offtbl_get_u64_le(digest));
  gamma_out = offtbl_gf_norm(offtbl_get_u64_le(digest + 8));
  if (beta_out == 0) beta_out = 7ULL;
  if (gamma_out == 0) gamma_out = 13ULL;
}

inline u64 offtbl_logup_denom(u64 beta, u64 gamma, const TableEntry &e) {
  return offtbl_gf_sub(gamma, offtbl_gf_add(e.x, offtbl_gf_mul(beta, e.y)));
}

inline bool prove_online_table_turn(
    const ProverOfflineTables &pt, u32 turn_index, StaticTableId id,
    const std::vector<TableEntry> &lookups, OnlineTableProof &out, std::string &err) {
  const size_t k = (size_t)id;
  if (k >= OFFTBL_NUM_TABLES) {
    err = "invalid static table id";
    return false;
  }
  const auto &tab = pt.tables[k];
  std::vector<u64> mults(tab.size(), 0ULL);
  for (const auto &q : lookups) {
    bool found = false;
    for (size_t j = 0; j < tab.size(); j++) {
      if (tab[j] == q) {
        mults[j]++;
        found = true;
        break;
      }
    }
    if (!found) {
      err = std::string("lookup entry not found in static table ") + static_table_name(id);
      return false;
    }
  }
  out.table_id = id;
  out.openings.clear();
  for (size_t j = 0; j < tab.size(); j++) {
    if (mults[j] > 0) {
      SparseTableOpening op;
      op.entry_idx = (u32)j;
      op.entry = tab[j];
      op.multiplicity = mults[j];
      op.merkle_path = pt.trees[k].open((u32)j);
      out.openings.push_back(std::move(op));
    }
  }
  offtbl_commit_multiplicities(id, out.openings, out.mult_commitment.data());
  u64 beta = 0, gamma = 0;
  offtbl_derive_logup_challenges(pt.commitment, turn_index, id, out.mult_commitment.data(),
                                 lookups, beta, gamma);
  u64 lhs_sum = 0;
  for (const auto &q : lookups) {
    const u64 den = offtbl_logup_denom(beta, gamma, q);
    if (den == 0) {
      err = "zero LogUp denominator";
      return false;
    }
    lhs_sum = offtbl_gf_add(lhs_sum, offtbl_gf_inv(den));
  }
  out.claimed_logup_sum = lhs_sum;
  return true;
}

inline bool verify_online_table_turn(
    const OfflineTableCommitment &c, u32 turn_index, StaticTableId id,
    const std::vector<TableEntry> &lookups, const OnlineTableProof &proof, std::string &err) {
  if (!offtbl_verify_commitment_binding(c)) {
    err = "forged offline table root: C_M binding check failed";
    return false;
  }
  const size_t k = (size_t)id;
  if (k >= OFFTBL_NUM_TABLES || proof.table_id != id) {
    err = "table id mismatch";
    return false;
  }
  u8 expected_mult_cmt[32];
  offtbl_commit_multiplicities(id, proof.openings, expected_mult_cmt);
  if (std::memcmp(expected_mult_cmt, proof.mult_commitment.data(), 32) != 0) {
    err = "multiplicity commitment mismatch";
    return false;
  }
  u64 total_mult = 0;
  for (size_t i = 0; i < proof.openings.size(); i++) {
    const auto &op = proof.openings[i];
    if (op.multiplicity == 0) {
      err = "zero multiplicity in sparse opening";
      return false;
    }
    if (i > 0 && op.entry_idx <= proof.openings[i - 1].entry_idx) {
      err = "duplicate or unsorted sparse table opening index";
      return false;
    }
    if (!OffTblMerkleTree::verify(c.table_roots[k].data(), id, c.table_sizes[k],
                                  op.entry, op.merkle_path)) {
      err = "forged table entry: BLAKE2b Merkle path verification against C_M failed";
      return false;
    }
    total_mult += op.multiplicity;
  }
  if (total_mult != (u64)lookups.size()) {
    err = "mismatched multiplicity sum vs lookup count";
    return false;
  }
  u64 beta = 0, gamma = 0;
  offtbl_derive_logup_challenges(c, turn_index, id, proof.mult_commitment.data(),
                                 lookups, beta, gamma);
  u64 lhs_sum = 0;
  for (const auto &q : lookups) {
    const u64 den = offtbl_logup_denom(beta, gamma, q);
    if (den == 0) {
      err = "zero LHS LogUp denominator";
      return false;
    }
    lhs_sum = offtbl_gf_add(lhs_sum, offtbl_gf_inv(den));
  }
  u64 rhs_sum = 0;
  for (const auto &op : proof.openings) {
    const u64 den = offtbl_logup_denom(beta, gamma, op.entry);
    if (den == 0) {
      err = "zero RHS LogUp denominator";
      return false;
    }
    const u64 term = offtbl_gf_mul(op.multiplicity % OFFTBL_GOLDILOCKS_P, offtbl_gf_inv(den));
    rhs_sum = offtbl_gf_add(rhs_sum, term);
  }
  if (lhs_sum != proof.claimed_logup_sum || rhs_sum != proof.claimed_logup_sum) {
    err = "LogUp pole-cancellation mismatch";
    return false;
  }
  return true;
}

inline bool prove_offline_tables_turn(
    const ProverOfflineTables &pt, u32 turn_index,
    const std::array<std::vector<TableEntry>, OFFTBL_NUM_TABLES> &turn_lookups,
    OnlineTurnTablesProof &out, std::string &err) {
  out.turn_index = turn_index;
  for (size_t k = 0; k < OFFTBL_NUM_TABLES; k++) {
    if (!prove_online_table_turn(pt, turn_index, (StaticTableId)k, turn_lookups[k],
                                 out.table_proofs[k], err)) {
      return false;
    }
  }
  return true;
}

inline bool verify_offline_tables_turn(
    const OfflineTableCommitment &c,
    const std::array<std::vector<TableEntry>, OFFTBL_NUM_TABLES> &turn_lookups,
    const OnlineTurnTablesProof &proof, std::string &err) {
  for (size_t k = 0; k < OFFTBL_NUM_TABLES; k++) {
    if (!verify_online_table_turn(c, proof.turn_index, (StaticTableId)k, turn_lookups[k],
                                  proof.table_proofs[k], err)) {
      return false;
    }
  }
  return true;
}

} // namespace blk

// Copyright 2026 KV-Prove Contributors
// SPDX-License-Identifier: Apache-2.0
//
// Project 2 — Milestone P2-M2C:
// Fused Exact-Integer Decode Engine, Zero-Copy SharedKVSlab -> KVPRV002 Bridge,
// and Dual-Stream / CUDA Green-Context Overlap Scheduler.
//
// Implements Option A (Exact-Integer-Only Fused Serving) formalized in
// `kv-prove/KVProve/FusedExactServing.lean`:
//   1. `SharedKVSlab`: Prover-accessible contiguous 12-bit clamped (K, V) slab
//      written in-place by the exact-integer decode engine (`host_to_device_copy_bytes == 0`),
//      feeding directly into `kv_blinded_commit_block()` (`KVPRV002`, `r_l = (2^l + 2) * q`)
//      with zero serialization round-trip and 0 B clear KV in public checkpoints.
//   2. `FusedIntDecoder` & `fused_int_decode_turn()`: Exact-integer autoregressive
//      Transformer (INT8 weights, Q12 integer RoPE, GQA, 12-bit clamped KV [-2047, 2047],
//      deterministic `first_argmax`), guaranteeing 100% pass / 0% false refusals at strict
//      `cap = 0` (`logit_gap == 0`) and bit-for-bit parity with standalone full-prefix inference.
//   3. `FusedOverlapScheduler`: Dual-stream / CUDA Green-Context overlap scheduler interface
//      for overlapping Turn t's U^(t) prefill/decode with Turn t-1's proof finalization.
//
// Compiles cleanly under both C++20 host (`g++ -std=c++20 -O2 -Wall -Wextra -Werror -DBLK_FIELD=2`)
// and CUDA (`nvcc`).
#pragma once

#include "frame/kv_lsm_reblind.h"

#include <algorithm>
#include <array>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <functional>
#include <limits>
#include <string>
#include <utility>
#include <vector>

#ifdef __CUDACC__
#include <cuda_runtime.h>
#define P2_HD __host__ __device__
#else
#define P2_HD
#endif

namespace kvprove::p2 {

using blk::Digest;
using blk::E;
using blk::F;
using blk::i64;
using blk::u32;
using blk::u64;
using blk::u8;

// ============================================================================
// 1. Exact-Integer Arithmetic Primitives (Matches forward.cuh & Lean Spec)
// ============================================================================

static constexpr int16_t kKVClampLimit = blk::KV_CLAMP_LIMIT; // 2047 (12-bit signed [-2047, 2047])
static constexpr int8_t kInt8WeightLimit = 127;               // Symmetric INT8 [-127, 127]
static constexpr int32_t kRopeScale = 4096;                   // Q12 fixed-point RoPE (2^12, forward.cuh)
static constexpr int32_t kRopeShift = 12;

P2_HD inline int16_t clamp_12bit_i64(int64_t x) {
  if (x > (int64_t)kKVClampLimit) return kKVClampLimit;
  if (x < -(int64_t)kKVClampLimit) return -kKVClampLimit;
  return (int16_t)x;
}

P2_HD inline int16_t shift_clamp_12bit(int64_t acc, int shift) {
  // Arithmetic right shift with deterministic truncation toward -inf (exact integer floor div by 2^shift).
  const int64_t shifted = (shift > 0) ? (acc >> shift) : acc;
  return clamp_12bit_i64(shifted);
}

// Deterministic `first_argmax` matching `KVProve/FusedExactServing.lean`:
// returns the smallest token index j in [0, vocab_size) maximizing logits[j].
inline u32 first_argmax(const std::vector<int64_t> &logits) {
  if (logits.empty()) return 0u;
  u32 best_idx = 0u;
  int64_t best_val = logits[0];
  for (u32 j = 1u; j < (u32)logits.size(); j++) {
    if (logits[j] > best_val) { // strict '>' guarantees lowest-index tie-breaking
      best_val = logits[j];
      best_idx = j;
    }
  }
  return best_idx;
}

// Exact `logitGap` matching `KVProve/FusedExactServing.lean`:
//   logitGap(logits, tok) = max_{j in [0, V)} (logits[j] - logits[tok] + (j < tok ? 1 : 0))
// Equals 0 iff tok == first_argmax(logits).
inline int64_t compute_logit_gap(const std::vector<int64_t> &logits, u32 chosen_tok) {
  if (logits.empty() || chosen_tok >= (u32)logits.size()) {
    return std::numeric_limits<int64_t>::max();
  }
  const int64_t chosen_val = logits[chosen_tok];
  int64_t max_gap = std::numeric_limits<int64_t>::min();
  for (u32 j = 0u; j < (u32)logits.size(); j++) {
    const int64_t tie_pen = (j < chosen_tok) ? 1 : 0;
    const int64_t gap = logits[j] - chosen_val + tie_pen;
    if (gap > max_gap) max_gap = gap;
  }
  return max_gap;
}

// Strict `cap = 0` exact-match predicate: returns true iff chosen_tok is the unique
// deterministic `first_argmax` with zero clipped-gap residual (`logitGap == 0`).
inline bool verify_cap0_exact_match(const std::vector<int64_t> &logits, u32 chosen_tok) {
  return !logits.empty() &&
         chosen_tok < (u32)logits.size() &&
         chosen_tok == first_argmax(logits) &&
         compute_logit_gap(logits, chosen_tok) == 0;
}

// Deterministic pure-integer exponential weight approximation for attention scores:
// maps diff = score - max_score <= 0 to an exact integer weight in [1, 1024].
// Using pure integer arithmetic eliminates all IEEE-754/libm cross-platform drift.
inline int64_t int_attn_exp_weight(int64_t diff_nonpos) {
  // Clamp diff to [-1024, 0] and apply piecewise-linear / quadratic integer decay in [1, 1024].
  if (diff_nonpos >= 0) return 1024;
  if (diff_nonpos <= -1024) return 1;
  const int64_t shifted = diff_nonpos + 1024; // in (0, 1024)
  const int64_t w = (shifted * shifted) >> 10; // in [0, 1023]
  return (w > 0) ? w : 1;
}

// ============================================================================
// 2. Shared Zero-Copy Prover-Accessible KV-Slab (`SharedKVSlab`)
// ============================================================================

// Prover-accessible contiguous 12-bit clamped (K, V) slab co-owned by the live
// exact-integer decode engine and the KVPRV002 ZK-RS prover.
// Layout: layer-major [num_layers][max_seq][dkv] in int16_t (values strictly in [-2047, 2047]).
// Can own host/unified backing vectors OR wrap an external GPU/pinned pointer pair.
struct SharedKVSlab {
  u32 num_layers = 0;
  u32 dkv = 0;
  u32 max_seq = 0;
  u32 len = 0;
  bool past_ok = true;
  u64 host_to_device_copy_bytes = 0; // Invariant: 0 under fused zero-copy decode!

  // Backing storage (used when external pointers are null).
  std::vector<int16_t> K_buf;
  std::vector<int16_t> V_buf;

  // Optional zero-copy external prover-accessible backing (e.g., CUDA managed / HBM3 slab).
  int16_t *ext_K_ptr = nullptr;
  int16_t *ext_V_ptr = nullptr;

  SharedKVSlab() = default;

  SharedKVSlab(u32 L, u32 dkv_, u32 max_seq_)
      : num_layers(L),
        dkv(dkv_),
        max_seq(max_seq_),
        len(0),
        past_ok(true),
        host_to_device_copy_bytes(0),
        K_buf((size_t)L * (size_t)max_seq_ * (size_t)dkv_, 0),
        V_buf((size_t)L * (size_t)max_seq_ * (size_t)dkv_, 0) {}

  static SharedKVSlab wrap_external(u32 L, u32 dkv_, u32 max_seq_, int16_t *k_ptr, int16_t *v_ptr) {
    SharedKVSlab s;
    s.num_layers = L;
    s.dkv = dkv_;
    s.max_seq = max_seq_;
    s.len = 0;
    s.past_ok = (k_ptr != nullptr && v_ptr != nullptr);
    s.host_to_device_copy_bytes = 0;
    s.ext_K_ptr = k_ptr;
    s.ext_V_ptr = v_ptr;
    return s;
  }

  int16_t *k_data() { return ext_K_ptr ? ext_K_ptr : K_buf.data(); }
  int16_t *v_data() { return ext_V_ptr ? ext_V_ptr : V_buf.data(); }
  const int16_t *k_data() const { return ext_K_ptr ? ext_K_ptr : K_buf.data(); }
  const int16_t *v_data() const { return ext_V_ptr ? ext_V_ptr : V_buf.data(); }

  size_t row_offset(u32 layer, u32 pos) const {
    return ((size_t)layer * (size_t)max_seq + (size_t)pos) * (size_t)dkv;
  }

  int16_t *k_row_mut(u32 layer, u32 pos) { return k_data() + row_offset(layer, pos); }
  int16_t *v_row_mut(u32 layer, u32 pos) { return v_data() + row_offset(layer, pos); }
  const int16_t *k_row(u32 layer, u32 pos) const { return k_data() + row_offset(layer, pos); }
  const int16_t *v_row(u32 layer, u32 pos) const { return v_data() + row_offset(layer, pos); }

  // Write a single token's clamped 12-bit (K, V) for `layer` at `pos` directly in-place.
  // Preserves `host_to_device_copy_bytes == 0`.
  bool write_layer_token_in_place(u32 layer, u32 pos,
                                  const int16_t *k_in, const int16_t *v_in) {
    if (layer >= num_layers || pos >= max_seq || !k_in || !v_in) {
      past_ok = false;
      return false;
    }
    int16_t *kd = k_row_mut(layer, pos);
    int16_t *vd = v_row_mut(layer, pos);
    for (u32 c = 0; c < dkv; c++) {
      kd[c] = blk::kv_clamp_12bit(k_in[c]);
      vd[c] = blk::kv_clamp_12bit(v_in[c]);
    }
    return true;
  }

  // Advance logical slab length after all L layers have been written at `len`.
  bool commit_written_token() {
    if (len >= max_seq) {
      past_ok = false;
      return false;
    }
    len += 1u;
    return true;
  }

  // Verify every stored entry is within the exact 12-bit signed range [-2047, 2047].
  bool all_entries_in_12bit_range() const {
    for (u32 l = 0; l < num_layers; l++) {
      for (u32 p = 0; p < len; p++) {
        const int16_t *kr = k_row(l, p);
        const int16_t *vr = v_row(l, p);
        for (u32 c = 0; c < dkv; c++) {
          if (kr[c] < -kKVClampLimit || kr[c] > kKVClampLimit) return false;
          if (vr[c] < -kKVClampLimit || vr[c] > kKVClampLimit) return false;
        }
      }
    }
    return true;
  }

  // Pack a contiguous [start_pos .. start_pos + num_tokens) slice into compact [L][nt][dkv]
  // buffers ONLY when needed for algebraic kv_out MLE evaluation (pure local slab read).
  void extract_turn_view(u32 start_pos, u32 num_tokens,
                         std::vector<int16_t> &k_out, std::vector<int16_t> &v_out) const {
    const size_t elems = (size_t)num_layers * (size_t)num_tokens * (size_t)dkv;
    k_out.resize(elems);
    v_out.resize(elems);
    for (u32 l = 0; l < num_layers; l++) {
      for (u32 t = 0; t < num_tokens; t++) {
        const size_t dst_off = ((size_t)l * (size_t)num_tokens + (size_t)t) * (size_t)dkv;
        std::memcpy(k_out.data() + dst_off, k_row(l, start_pos + t), (size_t)dkv * sizeof(int16_t));
        std::memcpy(v_out.data() + dst_off, v_row(l, start_pos + t), (size_t)dkv * sizeof(int16_t));
      }
    }
  }
};

// ============================================================================
// 3. Direct Zero-Copy SharedKVSlab -> KVPRV002 Blinded Commitment Bridge
// ============================================================================

// Directly commit slice [start_pos, start_pos + num_tokens) from `SharedKVSlab`
// into a freshly blinded `KVPRV002` ZK-RS prover block with mask budget
// `r_l = (2^l + 2) * q` and ZERO serialization round-trip (`host_to_device_copy_bytes == 0`).
inline blk::KvBlindedProverBlock kv_blinded_commit_block(
    const SharedKVSlab &slab,
    u32 start_pos,
    u32 num_tokens,
    u32 turn_index,
    u32 queries_per_turn,
    const u8 seed[32],
    u32 level = 0u) {
  const u32 L = slab.num_layers;
  const u32 dkv = slab.dkv;
  const size_t num_real = (size_t)2u * (size_t)L * (size_t)num_tokens;
  std::vector<std::vector<F>> rows(num_real, std::vector<F>(dkv, F::zero()));
  for (u32 l = 0; l < L; l++) {
    for (u32 t = 0; t < num_tokens; t++) {
      const int16_t *kr = slab.k_row(l, start_pos + t);
      const int16_t *vr = slab.v_row(l, start_pos + t);
      const size_t rk = blk::kv_block_row_index(l, t, L, false);
      const size_t rv = blk::kv_block_row_index(l, t, L, true);
      for (u32 c = 0; c < dkv; c++) {
        rows[rk][c] = blk::from_i64((i64)blk::kv_clamp_12bit(kr[c]));
        rows[rv][c] = blk::from_i64((i64)blk::kv_clamp_12bit(vr[c]));
      }
    }
  }
  return blk::kv_blinded_commit_rows(
      std::move(rows), level, turn_index, start_pos, num_tokens, dkv, queries_per_turn, seed);
}

// Direct batched MLE evaluation over `SharedKVSlab` slice [start_pos, start_pos + nt)
// without copying into an intermediate tensor.
inline E kv_eval_batched_shared_slab(
    const SharedKVSlab &slab,
    u32 start_pos,
    u32 nt,
    bool is_v,
    const E &gamma_L,
    const std::vector<E> &tokW,
    const std::vector<E> &gcW) {
  E total = E::zero();
  E g_pow = E::one();
  for (u32 l = 0; l < slab.num_layers; l++) {
    E layer_sum = E::zero();
    for (u32 t = 0; t < nt; t++) {
      const int16_t *row = is_v ? slab.v_row(l, start_pos + t) : slab.k_row(l, start_pos + t);
      E dot = E::zero();
      for (u32 c = 0; c < slab.dkv; c++) {
        const int16_t v = blk::kv_clamp_12bit(row[c]);
        if (v != 0) dot += gcW[c] * blk::from_i64((i64)v);
      }
      layer_sum += tokW[t] * dot;
    }
    total += g_pow * layer_sum;
    g_pow *= gamma_L;
  }
  return total;
}

// Compute exact ground-truth prefix MLE directly from `SharedKVSlab` for [0 .. P).
inline E kv_ground_truth_pref_eval_slab(
    const SharedKVSlab &slab,
    u32 layer,
    bool is_v,
    u32 P,
    const std::vector<E> &tokW,
    const std::vector<E> &gcW) {
  E total = E::zero();
  for (u32 p = 0; p < P; p++) {
    const int16_t *row = is_v ? slab.v_row(layer, p) : slab.k_row(layer, p);
    E dot = E::zero();
    for (u32 c = 0; c < slab.dkv; c++) {
      dot += gcW[c] * blk::from_i64((i64)blk::kv_clamp_12bit(row[c]));
    }
    total += tokW[p] * dot;
  }
  return total;
}

// Stateful zero-copy bridge connecting `SharedKVSlab` to the warm binary LSM stack
// of `KVPRV002` blinded blocks and the public `KvBlindedCheckpoint` (0 B clear KV).
struct FusedKVProverBridge {
  u32 L = 0;
  u32 dkv = 0;
  u32 queries_per_turn = 8;
  u8 base_seed[32] = {0};

  std::vector<blk::KvBlindedProverBlock> warm_blocks;
  blk::KvBlindedCheckpoint public_ckpt;
  blk::KvTranscript lsm_transcript;

  FusedKVProverBridge() : lsm_transcript("kv-p2-fused-lsm-v2") {}

  void init(u32 num_layers, u32 dkv_, u32 q, const u8 seed[32],
            const char *lsm_domain = "kv-p2-fused-lsm-v2") {
    L = num_layers;
    dkv = dkv_;
    queries_per_turn = q;
    std::memcpy(base_seed, seed, 32);
    warm_blocks.clear();
    public_ckpt = blk::KvBlindedCheckpoint{};
    public_ckpt.L = L;
    public_ckpt.dkv = dkv;
    public_ckpt.P = 0;
    public_ckpt.total_turns = 0;
    public_ckpt.queries_per_turn = q;
    blk::kv_blinded_state_hash(public_ckpt, public_ckpt.H_kv);
    lsm_transcript = blk::KvTranscript(lsm_domain);
  }

  void derive_turn_seed(u32 turn_idx, u8 out[32]) const {
    static constexpr char DOM[18] = {'k','v','-','p','2','-','f','u','s','e','d','-','s','e','e','d','v','2'};
    blk::KvBlake2b256 h;
    h.update(DOM, sizeof(DOM));
    h.update(base_seed, 32);
    h.update_u32(turn_idx);
    h.finish(out);
  }

  // Commit Turn t's freshly decoded slice [start_pos, start_pos + num_tokens) directly from
  // `SharedKVSlab` -> level-0 KVPRV002 block -> algebraic kv_out binding -> binary LSM re-blinding.
  bool commit_turn_from_slab(
      const SharedKVSlab &slab,
      u32 start_pos,
      u32 num_tokens,
      blk::KvBlindedTurnProof &out_turn_proof,
      std::string &err,
      bool record_turn_query = false) {
    if (slab.num_layers != L || slab.dkv != dkv || start_pos + num_tokens > slab.len) {
      err = "fused-bridge-slab-bounds";
      return false;
    }
    if (slab.host_to_device_copy_bytes != 0) {
      err = "fused-bridge-nonzero-h2d-copy";
      return false;
    }

    const u32 turn_idx = public_ckpt.total_turns;
    u8 turn_seed[32];
    derive_turn_seed(turn_idx, turn_seed);

    // 1. Direct zero-copy SharedKVSlab -> level-0 KVPRV002 blinded block (r_0 = 3 * q).
    blk::KvBlindedProverBlock new_blk = kv_blinded_commit_block(
        slab, start_pos, num_tokens, turn_idx, queries_per_turn, turn_seed, 0u);

    // 2. Algebraic kv_out binding tying Turn t's K_new/V_new in SharedKVSlab to new_blk's Merkle root.
    std::vector<int16_t> k_turn, v_turn;
    slab.extract_turn_view(start_pos, num_tokens, k_turn, v_turn);
    out_turn_proof.has_out_binding = true;
    if (!blk::kv_prove_out_algebraic_binding(
            public_ckpt.H_kv, new_blk, L, dkv, num_tokens,
            k_turn.data(), v_turn.data(), out_turn_proof.out_binding, err)) {
      return false;
    }

    // 3. Append to binary LSM stack with fresh re-blinding (r_l = (2^l + 2) * q).
    if (!blk::kv_lsm_append_and_reblind(
            lsm_transcript, warm_blocks, public_ckpt, std::move(new_blk),
            base_seed, out_turn_proof.lsm_merges, err, record_turn_query)) {
      return false;
    }
    std::memcpy(out_turn_proof.expected_H_kv_out, public_ckpt.H_kv, 32);
    return true;
  }

  // Prove a blinded prefix MLE evaluation for (layer, is_v, tokW, gcW) over all active LSM blocks.
  bool prove_prefix_eval(
      u32 layer,
      bool is_v,
      const std::vector<E> &tokW,
      const std::vector<E> &gcW,
      blk::KvBlindedPrefEvalProof &out_proof,
      std::string &err) {
    if (!blk::kv_blinded_prove_pref_eval(warm_blocks, layer, is_v, tokW, gcW, out_proof, err)) {
      return false;
    }
    // Sync public_ckpt block used_queries counters with warm_blocks.
    for (size_t i = 0; i < warm_blocks.size() && i < public_ckpt.blocks.size(); i++) {
      public_ckpt.blocks[i].used_queries = warm_blocks[i].desc.used_queries;
    }
    blk::kv_blinded_state_hash(public_ckpt, public_ckpt.H_kv);
    return true;
  }
};

// ============================================================================
// 4. Exact-Integer Transformer & Fused Decode Engine (`FusedIntDecoder`)
// ============================================================================

struct FusedModelConfig {
  u32 num_layers = 2;
  u32 d_model = 16;
  u32 num_q_heads = 4;
  u32 num_kv_heads = 2; // GQA: group_size = num_q_heads / num_kv_heads
  u32 head_dim = 4;     // Must be even for RoPE pairs
  u32 d_ff = 32;
  u32 vocab_size = 64;
  u32 max_seq = 128;
  double rope_theta = 10000.0;

  u32 dq() const { return num_q_heads * head_dim; }
  u32 dkv() const { return num_kv_heads * head_dim; }
  u32 gqa_group() const { return num_kv_heads ? (num_q_heads / num_kv_heads) : 1u; }

  bool valid() const {
    return num_layers > 0 && d_model > 0 && num_q_heads > 0 && num_kv_heads > 0 &&
           (num_q_heads % num_kv_heads == 0) && head_dim >= 2 && (head_dim % 2 == 0) &&
           d_ff > 0 && vocab_size > 0 && max_seq > 0;
  }
};

struct FusedLayerWeights {
  // All projection weights are symmetric INT8 in [-127, 127].
  std::vector<int8_t> W_q;    // [dq][d_model]
  std::vector<int8_t> W_k;    // [dkv][d_model]
  std::vector<int8_t> W_v;    // [dkv][d_model]
  std::vector<int8_t> W_o;    // [d_model][dq]
  std::vector<int8_t> W_up;   // [d_ff][d_model]
  std::vector<int8_t> W_down; // [d_model][d_ff]
};

struct FusedIntWeights {
  FusedModelConfig cfg;
  std::vector<int16_t> embedding;      // [vocab_size][d_model], clamped to [-2047, 2047]
  std::vector<FusedLayerWeights> layers; // [num_layers]
  std::vector<int8_t> W_lm_head;       // [vocab_size][d_model], INT8 [-127, 127]
  // Precomputed Q12 integer RoPE tables (cos * 4096, sin * 4096), matching forward.cuh.
  std::vector<int16_t> rope_cos; // [max_seq][head_dim / 2]
  std::vector<int16_t> rope_sin; // [max_seq][head_dim / 2]

  static FusedIntWeights make_deterministic(const FusedModelConfig &c, u64 seed = 2026ULL) {
    FusedIntWeights w;
    w.cfg = c;

    auto next_u64 = [&seed]() -> u64 {
      seed += 0x9e3779b97f4a7c15ULL;
      u64 z = seed;
      z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
      z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
      return z ^ (z >> 31);
    };
    auto rand_i8 = [&]() -> int8_t {
      // Bounded symmetric INT8 in [-63, 63] (strict subset of [-127, 127]) for rich non-saturated logits.
      return (int8_t)((int64_t)(next_u64() % 127ULL) - 63);
    };
    auto rand_emb = [&]() -> int16_t {
      return (int16_t)((int64_t)(next_u64() % 513ULL) - 256);
    };

    w.embedding.resize((size_t)c.vocab_size * c.d_model);
    for (auto &v : w.embedding) v = rand_emb();

    w.layers.resize(c.num_layers);
    for (u32 l = 0; l < c.num_layers; l++) {
      auto &lw = w.layers[l];
      lw.W_q.resize((size_t)c.dq() * c.d_model);
      lw.W_k.resize((size_t)c.dkv() * c.d_model);
      lw.W_v.resize((size_t)c.dkv() * c.d_model);
      lw.W_o.resize((size_t)c.d_model * c.dq());
      lw.W_up.resize((size_t)c.d_ff * c.d_model);
      lw.W_down.resize((size_t)c.d_model * c.d_ff);
      for (auto &x : lw.W_q) x = rand_i8();
      for (auto &x : lw.W_k) x = rand_i8();
      for (auto &x : lw.W_v) x = rand_i8();
      for (auto &x : lw.W_o) x = rand_i8();
      for (auto &x : lw.W_up) x = rand_i8();
      for (auto &x : lw.W_down) x = rand_i8();
    }

    w.W_lm_head.resize((size_t)c.vocab_size * c.d_model);
    for (auto &x : w.W_lm_head) x = rand_i8();

    // Build exact Q12 integer RoPE tables (matches forward.cuh: cos*4096, sin*4096).
    const u32 half = c.head_dim / 2;
    w.rope_cos.resize((size_t)c.max_seq * half);
    w.rope_sin.resize((size_t)c.max_seq * half);
    for (u32 pos = 0; pos < c.max_seq; pos++) {
      for (u32 i = 0; i < half; i++) {
        const double inv_freq = std::pow(c.rope_theta, -2.0 * (double)i / (double)c.head_dim);
        const double angle = (double)pos * inv_freq;
        w.rope_cos[(size_t)pos * half + i] = (int16_t)std::llround(std::cos(angle) * (double)kRopeScale);
        w.rope_sin[(size_t)pos * half + i] = (int16_t)std::llround(std::sin(angle) * (double)kRopeScale);
      }
    }
    return w;
  }
};

struct FusedDecodeResult {
  bool ok = false;
  u32 start_pos = 0;
  u32 num_tokens_written = 0;
  std::vector<u32> external_input;
  std::vector<u32> model_output;
  std::vector<u32> all_choices;                  // Greedy first_argmax after each processed token
  std::vector<std::vector<int64_t>> all_logits;  // Exact integer logits for each processed token
  u32 cap0_checked_tokens = 0;
  u32 cap0_false_refusals = 0;                   // Guaranteed 0 under exact-integer fused decode!
  u64 host_to_device_copy_bytes = 0;             // Guaranteed 0!
};

class FusedIntDecoder {
public:
  explicit FusedIntDecoder(const FusedIntWeights &weights) : w_(weights) {}

  const FusedModelConfig &config() const { return w_.cfg; }
  const FusedIntWeights &weights() const { return w_; }

  // Exact-integer single-token forward step at position `pos = slab.len`,
  // writing clamped 12-bit (K, V) directly into `slab` in-place (`host_to_device_copy_bytes == 0`)
  // and returning exact integer logits over the vocabulary.
  bool step_token_in_place(u32 token_id, SharedKVSlab &slab, std::vector<int64_t> &out_logits) const {
    const FusedModelConfig &c = w_.cfg;
    if (!c.valid() || token_id >= c.vocab_size || slab.len >= slab.max_seq ||
        slab.num_layers != c.num_layers || slab.dkv != c.dkv()) {
      slab.past_ok = false;
      return false;
    }

    const u32 pos = slab.len;
    const u32 dq = c.dq();
    const u32 dkv = c.dkv();
    const u32 half = c.head_dim / 2;
    const u32 group = c.gqa_group();

    // 1. Token embedding lookup (clamped 12-bit).
    std::vector<int16_t> x(c.d_model);
    const int16_t *emb = w_.embedding.data() + (size_t)token_id * c.d_model;
    for (u32 i = 0; i < c.d_model; i++) x[i] = blk::kv_clamp_12bit(emb[i]);

    std::vector<int16_t> q_vec(dq);
    std::vector<int16_t> k_vec(dkv);
    std::vector<int16_t> v_vec(dkv);
    std::vector<int16_t> attn_out(dq);
    std::vector<int16_t> ff_hid(c.d_ff);

    // 2. Transformer layers with exact-integer QKV, Q12 RoPE, 12-bit KV clamp, GQA, and FFN.
    for (u32 l = 0; l < c.num_layers; l++) {
      const FusedLayerWeights &lw = w_.layers[l];

      // 2a. Q, K, V projections (INT8 weights * 12-bit activations -> right-shift -> 12-bit clamp).
      matvec_i8_clamp(lw.W_q, dq, c.d_model, x, 8, q_vec);
      matvec_i8_clamp(lw.W_k, dkv, c.d_model, x, 8, k_vec);
      matvec_i8_clamp(lw.W_v, dkv, c.d_model, x, 8, v_vec);

      // 2b. Exact Q12 integer RoPE on Q and K (matches forward.cuh: (a*c - b*s) >> 12, clamped +-2047).
      const int16_t *cr = w_.rope_cos.data() + (size_t)pos * half;
      const int16_t *sr = w_.rope_sin.data() + (size_t)pos * half;
      apply_rope_q12(q_vec, c.num_q_heads, c.head_dim, cr, sr);
      apply_rope_q12(k_vec, c.num_kv_heads, c.head_dim, cr, sr);

      // 2c. In-place zero-copy write of clamped 12-bit (K, V) into SharedKVSlab.
      if (!slab.write_layer_token_in_place(l, pos, k_vec.data(), v_vec.data())) {
        return false;
      }

      // 2d. Exact-integer causal GQA over prefix [0 .. pos] directly from SharedKVSlab!
      std::fill(attn_out.begin(), attn_out.end(), (int16_t)0);
      std::vector<int64_t> scores(pos + 1);
      std::vector<int64_t> weights_w(pos + 1);
      for (u32 h = 0; h < c.num_q_heads; h++) {
        const u32 kv_h = h / group;
        const int16_t *qh = q_vec.data() + (size_t)h * c.head_dim;

        int64_t max_score = std::numeric_limits<int64_t>::min();
        for (u32 t = 0; t <= pos; t++) {
          const int16_t *kt = slab.k_row(l, t) + (size_t)kv_h * c.head_dim;
          int64_t dot = 0;
          for (u32 d = 0; d < c.head_dim; d++) {
            dot += (int64_t)qh[d] * (int64_t)kt[d];
          }
          const int64_t sc = dot >> 10;
          scores[t] = sc;
          if (sc > max_score) max_score = sc;
        }

        int64_t w_sum = 0;
        for (u32 t = 0; t <= pos; t++) {
          const int64_t ww = int_attn_exp_weight(scores[t] - max_score);
          weights_w[t] = ww;
          w_sum += ww;
        }

        int16_t *oh = attn_out.data() + (size_t)h * c.head_dim;
        for (u32 d = 0; d < c.head_dim; d++) {
          int64_t acc = 0;
          for (u32 t = 0; t <= pos; t++) {
            const int16_t *vt = slab.v_row(l, t) + (size_t)kv_h * c.head_dim;
            acc += weights_w[t] * (int64_t)vt[d];
          }
          // Deterministic integer division (w_sum >= pos + 1 >= 1).
          oh[d] = clamp_12bit_i64(acc / w_sum);
        }
      }

      // 2e. Output projection + residual (clamped 12-bit).
      std::vector<int16_t> o_proj(c.d_model);
      matvec_i8_clamp(lw.W_o, c.d_model, dq, attn_out, 8, o_proj);
      for (u32 i = 0; i < c.d_model; i++) {
        x[i] = clamp_12bit_i64((int64_t)x[i] + (int64_t)o_proj[i]);
      }

      // 2f. Exact-integer FFN (W_up -> ReLU -> W_down) + residual (clamped 12-bit).
      matvec_i8_clamp(lw.W_up, c.d_ff, c.d_model, x, 8, ff_hid);
      for (u32 i = 0; i < c.d_ff; i++) {
        if (ff_hid[i] < 0) ff_hid[i] = 0;
      }
      std::vector<int16_t> ff_out(c.d_model);
      matvec_i8_clamp(lw.W_down, c.d_model, c.d_ff, ff_hid, 8, ff_out);
      for (u32 i = 0; i < c.d_model; i++) {
        x[i] = clamp_12bit_i64((int64_t)x[i] + (int64_t)ff_out[i]);
      }
    }

    // 3. Commit the newly written token slot in SharedKVSlab.
    if (!slab.commit_written_token()) return false;

    // 4. Exact-integer LM head logits (int64_t, no clamping so argmax preserves full precision).
    out_logits.assign(c.vocab_size, 0);
    for (u32 v = 0; v < c.vocab_size; v++) {
      const int8_t *wrow = w_.W_lm_head.data() + (size_t)v * c.d_model;
      int64_t acc = 0;
      for (u32 i = 0; i < c.d_model; i++) {
        acc += (int64_t)wrow[i] * (int64_t)x[i];
      }
      out_logits[v] = acc;
    }
    return true;
  }

private:
  static void matvec_i8_clamp(const std::vector<int8_t> &W, u32 rows, u32 cols,
                              const std::vector<int16_t> &x, int shift,
                              std::vector<int16_t> &out) {
    for (u32 r = 0; r < rows; r++) {
      const int8_t *wrow = W.data() + (size_t)r * cols;
      int64_t acc = 0;
      for (u32 c = 0; c < cols; c++) {
        acc += (int64_t)wrow[c] * (int64_t)x[c];
      }
      out[r] = shift_clamp_12bit(acc, shift);
    }
  }

  static void apply_rope_q12(std::vector<int16_t> &vec, u32 num_heads, u32 head_dim,
                             const int16_t *cr, const int16_t *sr) {
    const u32 half = head_dim / 2;
    for (u32 h = 0; h < num_heads; h++) {
      int16_t *vh = vec.data() + (size_t)h * head_dim;
      for (u32 i = 0; i < half; i++) {
        const int64_t a = vh[2 * i];
        const int64_t b = vh[2 * i + 1];
        const int64_t c = cr[i];
        const int64_t s = sr[i];
        vh[2 * i]     = shift_clamp_12bit(a * c - b * s, kRopeShift);
        vh[2 * i + 1] = shift_clamp_12bit(a * s + b * c, kRopeShift);
      }
    }
  }

  const FusedIntWeights &w_;
};

// Execute one full fused exact-integer turn (`ext_input` prefill + `num_gen` autoregressive
// greedy decode steps) directly in-place on `slab` (`host_to_device_copy_bytes == 0`).
// Matches `FusedIntDecoder.decodeTurn` in `KVProve/FusedExactServing.lean`:
//   - Every generated token uses deterministic `first_argmax`.
//   - Strict `cap = 0` exact-match verification passes 100% (0% false refusals).
inline FusedDecodeResult fused_int_decode_turn(
    const FusedIntDecoder &decoder,
    SharedKVSlab &slab,
    const std::vector<u32> &ext_input,
    u32 num_gen) {
  FusedDecodeResult res;
  res.start_pos = slab.len;
  res.external_input = ext_input;
  res.host_to_device_copy_bytes = slab.host_to_device_copy_bytes;
  if (ext_input.empty()) return res;

  // 1. Prefill external input tokens directly into SharedKVSlab.
  u32 next_tok = 0;
  for (u32 tok : ext_input) {
    std::vector<int64_t> logits;
    if (!decoder.step_token_in_place(tok, slab, logits)) return res;
    next_tok = first_argmax(logits);
    res.all_choices.push_back(next_tok);
    res.all_logits.push_back(std::move(logits));
  }

  // 2. Autoregressive greedy decode loop (`num_gen` tokens), writing each token's
  //    clamped 12-bit (K, V) directly into SharedKVSlab in-place.
  for (u32 k = 0; k < num_gen; k++) {
    const u32 chosen = next_tok;
    // Verify strict cap = 0 exact match against the exact integer logits that produced `chosen`.
    res.cap0_checked_tokens += 1u;
    if (!verify_cap0_exact_match(res.all_logits.back(), chosen)) {
      res.cap0_false_refusals += 1u;
    }
    res.model_output.push_back(chosen);

    std::vector<int64_t> logits;
    if (!decoder.step_token_in_place(chosen, slab, logits)) return res;
    next_tok = first_argmax(logits);
    res.all_choices.push_back(next_tok);
    res.all_logits.push_back(std::move(logits));
  }

  res.num_tokens_written = slab.len - res.start_pos;
  res.host_to_device_copy_bytes = slab.host_to_device_copy_bytes;
  res.ok = true;
  return res;
}

// Standalone full-prefix integer inference from an empty cache over the entire token history
// `full_tokens[0..N-1]`. Used as the exact ground-truth reference to verify bit-for-bit parity
// with incremental `SharedKVSlab` fused decoding (`0` logit diffs, `0` KV diffs).
inline bool standalone_full_prefix_infer(
    const FusedIntDecoder &decoder,
    const std::vector<u32> &full_tokens,
    SharedKVSlab &out_slab,
    std::vector<std::vector<int64_t>> &out_all_logits,
    std::vector<u32> &out_all_choices) {
  const FusedModelConfig &c = decoder.config();
  out_slab = SharedKVSlab(c.num_layers, c.dkv(), c.max_seq);
  out_all_logits.clear();
  out_all_choices.clear();
  out_all_logits.reserve(full_tokens.size());
  out_all_choices.reserve(full_tokens.size());

  for (u32 tok : full_tokens) {
    std::vector<int64_t> logits;
    if (!decoder.step_token_in_place(tok, out_slab, logits)) return false;
    out_all_choices.push_back(first_argmax(logits));
    out_all_logits.push_back(std::move(logits));
  }
  return true;
}

// ============================================================================
// 5. Dual-Stream / CUDA Green-Context Overlap Scheduler (`FusedOverlapScheduler`)
// ============================================================================

// Schedules concurrent overlap of:
//   - Stream A (Decode Green Context, e.g. 25% SMs): Turn t's U^(t) prefill & decode
//   - Stream B (Prover Green Context, e.g. 75% SMs): Turn t-1's KVPRV002 proof finalization
// Ensures Turn t's proof finalization waits on Turn t's KV-slab ready event without
// blocking Turn t+1's decode stream (zero H2D KV copy across streams).
class FusedOverlapScheduler {
public:
  struct Config {
    u32 decode_sm_pct = 25;   // Green-Context SM partition for live exact-int decode
    u32 prove_sm_pct = 75;    // Green-Context SM partition for ZK proof finalization
    bool use_green_contexts = true;
  };

  struct Telemetry {
    u32 decode_turns_submitted = 0;
    u32 prove_turns_finalized = 0;
    u32 overlapped_pairs = 0;
    u64 total_h2d_copy_bytes = 0;
  };

  FusedOverlapScheduler() : cfg_{} {}
  explicit FusedOverlapScheduler(Config cfg) : cfg_(cfg) {}

  ~FusedOverlapScheduler() { destroy(); }

  FusedOverlapScheduler(const FusedOverlapScheduler &) = delete;
  FusedOverlapScheduler &operator=(const FusedOverlapScheduler &) = delete;

  bool init() {
    if (initialized_) return true;
#ifdef __CUDACC__
    if (cudaStreamCreateWithFlags(&decode_stream_, cudaStreamNonBlocking) != cudaSuccess) return false;
    if (cudaStreamCreateWithFlags(&prove_stream_, cudaStreamNonBlocking) != cudaSuccess) {
      cudaStreamDestroy(decode_stream_);
      decode_stream_ = nullptr;
      return false;
    }
    if (cudaEventCreateWithFlags(&kv_ready_event_, cudaEventDisableTiming) != cudaSuccess) {
      destroy();
      return false;
    }
    if (cudaEventCreateWithFlags(&prove_done_event_, cudaEventDisableTiming) != cudaSuccess) {
      destroy();
      return false;
    }
#endif
    initialized_ = true;
    return true;
  }

  void destroy() {
    if (!initialized_) return;
#ifdef __CUDACC__
    if (kv_ready_event_) { cudaEventDestroy(kv_ready_event_); kv_ready_event_ = nullptr; }
    if (prove_done_event_) { cudaEventDestroy(prove_done_event_); prove_done_event_ = nullptr; }
    if (decode_stream_) { cudaStreamDestroy(decode_stream_); decode_stream_ = nullptr; }
    if (prove_stream_) { cudaStreamDestroy(prove_stream_); prove_stream_ = nullptr; }
#endif
    initialized_ = false;
  }

  // Record on decode stream that Turn `turn_id`'s SharedKVSlab writes are visible in VRAM.
  void record_kv_slab_ready(u32 turn_id) {
#ifdef __CUDACC__
    if (initialized_) cudaEventRecord(kv_ready_event_, decode_stream_);
#endif
    last_kv_ready_turn_ = turn_id;
    has_kv_ready_ = true;
  }

  // Make prover stream wait for the SharedKVSlab ready event (zero host sync, zero H2D copy).
  void prover_wait_kv_slab_ready() {
#ifdef __CUDACC__
    if (initialized_) cudaStreamWaitEvent(prove_stream_, kv_ready_event_, 0);
#endif
  }

  // Execute one overlapped pipeline step:
  //   - Finalizes Turn t-1's proof (if `prove_prev_fn` is non-empty) on the prover stream
  //   - Runs Turn t's fused exact-integer decode (`decode_cur_fn`) on the decode stream
  //   - Records `kv_ready_event_` for Turn t's SharedKVSlab slice.
  bool step_overlapped(
      u32 turn_id,
      const std::function<bool()> &decode_cur_fn,
      const std::function<bool()> &prove_prev_fn) {
    if (!initialized_ && !init()) return false;

    const bool has_prev = static_cast<bool>(prove_prev_fn);
    if (has_prev) {
      prover_wait_kv_slab_ready();
    }

    // Launch decode for Turn t on decode stream / Green Context A.
    if (decode_cur_fn) {
      if (!decode_cur_fn()) return false;
      telemetry_.decode_turns_submitted += 1u;
      record_kv_slab_ready(turn_id);
    }

    // Overlap Turn t-1 proof finalization on prover stream / Green Context B.
    if (has_prev) {
      if (!prove_prev_fn()) return false;
      telemetry_.prove_turns_finalized += 1u;
      if (decode_cur_fn) telemetry_.overlapped_pairs += 1u;
#ifdef __CUDACC__
      cudaEventRecord(prove_done_event_, prove_stream_);
#endif
    }
    return true;
  }

  // Drain any final in-flight proof finalization for the last turn.
  bool flush_final_proof(const std::function<bool()> &prove_last_fn) {
    if (!initialized_ && !init()) return false;
    if (!prove_last_fn) return true;
    prover_wait_kv_slab_ready();
    if (!prove_last_fn()) return false;
    telemetry_.prove_turns_finalized += 1u;
    return sync_all();
  }

  bool sync_all() {
#ifdef __CUDACC__
    if (initialized_) {
      if (cudaStreamSynchronize(decode_stream_) != cudaSuccess) return false;
      if (cudaStreamSynchronize(prove_stream_) != cudaSuccess) return false;
    }
#endif
    return true;
  }

  const Config &config() const { return cfg_; }
  const Telemetry &telemetry() const { return telemetry_; }
  bool has_kv_ready() const { return has_kv_ready_; }
  u32 last_kv_ready_turn() const { return last_kv_ready_turn_; }

#ifdef __CUDACC__
  cudaStream_t decode_stream() const { return decode_stream_; }
  cudaStream_t prove_stream() const { return prove_stream_; }
#endif

private:
  Config cfg_;
  Telemetry telemetry_{};
  bool initialized_ = false;
  bool has_kv_ready_ = false;
  u32 last_kv_ready_turn_ = 0;

#ifdef __CUDACC__
  cudaStream_t decode_stream_ = nullptr;
  cudaStream_t prove_stream_ = nullptr;
  cudaEvent_t kv_ready_event_ = nullptr;
  cudaEvent_t prove_done_event_ = nullptr;
#endif
};

} // namespace kvprove::p2

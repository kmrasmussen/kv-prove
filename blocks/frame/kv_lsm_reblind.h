// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Geometric Binary LSM Compaction with Fresh Re-Blinding for KVPRV002.
//
// Port of KVProve/LSMReblind.lean to C++17/C++20/CUDA-host using FlashProve's
// Goldilocks ZK-RS code (blocks/code/code.h) and BLAKE2b Merkle tree (blocks/tree/tree.h).
//
// Invariant:
//   - Active blocks are stored in strictly decreasing level order (count = popcount(total_turns)).
//   - Every level-l block has mask budget r_l = (2^l + 2) * q and span 2^l turns.
//   - Merging two equal-level-l blocks samples fresh uniform column-axis masks of size
//     r_{l+1} = (2^(l+1) + 2) * q, resets used_queries = 0, and emits a compact KvLsmMergeProof
//     with qLeft, qRight, qMerged salted Merkle column openings.
#pragma once

#include "frame/kv_blinded_commit.h"

#include <cstdio>
#include <cstring>
#include <string>
#include <vector>

namespace blk {

// Helper: evaluate a single F row of width k at powers of delta in E: sum_{c=0}^{k-1} delta^c * row[c].
inline E kv_lsm_row_eval_E(const E &delta, const std::vector<F> &row, size_t k) {
  E acc = E::zero();
  E d_pow = E::one();
  for (size_t c = 0; c < k; c++) {
    acc += d_pow * row[c];
    d_pow *= delta;
  }
  return acc;
}

// Helper: evaluate a decoded E row of width k at powers of delta in E.
inline E kv_lsm_row_eval_EE(const E &delta, const std::vector<E> &row, size_t k) {
  E acc = E::zero();
  E d_pow = E::one();
  for (size_t c = 0; c < k; c++) {
    acc += d_pow * row[c];
    d_pow *= delta;
  }
  return acc;
}

// Helper: evaluate a contiguous slice of `count` rows starting at `start_idx` at (gamma, delta).
inline E kv_lsm_rows_slice_eval_E(const E &gamma, const E &delta,
                                  const std::vector<std::vector<F>> &rows,
                                  size_t k, size_t start_idx, size_t count) {
  E acc = E::zero();
  E g_pow = E::one();
  for (size_t i = 0; i < count; i++) {
    acc += g_pow * kv_lsm_row_eval_E(delta, rows[start_idx + i], k);
    g_pow *= gamma;
  }
  return acc;
}

// Helper: fold powers of gamma over a contiguous slice of column entries col[1 + start .. 1 + start + count).
inline E kv_lsm_col_slice_fold_E(const E &gamma, const std::vector<F> &col,
                                 size_t start_idx, size_t count) {
  E acc = E::zero();
  E g_pow = E::one();
  for (size_t i = 0; i < count; i++) {
    acc += g_pow * col[1 + start_idx + i];
    g_pow *= gamma;
  }
  return acc;
}

// Compact binary LSM re-blinding merge proof (matches ReblindMergeProof in LSMReblind.lean).
struct KvLsmMergeProof {
  u32 level = 0; // Input level l; merged_block.level == l + 1
  KvBlindedBlockDesc left_block;
  KvBlindedBlockDesc right_block;
  KvBlindedBlockDesc merged_block;
  Digest left_mask_row_commit{};
  Digest right_mask_row_commit{};
  Digest merged_mask_row_commit{};
  E left_mask_eval = E::zero();
  E right_mask_eval = E::zero();
  E merged_mask_eval = E::zero();
  E masked_eval_left = E::zero();
  E masked_eval_right = E::zero();
  E masked_eval_merged = E::zero();
  std::vector<E> masked_codeword_left;
  std::vector<E> masked_codeword_right;
  std::vector<E> masked_codeword_merged;
  KvColOpening left_opening;   // qLeft column openings
  KvColOpening right_opening;  // qRight column openings
  KvColOpening merged_opening; // qMerged column openings
};

// Prover: merge two level-l blocks into a freshly re-blinded level-(l+1) block with
// r_{l+1} = (2^(l+1) + 2) * q fresh mask symbols and used_queries = 0.
inline bool kv_lsm_prove_reblind_merge(
    KvTranscript &tr,
    KvBlindedProverBlock &left_blk,
    KvBlindedProverBlock &right_blk,
    const u8 merge_seed[32],
    KvBlindedProverBlock &out_merged,
    KvLsmMergeProof &out_proof,
    std::string &err) {
  const u32 lvl = left_blk.desc.level;
  const u32 q = left_blk.desc.queries_per_turn;
  const u32 dkv = left_blk.desc.message_width;
  if (right_blk.desc.level != lvl || right_blk.desc.queries_per_turn != q ||
      right_blk.desc.message_width != dkv) {
    err = "kv-lsm-merge-incompatible-blocks";
    return false;
  }
  if (left_blk.desc.used_queries + (u64)q > left_blk.desc.mask_budget ||
      right_blk.desc.used_queries + (u64)q > right_blk.desc.mask_budget) {
    err = "kv-lsm-merge-input-mask-budget-exhausted";
    return false;
  }

  // 1. Concatenate real rows (token-major layout => exact contiguous append) and re-blind at level l+1.
  std::vector<std::vector<F>> merged_rows;
  merged_rows.reserve(left_blk.real_rows.size() + right_blk.real_rows.size());
  for (const auto &r : left_blk.real_rows) merged_rows.push_back(r);
  for (const auto &r : right_blk.real_rows) merged_rows.push_back(r);

  const u32 merged_tokens = left_blk.desc.num_tokens + right_blk.desc.num_tokens;
  out_merged = kv_blinded_commit_rows(
      std::move(merged_rows),
      lvl + 1u,
      left_blk.desc.start_turn,
      left_blk.desc.start_pos,
      merged_tokens,
      dkv,
      q,
      merge_seed);

  // 2. Absorb commitments into Fiat-Shamir transcript and derive (gamma, delta, alpha).
  tr.absorb_u64("lsm.rb.lvl", lvl);
  tr.absorb_digest("lsm.rb.left", left_blk.desc.merkle_root);
  tr.absorb_digest("lsm.rb.right", right_blk.desc.merkle_root);
  tr.absorb_digest("lsm.rb.merged", out_merged.desc.merkle_root);
  tr.absorb_digest("lsm.rb.mL", left_blk.desc.mask_row_commit);
  tr.absorb_digest("lsm.rb.mR", right_blk.desc.mask_row_commit);
  tr.absorb_digest("lsm.rb.mM", out_merged.desc.mask_row_commit);

  const E gamma = tr.challenge_E("lsm.rb.gamma");
  const E delta = tr.challenge_E("lsm.rb.delta");
  const E alpha = tr.challenge_E("lsm.rb.alpha");

  const size_t left_real = left_blk.desc.num_real_rows;
  const size_t right_real = right_blk.desc.num_real_rows;

  const E left_mask_eval = kv_lsm_row_eval_E(delta, left_blk.mask_row_msg, dkv);
  const E right_mask_eval = kv_lsm_row_eval_E(delta, right_blk.mask_row_msg, dkv);
  const E merged_mask_eval = kv_lsm_row_eval_E(delta, out_merged.mask_row_msg, dkv);

  const E left_payload = kv_lsm_rows_slice_eval_E(gamma, delta, left_blk.real_rows, dkv, 0, left_real);
  const E right_payload = kv_lsm_rows_slice_eval_E(gamma, delta, right_blk.real_rows, dkv, 0, right_real);
  const E merged_payload =
      kv_lsm_rows_slice_eval_E(gamma, delta, out_merged.real_rows, dkv, 0, left_real) +
      kv_lsm_rows_slice_eval_E(gamma, delta, out_merged.real_rows, dkv, left_real, right_real) * alpha;

  const E masked_eval_left = left_payload + left_mask_eval;
  const E masked_eval_right = right_payload + right_mask_eval;
  const E masked_eval_merged = merged_payload + merged_mask_eval;

  // 3. Build blinded RS codewords for (left, right, merged).
  const size_t cwL = (size_t)left_blk.desc.codeword_width();
  const size_t cwR = (size_t)right_blk.desc.codeword_width();
  const size_t cwM = (size_t)out_merged.desc.codeword_width();

  std::vector<E> masked_cw_L(cwL), masked_cw_R(cwR), masked_cw_M(cwM);
  for (size_t x = 0; x < cwL; x++) {
    masked_cw_L[x] = E::from(left_blk.cols[x][0]) + kv_lsm_col_slice_fold_E(gamma, left_blk.cols[x], 0, left_real);
  }
  for (size_t x = 0; x < cwR; x++) {
    masked_cw_R[x] = E::from(right_blk.cols[x][0]) + kv_lsm_col_slice_fold_E(gamma, right_blk.cols[x], 0, right_real);
  }
  for (size_t x = 0; x < cwM; x++) {
    const E l_part = kv_lsm_col_slice_fold_E(gamma, out_merged.cols[x], 0, left_real);
    const E r_part = kv_lsm_col_slice_fold_E(gamma, out_merged.cols[x], left_real, right_real);
    masked_cw_M[x] = E::from(out_merged.cols[x][0]) + l_part + r_part * alpha;
  }

  tr.absorb_E("lsm.rb.eL", masked_eval_left);
  tr.absorb_E("lsm.rb.eR", masked_eval_right);
  tr.absorb_E("lsm.rb.eM", masked_eval_merged);
  tr.absorb_E("lsm.rb.meL", left_mask_eval);
  tr.absorb_E("lsm.rb.meR", right_mask_eval);
  tr.absorb_E("lsm.rb.meM", merged_mask_eval);
  tr.absorb_E_vec("lsm.rb.cwL", masked_cw_L);
  tr.absorb_E_vec("lsm.rb.cwR", masked_cw_R);
  tr.absorb_E_vec("lsm.rb.cwM", masked_cw_M);

  const std::vector<u64> qLeft = tr.challenge_cols("lsm.rb.qL", (u64)cwL, q);
  const std::vector<u64> qRight = tr.challenge_cols("lsm.rb.qR", (u64)cwR, q);
  const std::vector<u64> qMerged = tr.challenge_cols("lsm.rb.qM", (u64)cwM, q);

  out_proof = KvLsmMergeProof{};
  out_proof.level = lvl;
  out_proof.left_block = left_blk.desc;
  out_proof.right_block = right_blk.desc;
  out_proof.merged_block = out_merged.desc;
  out_proof.left_mask_row_commit = left_blk.desc.mask_row_commit;
  out_proof.right_mask_row_commit = right_blk.desc.mask_row_commit;
  out_proof.merged_mask_row_commit = out_merged.desc.mask_row_commit;
  out_proof.left_mask_eval = left_mask_eval;
  out_proof.right_mask_eval = right_mask_eval;
  out_proof.merged_mask_eval = merged_mask_eval;
  out_proof.masked_eval_left = masked_eval_left;
  out_proof.masked_eval_right = masked_eval_right;
  out_proof.masked_eval_merged = masked_eval_merged;
  out_proof.masked_codeword_left = std::move(masked_cw_L);
  out_proof.masked_codeword_right = std::move(masked_cw_R);
  out_proof.masked_codeword_merged = std::move(masked_cw_M);
  out_proof.left_opening = left_blk.open_cols(qLeft);
  out_proof.right_opening = right_blk.open_cols(qRight);
  out_proof.merged_opening = out_merged.open_cols(qMerged);

  left_blk.desc.used_queries += (u64)q;
  right_blk.desc.used_queries += (u64)q;
  return true;
}

// Verifier: verify a KvLsmMergeProof against public (left_blk, right_blk) at expected_level.
inline bool kv_lsm_verify_reblind_merge(
    KvTranscript &tr,
    const KvBlindedBlockDesc &left_blk,
    const KvBlindedBlockDesc &right_blk,
    u32 expected_level,
    const KvLsmMergeProof &proof,
    std::string &err) {
  const u32 q = left_blk.queries_per_turn;
  const u32 dkv = left_blk.message_width;
  const KvBlindedBlockDesc &mc = proof.merged_block;

  if (proof.level != expected_level || left_blk.level != expected_level || right_blk.level != expected_level) {
    err = "kv-lsm-merge-level-mismatch";
    return false;
  }
  if (proof.left_block.merkle_root != left_blk.merkle_root ||
      proof.right_block.merkle_root != right_blk.merkle_root) {
    err = "kv-lsm-merge-root-mismatch";
    return false;
  }
  if (q == 0 || left_blk.used_queries + (u64)q > left_blk.mask_budget ||
      right_blk.used_queries + (u64)q > right_blk.mask_budget) {
    err = "kv-lsm-merge-input-budget-exceeded";
    return false;
  }
  const u64 expected_merged_budget = kv_lsm_mask_budget(expected_level + 1u, q);
  if (mc.level != expected_level + 1u ||
      mc.turn_span != ((u32)1 << (expected_level + 1u)) ||
      mc.start_turn != left_blk.start_turn ||
      mc.start_pos != left_blk.start_pos ||
      mc.num_tokens != left_blk.num_tokens + right_blk.num_tokens ||
      mc.num_real_rows != left_blk.num_real_rows + right_blk.num_real_rows ||
      mc.message_width != dkv ||
      mc.queries_per_turn != q ||
      mc.used_queries != 0 ||
      mc.mask_budget != expected_merged_budget) {
    err = "kv-lsm-merge-metadata-invalid";
    return false;
  }

  const Code cL = left_blk.code(), cR = right_blk.code(), cM = mc.code();
  if (!code_ok(cL) || !code_ok(cR) || !code_ok(cM)) {
    err = "kv-lsm-merge-invalid-code";
    return false;
  }
  const size_t cwL = (size_t)cL.n(), cwR = (size_t)cR.n(), cwM = (size_t)cM.n();
  if (proof.masked_codeword_left.size() != cwL ||
      proof.masked_codeword_right.size() != cwR ||
      proof.masked_codeword_merged.size() != cwM) {
    err = "kv-lsm-merge-cw-size";
    return false;
  }

  tr.absorb_u64("lsm.rb.lvl", expected_level);
  tr.absorb_digest("lsm.rb.left", left_blk.merkle_root);
  tr.absorb_digest("lsm.rb.right", right_blk.merkle_root);
  tr.absorb_digest("lsm.rb.merged", mc.merkle_root);
  tr.absorb_digest("lsm.rb.mL", proof.left_mask_row_commit);
  tr.absorb_digest("lsm.rb.mR", proof.right_mask_row_commit);
  tr.absorb_digest("lsm.rb.mM", proof.merged_mask_row_commit);

  const E gamma = tr.challenge_E("lsm.rb.gamma");
  const E delta = tr.challenge_E("lsm.rb.delta");
  const E alpha = tr.challenge_E("lsm.rb.alpha");

  // 1. Check blinded payload concatenation identity (LSMReblind.lean):
  //    maskedEvalMerged + (leftMaskEval + rightMaskEval * alpha)
  // == mergedMaskEval   + (maskedEvalLeft + maskedEvalRight * alpha)
  const E lhs = proof.masked_eval_merged + (proof.left_mask_eval + proof.right_mask_eval * alpha);
  const E rhs = proof.merged_mask_eval + (proof.masked_eval_left + proof.masked_eval_right * alpha);
  if (lhs != rhs) {
    err = "kv-lsm-merge-payload-identity-failed";
    return false;
  }

  // 2. Verify all three blinded codewords are valid RS codewords whose delta-eval matches masked_eval_*.
  {
    Encoder encL(cL), encR(cR), encM(cM);
    std::vector<E> mL(dkv), tL((size_t)cL.r), mR(dkv), tR((size_t)cR.r), mM(dkv), tM((size_t)cM.r);
    if (!encL.decode(proof.masked_codeword_left.data(), mL.data(), tL.data()) ||
        !encR.decode(proof.masked_codeword_right.data(), mR.data(), tR.data()) ||
        !encM.decode(proof.masked_codeword_merged.data(), mM.data(), tM.data())) {
      err = "kv-lsm-merge-not-rs-codeword";
      return false;
    }
    if (kv_lsm_row_eval_EE(delta, mL, dkv) != proof.masked_eval_left ||
        kv_lsm_row_eval_EE(delta, mR, dkv) != proof.masked_eval_right ||
        kv_lsm_row_eval_EE(delta, mM, dkv) != proof.masked_eval_merged) {
      err = "kv-lsm-merge-delta-eval-mismatch";
      return false;
    }
  }

  tr.absorb_E("lsm.rb.eL", proof.masked_eval_left);
  tr.absorb_E("lsm.rb.eR", proof.masked_eval_right);
  tr.absorb_E("lsm.rb.eM", proof.masked_eval_merged);
  tr.absorb_E("lsm.rb.meL", proof.left_mask_eval);
  tr.absorb_E("lsm.rb.meR", proof.right_mask_eval);
  tr.absorb_E("lsm.rb.meM", proof.merged_mask_eval);
  tr.absorb_E_vec("lsm.rb.cwL", proof.masked_codeword_left);
  tr.absorb_E_vec("lsm.rb.cwR", proof.masked_codeword_right);
  tr.absorb_E_vec("lsm.rb.cwM", proof.masked_codeword_merged);

  const std::vector<u64> qLeft = tr.challenge_cols("lsm.rb.qL", (u64)cwL, q);
  const std::vector<u64> qRight = tr.challenge_cols("lsm.rb.qR", (u64)cwR, q);
  const std::vector<u64> qMerged = tr.challenge_cols("lsm.rb.qM", (u64)cwM, q);

  // 3. Verify all three salted BLAKE2b Merkle column openings.
  if (!kv_verify_col_opening(left_blk, qLeft, proof.left_opening) ||
      !kv_verify_col_opening(right_blk, qRight, proof.right_opening) ||
      !kv_verify_col_opening(mc, qMerged, proof.merged_opening)) {
    err = "kv-lsm-merge-merkle-opening-failed";
    return false;
  }

  // 4. Verify blinded RS codeword fold agreement at every queried column.
  const size_t left_real = left_blk.num_real_rows;
  const size_t right_real = right_blk.num_real_rows;
  for (size_t i = 0; i < qLeft.size(); i++) {
    const u64 x = qLeft[i];
    const auto &col = proof.left_opening.col_syms[i];
    const E expected = E::from(col[0]) + kv_lsm_col_slice_fold_E(gamma, col, 0, left_real);
    if (proof.masked_codeword_left[(size_t)x] != expected) {
      err = "kv-lsm-merge-fold-left-mismatch";
      return false;
    }
  }
  for (size_t i = 0; i < qRight.size(); i++) {
    const u64 x = qRight[i];
    const auto &col = proof.right_opening.col_syms[i];
    const E expected = E::from(col[0]) + kv_lsm_col_slice_fold_E(gamma, col, 0, right_real);
    if (proof.masked_codeword_right[(size_t)x] != expected) {
      err = "kv-lsm-merge-fold-right-mismatch";
      return false;
    }
  }
  for (size_t i = 0; i < qMerged.size(); i++) {
    const u64 x = qMerged[i];
    const auto &col = proof.merged_opening.col_syms[i];
    const E l_part = kv_lsm_col_slice_fold_E(gamma, col, 0, left_real);
    const E r_part = kv_lsm_col_slice_fold_E(gamma, col, left_real, right_real);
    const E expected = E::from(col[0]) + l_part + r_part * alpha;
    if (proof.masked_codeword_merged[(size_t)x] != expected) {
      err = "kv-lsm-merge-fold-merged-mismatch";
      return false;
    }
  }
  return true;
}

// Derive a deterministic per-merge seed from base_seed, turn index, and merge level.
inline void kv_lsm_derive_merge_seed(const u8 base_seed[32], u32 turn_idx, u32 level, u8 out[32]) {
  static constexpr char DOM[16] = {'k','v','-','r','b','-','m','e','r','g','e','-','s','e','e','d'};
  KvBlake2b256 h;
  h.update(DOM, sizeof(DOM));
  h.update(base_seed, 32);
  h.update_u32(turn_idx);
  h.update_u32(level);
  h.finish(out);
}

// Prover: append a newly committed level-0 block to the warm binary LSM stack, cascading
// equal-level re-blinded merges and updating the public KvBlindedCheckpoint.
// Note: if `record_turn_query` is true, records +q on all previously active blocks before merging
// (set false if prefEval already incremented used_queries on those blocks this turn).
inline bool kv_lsm_append_and_reblind(
    KvTranscript &tr,
    std::vector<KvBlindedProverBlock> &warm_blocks,
    KvBlindedCheckpoint &ckpt,
    KvBlindedProverBlock new_blk,
    const u8 base_seed[32],
    std::vector<KvLsmMergeProof> &out_merges,
    std::string &err,
    bool record_turn_query = false) {
  out_merges.clear();
  if (new_blk.desc.level != 0) {
    err = "kv-lsm-new-block-not-level-0";
    return false;
  }
  if (record_turn_query) {
    for (auto &pb : warm_blocks) {
      if (pb.desc.used_queries + (u64)pb.desc.queries_per_turn > pb.desc.mask_budget) {
        err = "kv-lsm-active-budget-exhausted";
        return false;
      }
      pb.desc.used_queries += (u64)pb.desc.queries_per_turn;
    }
  }

  KvBlindedProverBlock cur = std::move(new_blk);
  while (!warm_blocks.empty() && warm_blocks.back().desc.level == cur.desc.level) {
    KvBlindedProverBlock top = std::move(warm_blocks.back());
    warm_blocks.pop_back();
    u8 merge_seed[32];
    kv_lsm_derive_merge_seed(base_seed, ckpt.total_turns, cur.desc.level, merge_seed);
    KvBlindedProverBlock merged;
    KvLsmMergeProof mp;
    if (!kv_lsm_prove_reblind_merge(tr, top, cur, merge_seed, merged, mp, err)) return false;
    out_merges.push_back(std::move(mp));
    cur = std::move(merged);
  }
  warm_blocks.push_back(std::move(cur));

  ckpt.total_turns += 1u;
  ckpt.P += cur.desc.level == 0 ? warm_blocks.back().desc.num_tokens : 0u; // recalculated below
  ckpt.blocks.clear();
  ckpt.blocks.reserve(warm_blocks.size());
  u32 total_P = 0;
  for (const auto &pb : warm_blocks) {
    ckpt.blocks.push_back(pb.desc);
    total_P += pb.desc.num_tokens;
  }
  ckpt.P = total_P;
  kv_blinded_state_hash(ckpt, ckpt.H_kv);
  return true;
}

// Verifier: verify one turn of binary LSM append + cascading re-blinded merges on public state.
inline bool kv_lsm_verify_and_reblind(
    KvTranscript &tr,
    KvBlindedCheckpoint &ckpt,
    const KvBlindedBlockDesc &new_blk,
    const std::vector<KvLsmMergeProof> &merge_proofs,
    std::string &err,
    bool record_turn_query = false) {
  if (new_blk.level != 0) {
    err = "kv-lsm-verify-new-block-not-level-0";
    return false;
  }
  if (record_turn_query) {
    for (auto &b : ckpt.blocks) {
      if (b.used_queries + (u64)b.queries_per_turn > b.mask_budget) {
        err = "kv-lsm-verify-active-budget-exhausted";
        return false;
      }
      b.used_queries += (u64)b.queries_per_turn;
    }
  }

  KvBlindedBlockDesc cur = new_blk;
  size_t m_idx = 0;
  while (!ckpt.blocks.empty() && ckpt.blocks.back().level == cur.level) {
    if (m_idx >= merge_proofs.size()) {
      err = "kv-lsm-verify-missing-merge-proof";
      return false;
    }
    KvBlindedBlockDesc top = ckpt.blocks.back();
    ckpt.blocks.pop_back();
    const KvLsmMergeProof &mp = merge_proofs[m_idx++];
    if (!kv_lsm_verify_reblind_merge(tr, top, cur, cur.level, mp, err)) return false;
    cur = mp.merged_block;
  }
  if (m_idx != merge_proofs.size()) {
    err = "kv-lsm-verify-extra-merge-proofs";
    return false;
  }
  ckpt.blocks.push_back(cur);
  ckpt.total_turns += 1u;
  u32 total_P = 0;
  for (const auto &b : ckpt.blocks) total_P += b.num_tokens;
  ckpt.P = total_P;
  kv_blinded_state_hash(ckpt, ckpt.H_kv);
  return true;
}

// ============================================================================
// Bundled Turn Proof (PrefEval Openings + Algebraic kv_out + LSM Merges)
// ============================================================================

struct KvBlindedTurnProof {
  // Ordered list of blinded prefix evaluation openings consumed by vf_attention_check.h
  // in exact verifier order (K scores, V accumulator, K max-index check per layer group).
  std::vector<KvBlindedPrefEvalProof> pref_evals;
  bool has_out_binding = false;
  KvOutAlgebraicProof out_binding;
  std::vector<KvLsmMergeProof> lsm_merges;
  u8 expected_H_kv_out[32] = {0};
};

// Minimal binary serialization helpers for KvBlindedTurnProof (for cp_prove -> cp_verify).
namespace kv_ser {
inline bool wr_u32(FILE *f, u32 v) { return std::fwrite(&v, 4, 1, f) == 1; }
inline bool wr_u64(FILE *f, u64 v) { return std::fwrite(&v, 8, 1, f) == 1; }
inline bool wr_dig(FILE *f, const Digest &d) {
  u8 b[32];
  digest_to_bytes(d, b);
  return std::fwrite(b, 1, 32, f) == 32;
}
inline bool wr_E(FILE *f, const E &e) {
  u64 w[3] = {e.c[0].v, e.c[1].v, e.c[2].v};
  return std::fwrite(w, 8, 3, f) == 3;
}
inline bool rd_u32(FILE *f, u32 &v) { return std::fread(&v, 4, 1, f) == 1; }
inline bool rd_u64(FILE *f, u64 &v) { return std::fread(&v, 8, 1, f) == 1; }
inline bool rd_dig(FILE *f, Digest &d) {
  u8 b[32];
  if (std::fread(b, 1, 32, f) != 32) return false;
  digest_from_bytes(b, d);
  return true;
}
inline bool rd_E(FILE *f, E &e) {
  u64 w[3];
  if (std::fread(w, 8, 3, f) != 3) return false;
  if (w[0] >= P || w[1] >= P || w[2] >= P) return false;
  e = E::from(F{w[0]}, F{w[1]}, F{w[2]});
  return true;
}
inline bool wr_desc(FILE *f, const KvBlindedBlockDesc &b) {
  return wr_u32(f, b.level) && wr_u32(f, b.turn_span) && wr_u32(f, b.start_turn) &&
         wr_u32(f, b.start_pos) && wr_u32(f, b.num_tokens) && wr_u32(f, b.num_real_rows) &&
         wr_u32(f, b.message_width) && wr_u32(f, b.queries_per_turn) && wr_u32(f, b.log_n) &&
         wr_u64(f, b.mask_budget) && wr_u64(f, b.used_queries) &&
         wr_dig(f, b.merkle_root) && wr_dig(f, b.tree_start) && wr_dig(f, b.mask_row_commit);
}
inline bool rd_desc(FILE *f, KvBlindedBlockDesc &b) {
  return rd_u32(f, b.level) && rd_u32(f, b.turn_span) && rd_u32(f, b.start_turn) &&
         rd_u32(f, b.start_pos) && rd_u32(f, b.num_tokens) && rd_u32(f, b.num_real_rows) &&
         rd_u32(f, b.message_width) && rd_u32(f, b.queries_per_turn) && rd_u32(f, b.log_n) &&
         rd_u64(f, b.mask_budget) && rd_u64(f, b.used_queries) &&
         rd_dig(f, b.merkle_root) && rd_dig(f, b.tree_start) && rd_dig(f, b.mask_row_commit);
}
inline bool wr_open(FILE *f, const KvColOpening &op) {
  if (!wr_u32(f, (u32)op.col_indices.size()) || !wr_u32(f, (u32)op.auth_path.size())) return false;
  for (size_t i = 0; i < op.col_indices.size(); i++) {
    if (!wr_u64(f, op.col_indices[i]) || !wr_u32(f, (u32)op.col_syms[i].size())) return false;
    for (F s : op.col_syms[i])
      if (!wr_u64(f, s.v)) return false;
    if (std::fwrite(op.col_salts[i].data(), 1, KV_LEAF_SALT_BYTES, f) != KV_LEAF_SALT_BYTES) return false;
  }
  for (const Digest &d : op.auth_path)
    if (!wr_dig(f, d)) return false;
  return true;
}
inline bool rd_open(FILE *f, KvColOpening &op) {
  u32 nc = 0, na = 0;
  if (!rd_u32(f, nc) || !rd_u32(f, na) || nc > 4096 || na > 65536) return false;
  op.col_indices.resize(nc);
  op.col_syms.resize(nc);
  op.col_salts.resize(nc);
  for (u32 i = 0; i < nc; i++) {
    u32 ns = 0;
    if (!rd_u64(f, op.col_indices[i]) || !rd_u32(f, ns) || ns > (1u << 24)) return false;
    op.col_syms[i].resize(ns);
    for (u32 j = 0; j < ns; j++) {
      u64 v = 0;
      if (!rd_u64(f, v) || v >= P) return false;
      op.col_syms[i][j] = F{v};
    }
    if (std::fread(op.col_salts[i].data(), 1, KV_LEAF_SALT_BYTES, f) != KV_LEAF_SALT_BYTES) return false;
  }
  op.auth_path.resize(na);
  for (u32 i = 0; i < na; i++)
    if (!rd_dig(f, op.auth_path[i])) return false;
  return true;
}
inline bool wr_Evec(FILE *f, const std::vector<E> &v) {
  if (!wr_u32(f, (u32)v.size())) return false;
  for (const E &e : v)
    if (!wr_E(f, e)) return false;
  return true;
}
inline bool rd_Evec(FILE *f, std::vector<E> &v) {
  u32 n = 0;
  if (!rd_u32(f, n) || n > (1u << 22)) return false;
  v.resize(n);
  for (u32 i = 0; i < n; i++)
    if (!rd_E(f, v[i])) return false;
  return true;
}
} // namespace kv_ser

inline bool kv_blinded_turn_proof_write(const std::string &path, const KvBlindedTurnProof &tp, std::string &err) {
  FILE *f = std::fopen(path.c_str(), "wb");
  if (!f) {
    err = "cannot open kv-proof file for write: " + path;
    return false;
  }
  using namespace kv_ser;
  bool ok = std::fwrite(KV_BLINDED_PROOF_MAGIC, 1, 8, f) == 8 &&
            std::fwrite(tp.expected_H_kv_out, 1, 32, f) == 32 &&
            wr_u32(f, (u32)tp.pref_evals.size()) &&
            wr_u32(f, tp.has_out_binding ? 1u : 0u) &&
            wr_u32(f, (u32)tp.lsm_merges.size());
  for (const auto &pe : tp.pref_evals) {
    if (!ok) break;
    ok = wr_u32(f, pe.layer) && wr_u32(f, pe.is_v ? 1u : 0u) && wr_E(f, pe.claimed_eval) &&
         wr_u32(f, (u32)pe.block_proofs.size());
    for (const auto &bp : pe.block_proofs) {
      if (!ok) break;
      ok = wr_dig(f, bp.merkle_root) && wr_E(f, bp.mask_eval) && wr_E(f, bp.masked_eval) &&
           wr_Evec(f, bp.masked_codeword) && wr_open(f, bp.opening);
    }
  }
  if (ok && tp.has_out_binding) {
    const auto &ob = tp.out_binding;
    ok = wr_u32(f, ob.L) && wr_u32(f, ob.dkv) && wr_u32(f, ob.num_tokens) &&
         wr_desc(f, ob.new_block) && wr_E(f, ob.trace_eval_K) && wr_E(f, ob.trace_eval_V) &&
         wr_E(f, ob.mask_eval) && wr_E(f, ob.masked_eval) &&
         wr_Evec(f, ob.masked_codeword) && wr_open(f, ob.opening);
  }
  for (const auto &mp : tp.lsm_merges) {
    if (!ok) break;
    ok = wr_u32(f, mp.level) && wr_desc(f, mp.left_block) && wr_desc(f, mp.right_block) &&
         wr_desc(f, mp.merged_block) && wr_dig(f, mp.left_mask_row_commit) &&
         wr_dig(f, mp.right_mask_row_commit) && wr_dig(f, mp.merged_mask_row_commit) &&
         wr_E(f, mp.left_mask_eval) && wr_E(f, mp.right_mask_eval) && wr_E(f, mp.merged_mask_eval) &&
         wr_E(f, mp.masked_eval_left) && wr_E(f, mp.masked_eval_right) && wr_E(f, mp.masked_eval_merged) &&
         wr_Evec(f, mp.masked_codeword_left) && wr_Evec(f, mp.masked_codeword_right) &&
         wr_Evec(f, mp.masked_codeword_merged) &&
         wr_open(f, mp.left_opening) && wr_open(f, mp.right_opening) && wr_open(f, mp.merged_opening);
  }
  std::fclose(f);
  if (!ok) err = "kv-proof write failed";
  return ok;
}

inline bool kv_blinded_turn_proof_read(const std::string &path, KvBlindedTurnProof &tp, std::string &err) {
  FILE *f = std::fopen(path.c_str(), "rb");
  if (!f) {
    err = "cannot open kv-proof file: " + path;
    return false;
  }
  using namespace kv_ser;
  char magic[8];
  u32 n_pe = 0, has_ob = 0, n_lm = 0;
  bool ok = std::fread(magic, 1, 8, f) == 8 && std::memcmp(magic, KV_BLINDED_PROOF_MAGIC, 8) == 0 &&
            std::fread(tp.expected_H_kv_out, 1, 32, f) == 32 &&
            rd_u32(f, n_pe) && rd_u32(f, has_ob) && rd_u32(f, n_lm) &&
            n_pe <= 65536 && n_lm <= 64;
  if (ok) {
    tp.pref_evals.resize(n_pe);
    for (u32 i = 0; i < n_pe && ok; i++) {
      auto &pe = tp.pref_evals[i];
      u32 is_v_u = 0, nb = 0;
      ok = rd_u32(f, pe.layer) && rd_u32(f, is_v_u) && rd_E(f, pe.claimed_eval) && rd_u32(f, nb) && nb <= 64;
      pe.is_v = (is_v_u != 0);
      if (ok) {
        pe.block_proofs.resize(nb);
        for (u32 j = 0; j < nb && ok; j++) {
          auto &bp = pe.block_proofs[j];
          ok = rd_dig(f, bp.merkle_root) && rd_E(f, bp.mask_eval) && rd_E(f, bp.masked_eval) &&
               rd_Evec(f, bp.masked_codeword) && rd_open(f, bp.opening);
        }
      }
    }
  }
  tp.has_out_binding = (has_ob != 0);
  if (ok && tp.has_out_binding) {
    auto &ob = tp.out_binding;
    ok = rd_u32(f, ob.L) && rd_u32(f, ob.dkv) && rd_u32(f, ob.num_tokens) &&
         rd_desc(f, ob.new_block) && rd_E(f, ob.trace_eval_K) && rd_E(f, ob.trace_eval_V) &&
         rd_E(f, ob.mask_eval) && rd_E(f, ob.masked_eval) &&
         rd_Evec(f, ob.masked_codeword) && rd_open(f, ob.opening);
  }
  if (ok) {
    tp.lsm_merges.resize(n_lm);
    for (u32 i = 0; i < n_lm && ok; i++) {
      auto &mp = tp.lsm_merges[i];
      ok = rd_u32(f, mp.level) && rd_desc(f, mp.left_block) && rd_desc(f, mp.right_block) &&
           rd_desc(f, mp.merged_block) && rd_dig(f, mp.left_mask_row_commit) &&
           rd_dig(f, mp.right_mask_row_commit) && rd_dig(f, mp.merged_mask_row_commit) &&
           rd_E(f, mp.left_mask_eval) && rd_E(f, mp.right_mask_eval) && rd_E(f, mp.merged_mask_eval) &&
           rd_E(f, mp.masked_eval_left) && rd_E(f, mp.masked_eval_right) && rd_E(f, mp.masked_eval_merged) &&
           rd_Evec(f, mp.masked_codeword_left) && rd_Evec(f, mp.masked_codeword_right) &&
           rd_Evec(f, mp.masked_codeword_merged) &&
           rd_open(f, mp.left_opening) && rd_open(f, mp.right_opening) && rd_open(f, mp.merged_opening);
    }
  }
  std::fclose(f);
  if (!ok) err = "kv-proof read failed or malformed";
  return ok;
}

} // namespace blk

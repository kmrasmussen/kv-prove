// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Unit & Adversarial Tamper Tests for KVPRV002 Blinded ZK-RS KV Commitments,
// Algebraic kv_out Binding, and Geometric Binary LSM Compaction with Fresh Re-Blinding.
#include "frame/kv_lsm_reblind.h"

#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <unistd.h>
#include <vector>

using namespace blk;

static void check(bool cond, const char *msg) {
  if (!cond) {
    std::fprintf(stderr, "FAIL: %s\n", msg);
    std::exit(1);
  }
}

static E ground_truth_pref_eval(u32 L, u32 dkv, u32 P, const std::vector<int16_t> &X,
                                u32 layer, const std::vector<E> &tokW, const std::vector<E> &gcW) {
  (void)L;
  E sum = E::zero();
  for (u32 t = 0; t < P; t++) {
    const size_t off = ((size_t)layer * (size_t)P + (size_t)t) * (size_t)dkv;
    E dot = E::zero();
    for (u32 c = 0; c < dkv; c++) {
      dot += gcW[c] * from_i64((i64)kv_clamp_12bit(X[off + c]));
    }
    sum += tokW[t] * dot;
  }
  return sum;
}

static std::vector<u8> read_all_bytes(const std::string &path) {
  FILE *f = std::fopen(path.c_str(), "rb");
  check(f != nullptr, "open file for read_all_bytes");
  std::fseek(f, 0, SEEK_END);
  const long sz = std::ftell(f);
  std::fseek(f, 0, SEEK_SET);
  std::vector<u8> buf((size_t)(sz > 0 ? sz : 0));
  if (!buf.empty()) check(std::fread(buf.data(), 1, buf.size(), f) == buf.size(), "read_all_bytes");
  std::fclose(f);
  return buf;
}

int main() {
  const u32 L = 2;
  const u32 dkv = 16;
  const u32 tok_per_turn = 2;
  const u32 q = 4;
  const u32 num_turns = 8;

  // Check exact mask budget formula r_l = (2^l + 2) * q
  check(kv_lsm_mask_budget(0, q) == 3u * q, "r_0 = (2^0 + 2)*q");
  check(kv_lsm_mask_budget(1, q) == 4u * q, "r_1 = (2^1 + 2)*q");
  check(kv_lsm_mask_budget(2, q) == 6u * q, "r_2 = (2^2 + 2)*q");
  check(kv_lsm_mask_budget(3, q) == 10u * q, "r_3 = (2^3 + 2)*q");

  std::vector<KvBlindedProverBlock> warm_blocks;
  KvBlindedCheckpoint prover_ckpt;
  prover_ckpt.L = L;
  prover_ckpt.dkv = dkv;
  prover_ckpt.P = 0;
  prover_ckpt.total_turns = 0;
  prover_ckpt.queries_per_turn = q;
  kv_blinded_state_hash(prover_ckpt, prover_ckpt.H_kv);

  KvBlindedCheckpoint verifier_ckpt = prover_ckpt;
  KvTranscript prover_lsm_tr("kv-test-lsm-8turns");
  KvTranscript verifier_lsm_tr("kv-test-lsm-8turns");

  // Full clear prefix kept strictly in test harness to cross-check MLE ground truth.
  std::vector<int16_t> full_K, full_V;
  const u8 base_seed[32] = {0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88,
                            0x99, 0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff, 0x01,
                            0x10, 0x20, 0x30, 0x40, 0x50, 0x60, 0x70, 0x80,
                            0x90, 0xa0, 0xb0, 0xc0, 0xd0, 0xe0, 0xf0, 0x02};

  // Saved artifacts from Turn 7 -> Turn 8 for adversarial tamper tests
  KvBlindedPrefEvalProof saved_pref_proof;
  std::vector<KvBlindedBlockDesc> saved_pref_blocks;
  std::vector<E> saved_tokW, saved_gcW;
  KvOutAlgebraicProof saved_out_proof;
  KvBlindedBlockDesc saved_new_blk_desc;
  u8 saved_h_kv_in[32] = {0};
  E saved_trace_K = E::zero(), saved_trace_V = E::zero();
  KvLsmMergeProof saved_merge_proof;
  KvBlindedBlockDesc saved_merge_left, saved_merge_right;
  KvTranscript saved_merge_tr;
  bool have_saved_merge = false;

  const u32 expected_block_counts[8] = {1, 1, 2, 1, 2, 2, 3, 1};
  const u32 expected_merge_counts[8] = {0, 1, 0, 2, 0, 1, 0, 3};
  u32 total_merges_verified = 0;

  for (u32 turn = 0; turn < num_turns; turn++) {
    const u32 P_in = turn * tok_per_turn;

    // 1. If P_in > 0, verify blinded prefEval for K and V against public KVPRV002 blocks ONLY
    if (P_in > 0) {
      KvTranscript qtr("kv-test-query");
      qtr.absorb_u64("turn", turn);
      std::vector<E> tokW(P_in), gcW(dkv);
      for (u32 t = 0; t < P_in; t++) tokW[t] = qtr.challenge_E("tokW");
      for (u32 c = 0; c < dkv; c++) gcW[c] = qtr.challenge_E("gcW");

      // Check layer 0 K (using a working copy of warm_blocks so prefEval doesn't double-count with record_turn_query)
      std::vector<KvBlindedProverBlock> warm_copy = warm_blocks;
      std::vector<KvBlindedBlockDesc> pub_copy = verifier_ckpt.blocks;
      KvBlindedPrefEvalProof pe_K;
      std::string err;
      check(kv_blinded_prove_pref_eval(warm_copy, 0u, false, tokW, gcW, pe_K, err), "prove prefEval K");
      E verified_K = E::zero();
      check(kv_blinded_verify_pref_eval(pub_copy, 0u, false, tokW, gcW, pe_K, verified_K, err), "verify prefEval K");
      const E expected_K = ground_truth_pref_eval(L, dkv, P_in, full_K, 0u, tokW, gcW);
      check(verified_K == expected_K, "blinded prefEval K == ground-truth clear MLE");

      // Check layer 1 V
      std::vector<KvBlindedProverBlock> warm_copy_v = warm_blocks;
      std::vector<KvBlindedBlockDesc> pub_copy_v = verifier_ckpt.blocks;
      KvBlindedPrefEvalProof pe_V;
      check(kv_blinded_prove_pref_eval(warm_copy_v, 1u, true, tokW, gcW, pe_V, err), "prove prefEval V");
      E verified_V = E::zero();
      check(kv_blinded_verify_pref_eval(pub_copy_v, 1u, true, tokW, gcW, pe_V, verified_V, err), "verify prefEval V");
      const E expected_V = ground_truth_pref_eval(L, dkv, P_in, full_V, 1u, tokW, gcW);
      check(verified_V == expected_V, "blinded prefEval V == ground-truth clear MLE");

      if (turn == num_turns - 1) {
        saved_pref_proof = pe_K;
        saved_pref_blocks = verifier_ckpt.blocks;
        saved_tokW = tokW;
        saved_gcW = gcW;
      }
    }

    // 2. Generate Turn `turn` K_new, V_new [L][tok_per_turn][dkv] with distinctive sentinel values
    std::vector<int16_t> K_new((size_t)L * tok_per_turn * dkv);
    std::vector<int16_t> V_new((size_t)L * tok_per_turn * dkv);
    for (u32 l = 0; l < L; l++) {
      for (u32 t = 0; t < tok_per_turn; t++) {
        for (u32 c = 0; c < dkv; c++) {
          const size_t idx = ((size_t)l * tok_per_turn + t) * dkv + c;
          // Include out-of-range values to exercise exact 12-bit clamping [-2047, 2047]
          const int raw_k = (int)((turn + 1) * 137 + l * 311 + t * 53 + c * 19) - 1024;
          const int raw_v = (int)((turn + 1) * 173 + l * 227 + t * 71 + c * 29) - 900;
          K_new[idx] = (int16_t)raw_k;
          V_new[idx] = (int16_t)raw_v;
        }
      }
    }
    // Append to ground-truth full_K, full_V in [L][P_out][dkv] layout
    const u32 P_out = P_in + tok_per_turn;
    std::vector<int16_t> next_K((size_t)L * P_out * dkv), next_V((size_t)L * P_out * dkv);
    for (u32 l = 0; l < L; l++) {
      if (P_in > 0) {
        std::memcpy(next_K.data() + (size_t)l * P_out * dkv,
                    full_K.data() + (size_t)l * P_in * dkv,
                    (size_t)P_in * dkv * sizeof(int16_t));
        std::memcpy(next_V.data() + (size_t)l * P_out * dkv,
                    full_V.data() + (size_t)l * P_in * dkv,
                    (size_t)P_in * dkv * sizeof(int16_t));
      }
      std::memcpy(next_K.data() + ((size_t)l * P_out + P_in) * dkv,
                  K_new.data() + (size_t)l * tok_per_turn * dkv,
                  (size_t)tok_per_turn * dkv * sizeof(int16_t));
      std::memcpy(next_V.data() + ((size_t)l * P_out + P_in) * dkv,
                  V_new.data() + (size_t)l * tok_per_turn * dkv,
                  (size_t)tok_per_turn * dkv * sizeof(int16_t));
    }
    full_K.swap(next_K);
    full_V.swap(next_V);

    // 3. Commit level-0 KVPRV002 block + Algebraic kv_out binding
    u8 turn_seed[32];
    kv_lsm_derive_merge_seed(base_seed, turn, 99u, turn_seed);
    KvBlindedProverBlock new_blk = kv_blinded_commit_turn_slab(
        L, dkv, tok_per_turn, K_new.data(), V_new.data(), turn, P_in, q, turn_seed);
    check(new_blk.desc.level == 0 && new_blk.desc.mask_budget == 3u * q && new_blk.desc.used_queries == 0,
          "level-0 block initial metadata");

    KvBlindedBlockDesc new_blk_pub_before_out = new_blk.desc;
    KvOutAlgebraicProof out_proof;
    std::string err;
    check(kv_prove_out_algebraic_binding(prover_ckpt.H_kv, new_blk, L, dkv, tok_per_turn,
                                         K_new.data(), V_new.data(), out_proof, err),
          "prove algebraic kv_out binding");
    check(new_blk.desc.used_queries == (u64)q, "kv_out binding consumes 1*q");

    KvBlindedBlockDesc verify_new_blk = new_blk_pub_before_out;
    check(kv_verify_out_algebraic_binding(verifier_ckpt.H_kv, verify_new_blk, out_proof,
                                          &out_proof.trace_eval_K, &out_proof.trace_eval_V, err),
          "verify algebraic kv_out binding");
    check(verify_new_blk.used_queries == (u64)q, "verifier tracked 1*q for kv_out binding");

    if (turn == num_turns - 1) {
      saved_out_proof = out_proof;
      saved_new_blk_desc = new_blk_pub_before_out;
      std::memcpy(saved_h_kv_in, verifier_ckpt.H_kv, 32);
      saved_trace_K = out_proof.trace_eval_K;
      saved_trace_V = out_proof.trace_eval_V;
    }

    // 4. Binary LSM carry-chain compaction with fresh re-blinding (record +q for this turn's prefix read)
    const KvTranscript tr_before_lsm = verifier_lsm_tr;
    const KvBlindedCheckpoint ckpt_before_lsm = verifier_ckpt;
    std::vector<KvLsmMergeProof> merges;
    check(kv_lsm_append_and_reblind(prover_lsm_tr, warm_blocks, prover_ckpt, std::move(new_blk),
                                    base_seed, merges, err, /*record_turn_query=*/true),
          "prover append_and_reblind_lsm");
    check(merges.size() == expected_merge_counts[turn], "exact binary carry-chain merge count");

    if (turn == 1 && !merges.empty()) {
      saved_merge_proof = merges[0];
      saved_merge_left = ckpt_before_lsm.blocks.back();
      saved_merge_left.used_queries += q;
      saved_merge_right = verify_new_blk;
      saved_merge_tr = tr_before_lsm;
      have_saved_merge = true;
    }

    check(kv_lsm_verify_and_reblind(verifier_lsm_tr, verifier_ckpt, verify_new_blk, merges, err,
                                    /*record_turn_query=*/true),
          "verifier verify_and_reblind_lsm");
    total_merges_verified += (u32)merges.size();

    check(verifier_ckpt.blocks.size() == expected_block_counts[turn], "active blocks == popcount(total_turns)");
    check(std::memcmp(prover_ckpt.H_kv, verifier_ckpt.H_kv, 32) == 0, "prover and verifier H_kv agree");
    for (const auto &b : verifier_ckpt.blocks) {
      check(b.mask_budget == kv_lsm_mask_budget(b.level, q), "block mask_budget == (2^l + 2)*q");
      check(b.used_queries + q <= b.mask_budget, "block never exhausts mask budget");
    }
  }

  // After 8 turns: single level-3 block with used_queries == 0, mask_budget == 10*q, total merges == 7
  check(verifier_ckpt.total_turns == 8u, "total_turns == 8");
  check(verifier_ckpt.blocks.size() == 1u, "8 turns compacted into 1 L3 block");
  check(verifier_ckpt.blocks[0].level == 3u, "final block is L3");
  check(verifier_ckpt.blocks[0].used_queries == 0u, "L3 block freshly re-blinded (used_queries == 0)");
  check(verifier_ckpt.blocks[0].mask_budget == 10u * q, "L3 mask_budget == (2^3 + 2)*q");
  check(total_merges_verified == 7u, "total LSM merges across 8 turns == 7");
  check(have_saved_merge, "captured LSM merge proof for tamper test");

  // 5. Serialize KVPRV002 public checkpoint and verify EXACT 0 B clear (K, V)
  const std::string tmp_ckpt = "/tmp/kv_blinded_test_" + std::to_string((long)getpid()) + ".ckpt";
  const std::string tmp_proof = "/tmp/kv_blinded_test_" + std::to_string((long)getpid()) + ".proof";
  std::string err;
  KvBlindedCheckpoint ckpt_to_write = verifier_ckpt;
  check(kv_blinded_checkpoint_write(tmp_ckpt, ckpt_to_write, err), "write KVPRV002 checkpoint");
  check(kv_checkpoint_is_blinded(tmp_ckpt), "detect KVPRV002 magic");
  const std::vector<u8> raw_ckpt_bytes = read_all_bytes(tmp_ckpt);
  // Exact size: 8 (magic) + 24 (6*u32 hdr) + 32 (H_kv) + nblocks * (36 + 16 + 96 = 148)
  const size_t expected_ckpt_bytes = 8u + 24u + 32u + ckpt_to_write.blocks.size() * 148u;
  check(raw_ckpt_bytes.size() == expected_ckpt_bytes, "KVPRV002 file has exact header+roots size (0 B clear K/V)");

  // Confirm raw K/V tensor payload is strictly absent from serialized KVPRV002 file
  const u8 *k_bytes = reinterpret_cast<const u8 *>(full_K.data());
  const size_t needle_len = 16;
  bool found_clear_kv = false;
  for (size_t off = 0; off + needle_len <= raw_ckpt_bytes.size(); off++) {
    if (std::memcmp(raw_ckpt_bytes.data() + off, k_bytes, needle_len) == 0) {
      found_clear_kv = true;
      break;
    }
  }
  check(!found_clear_kv, "0 B clear K/V bytes in serialized KVPRV002 checkpoint");

  KvBlindedCheckpoint ckpt_read_back;
  check(kv_blinded_checkpoint_read(tmp_ckpt, ckpt_read_back, err), "read back KVPRV002 checkpoint");
  check(std::memcmp(ckpt_read_back.H_kv, ckpt_to_write.H_kv, 32) == 0, "round-trip H_kv matches");

  // Round-trip KvBlindedTurnProof serialization
  KvBlindedTurnProof tp_out;
  tp_out.pref_evals.push_back(saved_pref_proof);
  tp_out.has_out_binding = true;
  tp_out.out_binding = saved_out_proof;
  tp_out.lsm_merges.push_back(saved_merge_proof);
  std::memcpy(tp_out.expected_H_kv_out, verifier_ckpt.H_kv, 32);
  check(kv_blinded_turn_proof_write(tmp_proof, tp_out, err), "write KvBlindedTurnProof");
  KvBlindedTurnProof tp_in;
  check(kv_blinded_turn_proof_read(tmp_proof, tp_in, err), "read KvBlindedTurnProof");
  check(tp_in.pref_evals.size() == 1 && tp_in.has_out_binding && tp_in.lsm_merges.size() == 1,
        "round-trip KvBlindedTurnProof counts");

  // ==========================================================================
  // 5/5 Adversarial Tamper Rejection Tests
  // ==========================================================================
  int tamper_rejected = 0;

  // Tamper 1: Forged prefEval (perturb claimed_eval and masked_eval by +1)
  {
    KvBlindedPrefEvalProof bad_pe = saved_pref_proof;
    bad_pe.claimed_eval = bad_pe.claimed_eval + E::one();
    bad_pe.block_proofs[0].masked_eval = bad_pe.block_proofs[0].masked_eval + E::one();
    std::vector<KvBlindedBlockDesc> pub_b = saved_pref_blocks;
    E out_e = E::zero();
    std::string terr;
    check(!kv_blinded_verify_pref_eval(pub_b, 0u, false, saved_tokW, saved_gcW, bad_pe, out_e, terr),
          "Tamper 1: forged prefEval MUST be rejected");
    tamper_rejected++;
  }

  // Tamper 2: Forged kv_out commitment / trace evaluation mismatch
  {
    KvOutAlgebraicProof bad_out = saved_out_proof;
    E forged_trace_K = saved_trace_K + E::one();
    KvBlindedBlockDesc d = saved_new_blk_desc;
    std::string terr;
    check(!kv_verify_out_algebraic_binding(saved_h_kv_in, d, bad_out, &forged_trace_K, &saved_trace_V, terr),
          "Tamper 2a: forged kv_out trace_K MUST be rejected");
    bad_out.masked_eval = bad_out.masked_eval + E::one();
    d = saved_new_blk_desc;
    check(!kv_verify_out_algebraic_binding(saved_h_kv_in, d, bad_out, nullptr, nullptr, terr),
          "Tamper 2b: forged kv_out masked_eval MUST be rejected");
    tamper_rejected++;
  }

  // Tamper 3: 1-bit flip in LSM merge proof (codeword & Merkle opening)
  {
    KvLsmMergeProof bad_mp = saved_merge_proof;
    bad_mp.merged_opening.col_syms[0][0] = bad_mp.merged_opening.col_syms[0][0] + F::one();
    KvTranscript tr_c = saved_merge_tr;
    std::string terr;
    check(!kv_lsm_verify_reblind_merge(tr_c, saved_merge_left, saved_merge_right, 0u, bad_mp, terr),
          "Tamper 3a: 1-bit flip in LSM merge opening MUST be rejected");

    KvLsmMergeProof bad_mp2 = saved_merge_proof;
    bad_mp2.masked_codeword_merged[0] = bad_mp2.masked_codeword_merged[0] + E::one();
    tr_c = saved_merge_tr;
    check(!kv_lsm_verify_reblind_merge(tr_c, saved_merge_left, saved_merge_right, 0u, bad_mp2, terr),
          "Tamper 3b: 1-bit flip in LSM merged codeword MUST be rejected");
    tamper_rejected++;
  }

  // Tamper 4: Exceeded (2^l + 2)*q mask budget
  {
    std::vector<KvBlindedBlockDesc> exhausted = saved_pref_blocks;
    exhausted[0].used_queries = exhausted[0].mask_budget; // 0 remaining budget
    E out_e = E::zero();
    std::string terr;
    check(!kv_blinded_verify_pref_eval(exhausted, 0u, false, saved_tokW, saved_gcW, saved_pref_proof, out_e, terr),
          "Tamper 4a: exceeded mask budget in prefEval MUST be rejected");

    KvBlindedBlockDesc exhausted_left = saved_merge_left;
    exhausted_left.used_queries = exhausted_left.mask_budget;
    KvTranscript tr_c = saved_merge_tr;
    check(!kv_lsm_verify_reblind_merge(tr_c, exhausted_left, saved_merge_right, 0u, saved_merge_proof, terr),
          "Tamper 4b: exceeded mask budget in LSM merge MUST be rejected");
    tamper_rejected++;
  }

  // Tamper 5: Forged Merkle root (in-memory & on-disk KVPRV002 checkpoint)
  {
    std::vector<KvBlindedBlockDesc> forged_root = saved_pref_blocks;
    forged_root[0].merkle_root.w[0] ^= 1u;
    E out_e = E::zero();
    std::string terr;
    check(!kv_blinded_verify_pref_eval(forged_root, 0u, false, saved_tokW, saved_gcW, saved_pref_proof, out_e, terr),
          "Tamper 5a: forged Merkle root in prefEval MUST be rejected");

    // Flip 1 bit in serialized KVPRV002 file's Merkle root region and verify reader rejects
    std::vector<u8> corrupt_bytes = raw_ckpt_bytes;
    corrupt_bytes[corrupt_bytes.size() - 10] ^= 0x01;
    FILE *f = std::fopen(tmp_ckpt.c_str(), "wb");
    check(f != nullptr, "reopen tmp_ckpt for tamper");
    check(std::fwrite(corrupt_bytes.data(), 1, corrupt_bytes.size(), f) == corrupt_bytes.size(), "write tampered ckpt");
    std::fclose(f);
    KvBlindedCheckpoint dummy;
    check(!kv_blinded_checkpoint_read(tmp_ckpt, dummy, terr),
          "Tamper 5b: tampered KVPRV002 file on disk MUST be rejected");
    tamper_rejected++;
  }

  std::remove(tmp_ckpt.c_str());
  std::remove(tmp_proof.c_str());

  check(tamper_rejected == 5, "all 5/5 adversarial tamper tests rejected");
  std::printf("kv_blinded_test: OK (8-turn LSM L0->L3, %u merges, %zu B public ckpt = 0 B clear KV, %d/5 tamper rejections)\n",
              (unsigned)total_merges_verified, expected_ckpt_bytes, tamper_rejected);
  return 0;
}

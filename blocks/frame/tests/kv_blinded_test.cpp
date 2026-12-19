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

// ============================================================================
// C0: forgery and leak tests for the cleartext mask evaluations (review M3, N1, m12)
// ============================================================================
//
// Every blinded opening in KVPRV002 (LSM merge, prefix evaluation, kv_out binding) sends a mask
// evaluation mu in the clear next to the masked evaluation p_hat = p + mu. No verifier ties mu to
// the block's mask_row_commit. Two consequences follow, and the tests below exhibit each:
//
//   * Soundness: mu is a free variable for the prover. Every verifier identity that involves mu
//     can be satisfied for an arbitrary payload p by solving for mu. Fiat-Shamir does not help:
//     mu is absorbed only after the evaluation challenges (gamma, delta, alpha, tokW, gcW) are
//     squeezed, and only feeds the column-query challenges, which an honest commitment answers
//     for any query set.
//   * Zero knowledge: p = p_hat - mu is printed in the proof. And all folds of one block share a
//     single message-row mask, so two decoded masked codewords differ by an unmasked linear
//     combination of real rows; three prefix queries on a level-0 block recover its K rows.
//
// Each test asserts the property the protocol needs. Today each property is false, so each test
// is marked EXPECTED_FAIL_UNTIL_C1: it prints the demonstration and the suite stays green. The
// marker is strict: when a property starts to hold (node C1 lands), the test reports XPASS and
// fails, so the marker must be removed in the same change.

static int c0_expected_failures = 0;

static void c0_expect_fail_until_c1(const char *name, bool property_holds, const char *property) {
  if (property_holds) {
    std::fprintf(stderr,
                 "XPASS %s: property now holds (\"%s\"). The bug is fixed: remove the "
                 "EXPECTED_FAIL_UNTIL_C1 marker and make this a plain check.\n",
                 name, property);
    std::exit(1);
  }
  c0_expected_failures++;
  std::printf("EXPECTED_FAIL_UNTIL_C1 %s: property violated: \"%s\"\n", name, property);
}

static void c0_print_E(const char *label, const E &e) {
  std::printf("    %-34s = (%016llx, %016llx, %016llx)\n", label, (unsigned long long)e.c[0].v,
              (unsigned long long)e.c[1].v, (unsigned long long)e.c[2].v);
}

static long long c0_signed(F x) { return x.v > P / 2 ? (long long)x.v - (long long)P : (long long)x.v; }

// One turn's K, V slab [L][nt][dkv], values inside the 12-bit range so clamping is the identity.
static void c0_slab(u32 turn, u32 L, u32 dkv, u32 nt, std::vector<int16_t> &K, std::vector<int16_t> &V) {
  K.assign((size_t)L * nt * dkv, 0);
  V.assign((size_t)L * nt * dkv, 0);
  for (u32 l = 0; l < L; l++)
    for (u32 t = 0; t < nt; t++)
      for (u32 c = 0; c < dkv; c++) {
        const size_t i = ((size_t)l * nt + t) * dkv + c;
        K[i] = (int16_t)((int)(((turn + 1) * 137 + l * 311 + t * 53 + c * 19) % 4000) - 2000);
        V[i] = (int16_t)((int)(((turn + 1) * 173 + l * 227 + t * 71 + c * 29) % 4000) - 2000);
      }
}

static void c0_seed(u8 tag, u8 out[32]) {
  for (int i = 0; i < 32; i++) out[i] = (u8)(tag * 31 + i * 7 + 1);
}

// Adversarial merge prover. Mirrors kv_lsm_prove_reblind_merge line by line, except that the
// merged block `Mb` is supplied by the caller (honestly committed, but with any rows at all) and,
// if solve_mu, the merged mask evaluation is replaced by the value that makes the verifier's
// identity hold:  mu_M' := p_hat_M - (p_hat_L - mu_L) - alpha (p_hat_R - mu_R).
// Fiat-Shamir order: gamma, delta, alpha are squeezed from the roots and mask commits alone. mu_M'
// is computed after alpha and absorbed before the column challenges, exactly where the honest
// prover absorbs mu_M, so the verifier replays the same transcript.
static KvLsmMergeProof c0_adversarial_merge(KvTranscript &tr, KvBlindedProverBlock &Lb, KvBlindedProverBlock &Rb,
                                            KvBlindedProverBlock &Mb, bool solve_mu, E *true_mu_M, E *sent_mu_M) {
  const u32 lvl = Lb.desc.level, q = Lb.desc.queries_per_turn, dkv = Lb.desc.message_width;
  tr.absorb_u64("lsm.rb.lvl", lvl);
  tr.absorb_digest("lsm.rb.left", Lb.desc.merkle_root);
  tr.absorb_digest("lsm.rb.right", Rb.desc.merkle_root);
  tr.absorb_digest("lsm.rb.merged", Mb.desc.merkle_root);
  tr.absorb_digest("lsm.rb.mL", Lb.desc.mask_row_commit);
  tr.absorb_digest("lsm.rb.mR", Rb.desc.mask_row_commit);
  tr.absorb_digest("lsm.rb.mM", Mb.desc.mask_row_commit);
  const E gamma = tr.challenge_E("lsm.rb.gamma");
  const E delta = tr.challenge_E("lsm.rb.delta");
  const E alpha = tr.challenge_E("lsm.rb.alpha");

  const size_t lr = Lb.desc.num_real_rows, rr = Rb.desc.num_real_rows;
  const E muL = kv_lsm_row_eval_E(delta, Lb.mask_row_msg, dkv);
  const E muR = kv_lsm_row_eval_E(delta, Rb.mask_row_msg, dkv);
  const E muM = kv_lsm_row_eval_E(delta, Mb.mask_row_msg, dkv);
  const E pL = kv_lsm_rows_slice_eval_E(gamma, delta, Lb.real_rows, dkv, 0, lr);
  const E pR = kv_lsm_rows_slice_eval_E(gamma, delta, Rb.real_rows, dkv, 0, rr);
  const E pM = kv_lsm_rows_slice_eval_E(gamma, delta, Mb.real_rows, dkv, 0, lr) +
               kv_lsm_rows_slice_eval_E(gamma, delta, Mb.real_rows, dkv, lr, rr) * alpha;
  const E hatL = pL + muL, hatR = pR + muR, hatM = pM + muM; // all honest w.r.t. the commitments
  const E muM_sent = solve_mu ? hatM - (hatL - muL) - alpha * (hatR - muR) : muM;
  if (true_mu_M) *true_mu_M = muM;
  if (sent_mu_M) *sent_mu_M = muM_sent;

  const size_t cwL = Lb.desc.codeword_width(), cwR = Rb.desc.codeword_width(), cwM = Mb.desc.codeword_width();
  std::vector<E> cL(cwL), cR(cwR), cM(cwM);
  for (size_t x = 0; x < cwL; x++) cL[x] = E::from(Lb.cols[x][0]) + kv_lsm_col_slice_fold_E(gamma, Lb.cols[x], 0, lr);
  for (size_t x = 0; x < cwR; x++) cR[x] = E::from(Rb.cols[x][0]) + kv_lsm_col_slice_fold_E(gamma, Rb.cols[x], 0, rr);
  for (size_t x = 0; x < cwM; x++)
    cM[x] = E::from(Mb.cols[x][0]) + kv_lsm_col_slice_fold_E(gamma, Mb.cols[x], 0, lr) +
            kv_lsm_col_slice_fold_E(gamma, Mb.cols[x], lr, rr) * alpha;

  tr.absorb_E("lsm.rb.eL", hatL);
  tr.absorb_E("lsm.rb.eR", hatR);
  tr.absorb_E("lsm.rb.eM", hatM);
  tr.absorb_E("lsm.rb.meL", muL);
  tr.absorb_E("lsm.rb.meR", muR);
  tr.absorb_E("lsm.rb.meM", muM_sent);
  tr.absorb_E_vec("lsm.rb.cwL", cL);
  tr.absorb_E_vec("lsm.rb.cwR", cR);
  tr.absorb_E_vec("lsm.rb.cwM", cM);
  const std::vector<u64> qL = tr.challenge_cols("lsm.rb.qL", (u64)cwL, q);
  const std::vector<u64> qR = tr.challenge_cols("lsm.rb.qR", (u64)cwR, q);
  const std::vector<u64> qM = tr.challenge_cols("lsm.rb.qM", (u64)cwM, q);

  KvLsmMergeProof pf;
  pf.level = lvl;
  pf.left_block = Lb.desc;
  pf.right_block = Rb.desc;
  pf.merged_block = Mb.desc;
  pf.left_mask_row_commit = Lb.desc.mask_row_commit;
  pf.right_mask_row_commit = Rb.desc.mask_row_commit;
  pf.merged_mask_row_commit = Mb.desc.mask_row_commit;
  pf.left_mask_eval = muL;
  pf.right_mask_eval = muR;
  pf.merged_mask_eval = muM_sent;
  pf.masked_eval_left = hatL;
  pf.masked_eval_right = hatR;
  pf.masked_eval_merged = hatM;
  pf.masked_codeword_left = std::move(cL);
  pf.masked_codeword_right = std::move(cR);
  pf.masked_codeword_merged = std::move(cM);
  pf.left_opening = Lb.open_cols(qL);
  pf.right_opening = Rb.open_cols(qR);
  pf.merged_opening = Mb.open_cols(qM);
  return pf;
}

// Adversarial prefix-evaluation prover. Mirrors kv_blinded_prove_pref_eval, except that block 0's
// mask evaluation is sent as mu - shift (masked_eval and the codeword stay honest), and the claimed
// evaluation becomes truth + shift. mu is absorbed before the column challenges, so the openings are
// made at the columns the verifier will derive. shift = 0 reproduces the honest proof.
static KvBlindedPrefEvalProof c0_adversarial_pref_eval(std::vector<KvBlindedProverBlock> &blocks, u32 layer, bool is_v,
                                                       const std::vector<E> &tokW, const std::vector<E> &gcW,
                                                       const E &shift) {
  KvBlindedPrefEvalProof out;
  out.layer = layer;
  out.is_v = is_v;
  KvTranscript tr("kv-prove-pref-eval-v2");
  tr.absorb_u64("layer", layer);
  tr.absorb_u64("is_v", is_v ? 1u : 0u);
  tr.absorb_E_vec("tokW", tokW);
  tr.absorb_E_vec("gcW", gcW);
  E claimed = E::zero();
  for (size_t bi = 0; bi < blocks.size(); bi++) {
    KvBlindedProverBlock &pb = blocks[bi];
    const u32 q = pb.desc.queries_per_turn, dkv = pb.desc.message_width;
    const u32 nt = pb.desc.num_tokens, sp = pb.desc.start_pos;
    const u32 nl = pb.desc.num_real_rows / (2u * nt);
    const size_t n = pb.desc.codeword_width();
    E mu = E::zero();
    for (u32 c = 0; c < dkv; c++) mu += gcW[c] * pb.mask_row_msg[c];
    E payload = E::zero();
    for (u32 t = 0; t < nt; t++) {
      const size_t r = kv_block_row_index(layer, t, nl, is_v);
      E dot = E::zero();
      for (u32 c = 0; c < dkv; c++) dot += gcW[c] * pb.real_rows[r][c];
      payload += tokW[(size_t)sp + t] * dot;
    }
    const E s = bi == 0 ? shift : E::zero();
    KvBlindedBlockEvalProof bp;
    bp.merkle_root = pb.desc.merkle_root;
    bp.mask_eval = mu - s;
    bp.masked_eval = payload + mu;
    bp.masked_codeword.resize(n);
    for (size_t x = 0; x < n; x++) {
      E v = E::from(pb.cols[x][0]);
      for (u32 t = 0; t < nt; t++) v += tokW[(size_t)sp + t] * pb.cols[x][1 + kv_block_row_index(layer, t, nl, is_v)];
      bp.masked_codeword[x] = v;
    }
    tr.absorb_digest("blk.root", pb.desc.merkle_root);
    tr.absorb_digest("blk.mask_c", pb.desc.mask_row_commit);
    tr.absorb_E("blk.me", bp.mask_eval);
    tr.absorb_E("blk.mxe", bp.masked_eval);
    tr.absorb_E_vec("blk.cw", bp.masked_codeword);
    bp.opening = pb.open_cols(tr.challenge_cols("blk.q", (u64)n, q));
    pb.desc.used_queries += q;
    claimed += payload + s;
    out.block_proofs.push_back(std::move(bp));
  }
  out.claimed_eval = claimed;
  return out;
}

// Adversarial kv_out binding prover. Mirrors kv_prove_out_algebraic_binding, except that it claims
// trace_eval_K + shift for the trace and sends mask_eval - shift; masked_eval and the codeword stay
// honest. The verifier's identity masked_eval == eval_K + alpha eval_V + mask_eval still holds.
static KvOutAlgebraicProof c0_adversarial_out_binding(const u8 H_kv_in[32], KvBlindedProverBlock &nb, u32 L, u32 dkv,
                                                      u32 nt, const int16_t *K, const int16_t *V, const E &shift) {
  const u32 q = nb.desc.queries_per_turn;
  KvTranscript tr("kv-prove-out-bind-v2");
  tr.absorb_bytes("h_kv_in", H_kv_in, 32);
  tr.absorb_digest("new.root", nb.desc.merkle_root);
  tr.absorb_digest("new.mask_c", nb.desc.mask_row_commit);
  tr.absorb_u64("L", L);
  tr.absorb_u64("dkv", dkv);
  tr.absorb_u64("nt", nt);
  const E gamma_L = tr.challenge_E("gamma_L");
  const E alpha_kv = tr.challenge_E("alpha_kv");
  std::vector<E> tokW(nt), gcW(dkv);
  for (u32 t = 0; t < nt; t++) tokW[t] = tr.challenge_E("tokW");
  for (u32 c = 0; c < dkv; c++) gcW[c] = tr.challenge_E("gcW");
  const E eK = kv_eval_batched_slab(L, dkv, nt, K, gamma_L, tokW, gcW);
  const E eV = kv_eval_batched_slab(L, dkv, nt, V, gamma_L, tokW, gcW);
  E mu = E::zero();
  for (u32 c = 0; c < dkv; c++) mu += gcW[c] * nb.mask_row_msg[c];
  const size_t n = nb.desc.codeword_width();
  std::vector<E> w(nb.desc.num_real_rows, E::zero());
  E g = E::one();
  for (u32 l = 0; l < L; l++) {
    for (u32 t = 0; t < nt; t++) {
      w[kv_block_row_index(l, t, L, false)] = g * tokW[t];
      w[kv_block_row_index(l, t, L, true)] = alpha_kv * g * tokW[t];
    }
    g *= gamma_L;
  }
  KvOutAlgebraicProof pf;
  pf.L = L;
  pf.dkv = dkv;
  pf.num_tokens = nt;
  pf.new_block = nb.desc;
  pf.trace_eval_K = eK + shift;
  pf.trace_eval_V = eV;
  pf.mask_eval = mu - shift;
  pf.masked_eval = eK + alpha_kv * eV + mu;
  pf.masked_codeword.resize(n);
  for (size_t x = 0; x < n; x++) {
    E v = E::from(nb.cols[x][0]);
    for (size_t r = 0; r < w.size(); r++) v += w[r] * nb.cols[x][1 + r];
    pf.masked_codeword[x] = v;
  }
  tr.absorb_E("eval_K", pf.trace_eval_K);
  tr.absorb_E("eval_V", pf.trace_eval_V);
  tr.absorb_E("mask_eval", pf.mask_eval);
  tr.absorb_E("masked_eval", pf.masked_eval);
  tr.absorb_E_vec("masked_cw", pf.masked_codeword);
  pf.opening = nb.open_cols(tr.challenge_cols("q_out", (u64)n, q));
  nb.desc.used_queries += q;
  return pf;
}

static void c0_tests() {
  const u32 L = 2, dkv = 16, nt = 2, q = 4;
  std::printf("C0: cleartext mask-evaluation forgery and leak tests (L=%u, dkv=%u, tokens/turn=%u, q=%u)\n", L, dkv,
              nt, q);

  // Two honest level-0 blocks: turn 0 (positions 0..nt-1) and turn 1 (positions nt..2nt-1).
  std::vector<int16_t> K0, V0, K1, V1;
  c0_slab(0, L, dkv, nt, K0, V0);
  c0_slab(1, L, dkv, nt, K1, V1);
  u8 s0[32], s1[32], sM[32], sF[32];
  c0_seed(1, s0);
  c0_seed(2, s1);
  c0_seed(3, sM);
  c0_seed(4, sF);
  const KvBlindedProverBlock blkA = kv_blinded_commit_turn_slab(L, dkv, nt, K0.data(), V0.data(), 0, 0, q, s0);
  const KvBlindedProverBlock blkB = kv_blinded_commit_turn_slab(L, dkv, nt, K1.data(), V1.data(), 1, nt, q, s1);

  // --------------------------------------------------------------------------
  // C0.1  Merge forgery: merged rows != left || right, accepted by solving for mu_M.
  // --------------------------------------------------------------------------
  {
    std::printf("C0.1 merge forgery (kv_lsm_verify_reblind_merge)\n");
    // Sanity: the honest merge is accepted.
    KvBlindedProverBlock hL = blkA, hR = blkB, hM;
    KvLsmMergeProof honest;
    std::string err;
    KvTranscript ptr("c0-merge");
    check(kv_lsm_prove_reblind_merge(ptr, hL, hR, sM, hM, honest, err), "C0.1 honest merge proves");
    KvTranscript vtr("c0-merge");
    check(kv_lsm_verify_reblind_merge(vtr, blkA.desc, blkB.desc, 0, honest, err), "C0.1 honest merge verifies");

    // The forged merged block: left || right with one token of K replaced by attacker-chosen values,
    // committed honestly (fresh masks, valid RS codeword, valid Merkle tree, correct metadata).
    std::vector<std::vector<F>> rows;
    for (const auto &r : blkA.real_rows) rows.push_back(r);
    for (const auto &r : blkB.real_rows) rows.push_back(r);
    const size_t victim = kv_block_row_index(0, 0, L, false); // layer 0, token 0, K
    for (u32 c = 0; c < dkv; c++) rows[victim][c] = from_i64(1000 + (i64)c);
    KvBlindedProverBlock forged =
        kv_blinded_commit_rows(rows, 1, blkA.desc.start_turn, blkA.desc.start_pos, 2 * nt, dkv, q, sF);
    check(forged.desc.merkle_root != hM.desc.merkle_root, "C0.1 forged merged root differs from honest");
    check(forged.real_rows[victim] != blkA.real_rows[victim], "C0.1 forged merged rows != left || right");
    std::printf("    forged merged row %zu (layer 0, token 0, K): ", victim);
    for (u32 c = 0; c < 4; c++) std::printf("%lld ", c0_signed(forged.real_rows[victim][c]));
    std::printf("...  (true left row: ");
    for (u32 c = 0; c < 4; c++) std::printf("%lld ", c0_signed(blkA.real_rows[victim][c]));
    std::printf("...)\n");

    // Control: with the true mu_M the identity catches the forgery.
    {
      KvBlindedProverBlock aL = blkA, aR = blkB, aM = forged;
      KvTranscript t("c0-merge");
      const KvLsmMergeProof pf = c0_adversarial_merge(t, aL, aR, aM, /*solve_mu=*/false, nullptr, nullptr);
      KvTranscript v("c0-merge");
      std::string e;
      const bool ok = kv_lsm_verify_reblind_merge(v, blkA.desc, blkB.desc, 0, pf, e);
      check(!ok && e == "kv-lsm-merge-payload-identity-failed",
            "C0.1 control: forged rows with the TRUE mu_M are rejected by the payload identity");
      std::printf("    control (true mu_M):   verifier rejects: %s\n", e.c_str());
    }
    // Attack: solve for mu_M after alpha is known.
    {
      KvBlindedProverBlock aL = blkA, aR = blkB, aM = forged;
      KvTranscript t("c0-merge");
      E true_mu = E::zero(), sent_mu = E::zero();
      const KvLsmMergeProof pf = c0_adversarial_merge(t, aL, aR, aM, /*solve_mu=*/true, &true_mu, &sent_mu);
      c0_print_E("mu_M (true, from mask row)", true_mu);
      c0_print_E("mu_M (sent, solved)", sent_mu);
      KvTranscript v("c0-merge");
      std::string e;
      const bool accepted = kv_lsm_verify_reblind_merge(v, blkA.desc, blkB.desc, 0, pf, e);
      std::printf("    attack (solved mu_M):  verifier %s%s\n", accepted ? "ACCEPTS the forged merge" : "rejects: ",
                  accepted ? "" : e.c_str());
      c0_expect_fail_until_c1("C0.1 merge-forgery", !accepted,
                              "verifier rejects a merge whose merged rows != left || right");
    }
  }

  // --------------------------------------------------------------------------
  // C0.2  Merge leak: p_X = p_hat_X - mu_X is in the proof for X in {L, R, M}.
  // --------------------------------------------------------------------------
  {
    std::printf("C0.2 merge leak (KvLsmMergeProof carries de-masking pairs)\n");
    KvBlindedProverBlock hL = blkA, hR = blkB, hM;
    KvLsmMergeProof pf;
    std::string err;
    KvTranscript ptr("c0-merge");
    check(kv_lsm_prove_reblind_merge(ptr, hL, hR, sM, hM, pf, err), "C0.2 honest merge proves");
    // The verifier's own replay of the public transcript gives gamma, delta, alpha.
    KvTranscript v("c0-merge");
    v.absorb_u64("lsm.rb.lvl", 0);
    v.absorb_digest("lsm.rb.left", blkA.desc.merkle_root);
    v.absorb_digest("lsm.rb.right", blkB.desc.merkle_root);
    v.absorb_digest("lsm.rb.merged", pf.merged_block.merkle_root);
    v.absorb_digest("lsm.rb.mL", pf.left_mask_row_commit);
    v.absorb_digest("lsm.rb.mR", pf.right_mask_row_commit);
    v.absorb_digest("lsm.rb.mM", pf.merged_mask_row_commit);
    const E gamma = v.challenge_E("lsm.rb.gamma");
    const E delta = v.challenge_E("lsm.rb.delta");
    const E alpha = v.challenge_E("lsm.rb.alpha");
    const size_t lr = blkA.desc.num_real_rows, rr = blkB.desc.num_real_rows;
    // Ground truth from the prover's secret rows (the test harness may look; the verifier may not).
    const E truthL = kv_lsm_rows_slice_eval_E(gamma, delta, blkA.real_rows, dkv, 0, lr);
    const E truthR = kv_lsm_rows_slice_eval_E(gamma, delta, blkB.real_rows, dkv, 0, rr);
    const E truthM = kv_lsm_rows_slice_eval_E(gamma, delta, hM.real_rows, dkv, 0, lr) +
                     kv_lsm_rows_slice_eval_E(gamma, delta, hM.real_rows, dkv, lr, rr) * alpha;
    const E recL = pf.masked_eval_left - pf.left_mask_eval;
    const E recR = pf.masked_eval_right - pf.right_mask_eval;
    const E recM = pf.masked_eval_merged - pf.merged_mask_eval;
    c0_print_E("p_L recovered from proof", recL);
    c0_print_E("p_L true (secret rows)", truthL);
    const bool leakL = recL == truthL, leakR = recR == truthR, leakM = recM == truthM;
    std::printf("    p_L leaked: %s, p_R leaked: %s, p_M leaked: %s\n", leakL ? "yes" : "no", leakR ? "yes" : "no",
                leakM ? "yes" : "no");
    c0_expect_fail_until_c1("C0.2 merge-leak", !(leakL || leakR || leakM), "proof reveals no de-masking pair");
  }

  // Public query weights for the prefix tests, derived as the attention verifier would (any values work).
  std::vector<KvBlindedBlockDesc> pub = {blkA.desc, blkB.desc};
  KvTranscript qtr("c0-query");
  std::vector<E> tokW(2 * nt), gcW(dkv);
  for (auto &w : tokW) w = qtr.challenge_E("tokW");
  for (auto &w : gcW) w = qtr.challenge_E("gcW");

  // --------------------------------------------------------------------------
  // C0.3  Prefix-evaluation forgery: the verifier outputs truth + shift.
  // --------------------------------------------------------------------------
  {
    std::printf("C0.3 prefEval forgery (kv_blinded_verify_pref_eval, consumed by vf_attention_check.h prefEval)\n");
    std::vector<KvBlindedProverBlock> hb = {blkA, blkB};
    KvBlindedPrefEvalProof honest;
    std::string err;
    check(kv_blinded_prove_pref_eval(hb, 0, false, tokW, gcW, honest, err), "C0.3 honest prefEval proves");
    std::vector<KvBlindedBlockDesc> p0 = pub;
    E truth = E::zero();
    check(kv_blinded_verify_pref_eval(p0, 0, false, tokW, gcW, honest, truth, err), "C0.3 honest prefEval verifies");
    // Sanity: the adversarial prover with shift 0 is the honest prover.
    {
      std::vector<KvBlindedProverBlock> ab = {blkA, blkB};
      const KvBlindedPrefEvalProof z = c0_adversarial_pref_eval(ab, 0, false, tokW, gcW, E::zero());
      check(z.claimed_eval == honest.claimed_eval && z.block_proofs[0].mask_eval == honest.block_proofs[0].mask_eval &&
                z.block_proofs[0].opening.col_indices == honest.block_proofs[0].opening.col_indices,
            "C0.3 adversarial prover with shift 0 reproduces the honest proof");
    }
    const E shift = E::from(F{0xC0FFEEull}, F{7}, F{0});
    std::vector<KvBlindedProverBlock> ab = {blkA, blkB};
    const KvBlindedPrefEvalProof pf = c0_adversarial_pref_eval(ab, 0, false, tokW, gcW, shift);
    std::vector<KvBlindedBlockDesc> p1 = pub;
    E out = E::zero();
    const bool accepted = kv_blinded_verify_pref_eval(p1, 0, false, tokW, gcW, pf, out, err);
    c0_print_E("true prefix evaluation", truth);
    c0_print_E("verifier output", out);
    std::printf("    verifier %s; output == truth + shift: %s\n",
                accepted ? "ACCEPTS the shifted opening" : ("rejects: " + err).c_str(),
                (accepted && out == truth + shift) ? "yes" : "no");
    c0_expect_fail_until_c1("C0.3 prefEval-forgery", !(accepted && out != truth),
                            "verifier never outputs a prefix evaluation other than the committed one");
  }

  // --------------------------------------------------------------------------
  // C0.4  Prefix-evaluation leak: per-block payload = masked_eval - mask_eval.
  // --------------------------------------------------------------------------
  {
    std::printf("C0.4 prefEval leak (KvBlindedBlockEvalProof carries de-masking pairs)\n");
    std::vector<KvBlindedProverBlock> hb = {blkA, blkB};
    KvBlindedPrefEvalProof pf;
    std::string err;
    check(kv_blinded_prove_pref_eval(hb, 0, false, tokW, gcW, pf, err), "C0.4 honest prefEval proves");
    bool any_leak = false;
    const KvBlindedProverBlock *src[2] = {&blkA, &blkB};
    for (size_t bi = 0; bi < 2; bi++) {
      const KvBlindedProverBlock &b = *src[bi];
      E truth = E::zero();
      for (u32 t = 0; t < nt; t++) {
        E dot = E::zero();
        for (u32 c = 0; c < dkv; c++) dot += gcW[c] * b.real_rows[kv_block_row_index(0, t, L, false)][c];
        truth += tokW[b.desc.start_pos + t] * dot;
      }
      const E rec = pf.block_proofs[bi].masked_eval - pf.block_proofs[bi].mask_eval;
      std::printf("    block %zu: payload recovered == secret per-block evaluation: %s\n", bi,
                  rec == truth ? "yes" : "no");
      any_leak = any_leak || rec == truth;
    }
    c0_expect_fail_until_c1("C0.4 prefEval-leak", !any_leak, "proof reveals no de-masking pair");
  }

  // --------------------------------------------------------------------------
  // C0.5  Shared mask row: three honest prefix openings of one level-0 block (its full budget,
  //       (2^0 + 2) q = 3q) recover its K rows in the clear from the masked codewords alone.
  // --------------------------------------------------------------------------
  {
    std::printf("C0.5 shared-mask-row leak (decoded masked codewords of one block differ by unmasked rows)\n");
    std::vector<KvBlindedProverBlock> pb = {blkA};
    std::vector<KvBlindedBlockDesc> pubA = {blkA.desc};
    const Code code = blkA.desc.code();
    Encoder enc(code);
    std::vector<std::vector<E>> msg(3, std::vector<E>(dkv));
    std::vector<std::vector<E>> tw(3);
    for (int i = 0; i < 3; i++) {
      KvTranscript t("c0-query-shared");
      t.absorb_u64("i", (u64)i);
      tw[i].resize(nt);
      std::vector<E> g(dkv);
      for (auto &w : tw[i]) w = t.challenge_E("tokW");
      for (auto &w : g) w = t.challenge_E("gcW");
      KvBlindedPrefEvalProof pf;
      std::string err;
      check(kv_blinded_prove_pref_eval(pb, 0, false, tw[i], g, pf, err), "C0.5 honest prefEval proves");
      E out = E::zero();
      check(kv_blinded_verify_pref_eval(pubA, 0, false, tw[i], g, pf, out, err), "C0.5 honest prefEval verifies");
      std::vector<E> tail((size_t)blkA.desc.mask_budget);
      check(enc.decode(pf.block_proofs[0].masked_codeword.data(), msg[i].data(), tail.data()),
            "C0.5 masked codeword decodes");
    }
    check(pubA[0].used_queries == pubA[0].mask_budget, "C0.5 three openings use exactly the level-0 budget");
    // msg_i = mask_row + tw_i[0] K_0 + tw_i[1] K_1. Differences cancel the mask row:
    //   msg_0 - msg_1 = a K_0 + b K_1,  msg_0 - msg_2 = c K_0 + d K_1.  Solve the 2x2 system.
    const E a = tw[0][0] - tw[1][0], b = tw[0][1] - tw[1][1];
    const E c = tw[0][0] - tw[2][0], d = tw[0][1] - tw[2][1];
    const E inv_det = inv(a * d - b * c);
    bool recovered = true;
    std::vector<E> rec0(dkv), rec1(dkv);
    for (u32 col = 0; col < dkv; col++) {
      const E D1 = msg[0][col] - msg[1][col], D2 = msg[0][col] - msg[2][col];
      rec0[col] = (d * D1 - b * D2) * inv_det;
      rec1[col] = (a * D2 - c * D1) * inv_det;
      recovered = recovered && rec0[col] == E::from(from_i64(K0[0 * nt * dkv + 0 * dkv + col])) &&
                  rec1[col] == E::from(from_i64(K0[0 * nt * dkv + 1 * dkv + col]));
    }
    std::printf("    recovered K[layer 0][token 0][0..7]: ");
    for (u32 col = 0; col < 8; col++) std::printf("%lld ", c0_signed(rec0[col].c[0]));
    std::printf("\n    secret    K[layer 0][token 0][0..7]: ");
    for (u32 col = 0; col < 8; col++) std::printf("%d ", (int)K0[col]);
    std::printf("\n    all %u x 2 K values of layer 0 recovered exactly: %s\n", dkv, recovered ? "yes" : "no");
    c0_expect_fail_until_c1("C0.5 shared-mask-row-leak", !recovered,
                            "openings within a block's mask budget reveal no linear combination of real rows");
  }

  // --------------------------------------------------------------------------
  // C0.6  kv_out binding forgery: trace_eval_K shifted, mask_eval shifted back.
  // --------------------------------------------------------------------------
  {
    std::printf("C0.6 kv_out binding forgery (kv_verify_out_algebraic_binding)\n");
    u8 h_in[32];
    c0_seed(9, h_in);
    KvBlindedProverBlock nb = blkA;
    KvOutAlgebraicProof honest;
    std::string err;
    check(kv_prove_out_algebraic_binding(h_in, nb, L, dkv, nt, K0.data(), V0.data(), honest, err),
          "C0.6 honest kv_out proves");
    const E shift = E::from(F{424242ull});
    KvBlindedProverBlock ab = blkA;
    const KvOutAlgebraicProof pf = c0_adversarial_out_binding(h_in, ab, L, dkv, nt, K0.data(), V0.data(), shift);
    const E forged_K = honest.trace_eval_K + shift; // the evaluation of some other K trace
    KvBlindedBlockDesc d = blkA.desc;
    const bool accepted = kv_verify_out_algebraic_binding(h_in, d, pf, &forged_K, &honest.trace_eval_V, err);
    std::printf("    verifier %s a trace_eval_K that differs from the committed block's by a chosen shift\n",
                accepted ? "ACCEPTS" : ("rejects (" + err + ")").c_str());
    std::printf("    (note: cp_verify.cpp passes nullptr for both expected trace evaluations, so in the\n"
                "     production verifier trace_eval_K/V are not compared to the trace at all)\n");
    c0_expect_fail_until_c1("C0.6 kv_out-forgery", !accepted,
                            "verifier binds the new block only to the trace evaluation it commits");
  }

  check(c0_expected_failures == 6, "C0: all six expected failures observed");
  std::printf("C0: %d/6 EXPECTED_FAIL_UNTIL_C1 (bugs demonstrated; suite stays green until C1)\n",
              c0_expected_failures);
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

  // C0: forgery and leak tests (expected to fail until node C1 lands).
  c0_tests();

  std::printf("kv_blinded_test: OK (8-turn LSM L0->L3, %u merges, %zu B public ckpt = 0 B clear KV, %d/5 tamper rejections)\n",
              (unsigned)total_merges_verified, expected_ckpt_bytes, tamper_rejected);
  return 0;
}

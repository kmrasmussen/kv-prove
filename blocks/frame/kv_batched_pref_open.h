// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Cross-layer batched prefix-KV opening for KVPRV002 blocks (node X1, docs/design/x1-cuda-batching-port.md).
//
// Today (kv_blinded_commit.h) every prefix claim y = sum_t tokW[t] <gcW, row(layer, K|V, t)> is proved
// on its own: each (layer, K|V) call opens q fresh columns of EVERY active block. One turn makes about
// 3L such calls (K, V, K max-index per layer), so a block spends 3L*q of its column budget
// r_l = (2^l + 2) q per turn and runs dry in its first or second turn whenever L > 1.
//
// This file proves all C claims of a turn together and opens each block ONCE (q columns):
//   1. Absorb every claim (layer, is_v, tokW, gcW, y) and every block descriptor; draw gamma.
//   2. Sumcheck over the column index j (k = log2(D) rounds, D = dkv padded to a power of two):
//        sum_j sum_c gamma^c gcW_c[j] V_c[j] = sum_c gamma^c y_c,
//      where V_c[j] = sum_b sum_t tokW_c[sp_b + t] row_b(l_c, kv_c, t)[j]. It ends at a point rho.
//   3. The prover sends w_{c,b} = MLE(v_{c,b})(rho) for each claim and block. The verifier checks
//        sum_c gamma^c MLE(gcW_c)(rho) sum_b w_{c,b} == final sumcheck value,
//      then draws delta.
//   4. For each block b: row r of b gets coefficient kappa_r = sum_{c hits r} delta^c tokW_c[sp_b + t].
//      The prover sends the masked codeword u_b = mask + sum_r kappa_r codeword_r (n symbols) and
//      mask_eval_b = <eq(rho), mask_row_msg>. The verifier decodes u_b to (msg, tail) and checks
//        <eq(rho), msg> == mask_eval_b + sum_c delta^c w_{c,b},
//      then draws q columns and checks the Merkle opening and the fold at each column.
//      The block's used_queries grows by q, once per turn.
//
// Soundness (Schwartz-Zippel over E, |E| = p^3): gamma (C-1)/|E|, sumcheck 2k/|E|, delta (C-1)/|E|,
// plus the existing RS proximity / q-column error, which is unchanged per opening.
//
// KNOWN GAPS, inherited unchanged from kv_blinded_prove_pref_eval and owned elsewhere (see design doc):
//   * mask_eval_b is not bound to desc.mask_row_commit (review N1; owner Z0/C1). A prover can shift
//     mask_eval_b freely, so this file alone is NOT a sound evaluation argument until that is fixed.
//   * One static mask row per block masks every opening over the block's lifetime; two openings with
//     different combinations reveal their difference (hiding; owner Z0). Batching reduces this from
//     ~3L combinations per turn to 1, it does not remove it.
//   * The sumcheck round polynomials are sent in the clear (not masked); a ZK variant needs a masked
//     sumcheck (owner Z0 / X1 phase 2).
// This file is compiled only by its own test until the integration flag KV_BATCHED_PREF_OPEN lands.
#pragma once

#include "frame/kv_blinded_commit.h"

#include <string>
#include <vector>

namespace blk {

// One prefix claim of a turn: y = sum over active blocks b, tokens t of
// tokW[start_pos_b + t] * <gcW, row_b(layer, is_v, t)>.
struct KvPrefClaim {
  u32 layer = 0;
  bool is_v = false;
  std::vector<E> tokW; // indexed by absolute prefix position, size >= P
  std::vector<E> gcW;  // size dkv
  E claimed = E::zero();
};

struct KvBatchedBlockOpening {
  E mask_eval = E::zero();
  std::vector<E> masked_codeword; // n symbols
  KvColOpening opening;
};

struct KvBatchedPrefProof {
  std::vector<std::array<E, 3>> rounds;     // k round polynomials as values at 0, 1, 2
  std::vector<std::vector<E>> w;            // [C][B] = MLE(v_{c,b})(rho)
  std::vector<KvBatchedBlockOpening> blocks; // [B]
};

namespace kvbatch_detail {

inline u32 log2_pad(u32 dkv, u32 &D) {
  u32 k = 0;
  D = 1;
  while (D < dkv) {
    D <<= 1;
    k++;
  }
  return k;
}

// eq(rho, j) for j < D, variable i = bit i of j (low bit folded first).
inline std::vector<E> eq_table(const std::vector<E> &rho, u32 D) {
  std::vector<E> g(D, E::one());
  for (u32 j = 0; j < D; j++) {
    E acc = E::one();
    for (size_t i = 0; i < rho.size(); i++) acc = acc * (((j >> i) & 1u) ? rho[i] : E::one() - rho[i]);
    g[j] = acc;
  }
  return g;
}

inline E dot_prefix(const std::vector<E> &a, const std::vector<E> &b, size_t n) {
  E s = E::zero();
  for (size_t i = 0; i < n; i++) s += a[i] * b[i];
  return s;
}

// Value at r of the degree-<=2 polynomial with values s0, s1, s2 at 0, 1, 2 (Lagrange).
inline E interp2(const std::array<E, 3> &s, const E &r) {
  const E one = E::one();
  const E two = one + one;
  const E inv2 = inv(two);
  const E l0 = (r - one) * (r - two) * inv2;
  const E l1 = -(r * (r - two));
  const E l2 = r * (r - one) * inv2;
  return s[0] * l0 + s[1] * l1 + s[2] * l2;
}

// Common shape checks for prover and verifier. Fills dkv and num_layers.
inline bool check_shapes(const std::vector<const KvBlindedBlockDesc *> &descs,
                         const std::vector<KvPrefClaim> &claims, u32 &dkv, u32 &num_layers,
                         std::string &err) {
  dkv = 0;
  num_layers = 0;
  for (const KvBlindedBlockDesc *d : descs) {
    if (d->num_tokens == 0 || d->num_real_rows % (2u * d->num_tokens) != 0) {
      err = "kv-batch-block-shape";
      return false;
    }
    const u32 nl = d->num_real_rows / (2u * d->num_tokens);
    if (dkv == 0) {
      dkv = d->message_width;
      num_layers = nl;
    } else if (d->message_width != dkv || nl != num_layers) {
      err = "kv-batch-block-mismatch";
      return false;
    }
    if (d->queries_per_turn == 0) {
      err = "kv-batch-zero-q";
      return false;
    }
  }
  for (const KvPrefClaim &c : claims) {
    if (descs.empty()) continue;
    if (c.layer >= num_layers || c.gcW.size() != dkv) {
      err = "kv-batch-claim-shape";
      return false;
    }
    for (const KvBlindedBlockDesc *d : descs) {
      if ((size_t)d->start_pos + (size_t)d->num_tokens > c.tokW.size()) {
        err = "kv-batch-claim-tokw";
        return false;
      }
    }
  }
  return true;
}

inline void absorb_statement(KvTranscript &tr, const std::vector<const KvBlindedBlockDesc *> &descs,
                             const std::vector<KvPrefClaim> &claims) {
  tr.absorb_u64("num_claims", (u64)claims.size());
  tr.absorb_u64("num_blocks", (u64)descs.size());
  for (const KvBlindedBlockDesc *d : descs) {
    tr.absorb_digest("blk.root", d->merkle_root);
    tr.absorb_digest("blk.mask_c", d->mask_row_commit);
    tr.absorb_u64("blk.level", d->level);
    tr.absorb_u64("blk.start_pos", d->start_pos);
    tr.absorb_u64("blk.num_tokens", d->num_tokens);
    tr.absorb_u64("blk.used", d->used_queries);
  }
  for (const KvPrefClaim &c : claims) {
    tr.absorb_u64("c.layer", c.layer);
    tr.absorb_u64("c.is_v", c.is_v ? 1u : 0u);
    tr.absorb_E_vec("c.tokW", c.tokW);
    tr.absorb_E_vec("c.gcW", c.gcW);
    tr.absorb_E("c.y", c.claimed);
  }
}

// kappa_r for every real row r of a block: sum over claims hitting r of delta^c tokW_c[sp + t].
inline std::vector<E> row_coeffs(const KvBlindedBlockDesc &d, u32 num_layers,
                                 const std::vector<KvPrefClaim> &claims, const std::vector<E> &dpow) {
  std::vector<E> kappa(d.num_real_rows, E::zero());
  for (size_t c = 0; c < claims.size(); c++) {
    for (u32 t = 0; t < d.num_tokens; t++) {
      const size_t r = kv_block_row_index(claims[c].layer, t, num_layers, claims[c].is_v);
      kappa[r] += dpow[c] * claims[c].tokW[(size_t)d.start_pos + t];
    }
  }
  return kappa;
}

inline std::vector<E> powers(const E &x, size_t n) {
  std::vector<E> p(n, E::one());
  for (size_t i = 1; i < n; i++) p[i] = p[i - 1] * x;
  return p;
}

} // namespace kvbatch_detail

static constexpr const char *KV_BATCH_DOMAIN = "kv-prove-pref-batch-v1";

// Prover. On success every block's used_queries grows by exactly q (once), and the claims'
// `claimed` fields must equal the true values (the prover fills nothing; the caller states them).
inline bool kv_batched_prove_pref_evals(std::vector<KvBlindedProverBlock> &blocks,
                                        const std::vector<KvPrefClaim> &claims,
                                        KvBatchedPrefProof &out, std::string &err) {
  using namespace kvbatch_detail;
  out = KvBatchedPrefProof{};
  std::vector<const KvBlindedBlockDesc *> descs;
  for (const KvBlindedProverBlock &pb : blocks) descs.push_back(&pb.desc);
  u32 dkv = 0, num_layers = 0;
  if (!check_shapes(descs, claims, dkv, num_layers, err)) return false;
  const size_t C = claims.size(), B = blocks.size();
  for (const KvBlindedProverBlock &pb : blocks) {
    if (pb.desc.used_queries + (u64)pb.desc.queries_per_turn > pb.desc.mask_budget) {
      err = "kv-batch-mask-budget-exhausted";
      return false;
    }
  }

  KvTranscript tr(KV_BATCH_DOMAIN);
  absorb_statement(tr, descs, claims);
  if (B == 0 || C == 0) return true; // nothing to open; the verifier checks claims are zero
  const E gamma = tr.challenge_E("gamma");
  const std::vector<E> gpow = powers(gamma, C);

  u32 D = 1;
  const u32 k = log2_pad(dkv, D);
  // Per-claim, per-block row combinations v_{c,b}[j] (padded to D).
  std::vector<std::vector<std::vector<E>>> v(C, std::vector<std::vector<E>>(B, std::vector<E>(D, E::zero())));
  for (size_t c = 0; c < C; c++) {
    for (size_t b = 0; b < B; b++) {
      const KvBlindedProverBlock &pb = blocks[b];
      for (u32 t = 0; t < pb.desc.num_tokens; t++) {
        const size_t r = kv_block_row_index(claims[c].layer, t, num_layers, claims[c].is_v);
        const E wt = claims[c].tokW[(size_t)pb.desc.start_pos + t];
        for (u32 j = 0; j < dkv; j++) v[c][b][j] += wt * pb.real_rows[r][j];
      }
    }
  }
  // Sumcheck tables: A_c = gamma^c gcW_c, V_c = sum_b v_{c,b}.
  std::vector<std::vector<E>> A(C, std::vector<E>(D, E::zero())), V(C, std::vector<E>(D, E::zero()));
  for (size_t c = 0; c < C; c++) {
    for (u32 j = 0; j < dkv; j++) A[c][j] = gpow[c] * claims[c].gcW[j];
    for (size_t b = 0; b < B; b++)
      for (u32 j = 0; j < D; j++) V[c][j] += v[c][b][j];
  }
  std::vector<E> rho;
  u32 half = D;
  for (u32 i = 0; i < k; i++) {
    half >>= 1;
    std::array<E, 3> s = {E::zero(), E::zero(), E::zero()};
    for (size_t c = 0; c < C; c++) {
      for (u32 m = 0; m < half; m++) {
        const E a0 = A[c][2 * m], a1 = A[c][2 * m + 1];
        const E b0 = V[c][2 * m], b1 = V[c][2 * m + 1];
        s[0] += a0 * b0;
        s[1] += a1 * b1;
        s[2] += (a1 + a1 - a0) * (b1 + b1 - b0);
      }
    }
    tr.absorb_E("sc.s0", s[0]);
    tr.absorb_E("sc.s1", s[1]);
    tr.absorb_E("sc.s2", s[2]);
    out.rounds.push_back(s);
    const E r = tr.challenge_E("sc.r");
    rho.push_back(r);
    for (size_t c = 0; c < C; c++) {
      for (u32 m = 0; m < half; m++) {
        A[c][m] = A[c][2 * m] + r * (A[c][2 * m + 1] - A[c][2 * m]);
        V[c][m] = V[c][2 * m] + r * (V[c][2 * m + 1] - V[c][2 * m]);
      }
    }
  }
  const std::vector<E> g = eq_table(rho, D);
  out.w.assign(C, std::vector<E>(B, E::zero()));
  for (size_t c = 0; c < C; c++)
    for (size_t b = 0; b < B; b++) {
      out.w[c][b] = dot_prefix(g, v[c][b], D);
      tr.absorb_E("w", out.w[c][b]);
    }
  const E delta = tr.challenge_E("delta");
  const std::vector<E> dpow = powers(delta, C);

  for (size_t b = 0; b < B; b++) {
    KvBlindedProverBlock &pb = blocks[b];
    const std::vector<E> kappa = row_coeffs(pb.desc, num_layers, claims, dpow);
    const size_t n = (size_t)pb.desc.codeword_width();
    KvBatchedBlockOpening bo;
    bo.mask_eval = E::zero();
    for (u32 j = 0; j < dkv; j++) bo.mask_eval += g[j] * pb.mask_row_msg[j];
    bo.masked_codeword.assign(n, E::zero());
    for (size_t x = 0; x < n; x++) {
      E val = E::from(pb.cols[x][0]);
      for (size_t r = 0; r < kappa.size(); r++)
        if (!is_zero(kappa[r])) val += kappa[r] * pb.cols[x][1 + r];
      bo.masked_codeword[x] = val;
    }
    tr.absorb_E("blk.me", bo.mask_eval);
    tr.absorb_E_vec("blk.cw", bo.masked_codeword);
    const std::vector<u64> q_cols = tr.challenge_cols("blk.q", (u64)n, pb.desc.queries_per_turn);
    bo.opening = pb.open_cols(q_cols);
    pb.desc.used_queries += (u64)pb.desc.queries_per_turn;
    out.blocks.push_back(std::move(bo));
  }
  return true;
}

// Verifier. On success every public block's used_queries grows by exactly q, once.
// On failure the blocks are left unchanged.
inline bool kv_batched_verify_pref_evals(std::vector<KvBlindedBlockDesc> &public_blocks,
                                         const std::vector<KvPrefClaim> &claims,
                                         const KvBatchedPrefProof &proof, std::string &err) {
  using namespace kvbatch_detail;
  std::vector<const KvBlindedBlockDesc *> descs;
  for (const KvBlindedBlockDesc &d : public_blocks) descs.push_back(&d);
  u32 dkv = 0, num_layers = 0;
  if (!check_shapes(descs, claims, dkv, num_layers, err)) return false;
  const size_t C = claims.size(), B = public_blocks.size();
  for (const KvBlindedBlockDesc &d : public_blocks) {
    if (d.used_queries + (u64)d.queries_per_turn > d.mask_budget) {
      err = "kv-batch-mask-budget-exceeded";
      return false;
    }
  }

  KvTranscript tr(KV_BATCH_DOMAIN);
  absorb_statement(tr, descs, claims);
  if (B == 0 || C == 0) {
    // No prefix: every claim must be zero, and the proof must be empty.
    for (const KvPrefClaim &c : claims)
      if (!is_zero(c.claimed)) {
        err = "kv-batch-nonzero-claim-without-prefix";
        return false;
      }
    if (!proof.rounds.empty() || !proof.w.empty() || !proof.blocks.empty()) {
      err = "kv-batch-nonempty-proof";
      return false;
    }
    return true;
  }
  const E gamma = tr.challenge_E("gamma");
  const std::vector<E> gpow = powers(gamma, C);

  u32 D = 1;
  const u32 k = log2_pad(dkv, D);
  if (proof.rounds.size() != k || proof.w.size() != C || proof.blocks.size() != B) {
    err = "kv-batch-proof-shape";
    return false;
  }
  E claim = E::zero();
  for (size_t c = 0; c < C; c++) claim += gpow[c] * claims[c].claimed;
  std::vector<E> rho;
  for (u32 i = 0; i < k; i++) {
    const std::array<E, 3> &s = proof.rounds[i];
    if (s[0] + s[1] != claim) {
      err = "kv-batch-sumcheck-round";
      return false;
    }
    tr.absorb_E("sc.s0", s[0]);
    tr.absorb_E("sc.s1", s[1]);
    tr.absorb_E("sc.s2", s[2]);
    const E r = tr.challenge_E("sc.r");
    rho.push_back(r);
    claim = interp2(s, r);
  }
  const std::vector<E> g = eq_table(rho, D);
  E expect = E::zero();
  for (size_t c = 0; c < C; c++) {
    if (proof.w[c].size() != B) {
      err = "kv-batch-proof-shape";
      return false;
    }
    std::vector<E> gc(D, E::zero());
    for (u32 j = 0; j < dkv; j++) gc[j] = claims[c].gcW[j];
    const E gc_at_rho = dot_prefix(g, gc, D);
    E wsum = E::zero();
    for (size_t b = 0; b < B; b++) {
      wsum += proof.w[c][b];
      tr.absorb_E("w", proof.w[c][b]);
    }
    expect += gpow[c] * gc_at_rho * wsum;
  }
  if (expect != claim) {
    err = "kv-batch-sumcheck-final";
    return false;
  }
  const E delta = tr.challenge_E("delta");
  const std::vector<E> dpow = powers(delta, C);

  for (size_t b = 0; b < B; b++) {
    const KvBlindedBlockDesc &d = public_blocks[b];
    const KvBatchedBlockOpening &bo = proof.blocks[b];
    const Code code = d.code();
    if (!code_ok(code)) {
      err = "kv-batch-invalid-code";
      return false;
    }
    const size_t n = (size_t)code.n();
    if (bo.masked_codeword.size() != n) {
      err = "kv-batch-codeword-size";
      return false;
    }
    // 1. The masked codeword is an RS codeword whose message satisfies the delta-folded claim.
    Encoder enc(code);
    std::vector<E> msg(dkv), tail((size_t)d.mask_budget);
    if (!enc.decode(bo.masked_codeword.data(), msg.data(), tail.data())) {
      err = "kv-batch-not-rs-codeword";
      return false;
    }
    E lhs = E::zero();
    for (u32 j = 0; j < dkv; j++) lhs += g[j] * msg[j];
    E rhs = bo.mask_eval;
    for (size_t c = 0; c < C; c++) rhs += dpow[c] * proof.w[c][b];
    if (lhs != rhs) {
      err = "kv-batch-fold-eval-mismatch";
      return false;
    }
    // 2. Columns and Merkle opening.
    tr.absorb_E("blk.me", bo.mask_eval);
    tr.absorb_E_vec("blk.cw", bo.masked_codeword);
    const std::vector<u64> q_cols = tr.challenge_cols("blk.q", (u64)n, d.queries_per_turn);
    if (!kv_verify_col_opening(d, q_cols, bo.opening)) {
      err = "kv-batch-merkle-opening-failed";
      return false;
    }
    // 3. The codeword agrees with the committed columns under the same row coefficients.
    const std::vector<E> kappa = row_coeffs(d, num_layers, claims, dpow);
    for (size_t i = 0; i < q_cols.size(); i++) {
      const std::vector<F> &col = bo.opening.col_syms[i];
      E folded = E::from(col[0]);
      for (size_t r = 0; r < kappa.size(); r++) folded += kappa[r] * col[1 + r];
      if (bo.masked_codeword[(size_t)q_cols[i]] != folded) {
        err = "kv-batch-codeword-fold-mismatch";
        return false;
      }
    }
  }
  for (KvBlindedBlockDesc &d : public_blocks) d.used_queries += (u64)d.queries_per_turn;
  return true;
}

} // namespace blk

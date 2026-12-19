// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Tests for the cross-layer batched prefix-KV opening (frame/kv_batched_pref_open.h, node X1):
// honest acceptance, agreement with the per-claim prover's values, the column-budget saving, and
// rejection of tampered claims, sumcheck rounds, per-block values, codewords and columns.
// CPU only. Build and run from blocks/:
//   g++ -std=c++17 -O2 -Wall -Wextra -pthread -DDIGEST_WORDS=8 -DBLK_FIELD=2 -DBLK_HASH=1 -I . frame/tests/kv_batched_pref_open_test.cpp -o /tmp/kv_batched_pref_open_test && /tmp/kv_batched_pref_open_test
#include "frame/kv_batched_pref_open.h"

#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>

using namespace blk;

static int failures = 0;
static void check(bool cond, const char *msg) {
  if (!cond) {
    std::fprintf(stderr, "FAIL: %s\n", msg);
    failures++;
  } else {
    std::printf("ok: %s\n", msg);
  }
}

static E rand_E(KvPrng &g) {
  return E::from(g.uniform_F(), g.uniform_F(), g.uniform_F());
}

// A block of `nt` tokens at start_pos `sp`, level `lvl`, with random 12-bit K, V.
static KvBlindedProverBlock make_block(u32 L, u32 dkv, u32 nt, u32 sp, u32 lvl, u32 q, u8 seed_byte) {
  u8 seed[32] = {0};
  seed[0] = seed_byte;
  KvPrng g(seed);
  std::vector<std::vector<F>> rows((size_t)2 * L * nt, std::vector<F>(dkv));
  for (auto &row : rows)
    for (auto &x : row) x = from_i64((i64)((i64)(g.uniform_F().v % 4095) - 2047));
  return kv_blinded_commit_rows(std::move(rows), lvl, 0, sp, nt, dkv, q, seed);
}

static E truth(const std::vector<KvBlindedProverBlock> &blocks, u32 L, const KvPrefClaim &c) {
  E s = E::zero();
  for (const auto &pb : blocks)
    for (u32 t = 0; t < pb.desc.num_tokens; t++) {
      const size_t r = kv_block_row_index(c.layer, t, L, c.is_v);
      E dot = E::zero();
      for (u32 j = 0; j < pb.desc.message_width; j++) dot += c.gcW[j] * pb.real_rows[r][j];
      s += c.tokW[(size_t)pb.desc.start_pos + t] * dot;
    }
  return s;
}

static std::vector<KvBlindedBlockDesc> descs_of(const std::vector<KvBlindedProverBlock> &bs) {
  std::vector<KvBlindedBlockDesc> d;
  for (const auto &b : bs) d.push_back(b.desc);
  return d;
}

int main() {
  const u32 L = 3, dkv = 12, q = 4; // dkv not a power of two: exercises padding to D = 16
  // Two active blocks: level 1 (4 tokens at 0..3) and level 0 (2 tokens at 4..5). P = 6.
  std::vector<KvBlindedProverBlock> blocks;
  blocks.push_back(make_block(L, dkv, 4, 0, 1, q, 7));
  blocks.push_back(make_block(L, dkv, 2, 4, 0, q, 9));
  const u32 P = 6;

  u8 cseed[32] = {42};
  KvPrng g(cseed);
  // 3 claims per layer, as in the attention check: K, V and K again at another point.
  std::vector<KvPrefClaim> claims;
  for (u32 l = 0; l < L; l++)
    for (int kind = 0; kind < 3; kind++) {
      KvPrefClaim c;
      c.layer = l;
      c.is_v = (kind == 1);
      c.tokW.resize(P);
      for (auto &x : c.tokW) x = rand_E(g);
      c.gcW.resize(dkv);
      for (auto &x : c.gcW) x = rand_E(g);
      claims.push_back(c);
    }
  for (auto &c : claims) c.claimed = truth(blocks, L, c);

  // Agreement with the existing per-claim prover on one claim (it spends q of each block's budget).
  {
    std::vector<KvBlindedProverBlock> copy = blocks;
    KvBlindedPrefEvalProof pp;
    std::string err;
    const bool ok = kv_blinded_prove_pref_eval(copy, claims[0].layer, claims[0].is_v, claims[0].tokW,
                                               claims[0].gcW, pp, err);
    check(ok && pp.claimed_eval == claims[0].claimed, "per-claim prover agrees with the claimed value");
  }

  // Per-claim path: budget runs out. Level-0 budget is 3q, 9 claims need 9q.
  {
    std::vector<KvBlindedProverBlock> copy = blocks;
    size_t done = 0;
    for (const auto &c : claims) {
      KvBlindedPrefEvalProof pp;
      std::string err;
      if (!kv_blinded_prove_pref_eval(copy, c.layer, c.is_v, c.tokW, c.gcW, pp, err)) break;
      done++;
    }
    check(done < claims.size(), "per-claim openings exhaust the level-0 budget within one turn (L=3)");
    std::printf("   per-claim openings before exhaustion: %zu of %zu\n", done, claims.size());
  }

  // Batched: honest proof verifies; budget grows by q once per block.
  KvBatchedPrefProof proof;
  std::string err;
  std::vector<KvBlindedProverBlock> pblocks = blocks;
  check(kv_batched_prove_pref_evals(pblocks, claims, proof, err), "batched prover succeeds");
  {
    std::vector<KvBlindedBlockDesc> pub = descs_of(blocks);
    const bool ok = kv_batched_verify_pref_evals(pub, claims, proof, err);
    check(ok, ("honest batched proof verifies " + err).c_str());
    check(pub[0].used_queries == q && pub[1].used_queries == q, "verifier spends q per block, once");
    check(pblocks[0].desc.used_queries == q && pblocks[1].desc.used_queries == q, "prover spends q per block, once");
  }
  // A whole level-0 lifetime (3 turns of q) fits now: two more batched turns succeed, a fourth fails.
  {
    std::vector<KvBlindedProverBlock> pb2 = pblocks;
    KvBatchedPrefProof p2;
    std::string e2;
    const bool t2 = kv_batched_prove_pref_evals(pb2, claims, p2, e2);
    const bool t3 = kv_batched_prove_pref_evals(pb2, claims, p2, e2);
    const bool t4 = kv_batched_prove_pref_evals(pb2, claims, p2, e2);
    check(t2 && t3 && !t4, "level-0 block serves exactly 3 batched turns (r_0 = 3q)");
  }

  auto rejects = [&](const char *what, auto mutate_claims, auto mutate_proof) {
    std::vector<KvPrefClaim> cl = claims;
    KvBatchedPrefProof pr = proof;
    mutate_claims(cl);
    mutate_proof(pr);
    std::vector<KvBlindedBlockDesc> pub = descs_of(blocks);
    std::string e;
    const bool ok = kv_batched_verify_pref_evals(pub, cl, pr, e);
    check(!ok, (std::string("rejects ") + what + " (" + e + ")").c_str());
    check(pub[0].used_queries == 0, (std::string("no budget spent on rejected ") + what).c_str());
  };
  auto none_c = [](std::vector<KvPrefClaim> &) {};
  auto none_p = [](KvBatchedPrefProof &) {};
  rejects("wrong claimed value", [](std::vector<KvPrefClaim> &c) { c[4].claimed += E::one(); }, none_p);
  rejects("swapped K/V tag", [](std::vector<KvPrefClaim> &c) { c[0].is_v = !c[0].is_v; }, none_p);
  rejects("tampered round polynomial", none_c, [](KvBatchedPrefProof &p) { p.rounds[1][2] += E::one(); });
  rejects("tampered round sum", none_c, [](KvBatchedPrefProof &p) {
    p.rounds[0][0] += E::one();
    p.rounds[0][1] -= E::one();
  });
  rejects("tampered per-block value w", none_c, [](KvBatchedPrefProof &p) { p.w[2][1] += E::one(); });
  rejects("shifted w between blocks", none_c, [](KvBatchedPrefProof &p) {
    p.w[2][0] += E::one();
    p.w[2][1] -= E::one();
  });
  rejects("tampered codeword symbol", none_c, [](KvBatchedPrefProof &p) { p.blocks[0].masked_codeword[3] += E::one(); });
  rejects("tampered column symbol", none_c, [](KvBatchedPrefProof &p) { p.blocks[1].opening.col_syms[0][2] += F::one(); });
  rejects("missing round", none_c, [](KvBatchedPrefProof &p) { p.rounds.pop_back(); });

  // No prefix: zero claims accepted with an empty proof, a non-zero claim rejected.
  {
    std::vector<KvBlindedProverBlock> none;
    std::vector<KvPrefClaim> cl = claims;
    for (auto &c : cl) c.claimed = E::zero();
    KvBatchedPrefProof p0;
    std::string e;
    check(kv_batched_prove_pref_evals(none, cl, p0, e), "prover with no prefix blocks");
    std::vector<KvBlindedBlockDesc> pub;
    check(kv_batched_verify_pref_evals(pub, cl, p0, e), "zero claims without prefix verify");
    cl[0].claimed = E::one();
    check(!kv_batched_verify_pref_evals(pub, cl, p0, e), "non-zero claim without prefix rejected");
  }

  // Proof size: masked codewords sent once per block instead of once per claim per block.
  {
    size_t n_total = 0;
    for (const auto &b : blocks) n_total += (size_t)b.desc.codeword_width();
    std::printf("   codeword symbols sent: per-claim %zu, batched %zu (C = %zu claims)\n",
                n_total * claims.size(), n_total, claims.size());
  }

  if (failures) {
    std::fprintf(stderr, "%d FAILURES\n", failures);
    return 1;
  }
  std::printf("ALL PASS\n");
  return 0;
}

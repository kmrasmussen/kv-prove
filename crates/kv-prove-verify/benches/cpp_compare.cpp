// Copyright 2026 KV-Prove Contributors
// SPDX-License-Identifier: Apache-2.0
//
// C++ reference harness for:
//   1. `--dump-vectors`: emits bit-for-bit C++ `blocks/` golden vectors for Rust differential tests
//      (`gl64_point`, `symbol_at<F>`, `symbol_at<E>`, `fold_low`, `pair_products`,
//      `fold_mask_table`, `fold_mask_weights`, `FoldProverRounds` / `FoldVerifierRounds`,
//      `Blake2bF::F` / `Blake2bF::F_x2`).
//   2. `--bench`: runs head-to-head 1-thread and 16-thread benchmarks against Rust
//      `crates/kv-prove-verify/examples/bench_verify.rs` on identical workloads.
//
// Build (from crates/kv-prove-verify):
//   g++ -O3 -march=native -std=c++20 -pthread -DBLK_FIELD=2 -I../../blocks benches/cpp_compare.cpp -o /tmp/cpp_compare

#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

#include "chain/chain.h"
#include "chain/rounds.h"
#include "code/code.h"
#include "field/field.h"
#include "frame/check_key.h"
#include "frame/heads.h"
#include "frame/kv_lsm_reblind.h"
#include "frame/parameters.h"
#include "frame/req_frame.h"
#include "hash/blake2b_f.h"
#include "iop/fold_algebra.h"
#include "iop/fold_rounds.h"
#include "iop/foldeq.h"
#include "tree/opening.h"

using namespace blk;

static inline uint64_t splitmix64(uint64_t &state) {
  uint64_t z = (state += 0x9e3779b97f4a7c15ULL);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
  return z ^ (z >> 31);
}

static inline F det_fp(uint64_t &rng) {
  return F{splitmix64(rng) % GL64::P};
}

static inline E det_ext3(uint64_t &rng) {
  F f0 = det_fp(rng);
  F f1 = det_fp(rng);
  F f2 = det_fp(rng);
  return E::from(f0, f1, f2);
}

static void print_ext3(const char *label, const E &e) {
  std::printf("%s = (%llu, %llu, %llu)\n", label,
              (unsigned long long)e.c[0].v,
              (unsigned long long)e.c[1].v,
              (unsigned long long)e.c[2].v);
}

static void dump_vectors() {
  std::printf("=== C++ blocks/ Differential Vectors ===\n");
  // 1. gl64_point
  const unsigned log_n = 16;
  const uint64_t positions[] = {0, 1, 7, 42, 12345, 65535};
  for (uint64_t p : positions) {
    std::printf("gl64_point(%u, %llu) = %llu\n", log_n, (unsigned long long)p,
                (unsigned long long)gl64_point(log_n, p));
  }
  // Multi-coset (> 2^32) point
  std::printf("gl64_point(36, 0x100000007) = %llu\n",
              (unsigned long long)gl64_point(36, 0x100000007ULL));

  // 2. symbol_at<F> and symbol_at<E>
  Code code{14, 64, 16};
  uint64_t rng = 0x123456789ABCDEF0ULL;
  std::vector<F> msg_f(code.ell), tail_f(code.r);
  for (auto &x : msg_f) x = det_fp(rng);
  for (auto &x : tail_f) x = det_fp(rng);
  for (uint64_t p : {0ULL, 1ULL, 137ULL, 16383ULL}) {
    F sym = symbol_at<F>(code, p, msg_f.data(), tail_f.data());
    std::printf("symbol_at_fp(p=%llu) = %llu\n", (unsigned long long)p, (unsigned long long)sym.v);
  }

  std::vector<E> msg_e(code.ell), tail_e(code.r);
  for (auto &x : msg_e) x = det_ext3(rng);
  for (auto &x : tail_e) x = det_ext3(rng);
  for (uint64_t p : {0ULL, 1ULL, 137ULL, 16383ULL}) {
    E sym = symbol_at<E>(code, p, msg_e.data(), tail_e.data());
    char buf[64];
    std::snprintf(buf, sizeof(buf), "symbol_at_ext3(p=%llu)", (unsigned long long)p);
    print_ext3(buf, sym);
  }

  // 3. FOLD algebra & FoldProverRounds / FoldVerifierRounds
  const unsigned k = 4, h = 2;
  const size_t len_main = 8, len_zk = 8;
  std::vector<E> c_main((1u << k) * len_main), m_main((1u << k) * len_main);
  std::vector<E> d_mask((1u << h) * len_zk), mu_mask((1u << h) * len_zk);
  for (auto &x : c_main) x = det_ext3(rng);
  for (auto &x : m_main) x = det_ext3(rng);
  for (auto &x : d_mask) x = det_ext3(rng);
  for (auto &x : mu_mask) x = det_ext3(rng);
  std::vector<E> w(2 * k + 1);
  for (auto &x : w) x = det_ext3(rng);
  E eps = det_ext3(rng);
  std::vector<E> g(k);
  for (auto &x : g) x = det_ext3(rng);

  E target = inner(c_main, m_main) + inner(d_mask, mu_mask);
  FoldProverRounds<E> prover(k, h, len_zk, w, d_mask, mu_mask);
  E mask_sum = prover.mask_sum();
  prover.start(eps);
  FoldVerifierRounds<E> verifier(mask_sum, eps, target);

  print_ext3("fold_target", target);
  print_ext3("fold_mask_sum", mask_sum);

  std::vector<E> cur_c = c_main, cur_m = m_main;
  for (unsigned j = 0; j < k; j++) {
    std::vector<E> main_part = pair_products(cur_c, cur_m);
    std::vector<E> q = prover.round(main_part);
    char b0[64], b2[64];
    std::snprintf(b0, sizeof(b0), "fold_round_%u_c0", j);
    std::snprintf(b2, sizeof(b2), "fold_round_%u_c2", j);
    print_ext3(b0, q[0]);
    print_ext3(b2, q[2]);
    verifier.round(q[0], q[2], g[j]);
    prover.bind(g[j]);
    fold_low_once(cur_c, g[j]);
    fold_low_once(cur_m, g[j]);
  }
  FoldMaskEnd<E> end = prover.end(true);
  std::vector<E> u = fold_mask_weights<E>(k, h, len_zk, g);
  E final_rhs = inner(cur_c, cur_m) * eps + inner(end.d, end.mu) + inner(u, end.fresh);
  print_ext3("fold_verifier_claim", verifier.claim());
  print_ext3("fold_final_rhs", final_rhs);
  if (!(verifier.claim() == final_rhs)) {
    std::fprintf(stderr, "FATAL: C++ fold self-check mismatch!\n");
    std::exit(1);
  }

  // 4. Phase 2B: ChainT + PoW + draw_words + draw_trits + exact q_V hash-call count
  {
    auto print_digest = [](const char *lbl, const Digest &d) {
      u8 b[32];
      digest_to_bytes(d, b);
      std::printf("%s = ", lbl);
      for (int i = 0; i < 32; i++) std::printf("%02x", b[i]);
      std::printf("\n");
    };
#if BLK_COUNT_HASH_CALLS
    reset_hash_calls();
#endif
    FirstQuery q;
    q.label = LABEL_FIRST_CHAIN;
    for (int i = 0; i < 8; i++) q.parameters.w[i] = 0x11111111u * (u32)(i + 1);
    q.statement = {'k', 'v', '-', 'p', 'r', 'o', 'v', 'e', '-', '2', 'b'};
    q.record = {1, 2, 3, 4};
    q.salted = true;
    q.salt_in_proof = true;
    for (int i = 0; i < 8; i++) q.salt.w[i] = 0x22222222u * (u32)(i + 1);
    Chain c(q);
    print_digest("chain_rho0", c.value());
#if BLK_COUNT_HASH_CALLS
    std::printf("chain_qV_after_init = %llu\n", (unsigned long long)hash_calls_counted());
#endif

    // Round 1 (no PoW)
    ChainAbsorb m1 = c.message();
    m1.push_u64(0x1122334455667788ULL);
    m1.push(E::from(F{7}, F{8}, F{9}));
    c.close(m1, ChainKind::ALGEBRAIC);
    print_digest("chain_rho1", c.value());
    u64 w1[12];
    c.draw_words(w1, 12);
    std::printf("chain_w1_0 = %llu, chain_w1_11 = %llu\n", (unsigned long long)w1[0], (unsigned long long)w1[11]);
    F f1 = c.draw_F();
    E e1 = c.draw_E();
    E e1_nz = c.draw_E_nonzero();
    u64 p1 = c.draw_position(16);
    std::printf("chain_f1 = %llu, chain_p1 = %llu\n", (unsigned long long)f1.v, (unsigned long long)p1);
    print_ext3("chain_e1", e1);
    print_ext3("chain_e1_nz", e1_nz);
#if BLK_COUNT_HASH_CALLS
    std::printf("chain_qV_after_r1 = %llu\n", (unsigned long long)hash_calls_counted());
#endif

    // Round 2 (with 8-bit PoW)
    ChainAbsorb m2 = c.message();
    m2.push_u64(0xCAFEBABEDEADBEEFULL);
    ChainPrefix p2 = Chain::prefix(m2, ChainKind::BITS, 8);
    u64 nonce = search_nonce(p2, 8);
#if BLK_COUNT_HASH_CALLS
    reset_hash_calls();
#endif
    bool step_ok = c.step(p2, nonce, 8);
    if (!step_ok) std::exit(2);
    print_digest("chain_rho2", c.value());
    std::printf("chain_r2_nonce = %llu\n", (unsigned long long)nonce);
    // Draw 40 trits (2 words)
    u64 tw[2];
    c.draw_words(tw, 2);
    std::printf("chain_r2_trits_first16 =");
    for (int i = 0; i < 16; i++) {
      u64 w = tw[0] >> (2 * i);
      int tr = (int)(w & 1) - (int)(w & (w << 1) & 2);
      std::printf(" %d", tr);
    }
    std::printf("\n");
#if BLK_COUNT_HASH_CALLS
    std::printf("chain_qV_r2_verify = %llu\n", (unsigned long long)hash_calls_counted());
#endif

    // 5. Phase 2B: OracleTree + read_opening / check_opening + exact q_V
    OracleTreeShape os;
    os.log_n = 8;
    os.log_n_zk = 6;
    os.main_symbols = {6};
    os.mask_symbols = {2};
    os.tree_number = 3;
    os.salt_bytes = 40;
    os.stored = false;
    os.run = c.value();
    os.parameters = q.parameters;
    std::vector<Digest> leaves(1u << os.log_n);
    std::vector<std::vector<F>> cols(1u << os.log_n, std::vector<F>(os.width()));
    std::vector<std::vector<u8>> salts(1u << os.log_n, std::vector<u8>(os.salt_bytes));
    uint64_t orng = 0x5555AAAA12345678ULL;
    LeafHash lh(os);
    for (size_t x = 0; x < leaves.size(); x++) {
      for (size_t j = 0; j < os.width(); j++) cols[x][j] = det_fp(orng);
      for (size_t j = 0; j < os.salt_bytes; j++) salts[x][j] = (u8)((x * 31 + j * 17) & 0xFF);
      leaves[x] = lh(x, cols[x].data(), os.width(), salts[x].data());
    }
    Tree tree(os.tree(), leaves);
    print_digest("opening_root", tree.root());
    PositionList plist = PositionList::from_draws({3, 17, 17, 42, 128, 255}, os.log_n);
    Opening op;
    op.main_width = os.main_width();
    op.mask_width = os.mask_width();
    for (size_t i = 0; i < plist.size(); i++) {
      u64 x = plist[i];
      op.columns.insert(op.columns.end(), cols[x].begin(), cols[x].end());
      op.salts.insert(op.salts.end(), salts[x].begin(), salts[x].end());
    }
    op.given = tree.open(plist);
    Writer wr;
    write_opening(wr, os, plist, op);
    std::printf("opening_given = %zu, opening_bytes = %zu\n", op.given.size(), wr.size());
#if BLK_COUNT_HASH_CALLS
    reset_hash_calls();
#endif
    Reader rd(wr.data(), wr.size());
    Opening op2;
    bool ok_r = read_opening(rd, os, plist, op2);
    bool ok_c = check_opening(tree.root(), os, plist, op2, nullptr, nullptr, 1);
    if (!ok_r || !ok_c || !rd.at_end()) std::exit(3);
#if BLK_COUNT_HASH_CALLS
    std::printf("opening_qV_check = %llu\n", (unsigned long long)hash_calls_counted());
#endif
  }
}

// ============================================================================
// Head-to-Head Benchmarks (1T & 16T) matching Rust `examples/bench_verify.rs`
// ============================================================================

template <typename Fn>
static double time_ms(Fn &&fn) {
  auto t0 = std::chrono::steady_clock::now();
  fn();
  auto t1 = std::chrono::steady_clock::now();
  return std::chrono::duration<double, std::milli>(t1 - t0).count();
}

static inline void merkle_node_cpp_x2(const uint64_t init_h[8],
                                      const uint64_t l0[4], const uint64_t r0[4],
                                      const uint64_t l1[4], const uint64_t r1[4],
                                      uint64_t out0[4], uint64_t out1[4]) {
  uint64_t h0[8], h1[8];
  std::memcpy(h0, init_h, 64);
  std::memcpy(h1, init_h, 64);
  uint64_t m0[16] = {l0[0], l0[1], l0[2], l0[3], r0[0], r0[1], r0[2], r0[3], 0, 0, 0, 0, 0, 0, 0, 0};
  uint64_t m1[16] = {l1[0], l1[1], l1[2], l1[3], r1[0], r1[1], r1[2], r1[3], 0, 0, 0, 0, 0, 0, 0, 0};
#if BLK_BLAKE2B_NEON
  Blake2bF::F_x2(h0, h1, m0, m1, 64, 0, true);
#else
  Blake2bF::F(h0, m0, 64, 0, true);
  Blake2bF::F(h1, m1, 64, 0, true);
#endif
  std::memcpy(out0, h0, 32);
  std::memcpy(out1, h1, 32);
}

static void run_benchmarks() {
  std::printf("=== C++ blocks/ Head-to-Head Benchmarks (NEON=%d, HW threads=%u) ===\n",
              BLK_BLAKE2B_NEON, std::thread::hardware_concurrency());

  // ------------------------------------------------------------------------
  // 1. BLAKE2b-256 Compression Throughput (1T & 16T, single F and NEON F_x2)
  // ------------------------------------------------------------------------
  {
    const size_t total_blocks_1t = 4'000'000; // 4M blocks = 512 MB
    uint64_t m0[16], m1[16];
    for (int i = 0; i < 16; i++) { m0[i] = 0x0123456789ABCDEFULL + i; m1[i] = 0xFEDCBA9876543210ULL - i; }
    volatile uint64_t sink = 0;

    // 1T scalar F
    double ms_1t_f = time_ms([&]() {
      uint64_t h[8] = {blake2b_IV0 ^ 0x01010020ULL, blake2b_IV1, blake2b_IV2, blake2b_IV3,
                       blake2b_IV4, blake2b_IV5, blake2b_IV6, blake2b_IV7};
      for (size_t i = 0; i < total_blocks_1t; i++) {
        m0[0] = i;
        Blake2bF::F(h, m0, 128, 0, true);
      }
      sink ^= h[0];
    });
    double mb_s_1t_f = (double(total_blocks_1t) * 128.0 / 1e6) / (ms_1t_f / 1e3);
    double ns_blk_1t_f = (ms_1t_f * 1e6) / double(total_blocks_1t);

    // 1T NEON F_x2
    double ms_1t_x2 = time_ms([&]() {
      uint64_t h0[8] = {blake2b_IV0 ^ 0x01010020ULL, blake2b_IV1, blake2b_IV2, blake2b_IV3,
                        blake2b_IV4, blake2b_IV5, blake2b_IV6, blake2b_IV7};
      uint64_t h1[8] = {blake2b_IV0 ^ 0x01010020ULL, blake2b_IV1, blake2b_IV2, blake2b_IV3,
                        blake2b_IV4, blake2b_IV5, blake2b_IV6, blake2b_IV7};
      for (size_t i = 0; i < total_blocks_1t / 2; i++) {
        m0[0] = i;
        m1[0] = i + 1;
#if BLK_BLAKE2B_NEON
        Blake2bF::F_x2(h0, h1, m0, m1, 128, 0, true);
#else
        Blake2bF::F(h0, m0, 128, 0, true);
        Blake2bF::F(h1, m1, 128, 0, true);
#endif
      }
      sink ^= h0[0] ^ h1[0];
    });
    double mb_s_1t_x2 = (double(total_blocks_1t) * 128.0 / 1e6) / (ms_1t_x2 / 1e3);
    double ns_blk_1t_x2 = (ms_1t_x2 * 1e6) / double(total_blocks_1t);

    // 16T NEON F_x2
    const size_t threads = 16;
    const size_t blocks_per_thread = 1'000'000; // 16M blocks total = 2048 MB
    std::atomic<uint64_t> acc{0};
    double ms_16t_x2 = time_ms([&]() {
      std::vector<std::thread> workers;
      workers.reserve(threads);
      for (size_t t = 0; t < threads; t++) {
        workers.emplace_back([&, t]() {
          uint64_t h0[8] = {blake2b_IV0 ^ 0x01010020ULL, blake2b_IV1, blake2b_IV2, blake2b_IV3,
                            blake2b_IV4, blake2b_IV5, blake2b_IV6, blake2b_IV7};
          uint64_t h1[8] = {blake2b_IV0 ^ 0x01010020ULL, blake2b_IV1, blake2b_IV2, blake2b_IV3,
                            blake2b_IV4, blake2b_IV5, blake2b_IV6, blake2b_IV7};
          uint64_t lm0[16], lm1[16];
          std::memcpy(lm0, m0, sizeof(m0));
          std::memcpy(lm1, m1, sizeof(m1));
          for (size_t i = 0; i < blocks_per_thread / 2; i++) {
            lm0[0] = (t << 32) | i;
            lm1[0] = (t << 32) | (i + 1);
#if BLK_BLAKE2B_NEON
            Blake2bF::F_x2(h0, h1, lm0, lm1, 128, 0, true);
#else
            Blake2bF::F(h0, lm0, 128, 0, true);
            Blake2bF::F(h1, lm1, 128, 0, true);
#endif
          }
          acc.fetch_xor(h0[0] ^ h1[0], std::memory_order_relaxed);
        });
      }
      for (auto &w : workers) w.join();
    });
    sink ^= acc.load();
    double total_16t = double(threads * blocks_per_thread);
    double mb_s_16t_x2 = (total_16t * 128.0 / 1e6) / (ms_16t_x2 / 1e3);
    double ns_blk_16t_x2 = (ms_16t_x2 * 1e6) / total_16t;

    std::printf("[BLAKE2b-256] 1T F     : %7.1f MB/s  (%6.2f ns/block)\n", mb_s_1t_f, ns_blk_1t_f);
    std::printf("[BLAKE2b-256] 1T F_x2  : %7.1f MB/s  (%6.2f ns/block)\n", mb_s_1t_x2, ns_blk_1t_x2);
    std::printf("[BLAKE2b-256] 16T F_x2 : %7.1f MB/s  (%6.2f ns/block)\n", mb_s_16t_x2, ns_blk_16t_x2);
    (void)sink;
  }

  // ------------------------------------------------------------------------
  // 2. Merkle Internal Tree Build (65,536 leaves -> 65,535 node hashes) 1T & 16T
  // ------------------------------------------------------------------------
  {
    const size_t n_leaves = 65536;
    const uint64_t init_h[8] = {blake2b_IV0 ^ 0x01010020ULL, blake2b_IV1, blake2b_IV2, blake2b_IV3,
                                blake2b_IV4, blake2b_IV5, blake2b_IV6, blake2b_IV7};
    std::vector<uint64_t> leaves(n_leaves * 4);
    for (size_t i = 0; i < leaves.size(); i++) leaves[i] = i * 0x9e3779b97f4a7c15ULL;

    auto run_tree_1t = [&]() {
      std::vector<uint64_t> cur = leaves;
      std::vector<uint64_t> nxt;
      while (cur.size() > 4) {
        size_t pairs = (cur.size() / 4) / 2;
        nxt.resize(pairs * 4);
        for (size_t j = 0; j + 1 < pairs; j += 2) {
          merkle_node_cpp_x2(init_h, &cur[8 * j], &cur[8 * j + 4],
                             &cur[8 * j + 8], &cur[8 * j + 12],
                             &nxt[4 * j], &nxt[4 * j + 4]);
        }
        if (pairs & 1) {
          uint64_t h[8];
          std::memcpy(h, init_h, 64);
          size_t j = pairs - 1;
          uint64_t m[16] = {cur[8 * j], cur[8 * j + 1], cur[8 * j + 2], cur[8 * j + 3],
                            cur[8 * j + 4], cur[8 * j + 5], cur[8 * j + 6], cur[8 * j + 7],
                            0, 0, 0, 0, 0, 0, 0, 0};
          Blake2bF::F(h, m, 64, 0, true);
          std::memcpy(&nxt[4 * j], h, 32);
        }
        cur.swap(nxt);
      }
      return cur[0];
    };

    const int iters = 10;
    volatile uint64_t sink = 0;
    double ms_1t = time_ms([&]() {
      for (int it = 0; it < iters; it++) sink ^= run_tree_1t();
    }) / iters;

    const size_t threads = 16;
    const size_t sub_leaves = n_leaves / threads;
    auto run_tree_16t = [&]() {
      std::vector<uint64_t> sub_roots(threads * 4);
      std::vector<std::thread> workers;
      workers.reserve(threads);
      for (size_t t = 0; t < threads; t++) {
        workers.emplace_back([&, t]() {
          std::vector<uint64_t> cur(leaves.begin() + t * sub_leaves * 4,
                                    leaves.begin() + (t + 1) * sub_leaves * 4);
          std::vector<uint64_t> nxt;
          while (cur.size() > 4) {
            size_t pairs = (cur.size() / 4) / 2;
            nxt.resize(pairs * 4);
            for (size_t j = 0; j + 1 < pairs; j += 2) {
              merkle_node_cpp_x2(init_h, &cur[8 * j], &cur[8 * j + 4],
                                 &cur[8 * j + 8], &cur[8 * j + 12],
                                 &nxt[4 * j], &nxt[4 * j + 4]);
            }
            if (pairs & 1) {
              uint64_t h[8];
              std::memcpy(h, init_h, 64);
              size_t j = pairs - 1;
              uint64_t m[16] = {cur[8 * j], cur[8 * j + 1], cur[8 * j + 2], cur[8 * j + 3],
                                cur[8 * j + 4], cur[8 * j + 5], cur[8 * j + 6], cur[8 * j + 7],
                                0, 0, 0, 0, 0, 0, 0, 0};
              Blake2bF::F(h, m, 64, 0, true);
              std::memcpy(&nxt[4 * j], h, 32);
            }
            cur.swap(nxt);
          }
          std::memcpy(&sub_roots[t * 4], cur.data(), 32);
        });
      }
      for (auto &w : workers) w.join();
      std::vector<uint64_t> cur = std::move(sub_roots);
      std::vector<uint64_t> nxt;
      while (cur.size() > 4) {
        size_t pairs = (cur.size() / 4) / 2;
        nxt.resize(pairs * 4);
        for (size_t j = 0; j + 1 < pairs; j += 2) {
          merkle_node_cpp_x2(init_h, &cur[8 * j], &cur[8 * j + 4],
                             &cur[8 * j + 8], &cur[8 * j + 12],
                             &nxt[4 * j], &nxt[4 * j + 4]);
        }
        cur.swap(nxt);
      }
      return cur[0];
    };
    double ms_16t = time_ms([&]() {
      for (int it = 0; it < iters; it++) sink ^= run_tree_16t();
    }) / iters;

    std::printf("[Merkle 64k nodes] 1T  : %7.3f ms (%7.1f us)\n", ms_1t, ms_1t * 1000.0);
    std::printf("[Merkle 64k nodes] 16T : %7.3f ms (%7.1f us)\n", ms_16t, ms_16t * 1000.0);
    (void)sink;
  }

  // ------------------------------------------------------------------------
  // 3. Goldilocks Fp & Ext3 Multiply Throughput (Mops/s)
  // ------------------------------------------------------------------------
  {
    const size_t N = 50'000'000;
    uint64_t rng = 42;
    F a = det_fp(rng), b = det_fp(rng);
    double ms_fp = time_ms([&]() {
      for (size_t i = 0; i < N; i++) a = a * b + F::one();
    });
    E ea = det_ext3(rng), eb = det_ext3(rng);
    double ms_ext3 = time_ms([&]() {
      for (size_t i = 0; i < N / 4; i++) ea = ea * eb + E::one();
    });
    volatile uint64_t sink = a.v ^ ea.c[0].v;
    std::printf("[Goldilocks Fp mul+add]   1T : %7.1f Mops/s (%5.2f ns/op)\n",
                (double(N) / 1e6) / (ms_fp / 1e3), (ms_fp * 1e6) / double(N));
    std::printf("[Goldilocks Ext3 mul+add] 1T : %7.1f Mops/s (%5.2f ns/op)\n",
                (double(N / 4) / 1e6) / (ms_ext3 / 1e3), (ms_ext3 * 1e6) / double(N / 4));
    (void)sink;
  }

  // ------------------------------------------------------------------------
  // 4. IOP BASE Reed-Solomon Query Check (2048 queries, ell=512, r=64, log_n=16) 1T & 16T
  // ------------------------------------------------------------------------
  {
    Code code{16, 512, 64};
    uint64_t rng = 0xDEADBEEF12345678ULL;
    std::vector<E> msg(code.ell), tail(code.r);
    for (auto &x : msg) x = det_ext3(rng);
    for (auto &x : tail) x = det_ext3(rng);
    const size_t n_queries = 2048;
    std::vector<uint64_t> pos(n_queries);
    for (size_t i = 0; i < n_queries; i++) pos[i] = (i * 251 + 17) & ((1u << code.log_n) - 1);

    const int iters = 10;
    volatile uint64_t sink = 0;
    double ms_1t = time_ms([&]() {
      for (int it = 0; it < iters; it++) {
        E acc = E::zero();
        for (size_t i = 0; i < n_queries; i++) {
          acc += symbol_at<E>(code, pos[i], msg.data(), tail.data());
        }
        sink ^= acc.c[0].v;
      }
    }) / iters;

    const size_t threads = 16;
    double ms_16t = time_ms([&]() {
      for (int it = 0; it < iters; it++) {
        std::atomic<uint64_t> acc{0};
        size_t chunk = (n_queries + threads - 1) / threads;
        std::vector<std::thread> workers;
        workers.reserve(threads);
        for (size_t t = 0; t < threads; t++) {
          size_t s = t * chunk, e = std::min(s + chunk, n_queries);
          if (s >= e) continue;
          workers.emplace_back([&, s, e]() {
            E local = E::zero();
            for (size_t i = s; i < e; i++) {
              local += symbol_at<E>(code, pos[i], msg.data(), tail.data());
            }
            acc.fetch_xor(local.c[0].v, std::memory_order_relaxed);
          });
        }
        for (auto &w : workers) w.join();
        sink ^= acc.load();
      }
    }) / iters;

    std::printf("[IOP BASE RS 2048q (ell=512,r=64)] 1T  : %7.3f ms (%7.1f us, %5.2f us/query)\n",
                ms_1t, ms_1t * 1000.0, (ms_1t * 1000.0) / n_queries);
    std::printf("[IOP BASE RS 2048q (ell=512,r=64)] 16T : %7.3f ms (%7.1f us, %5.2f us/query)\n",
                ms_16t, ms_16t * 1000.0, (ms_16t * 1000.0) / n_queries);
    (void)sink;
  }

  // ------------------------------------------------------------------------
  // 5. IOP FOLD Table Fold (2^14 Ext3 elements, 14 rounds) 1T
  // ------------------------------------------------------------------------
  {
    const unsigned k = 14;
    const size_t n = 1u << k;
    uint64_t rng = 0xCAFEBABEULL;
    std::vector<E> orig(n);
    for (auto &x : orig) x = det_ext3(rng);
    std::vector<E> g(k);
    for (auto &x : g) x = det_ext3(rng);
    const int iters = 50;
    volatile uint64_t sink = 0;
    double ms_fold = time_ms([&]() {
      for (int it = 0; it < iters; it++) {
        auto out = fold_low(orig, g.data(), k);
        sink ^= out[0].c[0].v;
      }
    }) / iters;
    std::printf("[IOP FOLD 2^14 Ext3 (14 rounds)]  1T  : %7.3f ms (%7.1f us)\n",
                ms_fold, ms_fold * 1000.0);
    (void)sink;
  }

  // ------------------------------------------------------------------------
  // 6. Phase 2B: ChainT::draw_words (262,144 words = 2 MB) 1T & 16T
  // ------------------------------------------------------------------------
  {
    FirstQuery q;
    q.label = LABEL_FIRST_CHAIN;
    for (int i = 0; i < 8; i++) q.parameters.w[i] = 0x11111111u * (u32)(i + 1);
    q.statement = {'b', 'e', 'n', 'c', 'h'};
    q.salted = false;
    const size_t n_words = 262144; // 2 MB
    std::vector<u64> buf(n_words);
    const int iters = 20;
    volatile uint64_t sink = 0;

    set_verify_threads(1);
    double ms_1t = time_ms([&]() {
      for (int it = 0; it < iters; it++) {
        Chain c(q);
        c.round(ChainKind::BITS);
        c.draw_words(buf.data(), n_words);
        sink ^= buf[n_words - 1];
      }
    }) / iters;

    set_verify_threads(16);
    double ms_16t = time_ms([&]() {
      for (int it = 0; it < iters; it++) {
        Chain c(q);
        c.round(ChainKind::BITS);
        c.draw_words(buf.data(), n_words);
        sink ^= buf[n_words - 1];
      }
    }) / iters;
    set_verify_threads(1);

    std::printf("[Chain::draw_words 262k (2 MB)]   1T  : %7.3f ms (%7.1f MB/s)\n",
                ms_1t, (double(n_words * 8) / 1e6) / (ms_1t / 1e3));
    std::printf("[Chain::draw_words 262k (2 MB)]   16T : %7.3f ms (%7.1f MB/s)\n",
                ms_16t, (double(n_words * 8) / 1e6) / (ms_16t / 1e3));
    (void)sink;
  }

  // ------------------------------------------------------------------------
  // 7. Phase 2B: read_opening + check_opening (log_n=12, width=32, 256q) 1T & 16T
  // ------------------------------------------------------------------------
  {
    OracleTreeShape os;
    os.log_n = 12;
    os.log_n_zk = 10;
    os.main_symbols = {24};
    os.mask_symbols = {8};
    os.tree_number = 1;
    os.salt_bytes = 40;
    os.stored = false;
    for (int i = 0; i < 8; i++) {
      os.run.w[i] = 0x33333333u * (u32)(i + 1);
      os.parameters.w[i] = 0x44444444u * (u32)(i + 1);
    }
    const size_t n_leaves = 1u << os.log_n;
    std::vector<Digest> leaves(n_leaves);
    std::vector<std::vector<F>> cols(n_leaves, std::vector<F>(os.width()));
    std::vector<std::vector<u8>> salts(n_leaves, std::vector<u8>(os.salt_bytes));
    uint64_t rng = 0x1234ABCD5678EF01ULL;
    LeafHash lh(os);
    for (size_t x = 0; x < n_leaves; x++) {
      for (size_t j = 0; j < os.width(); j++) cols[x][j] = det_fp(rng);
      for (size_t j = 0; j < os.salt_bytes; j++) salts[x][j] = (u8)((x + j) & 0xFF);
      leaves[x] = lh(x, cols[x].data(), os.width(), salts[x].data());
    }
    Tree tree(os.tree(), leaves);
    std::vector<u64> draws(256);
    for (size_t i = 0; i < 256; i++) draws[i] = (i * 157 + 13) & (n_leaves - 1);
    PositionList plist = PositionList::from_draws(draws, os.log_n);
    Opening op;
    op.main_width = os.main_width();
    op.mask_width = os.mask_width();
    for (size_t i = 0; i < plist.size(); i++) {
      u64 x = plist[i];
      op.columns.insert(op.columns.end(), cols[x].begin(), cols[x].end());
      op.salts.insert(op.salts.end(), salts[x].begin(), salts[x].end());
    }
    op.given = tree.open(plist);
    Writer wr;
    write_opening(wr, os, plist, op);

    const int iters = 30;
    volatile int sink = 0;
    set_verify_threads(1);
    double ms_1t = time_ms([&]() {
      for (int it = 0; it < iters; it++) {
        Reader rd(wr.data(), wr.size());
        Opening dec;
        bool ok = read_opening(rd, os, plist, dec) && check_opening(tree.root(), os, plist, dec, nullptr, nullptr, 1);
        sink ^= (int)ok;
      }
    }) / iters;

    set_verify_threads(16);
    double ms_16t = time_ms([&]() {
      for (int it = 0; it < iters; it++) {
        Reader rd(wr.data(), wr.size());
        Opening dec;
        bool ok = read_opening(rd, os, plist, dec) && check_opening(tree.root(), os, plist, dec, nullptr, nullptr, 16);
        sink ^= (int)ok;
      }
    }) / iters;
    set_verify_threads(1);

    std::printf("[Opening read+check 4k/w32/256q]  1T  : %7.3f ms (%7.1f us)\n", ms_1t, ms_1t * 1000.0);
    std::printf("[Opening read+check 4k/w32/256q]  16T : %7.3f ms (%7.1f us)\n", ms_16t, ms_16t * 1000.0);
    (void)sink;
  }

  // ------------------------------------------------------------------------
  // 8. Phase 2B: Proof-Frame Parsing (layout_read on real layout.txt) 1T
  // ------------------------------------------------------------------------
  {
    std::ifstream lf("../../examples/accepted-proof/config/layout.txt", std::ios::binary);
    if (lf) {
      std::ostringstream ss;
      ss << lf.rdbuf();
      std::string layout_txt = ss.str();
      const int iters = 200;
      volatile size_t sink = 0;
      double ms_lay = time_ms([&]() {
        for (int it = 0; it < iters; it++) {
          LayoutLines lines;
          const char *err = layout_read(layout_txt, lines);
          if (err) std::exit(4);
          sink ^= lines.blocks.size() + lines.groups.size();
        }
      }) / iters;
      std::printf("[Frame layout_read (27 KB real)]  1T  : %7.3f ms (%7.1f us)\n", ms_lay, ms_lay * 1000.0);
      (void)sink;
    }
  }

  // ------------------------------------------------------------------------
  // 9. Phase 3: KVPRV002 8-Turn Binary LSM Verification (1T & 16T)
  // ------------------------------------------------------------------------
  {
    const u32 L = 2, dkv = 16, tok_per_turn = 2, q = 4, num_turns = 8;
    const u8 base_seed[32] = {0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88,
                              0x99, 0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff, 0x01,
                              0x10, 0x20, 0x30, 0x40, 0x50, 0x60, 0x70, 0x80,
                              0x90, 0xa0, 0xb0, 0xc0, 0xd0, 0xe0, 0xf0, 0x02};
    struct TurnArt {
      bool has_pref = false;
      std::vector<E> tokW, gcW;
      KvBlindedPrefEvalProof pe;
      KvBlindedBlockDesc new_blk_pub;
      KvOutAlgebraicProof out_proof;
      std::vector<KvLsmMergeProof> merges;
    };
    std::vector<KvBlindedProverBlock> warm_blocks;
    KvBlindedCheckpoint prover_ckpt;
    prover_ckpt.L = L;
    prover_ckpt.dkv = dkv;
    prover_ckpt.P = 0;
    prover_ckpt.total_turns = 0;
    prover_ckpt.queries_per_turn = q;
    kv_blinded_state_hash(prover_ckpt, prover_ckpt.H_kv);
    const KvBlindedCheckpoint init_ckpt = prover_ckpt;
    KvTranscript prover_lsm_tr("kv-test-lsm-8turns");
    std::vector<TurnArt> arts(num_turns);
    std::string err;

    for (u32 turn = 0; turn < num_turns; turn++) {
      const u32 P_in = turn * tok_per_turn;
      if (P_in > 0) {
        KvTranscript qtr("kv-test-query");
        qtr.absorb_u64("turn", turn);
        arts[turn].tokW.resize(P_in);
        arts[turn].gcW.resize(dkv);
        for (u32 t = 0; t < P_in; t++) arts[turn].tokW[t] = qtr.challenge_E("tokW");
        for (u32 c = 0; c < dkv; c++) arts[turn].gcW[c] = qtr.challenge_E("gcW");
        std::vector<KvBlindedProverBlock> wc = warm_blocks;
        if (!kv_blinded_prove_pref_eval(wc, 0u, false, arts[turn].tokW, arts[turn].gcW, arts[turn].pe, err)) std::exit(5);
        arts[turn].has_pref = true;
      }
      std::vector<int16_t> K_new((size_t)L * tok_per_turn * dkv), V_new((size_t)L * tok_per_turn * dkv);
      for (u32 l = 0; l < L; l++)
        for (u32 t = 0; t < tok_per_turn; t++)
          for (u32 c = 0; c < dkv; c++) {
            const size_t idx = ((size_t)l * tok_per_turn + t) * dkv + c;
            K_new[idx] = (int16_t)((int)((turn + 1) * 137 + l * 311 + t * 53 + c * 19) - 1024);
            V_new[idx] = (int16_t)((int)((turn + 1) * 173 + l * 227 + t * 71 + c * 29) - 900);
          }
      u8 turn_seed[32];
      kv_lsm_derive_merge_seed(base_seed, turn, 99u, turn_seed);
      KvBlindedProverBlock nb = kv_blinded_commit_turn_slab(L, dkv, tok_per_turn, K_new.data(), V_new.data(), turn, P_in, q, turn_seed);
      arts[turn].new_blk_pub = nb.desc;
      if (!kv_prove_out_algebraic_binding(prover_ckpt.H_kv, nb, L, dkv, tok_per_turn, K_new.data(), V_new.data(), arts[turn].out_proof, err)) std::exit(5);
      if (!kv_lsm_append_and_reblind(prover_lsm_tr, warm_blocks, prover_ckpt, std::move(nb), base_seed, arts[turn].merges, err, true)) std::exit(5);
    }
    std::printf("[KVPRV002 8-turn H_kv (C++)]          : ");
    for (int i = 0; i < 32; i++) std::printf("%02x", prover_ckpt.H_kv[i]);
    std::printf("\n");

    auto verify_one = [&]() -> u8 {
      KvBlindedCheckpoint vc = init_ckpt;
      KvTranscript vt("kv-test-lsm-8turns");
      std::string verr;
      for (u32 turn = 0; turn < num_turns; turn++) {
        if (arts[turn].has_pref) {
          std::vector<KvBlindedBlockDesc> pc = vc.blocks;
          E ev = E::zero();
          if (!kv_blinded_verify_pref_eval(pc, 0u, false, arts[turn].tokW, arts[turn].gcW, arts[turn].pe, ev, verr)) std::exit(6);
        }
        KvBlindedBlockDesc nb = arts[turn].new_blk_pub;
        if (!kv_verify_out_algebraic_binding(vc.H_kv, nb, arts[turn].out_proof, &arts[turn].out_proof.trace_eval_K, &arts[turn].out_proof.trace_eval_V, verr)) std::exit(6);
        if (!kv_lsm_verify_and_reblind(vt, vc, nb, arts[turn].merges, verr, true)) std::exit(6);
      }
      return vc.H_kv[0];
    };

    const int iters = 20;
    volatile u64 sink = 0;
    double ms_1t = time_ms([&]() {
      for (int it = 0; it < iters; it++) sink ^= verify_one();
    }) / iters;

    const int threads = 16;
    const int iters_16t = 8;
    std::atomic<u64> acc{0};
    double ms_16t = time_ms([&]() {
      for (int it = 0; it < iters_16t; it++) {
        std::vector<std::thread> ts;
        ts.reserve(threads);
        for (int t = 0; t < threads; t++) {
          ts.emplace_back([&]() { acc.fetch_xor(verify_one(), std::memory_order_relaxed); });
        }
        for (auto &th : ts) th.join();
      }
    }) / (double)(iters_16t * threads);
    sink ^= acc.load(std::memory_order_relaxed);

    std::printf("[KVPRV002 8-turn LSM verify]      1T  : %7.3f ms/session (%6.1f us/turn)\n", ms_1t, ms_1t * 1000.0 / 8.0);
    std::printf("[KVPRV002 8-turn LSM verify]      16T : %7.3f ms/session (%6.1f us/turn, %.2fx scaling)\n", ms_16t, ms_16t * 1000.0 / 8.0, ms_1t / ms_16t);
    (void)sink;
  }

  // ------------------------------------------------------------------------
  // 10. Phase 3: Real Accepted-Proof Plan + Key + ID + Proof Header (1T & 16T)
  // ------------------------------------------------------------------------
  {
    auto read_str = [](const char *p) -> std::string {
      std::ifstream f(p, std::ios::binary);
      if (!f) return {};
      std::ostringstream ss;
      ss << f.rdbuf();
      return ss.str();
    };
    std::string pol_s = read_str("../../examples/accepted-proof/config/policy.txt");
    std::string lay_s = read_str("../../examples/accepted-proof/config/layout.txt");
    std::string kl_s = read_str("../../examples/accepted-proof/config/KL.bin");
    std::string key_s = read_str("../../examples/accepted-proof/ivk/key.bin");
    std::string prf_s = read_str("../../examples/accepted-proof/example.proof");
    if (!pol_s.empty() && !lay_s.empty() && !key_s.empty() && !prf_s.empty()) {
      auto verify_one = [&]() -> u64 {
        Parameters par;
        std::string why;
        if (!read_parameters(pol_s, par, why)) std::exit(7);
        LayoutLines lines;
        if (layout_read(lay_s, lines)) std::exit(7);
        IndexShape shape{par.table_log_n, (size_t)par.table_data, (size_t)par.table_random, par.table_rows_log, par.answers, par.salt};
        Reader kr(reinterpret_cast<const u8 *>(key_s.data()), key_s.size());
        if (read_head(kr, TAG_KEY)) std::exit(7);
        Digest root{};
        if (!kr.get(root)) std::exit(7);
        const size_t nrec = (size_t)shape.rows() * (size_t)shape.answers;
        std::vector<E> rec(nrec);
        for (size_t i = 0; i < nrec; i++)
          if (!kr.get(rec[i])) std::exit(7);
        std::vector<std::string> files = {pol_s, lay_s, kl_s};
        Digest cfg = configuration_digest(files);
        std::vector<u8> tname = index_name(root, shape, cfg);
        std::vector<SampleSeed> seeds = record_seeds(shape, tname);
        Digest pid = published_id(cfg, tname, seeds, rec);
        Reader pr(reinterpret_cast<const u8 *>(prf_s.data()), prf_s.size());
        u32 entry = 0;
        if (read_head(pr, TAG_PROOF, entry)) std::exit(7);
        Digest salt{};
        if (!pr.get(salt)) std::exit(7);
        (void)entry;
        FirstQuery fq;
        fq.label = LABEL_FIRST_CHAIN;
        fq.parameters = cfg;
        fq.statement = tname;
        fq.salted = true;
        fq.salt_in_proof = true;
        fq.salt = salt;
        Chain ch(fq);
        return (u64)pid.w[0] ^ (u64)ch.value().w[0];
      };
      const int p_iters = 50;
      volatile u64 sink = 0;
      double ms_1t = time_ms([&]() {
        for (int it = 0; it < p_iters; it++) sink ^= verify_one();
      }) / p_iters;
      const int threads = 16;
      const int p_iters_16t = 10;
      std::atomic<u64> p_acc{0};
      double ms_16t = time_ms([&]() {
        for (int it = 0; it < p_iters_16t; it++) {
          std::vector<std::thread> ts;
          ts.reserve(threads);
          for (int t = 0; t < threads; t++) {
            ts.emplace_back([&]() { p_acc.fetch_xor(verify_one(), std::memory_order_relaxed); });
          }
          for (auto &th : ts) th.join();
        }
      }) / (double)(p_iters_16t * threads);
      sink ^= p_acc.load(std::memory_order_relaxed);
      std::printf("[Accepted-Proof Plan+ID+Hdr]      1T  : %7.3f ms (%7.1f us)\n", ms_1t, ms_1t * 1000.0);
      std::printf("[Accepted-Proof Plan+ID+Hdr]      16T : %7.3f ms (%7.1f us, %.2fx scaling)\n", ms_16t, ms_16t * 1000.0, ms_1t / ms_16t);
      (void)sink;
    }
  }
}

int main(int argc, char **argv) {
  bool do_dump = false;
  bool do_bench = false;
  for (int i = 1; i < argc; i++) {
    if (std::string(argv[i]) == "--dump-vectors") do_dump = true;
    if (std::string(argv[i]) == "--bench") do_bench = true;
  }
  if (!do_dump && !do_bench) {
    do_dump = true;
    do_bench = true;
  }
  if (do_dump) dump_vectors();
  if (do_bench) run_benchmarks();
  return 0;
}

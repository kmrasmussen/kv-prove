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
#include <iostream>
#include <string>
#include <thread>
#include <vector>

#include "code/code.h"
#include "field/field.h"
#include "hash/blake2b_f.h"
#include "iop/fold_algebra.h"
#include "iop/fold_rounds.h"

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

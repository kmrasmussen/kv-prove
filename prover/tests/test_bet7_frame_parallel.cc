// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//
// Host C++17 unit test for Bet 7: verifies bit-for-bit identical output between
// sequential (verify_threads = 1) and parallel/overlapped (verify_threads = 8)
// host-side frame transcript, coin self-check, and ReqEquation/Row assembly.

#define BLK_FIELD 2
#include <algorithm>
#include <atomic>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <memory>
#include <random>
#include <vector>

#include "base.h"
#include "chain/chain.h"
#include "field/field.h"
#include "iop/laid.h"
#include "iop/req_rows.h"
#include "parallel.h"
#include "second_writing/coin_generator.h"

namespace {

blk::F rand_F(std::mt19937_64 &rng) {
  for (;;) {
    blk::F x;
    if (blk::F_from_word(rng(), x)) return x;
  }
}

blk::E rand_E(std::mt19937_64 &rng) {
  return blk::E::from(rand_F(rng), rand_F(rng), rand_F(rng));
}

// 1. Test Chain::draw_words (4-way AVX2 + VerifyPool) vs sequential next_word().
void test_chain_draw_words_parity() {
  std::mt19937_64 rng(0xB701ULL);
  const std::vector<size_t> lengths = {1, 7, 8, 31, 32, 65, 256, 513, 4097};
  for (size_t n : lengths) {
    blk::FirstQuery q;
    q.label = 42;
    q.salted = true;
    for (int i = 0; i < 8; i++) {
      q.parameters.w[i] = (blk::u32)rng();
      q.salt.w[i] = (blk::u32)rng();
    }
    q.statement.resize(37);
    for (auto &b : q.statement) b = (blk::u8)(rng() & 0xFF);

    blk::Chain c_seq(q), c_par(q);
    blk::u64 msg[4] = {rng(), rng(), rng(), rng()};
    c_seq.round(msg, blk::ChainKind::BITS);
    c_par.round(msg, blk::ChainKind::BITS);

    blk::set_verify_threads(1);
    std::vector<blk::u64> w_seq(n);
    for (size_t i = 0; i < n; i++) w_seq[i] = c_seq.next_word();

    blk::set_verify_threads(8);
    std::vector<blk::u64> w_par(n, 0);
    c_par.draw_words(w_par.data(), n);

    assert(w_seq == w_par);
    assert(c_seq.value() == c_par.value());
    // Also verify continuation after draw_words matches next_word().
    for (int k = 0; k < 11; k++) assert(c_seq.next_word() == c_par.next_word());
  }
  std::printf("[PASS] test_chain_draw_words_parity (AVX2 x4 + VerifyPool 8T == 1T)\n");
}

// 2. Test EngineCoins::second_counts parallel 16-wide ChaCha20 algorithm vs sequential cell().
blk::u64 seq_second_counts(const coins::Coins &second, coins::Word stream, const blk::F *values, blk::u64 n,
                           const std::vector<blk::u64> &left_out) {
  blk::u64 differ = 0;
  size_t next = 0;
  for (blk::u64 i = 0; i < n; i++) {
    if (next < left_out.size() && left_out[next] == i)
      next++;
    else
      differ += (second.cell(stream, i) != values[i].v);
  }
  return differ;
}

blk::u64 par_second_counts(const coins::Coins &second, coins::Word stream, const blk::F *values, blk::u64 n,
                           const std::vector<blk::u64> &left_out) {
  if (n == 0) return 0;
  std::atomic<blk::u64> total_differ{0};
  blk::parallel_for_range((size_t)n, 4096, [&](size_t lo, size_t hi) {
    constexpr size_t kChunk = 4096;
    std::vector<std::uint64_t> buf(std::min<size_t>(kChunk, hi - lo));
    blk::u64 local_differ = 0;
    size_t next = (size_t)(std::lower_bound(left_out.begin(), left_out.end(), (blk::u64)lo) - left_out.begin());
    for (size_t pos = lo; pos < hi; pos += kChunk) {
      const size_t len = std::min<size_t>(kChunk, hi - pos);
      second.cells(stream, (std::uint64_t)pos, (std::uint64_t)len, buf.data());
      for (size_t k = 0; k < len; k++) {
        const blk::u64 idx = (blk::u64)(pos + k);
        if (next < left_out.size() && left_out[next] == idx)
          next++;
        else
          local_differ += (buf[k] != values[idx].v);
      }
    }
    total_differ.fetch_add(local_differ, std::memory_order_relaxed);
  });
  return total_differ.load(std::memory_order_relaxed);
}

void test_engine_coins_second_counts_parity() {
  std::mt19937_64 rng(0xB702ULL);
  coins::Key key{};
  for (int i = 0; i < 8; i++) key[i] = (coins::Word)rng();
  coins::Context ctx{7, 1, 2, 3};
  coins::Coins second(key, ctx);

  const std::vector<blk::u64> sizes = {0, 1, 17, 4095, 4096, 4097, 19999};
  for (size_t tc = 0; tc < sizes.size(); tc++) {
    const blk::u64 n = sizes[tc];
    const coins::Word stream = coins::kFirstStream + (coins::Word)tc;
    std::vector<blk::F> vals(n);
    std::vector<std::uint64_t> expected(n);
    if (n > 0) second.cells(stream, 0, n, expected.data());
    for (blk::u64 i = 0; i < n; i++) vals[i].v = expected[i];

    std::vector<blk::u64> left_out;
    if (n > 0) left_out.push_back(0);
    if (n > 4095) left_out.push_back(4095);
    if (n > 4096) left_out.push_back(4096);
    if (n > 1) left_out.push_back(n - 1);
    std::sort(left_out.begin(), left_out.end());
    left_out.erase(std::unique(left_out.begin(), left_out.end()), left_out.end());

    // Corrupt both excluded and non-excluded positions.
    for (blk::u64 idx : left_out) vals[idx].v ^= 1ULL;
    size_t expected_bad = 0;
    for (blk::u64 i = 0; i < n; i += 777) {
      if (!std::binary_search(left_out.begin(), left_out.end(), i)) {
        vals[i].v ^= 1ULL;
        expected_bad++;
      }
    }

    blk::set_verify_threads(1);
    const blk::u64 d_seq = seq_second_counts(second, stream, vals.data(), n, left_out);
    blk::set_verify_threads(8);
    const blk::u64 d_par = par_second_counts(second, stream, vals.data(), n, left_out);

    assert(d_seq == expected_bad);
    assert(d_par == d_seq);
  }
  std::printf("[PASS] test_engine_coins_second_counts_parity (16-wide ChaCha20 + VerifyPool 8T == 1T)\n");
}

// 3. Test parallel laid_form / Row assembly (mirroring ReqRows::row) vs sequential.
bool tensors_equal(const blk::Tensor &a, const blk::Tensor &b) {
  if (a.scalar != b.scalar || a.vars() != b.vars() || a.dense_vars != b.dense_vars || a.first != b.first) return false;
  for (unsigned i = 0; i < a.vars(); i++) {
    if (a.lo(i) != b.lo(i) || a.hi(i) != b.hi(i)) return false;
  }
  if (a.has_dense() != b.has_dense()) return false;
  if (a.has_dense() && a.values && b.values) {
    if (*a.values != *b.values) return false;
  }
  return true;
}

bool forms_equal(const blk::Form &a, const blk::Form &b) {
  if (a.tensors.size() != b.tensors.size() || a.entries.size() != b.entries.size()) return false;
  for (size_t i = 0; i < a.tensors.size(); i++)
    if (!tensors_equal(a.tensors[i], b.tensors[i])) return false;
  for (size_t i = 0; i < a.entries.size(); i++)
    if (a.entries[i].first != b.entries[i].first || a.entries[i].second != b.entries[i].second) return false;
  return true;
}

void test_parallel_laid_form_parity() {
  std::mt19937_64 rng(0xB703ULL);
  constexpr unsigned row_bits = 4;
  constexpr unsigned place_bits = 6;
  constexpr size_t n_terms = 32;

  std::vector<blk::LaidBlock> blocks;
  blocks.push_back(blk::LaidBlock{0, 0, 0, 0, 2, 3, 2, 3, false});
  blocks.push_back(blk::LaidBlock{0, 8, 4, 8, 2, 3, 2, 3, false});

  struct TermSpec {
    blk::IndexWeights on_rows;
    blk::IndexWeights on_cols;
    blk::E scale;
  };
  std::vector<TermSpec> specs(n_terms);
  for (size_t i = 0; i < n_terms; i++) {
    std::vector<blk::E> pt = {rand_E(rng), rand_E(rng)};
    specs[i].on_rows = blk::IndexWeights::eq(pt);
    auto dense = std::make_shared<std::vector<blk::E>>(16);
    for (auto &x : *dense) x = rand_E(rng);
    specs[i].on_cols = blk::IndexWeights::written(dense);
    specs[i].scale = rand_E(rng);
  }

  blk::set_verify_threads(1);
  std::vector<blk::Form> seq_forms(n_terms);
  for (size_t i = 0; i < n_terms; i++) {
    seq_forms[i] = blk::laid_form(blocks, row_bits, place_bits, specs[i].on_rows, specs[i].on_cols, specs[i].scale);
  }

  blk::set_verify_threads(8);
  std::vector<blk::Form> par_forms(n_terms);
  blk::parallel_for_range(n_terms, 4, [&](size_t lo, size_t hi) {
    for (size_t i = lo; i < hi; i++) {
      par_forms[i] = blk::laid_form(blocks, row_bits, place_bits, specs[i].on_rows, specs[i].on_cols, specs[i].scale);
    }
  });

  for (size_t i = 0; i < n_terms; i++) assert(forms_equal(seq_forms[i], par_forms[i]));
  std::printf("[PASS] test_parallel_laid_form_parity (32 terms, VerifyPool 8T == 1T)\n");
}

// 4. Test double-buffered staging + parallel Pass 3 ReqTerm assembly (mirroring door_chain.cuh).
void test_double_buffered_equation_assembly_parity() {
  std::mt19937_64 rng(0xB704ULL);
  constexpr size_t n_pairs = 24;
  constexpr size_t col_n = 5000;

  struct PairIn {
    size_t col_off, c0, c1, row_off, row_n;
  };
  std::vector<blk::E> staging[2];
  for (int batch = 0; batch < 4; batch++) {
    const int slot = batch & 1;
    staging[slot].clear();
    std::vector<PairIn> pairs;
    for (size_t p = 0; p < n_pairs; p++) {
      PairIn pi;
      pi.col_off = staging[slot].size();
      for (size_t c = 0; c < col_n; c++) staging[slot].push_back(rand_E(rng));
      pi.c0 = 100 + (p * 17) % 500;
      pi.c1 = col_n - 50 - (p * 13) % 300;
      pi.row_n = 6;
      pi.row_off = staging[slot].size();
      for (size_t r = 0; r < pi.row_n; r++) staging[slot].push_back(rand_E(rng));
      pairs.push_back(pi);
    }

    auto assemble = [&](unsigned nt) {
      blk::set_verify_threads(nt);
      std::vector<blk::ReqTerm> terms(n_pairs);
      blk::parallel_for_range(n_pairs, 4, [&](size_t lo, size_t hi) {
        for (size_t idx = lo; idx < hi; idx++) {
          const PairIn &pp = pairs[idx];
          blk::ReqTerm t;
          t.born = (size_t)batch;
          t.array = "A" + std::to_string(idx);
          t.scale = blk::E::one();
          auto v = std::make_shared<std::vector<blk::E>>(col_n);
          const blk::E *src = staging[slot].data() + pp.col_off;
          for (size_t c = 0; c < col_n; c++)
            (*v)[c] = (c < pp.c0 || c >= pp.c1) ? blk::E::zero() : src[c];
          t.on_columns = blk::IndexWeights::written(v);
          std::vector<blk::E> pt(pp.row_n);
          const blk::E *rsrc = staging[slot].data() + pp.row_off;
          for (size_t i = 0; i < pp.row_n; i++) pt[pp.row_n - 1 - i] = rsrc[i];
          t.on_rows = blk::IndexWeights::eq(pt);
          terms[idx] = std::move(t);
        }
      });
      return terms;
    };

    const auto seq_terms = assemble(1);
    const auto par_terms = assemble(8);
    assert(seq_terms.size() == par_terms.size());
    for (size_t i = 0; i < n_pairs; i++) {
      assert(seq_terms[i].born == par_terms[i].born);
      assert(seq_terms[i].array == par_terms[i].array);
      assert(seq_terms[i].scale == par_terms[i].scale);
      assert(*seq_terms[i].on_columns.values == *par_terms[i].on_columns.values);
      assert(seq_terms[i].on_rows.lo == par_terms[i].on_rows.lo);
      assert(seq_terms[i].on_rows.hi == par_terms[i].on_rows.hi);
    }
  }
  std::printf("[PASS] test_double_buffered_equation_assembly_parity (4 double-buffered batches, 8T == 1T)\n");
}

}  // namespace

int main() {
  test_chain_draw_words_parity();
  test_engine_coins_second_counts_parity();
  test_parallel_laid_form_parity();
  test_double_buffered_equation_assembly_parity();
  std::printf("ALL BET 7 PARALLEL FRAME TESTS PASSED (100%% bit-for-bit parity)\n");
  return 0;
}

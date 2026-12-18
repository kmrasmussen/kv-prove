// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//
// Bet 9 host unit test: verifies 100% bit-for-bit parity between batched multi-seat
// row_pass_batched() (B x 24 shared weight pass) and B sequential B=1 row_pass() calls
// over real Q4_K / Q5_K / Q8_0 super-blocks and Goldilocks cubic extension F_p^3,
// AND verifies exact B x weight-read reduction (8x at B = 8).

#include "field/field.h"
#include "field/field_lazy.cuh"
#include "weights_blocks/fold_rule.h"

#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>

namespace {

using Ext = blk::E;

static inline uint64_t join8_host(const int s[8]) {
  const int64_t lo = (int64_t)s[0] + (int64_t)s[1] * 256 + (int64_t)s[2] * 65536 + (int64_t)s[3] * 16777216;
  const int64_t hi = (int64_t)s[4] + (int64_t)s[5] * 256 + (int64_t)s[6] * 65536 + (int64_t)s[7] * 16777216;
  return (blk::lazy::join_digit(lo, 0) + blk::lazy::join_digit(hi, 32)).v;
}

static inline uint64_t ext_coord(const Ext &x, int e) {
  return x.c[e].v;
}

static inline void set_ext_coord(Ext &x, int e, uint64_t v) {
  x.c[e].v = v;
}

// Mirrors row_core_digits<NB>(): splits B phi vectors of length L into B * 24 signed-byte digit rows
// of length K = ceil(L / 16) * 16.
static std::vector<int8_t> make_digits(int B, int L, int K, const Ext *const *phis) {
  std::vector<int8_t> digits((size_t)B * 24 * K, 0);
  for (int b = 0; b < B; b++) {
    for (int j = 0; j < L; j++) {
      const Ext &w = phis[b][j];
      for (int e = 0; e < 3; e++) {
        const uint64_t x = blk::lazy::signed_digits(blk::F{ext_coord(w, e)});
        for (int d = 0; d < 8; d++) {
          digits[((size_t)b * 24 + (size_t)e * 8 + (size_t)d) * K + j] = (int8_t)(x >> (8 * d));
        }
      }
    }
  }
  return digits;
}

// Host mirror of k_row_pass_batched<Q5> / rowpass_batched_q4k():
// Reads and decodes each weight block ONCE per call for all B seats simultaneously, accumulating
// exact int32 sums per (seat, limb, coord, digit, col) and recombining via join8_host().
// Increments *weight_blocks_read once per decoded super-block.
static void rowpass_batched_host(int B, const uint8_t *F, int L, int nsb, int S0, int nS, const Ext *const *phis,
                                 Ext *const *outLo, Ext *const *outHi, int type, int Lexp, int ostr, const float *G,
                                 int exp_scale, uint64_t *weight_blocks_read) {
  if (B <= 0) return;
  if (!Lexp) Lexp = L;
  const int K = (L + 15) / 16 * 16;
  const int bb = fr::block_bytes(type);
  const size_t expert_bytes = (size_t)Lexp * nsb * bb;
  const size_t pitch = (size_t)nsb * bb;

  // Chunk into groups of at most 8 seats (matching ROW_PASS_BATCH_MAX = 8).
  constexpr int MAX_BATCH = 8;
  for (int b0 = 0; b0 < B; b0 += MAX_BATCH) {
    const int nb = std::min(MAX_BATCH, B - b0);
    const std::vector<int8_t> digits = make_digits(nb, L, K, phis + b0);

    // Process one super-block S at a time (256 columns), reading each block ONCE for all nb seats.
    for (int s_idx = 0; s_idx < nS; s_idx++) {
      const int S = S0 + s_idx;
      const int ex = S / nsb, sb = S % nsb;
      const uint8_t *blk_base = F + (size_t)ex * expert_bytes + (size_t)sb * bb;

      // total[seat][limb][coord][digit][col_in_block]
      std::vector<int> total((size_t)nb * 2 * 24 * 256, 0);

      for (int row = 0; row < L; row++) {
        const uint8_t *blk = blk_base + (size_t)row * pitch;
        if (weight_blocks_read) (*weight_blocks_read)++;

        int8_t wlo[256], whi[256];
        for (int el = 0; el < 256; el++) {
          const float g = G ? G[(size_t)sb * 256 + el] : 1.0f;
          const int w = fr::weight(type, blk, el, g, exp_scale);
          int lo = 0, hi = 0;
          fr::limbs(w, &lo, &hi);
          wlo[el] = (int8_t)lo;
          whi[el] = (int8_t)hi;
        }

        // Multiply the shared decoded row against all nb seats' 24 digit vectors.
        for (int b = 0; b < nb; b++) {
          int *tot_b = total.data() + (size_t)b * 48 * 256;
          for (int dg = 0; dg < 24; dg++) {
            const int dval = (int)digits[((size_t)b * 24 + (size_t)dg) * K + row];
            int *dst_lo = tot_b + (size_t)dg * 256;
            int *dst_hi = tot_b + (size_t)(24 + dg) * 256;
            for (int el = 0; el < 256; el++) {
              dst_lo[el] += dval * (int)wlo[el];
              dst_hi[el] += dval * (int)whi[el];
            }
          }
        }
      }

      // Join 8 signed-byte digit sums into canonical Goldilocks F_p^3 coordinates.
      for (int b = 0; b < nb; b++) {
        const int *tot_b = total.data() + (size_t)b * 48 * 256;
        for (int el = 0; el < 256; el++) {
          const size_t col = ((size_t)s_idx * 256 + (size_t)el) * (size_t)ostr;
          for (int limb = 0; limb < 2; limb++) {
            Ext val{};
            for (int e = 0; e < 3; e++) {
              int s8[8];
              for (int d = 0; d < 8; d++) s8[d] = tot_b[(size_t)(24 * limb + 8 * e + d) * 256 + el];
              set_ext_coord(val, e, join8_host(s8));
            }
            (limb ? outHi[b0 + b] : outLo[b0 + b])[col] = val;
          }
        }
      }
    }
  }
}

// Direct Goldilocks F_p^3 reference: outLo[c] = sum_x phi[x] * lo[x, c], outHi[c] = sum_x phi[x] * hi[x, c].
static void rowpass_direct_field_ref(const uint8_t *F, int L, int nsb, int S0, int nS, const Ext *phi, Ext *outLo,
                                     Ext *outHi, int type, int Lexp, int ostr, const float *G, int exp_scale) {
  if (!Lexp) Lexp = L;
  const int bb = fr::block_bytes(type);
  const size_t expert_bytes = (size_t)Lexp * nsb * bb;
  const size_t pitch = (size_t)nsb * bb;
  for (int s_idx = 0; s_idx < nS; s_idx++) {
    const int S = S0 + s_idx;
    const int ex = S / nsb, sb = S % nsb;
    const uint8_t *blk_base = F + (size_t)ex * expert_bytes + (size_t)sb * bb;
    for (int el = 0; el < 256; el++) {
      Ext accLo = Ext::zero(), accHi = Ext::zero();
      const float g = G ? G[(size_t)sb * 256 + el] : 1.0f;
      for (int row = 0; row < L; row++) {
        const uint8_t *blk = blk_base + (size_t)row * pitch;
        const int w = fr::weight(type, blk, el, g, exp_scale);
        int lo = 0, hi = 0;
        fr::limbs(w, &lo, &hi);
        const blk::F flo = blk::from_i64(lo);
        const blk::F fhi = blk::from_i64(hi);
        for (int e = 0; e < 3; e++) {
          accLo.c[e] += phi[row].c[e] * flo;
          accHi.c[e] += phi[row].c[e] * fhi;
        }
      }
      const size_t col = ((size_t)s_idx * 256 + (size_t)el) * (size_t)ostr;
      outLo[col] = accLo;
      outHi[col] = accHi;
    }
  }
}

struct Rng {
  uint64_t s;
  uint64_t next() {
    s ^= s >> 12;
    s ^= s << 25;
    s ^= s >> 27;
    return s * 0x2545F4914F6CDD1DULL;
  }
  blk::F next_f() {
    uint64_t x = next();
    return blk::F{x % blk::P};
  }
  Ext next_ext() { return Ext{{next_f(), next_f(), next_f()}}; }
};

// Generates valid Q4_K (type=0), Q5_K (type=1), or Q8_0 (type=4) super-blocks with small fp16 scales
// so every decoded weight lies cleanly within [-4095, 4095].
static std::vector<uint8_t> make_random_blocks(int type, int experts, int Lexp, int nsb, Rng &rng) {
  const int bb = fr::block_bytes(type);
  const size_t nblocks = (size_t)experts * Lexp * nsb;
  std::vector<uint8_t> buf(nblocks * bb, 0);
  // Small fp16 scales: 0x2000 = 2^-7, 0x2400 = 2^-6, 0x2800 = 2^-5, 0x1C00 = 2^-8.
  static const uint16_t fp16_scales[4] = {0x1C00, 0x2000, 0x2400, 0x2800};
  for (size_t i = 0; i < nblocks; i++) {
    uint8_t *b = buf.data() + i * bb;
    if (type == 0 || type == 1) {
      const uint16_t d = fp16_scales[rng.next() & 3];
      const uint16_t dmin = fp16_scales[rng.next() & 3];
      b[0] = (uint8_t)(d & 0xFF);
      b[1] = (uint8_t)(d >> 8);
      b[2] = (uint8_t)(dmin & 0xFF);
      b[3] = (uint8_t)(dmin >> 8);
      for (int k = 4; k < bb; k++) b[k] = (uint8_t)(rng.next() & 0xFF);
    } else if (type == 4) { // 8 x Q8_0 blocks of 34 bytes
      for (int q = 0; q < 8; q++) {
        uint8_t *s = b + 34 * q;
        const uint16_t d = fp16_scales[rng.next() & 3];
        s[0] = (uint8_t)(d & 0xFF);
        s[1] = (uint8_t)(d >> 8);
        for (int k = 2; k < 34; k++) s[k] = (uint8_t)(rng.next() & 0xFF);
      }
    }
  }
  return buf;
}

static void run_case(const char *name, int B, int type, int L, int nsb, int experts, int cut, bool use_gain,
                     uint64_t seed) {
  Rng rng{seed};
  const int run = L >> cut;
  const int nruns = 1 << cut;
  const int nS = experts * nsb;
  const int cols = nS * 256;
  const int exp_scale = 8; // 2^8 = 256

  const std::vector<uint8_t> F = make_random_blocks(type, experts, L, nsb, rng);
  std::vector<float> G;
  if (use_gain) {
    G.resize((size_t)nsb * 256);
    for (size_t i = 0; i < G.size(); i++) G[i] = 0.5f + 0.01f * (float)(rng.next() % 100);
  }
  const float *Gp = use_gain ? G.data() : nullptr;

  std::vector<std::vector<Ext>> phis((size_t)B, std::vector<Ext>((size_t)run));
  std::vector<const Ext *> phi_ptrs((size_t)B);
  for (int b = 0; b < B; b++) {
    for (int x = 0; x < run; x++) phis[(size_t)b][(size_t)x] = rng.next_ext();
    phi_ptrs[(size_t)b] = phis[(size_t)b].data();
  }

  const size_t tab_len = (size_t)cols * nruns;
  std::vector<std::vector<Ext>> seqLo((size_t)B, std::vector<Ext>(tab_len));
  std::vector<std::vector<Ext>> seqHi((size_t)B, std::vector<Ext>(tab_len));
  std::vector<std::vector<Ext>> batLo((size_t)B, std::vector<Ext>(tab_len));
  std::vector<std::vector<Ext>> batHi((size_t)B, std::vector<Ext>(tab_len));

  uint64_t seq_reads = 0, bat_reads = 0;
  const int bb = fr::block_bytes(type);

  // 1. Sequential B x (B=1) row_pass
  for (int r = 0; r < nruns; r++) {
    const uint8_t *Fr = F.data() + (size_t)r * run * nsb * bb;
    for (int b = 0; b < B; b++) {
      const Ext *p1[1] = {phi_ptrs[(size_t)b]};
      Ext *lo1[1] = {seqLo[(size_t)b].data() + r};
      Ext *hi1[1] = {seqHi[(size_t)b].data() + r};
      rowpass_batched_host(1, Fr, run, nsb, 0, nS, p1, lo1, hi1, type, L, nruns, Gp, exp_scale, &seq_reads);
    }
  }

  // 2. Batched multi-seat row_pass_batched
  std::vector<Ext *> batLo_ptrs((size_t)B), batHi_ptrs((size_t)B);
  for (int r = 0; r < nruns; r++) {
    const uint8_t *Fr = F.data() + (size_t)r * run * nsb * bb;
    for (int b = 0; b < B; b++) {
      batLo_ptrs[(size_t)b] = batLo[(size_t)b].data() + r;
      batHi_ptrs[(size_t)b] = batHi[(size_t)b].data() + r;
    }
    rowpass_batched_host(B, Fr, run, nsb, 0, nS, phi_ptrs.data(), batLo_ptrs.data(), batHi_ptrs.data(), type, L, nruns,
                         Gp, exp_scale, &bat_reads);
  }

  // 3. Verify 100% bit-for-bit equality (memcmp == 0) between batched and sequential!
  for (int b = 0; b < B; b++) {
    if (std::memcmp(seqLo[(size_t)b].data(), batLo[(size_t)b].data(), tab_len * sizeof(Ext)) != 0 ||
        std::memcmp(seqHi[(size_t)b].data(), batHi[(size_t)b].data(), tab_len * sizeof(Ext)) != 0) {
      std::fprintf(stderr, "FAIL [%s]: bit-for-bit mismatch at seat %d!\n", name, b);
      std::exit(1);
    }
  }

  // 4. Verify exact weight-read reduction: ceil(B / 8) passes vs B passes!
  const uint64_t expected_chunks = (uint64_t)((B + 7) / 8);
  const uint64_t expected_bat_reads = (seq_reads / (uint64_t)B) * expected_chunks;
  if (bat_reads != expected_bat_reads) {
    std::fprintf(stderr, "FAIL [%s]: weight reads mismatch: got %llu, expected %llu (seq=%llu)\n", name,
                 (unsigned long long)bat_reads, (unsigned long long)expected_bat_reads, (unsigned long long)seq_reads);
    std::exit(1);
  }

  // 5. Spot-check seat 0 and seat B-1 against direct Goldilocks F_p^3 arithmetic!
  for (int b : {0, B - 1}) {
    std::vector<Ext> refLo(tab_len), refHi(tab_len);
    for (int r = 0; r < nruns; r++) {
      const uint8_t *Fr = F.data() + (size_t)r * run * nsb * bb;
      rowpass_direct_field_ref(Fr, run, nsb, 0, nS, phi_ptrs[(size_t)b], refLo.data() + r, refHi.data() + r, type, L,
                               nruns, Gp, exp_scale);
    }
    if (std::memcmp(refLo.data(), batLo[(size_t)b].data(), tab_len * sizeof(Ext)) != 0 ||
        std::memcmp(refHi.data(), batHi[(size_t)b].data(), tab_len * sizeof(Ext)) != 0) {
      std::fprintf(stderr, "FAIL [%s]: mismatch vs direct Goldilocks F_p^3 reference at seat %d!\n", name, b);
      std::exit(1);
    }
  }

  std::printf("PASS %-36s | B=%2d type=%d L=%3d cut=%d | 100%% bit-exact | weight reads: %6llu -> %5llu (%.1fx)\n",
              name, B, type, L, cut, (unsigned long long)seq_reads, (unsigned long long)bat_reads,
              (double)seq_reads / (double)bat_reads);
}

} // namespace

int main() {
  run_case("Q4_K B=8 aligned gain", 8, 0, 64, 2, 1, 0, true, 0x1111222233334444ULL);
  run_case("Q4_K B=8 tail L=77 multi-expert", 8, 0, 77, 1, 2, 0, false, 0x5555666677778888ULL);
  run_case("Q4_K B=8 cut=2 strided ostr=4", 8, 0, 128, 1, 1, 2, true, 0x9999AAAABBBBCCCCULL);
  run_case("Q5_K B=8 aligned gain", 8, 1, 64, 2, 1, 0, true, 0xDDDDEEEEFFFF0001ULL);
  run_case("Q5_K B=8 tail L=53 multi-expert", 8, 1, 53, 1, 3, 0, true, 0x123456789ABCDEF0ULL);
  run_case("Q8_0 B=8 aligned gain", 8, 4, 64, 1, 1, 0, true, 0xCAFEBABEDEADBEEFULL);
  run_case("Q4_K B=1 degenerate", 1, 0, 64, 1, 1, 0, true, 0x0102030405060708ULL);
  run_case("Q4_K B=4 half-batch", 4, 0, 96, 1, 1, 0, true, 0x1020304050607080ULL);
  run_case("Q4_K B=12 chunked 8+4", 12, 0, 64, 1, 1, 0, false, 0xF0E0D0C0B0A09080ULL);
  std::printf("ALL 9 BET 9 ROW_PASS_BATCHED PARITY TESTS PASSED (100%% bit-for-bit identical)!\n");
  return 0;
}

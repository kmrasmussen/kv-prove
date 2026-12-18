// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Terms: docs/glossary.md.

// Translates the linear equation that ends a sub-proof (for one part of the forward pass) from an
// `hd::Door` (prover/hiding/door.cuh) into a blk::ReqEquation (blocks/iop/req_rows.h) and closes
// the sub-proof's link with it (ChainRun::close(), prover/prover/chain_run.cuh). A `link`, or
// segment, is a sub-proof's part of a request's proof (blocks/iop/req.h).
//
// An hd::Term (prover/hiding/door_terms.cuh) is a committed array with pairs of vectors. Each
// hd::Pair (cv, L, c0, c1) becomes one blk::ReqTerm, with the weight cv[r] * L[c] on element (r, c)
// of the array, or 0 if c is outside [c0, c1). A ReqTerm takes each factor as a product form (two
// values for each bit of the index) or, for at most one of the two, as a written-out vector. L is
// written out, so the weights on the rows must be a product form, by Term::kind:
//   SYMBOLS   (symbols of three cells) the product of Term::point[j] over the row number's set bits
//   ELEMENTS  (elements of blk::E) the array has one row, with the weight 1
//   CELLS16   (16-bit cells) the form in Pair::form; stating none (PLAIN) is an internal error
// The form is compared with cv only for CELLS16, and only under the test variable
// CHAIN_CHECK_FORMS, which no test in this tree sets.
#pragma once
#include "hiding/door_values.cuh"
#include "hiding/door_vectors.cuh"
#include "parallel.h"
#include "prover/chain_host.cuh"
#include <algorithm>
#include <memory>
namespace hd {
static ChainHost *the_chain = nullptr;
static bool the_chain_puts_vectors = false; // set by link_frame() alone

// eq(point, .) as a product form. Coordinate 0 of the point belongs to the top bit of the index;
// blk::IndexWeights counts bits from the lowest.
static inline blk::IndexWeights chain_equality(const T *point_on_card, int bits) {
  std::vector<blk::E> point = chain_fetch(point_on_card, (size_t)bits, cudaStreamPerThread);
  std::reverse(point.begin(), point.end());
  return blk::IndexWeights::eq(point);
}
// The product form in which a set bit of the index has the factor point[j] and a clear bit the
// factor 1. Element 0 belongs to the top bit.
static inline blk::IndexWeights chain_set_bits(const T *point_on_card, int bits) {
  blk::IndexWeights w;
  w.hi = chain_fetch(point_on_card, (size_t)bits, cudaStreamPerThread);
  std::reverse(w.hi.begin(), w.hi.end());
  w.lo.assign(w.hi.size(), blk::E::one());
  return w;
}
// A written-out vector on the host: n entries from the GPU, with 0 outside [c0, c1).
static inline blk::IndexWeights chain_written(const T *on_card, size_t n, size_t c0, size_t c1) {
  auto v = std::make_shared<std::vector<blk::E>>(chain_fetch(on_card, n, cudaStreamPerThread));
  for (size_t c = 0; c < n; c++)
    if (c < c0 || c >= c1) (*v)[c] = blk::E::zero();
  return blk::IndexWeights::written(v);
}
// The same on the GPU, one thread for each entry: the launch must cover n, which is not checked.
__global__ static void k_door_factor(T *to, const T *from, size_t n, size_t c0, size_t c1) {
  const size_t c = (size_t)blockIdx.x * blockDim.x + threadIdx.x;
  if (c < n) to[c] = c >= c0 && c < c1 ? from[c] : T{};
}
// Sets w to a pair's weights on the R rows of its array, from Pair::form. Returns false for PLAIN.
static inline bool chain_rows_of(const Pair &p, size_t R, blk::IndexWeights &w) {
  const unsigned row_bits = blk::ceil_log2(R);
  if (p.form == EQUALITY) {
    BLK_REQUIRE(p.bits >= 0 && (unsigned)p.bits <= row_bits && (p.first >> p.bits << p.bits) == p.first && p.first < (size_t(1) << row_bits),
                "door: an equality vector's block is not aligned or lies beyond the array's rows");
    w = chain_equality(p.point, p.bits);
    for (unsigned t = (unsigned)p.bits; t < row_bits; t++) {  // the bits above pick the block
      const bool one = (p.first >> t) & 1;
      w.lo.push_back(one ? blk::E::zero() : blk::E::one()), w.hi.push_back(one ? blk::E::one() : blk::E::zero());
    }
    return true;
  }
  if (p.form == ONES) {
    w = blk::IndexWeights();
    w.lo.assign(row_bits, blk::E::one()), w.hi.assign(row_bits, blk::E::one());
    return true;
  }
  if (p.form == SET_BITS) {
    BLK_REQUIRE(p.bits >= 0 && (unsigned)p.bits == row_bits, "door: a product over the set bits has not one factor for each bit of the row's number");
    w = chain_set_bits(p.point, p.bits);
    return true;
  }
  return false;
}
static inline blk::E chain_weight_at(const blk::IndexWeights &w, size_t r) {
  blk::E x = blk::E::one();
  for (size_t t = 0; t < w.lo.size(); t++) x *= ((r >> t) & 1) ? w.hi[t] : w.lo[t];
  return x;
}

// The closing function, which hd::close() calls; the frame is a request's proof outside its
// sub-proofs (blocks/iop/req.h). who and g name the sub-proof in printed lines. tr must be the
// request's transcript (a hash chain: blocks/chain/chain.h), or the process exits with code 4.
// D's vectors must be filled before the call, by work that is complete or queued on this thread's
// cudaStreamPerThread; this is not checked. Returns 0, or 4 after printing an error.
//
// A term's array is found in the layout by the link that committed it and its name there, Term::nm:
// "M<mu>" for a symbol matrix (prover/prover/chain_frame.cuh), "U3", "ZZ", "BZ"
// (prover/prover/chain_moments.cuh). A foreign matrix, one that an earlier link committed, takes
// both from ChainLink::reads: the n-th foreign term of D.t uses the n-th entry (a convention of
// this file; Prover::chain_make() gives a link at most one entry). The first D.ns entries of D.LS0
// are the coefficients on the link's mask row, whose entry i masks the sub-proof's scalar i.
// ReqEquation::target is not set: the prover computes no constant, and the fold in
// ChainRun::close() takes its starting claim from its own first round, that is, from the committed
// arrays (under the test variable CHAIN_ROW_VALUE, from the equation's value on them).
static int close_by_frame(const Door &D, Tr *tr, const char *who, int g) {
  ChainHost &C = *the_chain;
  if (D.link < 0 || D.link >= C.links()) {
    printf("internal error: door: %s %d: the link number is not set or is out of range\n", who, g);
    return 4;
  }
  C.hold_the_transcript(tr);
  C.request->take_back(); // the hash chain returns to the host: no more sub-proof challenges
  sc_door::cheat_say_seen(who, g); // a test hook: empty in this repository
  const ChainLink &L = C.plan[D.link];
  blk::ReqEquation eq;
  size_t foreign_seen = 0, pairs = 0;
  // The pairs' vectors L stay on the GPU: each pair gets a range of the link's one buffer
  // (ChainRun::take_factors()), a copy of L with zeros outside [c0, c1). Two exceptions go to the
  // host:
  // (1) A term on an array whose oracle message (rows sent together as Merkle roots) is still kept
  //     after this link, because a later link reads it (ReqTerm::born + ReqMessage::life > this
  //     link, which the public shape decides). The closing does not fold such a term but passes it
  //     on into the next link (blocks/iop/fold.h), where the factor is read again after
  //     ChainRun::close() has released this link's buffer. The room that such pairs leave unused at
  //     the buffer's end is not initialised; no term points into it, but CardFold::make_forms()
  //     (prover/engine/fold.cuh) can copy it.
  // (2) Every term, under the test variable CHAIN_L_ON_HOST. With the same private randomness both
  //     ways must give the same proof, byte for byte; no test in this tree sets the variable.
  const bool all_on_host = TESTENV("CHAIN_L_ON_HOST") != nullptr;
  size_t room = 0, held_elements = 0, host_elements = 0, d2h_elems = D.ns;
  if (!all_on_host)
    for (const Term &x : D.t) room += x.K * x.v.size();  // room for every pair

  // Bet 1: Pass 1 validates all terms/pairs on the host and computes the exact pinned D2H staging
  // size so Pass 2 can overlap all async D2H copies on C.d2h.d2h_stream with k_door_factor kernels
  // on cudaStreamPerThread, synchronizing ONCE on d2h_done instead of per-pair stream stalls.
  struct PendingPair {
    size_t born = 0;
    std::string array;
    bool col_on_host = false;
    size_t col_off = 0, col_n = 0, c0 = 0, c1 = 0;
    const T *col_dev = nullptr;
    blk::IndexWeights col_gpu;
    int kind = 0;
    int form = 0;
    size_t row_off = 0, row_n = 0, row_R = 0, first = 0;
    const T *row_dev = nullptr;
    const T *cv = nullptr;
    std::string nm;
  };
  std::vector<PendingPair> pending;
  std::vector<std::string> names; // for a test's files: each term's array as the frame has it: "<the link that committed it>:<its name there>"
  for (const Term &x : D.t) {
    size_t born = (size_t)D.link;
    std::string arr_name = x.nm;
    if (x.foreign) {
      if (foreign_seen >= L.reads.size()) {
        printf("door: the link %s reads no array of an earlier link for the matrix %s, which another sub-proof committed\n", L.name.c_str(),
               x.nm.c_str());
        return 4;
      }
      born = (size_t)L.reads[foreign_seen].first, arr_name = L.reads[foreign_seen].second;
      foreign_seen++;
    }
    names.push_back(std::to_string(born) + ":" + arr_name);
    const blk::ReqArray *const array = C.fixed.layout.find(born, arr_name);
    if (!array) {
      printf("internal error: door: %s %d: the layout has no array %s of link %zu\n", who, g, arr_name.c_str(), born + 1);
      return 4;
    }
    const bool still_kept = born + C.fixed.shape.link[born].messages[array->message].life > (size_t)D.link;
    const unsigned row_bits = blk::ceil_log2(x.R);
    for (const Pair &p : x.v) {
      PendingPair pp;
      pp.born = born;
      pp.array = arr_name;
      pp.col_n = x.K;
      pp.c0 = p.c0;
      pp.c1 = p.c1;
      pp.col_dev = p.L;
      pp.col_on_host = (!room || still_kept || !x.K);
      if (pp.col_on_host) {
        d2h_elems += x.K;
        host_elements += x.K;
      }
      pp.kind = x.kind;
      pp.form = p.form;
      pp.row_R = x.R;
      pp.first = p.first;
      pp.cv = p.cv;
      pp.nm = x.nm;
      if (x.kind == SYMBOLS) {
        pp.row_n = (size_t)x.nb;
        pp.row_dev = x.point;
        d2h_elems += pp.row_n;
      } else if (x.kind == ELEMENTS) {
        pp.row_n = 0;
      } else if (p.form == EQUALITY) {
        BLK_REQUIRE(p.bits >= 0 && (unsigned)p.bits <= row_bits && (p.first >> p.bits << p.bits) == p.first && p.first < (size_t(1) << row_bits),
                    "door: an equality vector's block is not aligned or lies beyond the array's rows");
        pp.row_n = (size_t)p.bits;
        pp.row_dev = p.point;
        d2h_elems += pp.row_n;
      } else if (p.form == ONES) {
        pp.row_n = 0;
      } else if (p.form == SET_BITS) {
        BLK_REQUIRE(p.bits >= 0 && (unsigned)p.bits == row_bits, "door: a product over the set bits has not one factor for each bit of the row's number");
        pp.row_n = (size_t)p.bits;
        pp.row_dev = p.point;
        d2h_elems += pp.row_n;
      } else {
        // A pair without a form could go as one term for each row, which is correct but costly.
        // Measured on a small request's passes: 90 s and 46 GB of host memory with one term for
        // each row of the approximate range check's pairs, 3 s and 1.4 GB with their product forms.
        // The two builds differed in other ways too; no run has changed this alone.
        printf("internal error: door: %s %d: array %s: a pair states no product form for its weights on the rows (hd::Pair::form)\n", who, g, x.nm.c_str());
        return 4;
      }
      pending.push_back(std::move(pp));
      pairs++;
    }
  }

  T *const factors = room ? C.request->take_factors(room) : nullptr;
  // Pass 2: Launch all k_door_factor kernels on cudaStreamPerThread while asynchronously copying
  // all host-bound vectors, row product-form points, and D.LS0 masks into pinned host memory on
  // C.d2h.d2h_stream.
  C.d2h.begin_batch(cudaStreamPerThread, d2h_elems);
  for (PendingPair &pp : pending) {
    if (pp.col_on_host || !factors) {
      pp.col_on_host = true;
      pp.col_off = C.d2h.enqueue(pp.col_dev, pp.col_n);
    } else {
      k_door_factor<<<(unsigned)((pp.col_n + 255) / 256), 256, 0, cudaStreamPerThread>>>(factors + held_elements, pp.col_dev, pp.col_n, pp.c0, pp.c1);
      CK(cudaGetLastError());
      pp.col_gpu = blk::IndexWeights::held_by_engine(C.request->factors_table(), held_elements, pp.col_n, room);
      held_elements += pp.col_n;
    }
    if (pp.row_n > 0) pp.row_off = C.d2h.enqueue(pp.row_dev, pp.row_n);
  }
  const size_t masks_off = C.d2h.enqueue(D.LS0, D.ns);
  C.d2h.finish_batch();

  // Pass 3 (Bet 7): Assemble blk::ReqEquation from the double-buffered pinned host staging buffer
  // in parallel across blk::VerifyPool (bit-for-bit identical to synchronous chain_fetch),
  // overlapping CPU framing with k_door_factor execution on GPU.
  const bool check_forms = TESTENV("CHAIN_CHECK_FORMS") != nullptr;
  eq.terms.resize(pending.size());
  auto assemble_one = [&](size_t idx, bool parallel_inner) {
    PendingPair &pp = pending[idx];
    blk::ReqTerm t;
    t.born = pp.born;
    t.array = std::move(pp.array);
    t.scale = blk::E::one();
    if (pp.col_on_host) {
      auto v = std::make_shared<std::vector<blk::E>>(pp.col_n);
      const T *src = C.d2h.at(pp.col_off);
      if (parallel_inner && pp.col_n >= 4096) {
        blk::parallel_for_range(pp.col_n, 4096, [&](size_t lo, size_t hi) {
          for (size_t c = lo; c < hi; c++)
            (*v)[c] = (c < pp.c0 || c >= pp.c1) ? blk::E::zero() : chain_element(src[c]);
        });
      } else {
        for (size_t c = 0; c < pp.col_n; c++)
          (*v)[c] = (c < pp.c0 || c >= pp.c1) ? blk::E::zero() : chain_element(src[c]);
      }
      t.on_columns = blk::IndexWeights::written(v);
    } else {
      t.on_columns = std::move(pp.col_gpu);
    }
    if (pp.kind == SYMBOLS) {
      blk::IndexWeights w;
      w.hi.resize(pp.row_n);
      const T *src = C.d2h.at(pp.row_off);
      for (size_t i = 0; i < pp.row_n; i++) w.hi[pp.row_n - 1 - i] = chain_element(src[i]);
      w.lo.assign(pp.row_n, blk::E::one());
      t.on_rows = std::move(w);
    } else if (pp.kind == ELEMENTS) {
      t.on_rows = blk::IndexWeights::eq({});
    } else {
      const unsigned row_bits = blk::ceil_log2(pp.row_R);
      if (pp.form == EQUALITY) {
        std::vector<blk::E> point(pp.row_n);
        const T *src = C.d2h.at(pp.row_off);
        for (size_t i = 0; i < pp.row_n; i++) point[pp.row_n - 1 - i] = chain_element(src[i]);
        t.on_rows = blk::IndexWeights::eq(point);
        for (unsigned bit = (unsigned)pp.row_n; bit < row_bits; bit++) {
          const bool one = (pp.first >> bit) & 1;
          t.on_rows.lo.push_back(one ? blk::E::zero() : blk::E::one());
          t.on_rows.hi.push_back(one ? blk::E::one() : blk::E::zero());
        }
      } else if (pp.form == ONES) {
        t.on_rows = blk::IndexWeights();
        t.on_rows.lo.assign(row_bits, blk::E::one());
        t.on_rows.hi.assign(row_bits, blk::E::one());
      } else { // SET_BITS
        blk::IndexWeights w;
        w.hi.resize(pp.row_n);
        const T *src = C.d2h.at(pp.row_off);
        for (size_t i = 0; i < pp.row_n; i++) w.hi[pp.row_n - 1 - i] = chain_element(src[i]);
        w.lo.assign(pp.row_n, blk::E::one());
        t.on_rows = std::move(w);
      }
    }
    eq.terms[idx] = std::move(t);
  };
  if (!check_forms && pending.size() >= 8 && blk::verify_threads() > 1) {
    blk::parallel_for_range(pending.size(), 4, [&](size_t lo, size_t hi) {
      for (size_t idx = lo; idx < hi; idx++) assemble_one(idx, false);
    });
  } else {
    for (size_t idx = 0; idx < pending.size(); idx++) {
      assemble_one(idx, !check_forms);
      if (check_forms && pending[idx].kind != SYMBOLS && pending[idx].kind != ELEMENTS) {
        const PendingPair &pp = pending[idx];
        const std::vector<blk::E> cv = chain_fetch(pp.cv, pp.row_R, cudaStreamPerThread);
        for (size_t r = 0; r < pp.row_R; r++)
          if (!(chain_weight_at(eq.terms[idx].on_rows, r) == cv[r])) {
            printf("internal error: door: %s %d: array %s: the product form (kind %d) that a pair states for its weights on the rows differs from the vector at row %zu\n",
                   who, g, pp.nm.c_str(), pp.form, r);
            return 4;
          }
      }
    }
  }
  if (TESTENV("CHAIN_TIMES"))
    printf("# chain: link %d: the door: %zu arrays, %zu pairs; of their written-out vectors %zu elements stay on the GPU, %zu go to the host\n", D.link + 1, D.t.size(), pairs,
           held_elements, host_elements);
  if (const char *folder = the_chain_puts_vectors ? TESTENV("CHAIN_PUT_VECTORS") : nullptr) {
    // A test variable: the name of an existing directory. Only for runs on synthetic weights, and
    // of one request: the files are created, never overwritten, so a second request, or a second run
    // into the same directory, ends with the internal error below. The files stay on the machine.
    //   <folder>/link_<N>.vectors: the link's coefficient vectors. The verifier computes them by
    //     separate code, and a test build of it (not part of this repository) compares the two results, entry by entry
    //     (prover/hiding/door_vectors.cuh; verifier/tests/coefficient_vectors.h).
    //   <folder>/link_<N>.values: each pair's virtual row, the sum over r of cv[r] * row r of the
    //     committed array (computed from the cells at Term::data), and the first D.ns entries of
    //     the link's mask row: data of the request and the model, and private randomness. With them
    //     that build lists which single claims of a malicious prover's link are false
    //     (prover/hiding/door_values.cuh; verifier/tests/claims_report.h).
    // TESTENV() reads no variable in a production build (`SERVING_BUILD`). Prover::read_isk()
    // rejects this variable at start-up unless the weights are synthetic and the seed is a test
    // seed (made_up_under_a_tests_seed()). Nothing is written here unless link_frame(), the only
    // function that installs this closing function, was told that both hold.
    CK(cudaStreamSynchronize(cudaStreamPerThread));
    const std::string stem = std::string(folder) + "/link_" + std::to_string(D.link + 1);
    std::vector<T> mask_row(D.ns);
    if (D.ns) CK(cudaMemcpy(mask_row.data(), L.masks, D.ns * sizeof(T), cudaMemcpyDeviceToHost));
    for (const char *kind : {".vectors", ".values"}) {
      const std::string path = stem + kind;
      FILE *o = fopen(path.c_str(), "wbx"); // x: create, or fail if anything has the name, a symbolic link included
      if (o && kind[2] == 'e') put_door_vectors(o, door_vectors(D.t, &names));
      if (o && kind[2] == 'a') put_door_values(o, door_values(D.t, ERAD, &names), mask_row);
      if (!o || fclose(o) != 0) {
        printf("internal error: door: %s %d: the test's file %s cannot be created (it must not exist yet), or was not written whole\n", who, g, path.c_str());
        return 4;
      }
    }
  }
  eq.on_masks.resize(D.ns);
  if (D.ns) {
    const T *msrc = C.d2h.at(masks_off);
    blk::parallel_for_range(D.ns, 4096, [&](size_t lo, size_t hi) {
      for (size_t i = lo; i < hi; i++) eq.on_masks[i] = chain_element(msrc[i]);
    });
  }
  C.request->close(std::move(eq));
  return 0;
}
// Installs close_by_frame() as hd::close_fn and keeps C's address. puts_vectors: whether
// CHAIN_PUT_VECTORS may write its files in this process; Prover::chain_make() passes
// made_up_under_a_tests_seed() (prover/common/made_up_alone.h).
static inline void link_frame(ChainHost &C, bool puts_vectors) {
  the_chain = &C;
  the_chain_puts_vectors = puts_vectors;
  close_fn = close_by_frame;
}
} // namespace hd

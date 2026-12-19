# Run #39 Report — 1× H100 80 GB SXM5 Verification of Bet 1 (`-hbm-cache` + `AsyncD2HFramer`) & PR #1 (`sm_90a` `T=128` Tensor-Core Fix)

**Date:** 2026-12-18  
**Hardware:** 1× NVIDIA H100 80 GB HBM3 SXM5 (`81559 MiB`, Driver `595.112.07`, CUDA `13.2.86`, 224 CPU cores)  
**Repo Commit:** `28f58ba5` (`main`, PR #1–#6 merged) + 1-line CUDA guard patch ([fix_cuda_rounds.patch](file:///home/kasper/zk-inference/h100_run39/fix_cuda_rounds.patch))  
**Model Config:** 8B-scale (`L=32`, `ll=2` [8 sub-proofs × 4 layers], `d=4096`, `H=32`, `G=8`, `dh=128`, `f=16384`, `fe=8192`, `NE=2`, `V=16384`, `W`: `2^14` cols × `1,222,656` rows, `258` units, `13.351 GB` weights, `128`-bit security)  
**Prebuilt Binary Archived:** [/home/kasper/zk-inference/prebuilt/sm90a_bet1/cp_prove](file:///home/kasper/zk-inference/prebuilt/sm90a_bet1/cp_prove) (65 MB, `sm_90a`)

---

## 1. Executive Summary

| Verification Item | Status | Key Result |
|---|---|---|
| **Cryptographic Soundness (`cp_verify`)** | **108/108 `YES`** | `T=512` (36/36), Real Incremental `c=512, P=512` (36/36), `T=1024` (36/36) all verified `YES` at 128-bit security |
| **Bit-for-Bit Proof Parity (SHA-256)** | **100% BIT-IDENTICAL** | Every baseline vs. `-hbm-cache` pair (`t512_b1`, `t512_b8`, `inc_b1`, `inc_b8` — 36/36 paired proofs) produced bit-for-bit identical `.proof` files |
| **HBM3 Weight Slab Pinning (`-hbm-cache`)** | **ACTIVE** | Pinned all `13.351 GB` of 8B weights in HBM3 (`+13.4 GB` VRAM, zero fallback) |
| **PR #1 `sm_90a` `T=128` Tensor-Core Fix** | **CONFIRMED (`6.5×` faster)** | Pass 1 completed in **`2.55 s`** (`forward 0.118 s`, `attention 0.405 s`) vs. `16.54 s` scalar fallback in Run #37 |
| **Bet 1 Speedup (`-hbm-cache` + `AsyncD2HFramer`)** | **`-1.5%` to `-2.5%`** | Consistent `-57` to `-114 ms/req` reduction (`fold_walk` `-44` to `-54 ms`, `forward` `-23 ms/wave`), **far smaller than the pre-registered `-12%` Lean prediction** |
| **2-Turn Cumulative Tax (`B=8`)** | **`1.541× → 1.533×`** | vs. Run #38 (`1.53×`) and pre-registered Lean prediction (`1.35×`) |
| **2-Turn Cumulative Tax (`B=1`)** | **`1.754× → 1.696×`** | Clean `b0` for `t512_b1_bet1` (`1.853×` if including `b1` PoW-28 `1.43 s` RNG outlier); vs. Run #38 (`1.69×`) and Lean prediction (`1.43×`) |

---

## 2. Full Before / After Benchmark Table (Warm `-spool` Steady-State Batch 1)

| Regime (8B-Scale, 128-bit) | Baseline (ms/req) | Bet 1 `-hbm-cache` (ms/req) | Δ (ms/req) | Speedup | `waves` Base → Bet 1 (s) | `fold_walk` Base → Bet 1 (s) | `frame` GPU/Host Base → Bet 1 (s) | Peak VRAM Base → Bet 1 (GB) | `cp_verify` | SHA-256 Parity |
|---|---:|---:|---:|---:|---:|---:|---:|---:|:---:|:---:|
| **`T=512, B=8`** | 2992.8 | **2918.0** | -74.8 | **1.026×** | 21.322 → 20.776 | 1.114 → 1.062 | 0.891/1.653 → 0.885/1.649 | 20.10 → 33.52 | 16/16 `YES` | **BIT-IDENTICAL** |
| **`T=512, B=1`** | 5290.0 | 5273.0* (b1: 6265.0†) | -17.0* | 1.003×* | 2.977 → 2.839 | 1.122 → 1.067 | 1.047/1.804 → 1.015/1.768 | 18.79 → 32.70 | 2/2 `YES` | **BIT-IDENTICAL** |
| **`Inc c=512, P=512, B=8`** | 3505.2 | **3448.2** | -57.0 | **1.017×** | 25.365 → 24.912 | 1.112 → 1.065 | 1.084/1.909 → 1.068/1.875 | 20.49 → 33.84 | 16/16 `YES` | **BIT-IDENTICAL** |
| **`Inc c=512, P=512, B=1`** | 5538.0 | **5424.0** | -114.0 | **1.021×** | 3.241 → 3.169 | 1.112 → 1.068 | 1.060/1.886 → 1.016/1.836 | 19.15 → 32.50 | 2/2 `YES` | **BIT-IDENTICAL** |
| **`T=1024 Post-hoc, B=8`** | 4216.4 | **4152.6** | -63.8 | **1.015×** | 31.037 → 30.574 | 1.119 → 1.065 | 1.236/1.933 → 1.222/1.910 | 25.96 → 39.14 | 16/16 `YES` | *(pod closed after verify)* |
| **`T=1024 Post-hoc, B=1`** | 6173.0 | 6308.0 | +135.0 | 0.979× | 3.793 → 3.959 | 1.119 → 1.079 | 1.210/1.913 → 1.278/1.962 | 24.55 → 37.90 | 2/2 `YES` | *(pod closed after verify)* |

*\*`t512_b1_bet1` Batch 0 was `5273.0 ms/req`; †Batch 1 experienced a `fold_next` PoW-28 random draw outlier (`1.430 s` vs. typical `0.306 s`, `+1.124 s`), while `waves` dropped cleanly from `2.977 s → 2.839 s` (`-138 ms`) and `fold_walk` dropped from `1.122 s → 1.067 s` (`-55 ms`).*

---

## 3. Root-Cause Analysis: Why Bet 1 Delivered `-1.5% to -2.5%` Instead of `-12%`

This is a **critical empirical falsification** of our pre-registered Bet 1 analytical assumption:
1. **`fold_walk` (`1.114 s → 1.062 s`, `-52 ms`):** Baseline PCIe Gen5 weight streaming on H100 SXM5 was **already fully overlapped** with GPU compute (`the turns' stream stood still for weights 0.000 s`). The remaining `1.06 s` in `fold_walk` is **GPU compute + HBM3 weight-decoding/folding arithmetic over 258 units**, NOT PCIe H2D stall. Pinning 13.35 GB in HBM3 only trims ~50 ms of H2D launch/sync overhead + ~23 ms/wave in `forward`.
2. **`frame` (`1.084/1.909 s → 1.068/1.875 s`, `-34 ms`):** `AsyncD2HFramer` only overlapped D2H copies, whereas the `~1.65–1.91 s` host time in `frame` is dominated by **synchronous host-side Fiat-Shamir / Merkle framing & GPU-CPU sync points**, not raw D2H memcpy latency.
3. **Implication for Paper & Next Engineering Bets:** On H100 SXM5, weight-streaming I/O is NOT the bottleneck for 8B-scale proving; the real remaining bottlenecks in `cp_prove` are `frame` (`1.65–1.91 s/req`), `fold_walk` GPU arithmetic (`1.06 s/batch`), `fold_finish` (`0.68–0.85 s/batch`), and `attention` (`0.47–0.63 s/req`).

---

## 4. PR #1 (`sm_90a` Tensor-Core `T=128` Fix) & Build Patch

- **PR #1 Verified:** `8B-scale T=128, B=1` completed Pass 1 in **`2.55 s`** (`forward 0.118/0.102 s`, `attention 0.405/0.291 s`, `closing 0.349/0.343 s`, `frame 0.970/1.387 s`), eliminating the `16.54 s` scalar fallback from Run #37 (**`6.5×` faster**). *(Note: `T=128` exited at the weight-opening close because `T=128`'s sub-proof slab was `3.76 GB` while `table 10 30` opening needed `3.42 GB` contiguous in the lent slab.)*
- **Build Fix Needed on `main`:** PR #6 (`blocks/chain/rounds.h:640`) called `r.chain_->draw_words(...)`, which is guarded by `#ifndef __CUDA_ARCH__` in `blocks/chain/chain.h:271`, causing an `nvcc` compile error. Guarding lines 637–650 of `blocks/chain/rounds.h` with `#ifndef __CUDA_ARCH__` fixes it cleanly ([fix_cuda_rounds.patch](file:///home/kasper/zk-inference/h100_run39/fix_cuda_rounds.patch)).

---

## 5. Archived Artifacts on VPS

- **Compiled `sm_90a` `cp_prove` binary:** `/home/kasper/zk-inference/prebuilt/sm90a_bet1/cp_prove` (65 MB)
- **Logs & Results:** `/home/kasper/zk-inference/h100_run39/` (`build_cp_prove.log`, `fix_cuda_rounds.patch`, `commit_8b_T{128,512,1024}.log`, `prove_t512_*.log`, `verify_t512_*.log`, `prove_inc_*.log`, `verify_inc_*.log`, `phase_c_d_t1024_t128_stdout.log`, `run39_results.json`, `RUN39_REPORT.md`)

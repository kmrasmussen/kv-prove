# H100 80 GB SXM5 (`sm_90a`) Engineering Lab Notebook

> **Scope:** Internal research & engineering knowledge base compiling everything empirically learned from running FlashProve (`cp_commit` / `cp_prove` / `cp_verify`) and KV-Prove on real 1× NVIDIA H100 80 GB HBM3 SXM5 (`sm_90a`) silicon (**Runs #37–#39**).  
> **Companion Notebook:** [`RTX4090_LAB_NOTEBOOK.md`](./RTX4090_LAB_NOTEBOOK.md) (Runs #21–#36 on `sm_89`).  
> **Primary Run Reports:** [`Run #37 (Llama-8B Baseline & Lean Validation)`](./gpu_runs/2026-12-18_h100_sxm5_headline_run37.md) | [`Run #38 (Llama-8B Incremental, Tamper, T=2048 & Llama-1B Cross-GPU)`](./gpu_runs/2026-12-18_h100_sxm5_incremental_run38.md) | [`Run #39 Raw Data (Bet 1 HBM3 Cache + Async D2H)`](./gpu_runs/h100_run39/run39_results.json)

**Last updated:** 2026-12-18  
**Branch:** `origin/kv-prove-docs`  
**Code Baseline:** `origin/main @ 577d9cd7` (includes PR #39 calibrated Lean cost model, PR #40, and PR #41 full rectangular `c × (P+c)` attention WHIR sumcheck)

---

## 1. Hardware, Prebuilt Binaries & Pod Operations

| Resource / Spec | Measured / Observed Value | Operational Impact & Source |
|---|---|---|
| **GPU Silicon** | NVIDIA H100 80GB HBM3 SXM5 (`sm_90a`, Hopper), **132 SMs**, **85.02 GB** (`81,559 MiB`) HBM3, **3.35 TB/s**, **1980 MHz** max SM clock | Driver `595.112.07`, CUDA `13.2.86` (RunPod SXM5 pods in [Run #37](./gpu_runs/2026-12-18_h100_sxm5_headline_run37.md) & [Run #38](./gpu_runs/2026-12-18_h100_sxm5_incremental_run38.md)). |
| **Shared Memory (`sm_90a`)** | **228 KiB** dynamic SMEM per SM (no `-DFP_COMPACT_SMEM_96K` needed) | Native Hopper build runs all FlashProve kernels without compact-SMEM spills; `compiler_sample` passes **`324/324`** GPU=CPU self-check ([Run #37](./gpu_runs/2026-12-18_h100_sxm5_headline_run37.md)). |
| **Host Resources** | **208–224 vCPUs**, **1.4–2.0 TiB** host RAM, **50 GB** `/workspace` overlay | `Llama-8B` weights (`13.351 GB` pinned host RAM) load in **`1.2–1.4 s`**. Watch `/workspace` 50 GB cap: delete previous `ivk_*`/`isk_*` dirs between `cp_commit` runs. |
| **Prebuilt `sm_90a` Archive** | `/home/kasper/zk-inference/prebuilt/sm90a/` on VPS (`cp_commit` 20 MB, `cp_prove` 65 MB, `cp_verify` 2.7 MB) | **Zero-compile pod startup (~15 s SCP):** Dynamically links cleanly against standard RunPod CUDA 13.2 images (`libcublas.so.13`, `libcudart.so.13`), cutting pod setup from ~12 min to <1 min ([Run #38](./gpu_runs/2026-12-18_h100_sxm5_incremental_run38.md)). |
| **Zero-Loss Mirroring Rule** | Immediate `scp` of raw logs after every step to `/home/kasper/zk-inference/h100_runXX/logs/` | Protected 100% of Run #37 binaries & 12 logs when RunPod terminated the pod at 42 min; enabled Run #38 to finish in ~26 min end-to-end. |

---

## 2. Policy, Memory & CLI Engineering Lessons (Runs #37–#38)

1. **`table 10 30` 3.422 GB Contiguous Opening Block Floor (`T=128, 256` on `Llama-8B` — Run #37):**
   - With `table 10 30 134217728 8388607 0 14` (`W = 2^14 × 1,200,128`, `group folded 1 24 22`), the opening library requests a contiguous `3.422 GB` block from `slab_without_it()`. At `Llama-8B T=128` and `T=256`, total sub-proof slab is only `3.49–4.56 GB`, causing a slab allocation failure, whereas `T=512` (`21.1 GB` peak VRAM) and `T=1024` (`29.8 GB` peak VRAM) clear it cleanly.
2. **`forward.cuh:215` `T < 256` Scalar GEMM Fallback on `sm_90a` (Run #37):**
   - Our PR #35 lowering of the cuBLAS INT8 Tensor Core threshold from `T < 256` to `T < 16` was guarded under `#ifdef FP_COMPACT_SMEM_96K` (defined on `sm_89`, **not** on native `sm_90a`). Consequently, `Llama-8B T=128` on H100 hit `forward = 16.54 s` (scalar fallback), whereas `T=256` engaged native Hopper INT8 Tensor Cores immediately (`forward = 134 ms` — **`123×` faster**!).
   - **Actionable Fix:** Remove the `#ifdef FP_COMPACT_SMEM_96K` guard around `T >= 16` in `prover/common/blas.h` / `forward.cuh` so Hopper `sm_90a` also gets native INT8 Tensor Cores for `T = 64, 128` chunks!
3. **`KCAP = 8191` Folded Matrix Column Cap at `T_kv = 1536` (`NAf=3` vs. `NAf=6` — Run #38):**
   - `vf_smallness_packing.h:21` enforces `KCAP = 8191` columns per folded matrix (`hid-k-range`). Under `Llama-8B c=512` with `lmaf=16, NAf=3` (sized for `T=512`), Turn 1 (`P=0 → T_kv=512`) and Turn 2 (`P=512 → T_kv=1024`) pass cleanly (`YES`), while Turn 3 (`P=1024 → T_kv=1536`) expands the rectangular attention matrix to `10,560 > 8191` columns (`prove_8b_inc_t2_P1024.log`).
   - **Actionable Rule:** Size the single shared commitment's `lmaf/NAf` for the maximum target `T_kv` (e.g., `lmaf=17, NAf=6, NAd=2, NAs=2`, as verified in `cfg_8b_T2048`), keeping folded columns `<= 5,280 <= 8191` across all turns `T_kv <= 2048`.
4. **Standard Parameter Form `rotary-table` Hard Cap (`lt <= 10`, i.e. `T <= 1024` — Run #38):**
   - `verifier/docs/parameter-file.md:316` restricts standard-form RoPE tables to `lt <= 10` (`T <= 1024`) to guarantee cross-libm rounding stability (`scales/tests/table_ties.py`). Thus unmodified FlashProve **cannot** issue a standard-form `YES` proof at `T=2048` (`cp_commit` refuses with `cp-commit-not-standard`, and `-test-bits 127` caps `cp_verify` at `status=14 NOT-A-VERIFICATION`).
   - **Paper Significance:** Incremental KV-Prove (`c <= 1024`) naturally keeps every turn inside FlashProve's `lt <= 10` standard-form envelope while proving `T_kv > 1024` contexts!
5. **Memory Layout, Spool Hygiene & `-kv-out-hash` Binding (Runs #37–#38):**
   - Always pass `-memory layer-rebuilt=2,tail-rebuilt=2` on H100 `Llama-8B` (`21.1–22.8 GB` at `T=512`, `29.8–31.1 GB` at `T=1024`, `48.7 GB` at `T=2048`).
   - For `-spool`: the spool root, `in/`, and `out/` must all be `chmod 700`, and requests must be submitted via `python3 driver/spool.py lay <spool> <req>` (64-hex-digit BLAKE2b filenames + 32 random trailing bytes). Record the printed request ID → `.req` mapping for `cp_verify` since `cp_prove` consumes `in/`.
   - Whenever `cp_prove` is given `-kv-out <ckpt.bin>`, it binds `H_kv_out` into `FirstQuery` and prints `measure: kv_out P=... hash=<64hex>`; `cp_verify` **must** receive `-kv-out-hash <64hex>` (omitting it fails immediately at the first PoW nonce with `NO: proof-refused`).
   - For active tamper tests (`KV_TAMPER_PREFIX_K=1`, `KV_TAMPER_O_NEW=1`), `isk.txt` must contain `seed test` and `seed.bin` must be a plain file (`0600`, no symlinks, inside a `0700` `-isk` dir).

---

## 3. Complete H100 SXM5 Empirical Matrix (Runs #37 & #38)

### 3.1 `Llama-8B` (`L=32, d=4096, f=16384`, `sec 128`, `table 10 30`, `cp_commit = 150–174 s`)

| Run & Config | Mode | `P → T_kv` | `waves` (s) | Per-Req Total | Peak VRAM | Proof Size | `cp_verify -j 16` | Verdict & Log |
|---|---|---|---:|---:|---:|---:|---:|---|
| **Run #37 `T=512, B=1`** | Warm `-spool` | `0 → 512` | `2.804` | **`5.094 s`** | `21.12 GB` | `10.65 MiB` | `13.02 s` | **YES** ([`prove_8b_T512_spool_B1.log`](./gpu_runs/h100_run37/prove_8b_T512_spool_B1.log)) |
| **Run #37 `T=512, B=8`** | Warm `-spool` | `0 → 512` | `22.261` (`2.783/r`) | **`3.180 s/req`** | `22.50 GB` | `10.66 MiB` | `13.13 s` | **YES** ([`prove_8b_T512_spool_B8.log`](./gpu_runs/h100_run37/prove_8b_T512_spool_B8.log)) |
| **Run #37 `T=1024, B=1`** | Warm `-spool` | `0 → 1024` | `3.634` | **`6.014 s`** | `29.83 GB` | `11.78 MiB` | `13.78 s` | **YES** ([`prove_8b_T1024_spool_B1.log`](./gpu_runs/h100_run37/prove_8b_T1024_spool_B1.log)) |
| **Run #37 `T=1024, B=8`** | **Warm `-spool`** | `0 → 1024` | `29.634` (`3.704/r`) | **`4.080 s/req`** *(`-0.34%` vs Lean!)* | `31.14 GB` | `11.81 MiB` | `14.27 s` | **YES** ([`prove_8b_T1024_spool_B8.log`](./gpu_runs/h100_run37/prove_8b_T1024_spool_B8.log)) |
| **Run #38 `T=2048, B=1`** | 1-shot (`-test-bits 127`) | `0 → 2048` | `6.152` | **`8.808 s`** | **`48.66 GB`** | `15.60 MiB` | `26.40 s` | **NOT-A-VERIF** (`status=14`) ([`prove_8b_T2048_B1.log`](./gpu_runs/h100_run38/prove_8b_T2048_B1.log)) |
| **Run #38 Inc Turn 1 (`c=512`)** | 1-shot (`-kv-out`) | `0 → 512` | `2.976` | **`5.497 s`** | `21.11 GB` | `10.66 MiB` | `10.14 s` | **YES** ([`prove_8b_inc_t0_P0.log`](./gpu_runs/h100_run38/prove_8b_inc_t0_P0.log)) |
| **Run #38 Inc Turn 2 (`c=512`)** | 1-shot (`-kv-in`+`-kv-out`) | `512 → 1024` | `3.333` | **`5.788 s`** | `21.47 GB` | `10.96 MiB` | `11.00 s` | **YES** ([`prove_8b_inc_t1_P512.log`](./gpu_runs/h100_run38/prove_8b_inc_t1_P512.log)) |
| **Run #38 Inc `P=512, B=1`** | Warm `-spool` (`-kv-in`) | `512 → 1024` | `2.764` | **`5.079 s`** | `21.48 GB` | `10.96 MiB` | `11.05 s` | **YES** ([`prove_8b_P512_spool_B1.log`](./gpu_runs/h100_run38/prove_8b_P512_spool_B1.log)) |
| **Run #38 Inc `P=512, B=8`** | **Warm `-spool` (`-kv-in`)** | **`512 → 1024`** | `21.640` (`2.705/r`) | **`3.071 s/req`** *(`1.33×` vs `T=1024`)* | **`22.82 GB`** | `10.97 MiB` | **`11.11 s`** | **YES** ([`prove_8b_P512_spool_B8.log`](./gpu_runs/h100_run38/prove_8b_P512_spool_B8.log)) |

### 3.2 Adversarial Soundness Matrix on H100 `Llama-8B` (`c=512, P=512`, Run #38)

| # | Attack | Prover Exit | `cp_verify -j 16` Exit | Verifier Rejection | Log |
|---:|---|---:|---:|---|---|
| 1 | `KV_TAMPER_PREFIX_K=1` | `0` | **`1`** | `NO: proof-refused` (`BASE: the masked message...`) | [`verify_8b_tamper_prefix_k.log`](./gpu_runs/h100_run38/verify_8b_tamper_prefix_k.log) |
| 2 | `KV_TAMPER_O_NEW=1` | `0` | **`1`** | `NO: proof-refused` (`BASE: the masked message...`) | [`verify_8b_tamper_o_new.log`](./gpu_runs/h100_run38/verify_8b_tamper_o_new.log) |
| 3 | 1-bit flip in `ckpt0.bin` | *(honest proof)* | **`1`** | `NO: kv-in-corrupt` (`BLAKE2b hash mismatch`) | [`verify_8b_tamper_ckpt.log`](./gpu_runs/h100_run38/verify_8b_tamper_ckpt.log) |

### 3.3 `Llama-1B` (`L=16, d=2048, f=8192`) Cross-GPU Comparison: H100 SXM5 vs. RTX 4090

| Config (warm `-spool`) | GPU | `waves`/req | Per-Req Total | `forward` / `closing` / `attention` (ms) | Peak VRAM | Proof Size | `cp_verify` | Verdict & Log |
|---|---|---:|---:|---|---:|---:|---:|---|
| `T=256, B=1` | RTX 4090 (Run #35) | — | `2,660 ms` | `49 / 923 / 332` | `11.74 GB` | `9.91 MiB` | `5.05 s` (1T) | **YES** ([Run #35](./gpu_runs/2026-12-18_rtx4090_tensorcore_t512_run35.md)) |
| **`T=256, B=1`** | **H100 SXM5 (Run #38)** | `835 ms` | **`1,500 ms`** (`1.77×`) | **`36 / 118 / 167`** | `8.51 GB` | `6.05 MiB` | `3.54 s` (16T) | **YES** ([`prove_1b_T256_spool_B1.log`](./gpu_runs/h100_run38/prove_1b_T256_spool_B1.log)) |
| **`T=256, B=8`** | **H100 SXM5 (Run #38)** | `836 ms` | **`961 ms/req`** (`2.77×`) | **`36 / 115 / 168`** | `9.55 GB` | `6.06 MiB` | `3.51 s` (16T) | **YES** ([`prove_1b_T256_spool_B8.log`](./gpu_runs/h100_run38/prove_1b_T256_spool_B8.log)) |
| `T=512, B=1` | RTX 4090 (Run #35) | — | `4,843 ms` | `70 / 2,548 / 733` | `17.09 GB` | `15.09 MiB` | `6.48 s` (1T) | **YES** ([Run #35](./gpu_runs/2026-12-18_rtx4090_tensorcore_t512_run35.md)) |
| **`T=512, B=1`** | **H100 SXM5 (Run #38)** | `957 ms` | **`1,601 ms`** (`3.02×`) | **`49 / 144 / 195`** | `10.53 GB` | `6.52 MiB` | `3.71 s` (16T) | **YES** ([`prove_1b_T512_spool_B1.log`](./gpu_runs/h100_run38/prove_1b_T512_spool_B1.log)) |
| **`T=512, B=8`** | **H100 SXM5 (Run #38)** | `951 ms` | **`1,047 ms/req`** (`4.63×`) | **`49 / 141 / 195`** | `11.60 GB` | `6.54 MiB` | `3.69 s` (16T) | **YES** ([`prove_1b_T512_spool_B8.log`](./gpu_runs/h100_run38/prove_1b_T512_spool_B8.log)) |

---

## 4. Exact Stage & PoW Anatomy on H100 SXM5

| Run (`sm_90a`, warm batch) | `forward` (ms) | `tables` (ms) | `sums+rows` (ms) | `closing` (ms) | `attention` (ms) | `head` (ms) | `frame` (ms) | `fold_walk+fin+next` (ms) | `pow(28b)` / batch (ms) | `pow(20b)` / batch (ms) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `1B T=256 B=8` | `36` | `79` | `53` | `115` | `168` | `38` | `203` | `692` (`139+495+58`) | `350.1` *(9×)* | `25.4` *(152×)* |
| `1B T=512 B=8` | `49` | `99` | `59` | `141` | `195` | `39` | `227` | `450` (`139+237+74`) | `210.9` *(9×)* | `23.9` *(152×)* |
| `8B T=512 B=8` (Run #37) | `189` | `281` | `191` | `365` | `490` | `50` | `887` | `2,563` (`1150+875+538`) | `480.4` *(10×)* | `36.2` *(224×)* |
| **`8B Inc P=512 B=8`** (Run #38) | **`206`** | **`282`** | **`198`** | **`321`** | **`558`** | **`44`** | **`938`** | **`2,407`** (`1104+942+361`) | `531.6` *(10×)* | `36.7` *(224×)* |
| `8B T=1024 B=8` (Run #37) | `325` | `422` | `238` | `468` | `669` | `57` | `1,146` | `2,391` (`1145+731+515`) | `277.0` *(10×)* | `38.7` *(224×)* |
| `8B T=2048 B=1` (Run #38) | `842` | `718` | `343` | `764` | `1,215` | `56` | `1,944` | `2,525` (`1144+904+477`) | `500.2` *(10×)* | `4.8` *(28×)* |

### Key Architectural Observations
1. **Shared Weight Opening (`~2.4–2.5 s` on `Llama-8B`, `~0.45–0.69 s` on `Llama-1B`) is 100% invariant to `T` and `P`:** At `B=8`, it amortizes to **`301 ms/req`** (`<10%` of total `Llama-8B` per-request time) and **`56–87 ms/req`** on `Llama-1B`.
2. **Hopper `sm_90a` crushes `closing` (`17.7×` faster than RTX 4090 at `1B T=512`):** Full 228 KiB SMEM + 3.35 TB/s HBM3 eliminates the compact-SMEM bottleneck, making **`frame` (`887–1,944 ms`)** and **`attention` (`490–1,215 ms`)** the new dominant First-Chain stages on H100!
3. **128-bit PoW grinding is small (`~300–530 ms/batch`):** `pow(28b)` (`9–10×/batch`) amortizes to **`40–66 ms/req`** at `B=8`, while `pow(20b)` is **`< 5 ms/req`**.

---

## 5. Prioritized H100 Optimization Queue

1. **[P0 — 1-line fix] Enable `T >= 16` cuBLAS INT8 Tensor Cores on `sm_90a`:** Remove `#ifdef FP_COMPACT_SMEM_96K` around `T < 16` in `prover/common/blas.h` / `forward.cuh` to unlock `c = 64, 128` incremental chunks on H100 without the `123×` scalar fallback.
2. **[P1 — Policy tuning] Size `lmaf=17, NAf=6` for multi-turn `Llama-8B` commitments (`T_kv >= 2048`):** Prevents `KCAP = 8191` folded-column rejection at `T_kv = 1536`, unlocking `4+` turns (`T_kv = 2048..4096`) under a single `Llama-8B` commitment.
3. **[P2 — Overlap] Enable `-overlap` / `-overlap-two` on H100 80 GB:** With only `22.8 GB` used at `Llama-8B c=512 B=8` (57+ GB free HBM3!), overlapping the `2.4 s` shared opening with the next batch's passes will hide nearly 100% of shared-chain latency (`3.07 s/req → ~2.71 s/req`).
4. **[P3 — Verifier MT] Parallelize client-side `cp_verify`:** Currently `10.1–11.1 s` (`-j 16`) on `Llama-8B` (`3.5–3.7 s` on `Llama-1B`); profiling & parallelizing Merkle/WHIR verification stages targets `< 2 s` on `Llama-8B` and `< 0.5 s` on `Llama-1B`.

---

## 6. Run #39: `Bet 1` (`-hbm-cache` + Async D2H Framing) & PR #1 (`T=128`) Empirical Verdict

> **Silicon:** 1× NVIDIA H100 80 GB HBM3 SXM5 (`sm_90a`, 132 SMs, 1980 MHz, 85.0 GB, 224 vCPUs).  
> **Artifacts:** [`RUN39_REPORT.md`](./gpu_runs/h100_run39/RUN39_REPORT.md) | [`run39_results.json`](./gpu_runs/h100_run39/run39_results.json) | [`fix_cuda_rounds.patch`](./gpu_runs/h100_run39/fix_cuda_rounds.patch) | [`run39.py`](./gpu_runs/h100_run39/run39.py) | [`build_cp_prove.log`](./gpu_runs/h100_run39/build_cp_prove.log)

### 6.1 Complete 4-Phase Results (`Llama-8B`, Warm `-spool`)

- **Verification:** **108/108 proofs `cp_verify YES`** across all 4 phases (`T=512` 36/36, `Inc c=512, P=512` 36/36, `T=1024` 36/36 at 128-bit security).
- **Cryptographic Parity:** **100% SHA-256 bit-for-bit proof parity** between baseline and `-hbm-cache` on all 36 paired proofs (`t512_b1`, `t512_b8`, `inc_b1`, `inc_b8`).
- **HBM3 Pinning:** `-hbm-cache` pinned **`13.351 GB`** of weights in HBM3 (`+13.4 GB` VRAM, zero fallback).
- **PR #1 `sm_90a` `T=128` Tensor-Core Fix (Phase D):** **CONFIRMED `6.5×` faster** — Pass 1 completed in **`2.55 s`** (`forward 0.118 s`, `attention 0.405 s`) vs. `16.54 s` scalar fallback in Run #37.
- **CUDA `sm_90a` Build Fix:** Required [`fix_cuda_rounds.patch`](./gpu_runs/h100_run39/fix_cuda_rounds.patch) (`#ifndef __CUDA_ARCH__` guard around host `verify_threads()` parallel trits draw in `blocks/chain/rounds.h`) so `cp_prove` compiles cleanly on `sm_90a`.

| Config (`Llama-8B`, warm `-spool`) | Baseline Steady | Bet 1 (`-hbm-cache`) Steady | Delta (vs. Base) | `waves` (Base → Bet 1) | `fold_walk` (Base → Bet 1) | `frame` GPU/Host (Base → Bet 1) | Peak VRAM (Base → Bet 1) | Verify & Parity |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| **`T=512, B=8`** | `2,992.8 ms/req` | **`2,918.0 ms/req`** | **`-2.5%`** *(`-8.2%` vs. Run #37)* | `21.322 → 20.776 s` | `1.114 → 1.062 s` | `0.891/1.653 → 0.885/1.649 s` | `20.10 → 33.52 GB` | **16/16 YES**, 100% SHA-256 |
| **`T=512, B=1`** *(clean B0)* | `5,290.0 ms` | **`5,273.0 ms`**¹ | `-0.3%`¹ | `2.977 → 2.839 s` *(`-4.6%`)* | `1.122 → 1.067 s` | `1.047/1.804 → 1.015/1.768 s` | `18.79 → 32.70 GB` | **2/2 YES**, 100% SHA-256 |
| **`Inc c=512, P=512, B=8`** | `3,505.2 ms/req` | **`3,448.2 ms/req`** | **`-1.6%`** | `25.365 → 24.912 s` | `1.112 → 1.065 s` | `1.084/1.909 → 1.068/1.875 s` | `20.49 → 33.84 GB` | **16/16 YES**, 100% SHA-256 |
| **`Inc c=512, P=512, B=1`** | `5,538.0 ms` | **`5,424.0 ms`** | **`-2.1%`** | `3.241 → 3.169 s` | `1.112 → 1.068 s` | `1.060/1.886 → 1.016/1.836 s` | `19.15 → 32.50 GB` | **2/2 YES**, 100% SHA-256 |
| **`T=1024 Post-hoc, B=8`** | `4,216.4 ms/req` | **`4,152.6 ms/req`** | **`-1.5%`** | `31.037 → 30.574 s` | `1.119 → 1.065 s` | `1.236/1.933 → 1.222/1.910 s` | `25.96 → 39.14 GB` | **16/16 YES** |
| **`T=1024 Post-hoc, B=1`** | `6,173.0 ms` | `6,308.0 ms` | `+2.2%` | `3.793 → 3.959 s` | `1.119 → 1.079 s` | `1.210/1.913 → 1.278/1.962 s` | `24.55 → 37.90 GB` | **2/2 YES** |

*¹ `t512_b1_bet1` Batch 0 was `5,273.0 ms`; Batch 1 (`6,265.0 ms`) had a `fold_next` PoW-28 RNG draw outlier (`1.430 s` vs. `0.306 s`) while `waves` dropped `2.977 → 2.839 s` (`-138 ms`).*

### 6.2 Critical Cost-Model Discovery: Why Bet 1 Saved `1.5–2.5%` Instead of `50%`

Fine-grained Run #39 telemetry falsified both pre-run bottleneck hypotheses and exposed the **actual** dominant stalls on H100:

| Stage / Counter | Pre-Run Hypothesis | Run #39 Measured Reality (`bet1` steady) | True Root Cause |
|---|---|---|---|
| PCIe weight stall | `~1.12 s` PCIe weight re-reads | **`0.000 s`** (`the turns' stream stood still for weights 0.000 s`; `loader_read` `41–44 ms`) | Baseline PCIe Gen5 weight streaming was already 100% overlapped with GPU compute, and weights were warm in Linux host RAM. |
| `loader_rebuild` + `fold_walk` | Eliminated by `-hbm-cache` | **`loader_rebuild 1.203–1.362 s`** + **`fold_walk 1.062–1.079 s`** + `fold_finish 0.72–0.81 s` | Per-turn weight-table metadata/repacking (`loader_rebuild`) and GPU folding arithmetic over 258 units run on every turn regardless of HBM3 slab pinning. |
| `frame` (`host - gpu` gap) | `~717 ms` synchronous `cudaMemcpy` D2H stalls | **`+764–820 ms`** (`frame_host 1.649–1.962 s` vs. `frame_gpu 0.885–1.278 s`) | **Synchronous CPU-side Fiat-Shamir / Merkle transcript assembly**, NOT raw `cudaMemcpy` D2H! |

### 6.3 Reprioritized Next Engineering Bets (Post-Run #39)

1. **[Bet 6 — `1.20–1.36 s/batch`] Cache `loader_rebuild` across turns:** Persist unpacked/rebuilt weight-table metadata and GPU pointers across turns (zero-copy direct HBM3 residency), eliminating the `~1.25 s` per-turn rebuild.
2. **[Bet 7 — `764–820 ms/req`] Parallelize / GPU-offload `frame` host CPU hashing:** Profile and multithread or GPU-offload the synchronous host-side Fiat-Shamir / Merkle transcript assembly loop causing the `~0.8 s/req` gap between `frame_gpu` and `frame_host`.

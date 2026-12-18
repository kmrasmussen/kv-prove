# Run #37: 1× NVIDIA H100 80 GB SXM5 (`sm_90a`) Headline `Llama-8B` Validation

- **Date:** 2026-12-18
- **GPU:** `NVIDIA H100 80GB HBM3` (`sm_90a`, 81,559 MiB HBM3, Driver `595.112.07`, CUDA `13.2.86`)
- **Host:** 224 CPU threads, 2.0 TiB RAM (RunPod SXM5 pod)
- **Code Commit:** `origin/main` `577d9cd7` (includes PR #39 calibrated Lean cost model, PR #40, and PR #41 full rectangular `c × (P+c)` attention WHIR sumcheck)
- **Native `sm_90a` Build:** Clean Hopper build (full 228 KiB SMEM, no `FP_COMPACT_SMEM_96K`), passed GPU compiler self-check (`compiler_sample: 324 values are the same on the GPU and on the CPU`). All 3 `sm_90a` binaries (`cp_commit`, `cp_prove`, `cp_verify`) mirrored off-pod to `/home/kasper/zk-inference/prebuilt/sm90a/`.
- **Model Configuration:** Standard-form `Llama-8B` (`L=32, ll=2, d=4096, H=32, G=8, dh=128, f=16384, fe=8192, NE=2, V=2048`, 128-bit security `sec 128`, `table 10 30`, `W` = `905,216 × 2^14` weight table, `cp_commit` = `170.2–174.0 s` per `T`).
- **Raw Logs & CSV:** [`gpu_runs/h100_run37/`](./h100_run37/) (`results.csv` + 12 raw `commit`/`prove`/`verify` logs).

---

## 1. Pre-Registered Lean `stageCostH100_SXM5` Predictions vs. Real 1× H100 80 GB SXM5 Measurements

Before provisioning the H100 pod, `KVProve/CostModel.lean` (`stageCostH100_SXM5`, PR #39) pre-registered `Llama-8B` (`L=32, d=4096, f=14336`) warm `-spool` proving times and stage breakdowns. Below is the direct head-to-head comparison against our real H100 SXM5 measurements (all 4 runs verified **`YES`** at 128-bit security by `cp_verify -j 16`):

| Config (`Llama-8B`, warm `-spool`) | Metric | Pre-Registered Lean (`stageCostH100_SXM5`) | Real 1× H100 SXM5 (`sm_90a`) | Rel. Diff | Verdict |
|---|---|---:|---:|---:|:---:|
| **`T = 512, B = 1`** | Warm per-req prove | `2,861 ms` | **`5,094.0 ms`** (`5,527 ms` batch 0) | `+78.1%` *(see §2)* | **YES** |
| | `forward` (cuBLAS INT8) | `168 ms` | **`189.0 ms`** | `+12.5%` *(exact `f=16384/14336`)* | — |
| | `attention` | `303 ms` | **`490.0 ms`** | `+61.7%` | — |
| | Peak VRAM | `26.65 GB` (`27,288 MiB`) | **`21.119 GB`** | `-20.8%` *(better!)* | — |
| | Proof size / `cp_verify -j 16` | — | **`10.65 MiB`** (`11,168,436 B`) / **`13.015 s`** | — | **YES** |
| **`T = 512, B = 8`** | **Warm per-req prove** | **`2,326 ms/req`** (`18,611 ms` batch) | **`3,180.0 ms/req`** (`25,440 ms` batch) | `+36.7%` | **YES** |
| | `waves / 8` (per-req First-Chain) | `2,250 ms/req` | **`2,782.6 ms/req`** (`22,261 ms / 8`) | `+23.7%` | — |
| | Peak VRAM | `26.65 GB` | **`22.495 GB`** | `-15.6%` | — |
| | Proof size / `cp_verify -j 16` | — | **`10.66 MiB`** (`11,182,356 B`) / **`13.125 s`** | — | **YES** |
| **`T = 1024, B = 1`** | Warm per-req prove | `4,629 ms` | **`6,014.0 ms`** (`6,382 ms` batch 0) | `+29.9%` | **YES** |
| | `forward` (cuBLAS INT8) | `326 ms` | **`327.0 ms`** | **`+0.31%`** | — |
| | `attention` | `571 ms` | **`660.0 ms`** | `+15.6%` | — |
| | Peak VRAM | `46.92 GB` (`48,050 MiB`) | **`29.831 GB`** | `-36.4%` *(better!)* | — |
| | Proof size / `cp_verify -j 16` | — | **`11.78 MiB`** (`12,357,060 B`) / **`13.778 s`** | — | **YES** |
| **`T = 1024, B = 8`** | **Warm per-req prove** | **`4,094 ms/req`** (`32,755 ms` batch) | **`4,079.9 ms/req`** (`32,639 ms` batch) | **`-0.34%`!!** | **YES** |
| | `forward` (cuBLAS INT8) | `326 ms` | **`325.0 ms`** | **`-0.31%`!!** | — |
| | `waves / 8` (per-req First-Chain) | `4,018 ms/req` | **`3,704.3 ms/req`** (`29,634 ms / 8`) | **`-7.8%`** | — |
| | Peak VRAM | `46.92 GB` | **`31.139 GB`** | `-33.6%` | — |
| | Proof size / `cp_verify -j 16` | — | **`11.81 MiB`** (`12,385,820 B`) / **`14.272 s`** | — | **YES** |

### Key Validation Takeaways
1. **Headline `Llama-8B T=1024 B=8` hits `-0.34%` prediction error:** Pre-registered Lean predicted **`4,094 ms/req`** (`32.76 s` batch); real 1× H100 SXM5 measured **`4,079.9 ms/req`** (`32.64 s` batch) with `cp_verify -j 16 = YES` (`14.27 s`).
2. **cuBLAS INT8 Tensor Core `forward` hits `±0.3%` error at `T=1024`:** **`325–327 ms`** measured vs. **`326 ms`** predicted (and `189 ms` at `T=512`, `134 ms` at `T=256`).
3. **Exact Stage Decomposition (from `-measure` logs):**

| Run | `waves` (s) | `forward` (ms) | `tables` (ms) | `sums+rows` (ms) | `closing` (ms) | `attention` (ms) | `head` (ms) | `frame` (ms) | `fold_walk+finish+next` (ms) | `pow(28b)` sum (ms) | `pow(20b)` sum (ms) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `8b_T512 B=1` (batch 1) | `2.804` | `189` | `282` | `191` | `363` | `490` | `54` | `923` | `2,148` (`1117+640+391`) | `244.7` *(10×/batch)* | `5.5` *(28×/batch)* |
| `8b_T512 B=8` (batch 0) | `22.261` (`2.78/r`) | `189` | `281` | `191` | `365` | `490` | `50` | `887` | `2,563` (`1150+875+538`) | `480.4` *(10×/batch)* | `36.2` *(224×/batch)* |
| `8b_T1024 B=1` (batch 1) | `3.634` | `327` | `423` | `240` | `472` | `660` | `64` | `1,126` | `2,238` (`1111+690+437`) | `327.8` *(10×/batch)* | `4.9` *(28×/batch)* |
| `8b_T1024 B=8` (batch 0) | `29.634` (`3.70/r`) | `325` | `422` | `238` | `468` | `669` | `57` | `1,146` | `2,391` (`1145+731+515`) | `277.0` *(10×/batch)* | `38.7` *(224×/batch)* |

---

## 2. Two Engineering Findings Discovered on Real H100 Silicon

1. **`B=1` shared opening overhead (`~2.2 s`) vs. `B=8` amortization (`~0.30 s/req`):** Because our `table 10 30` configuration used `group folded 1 24 22` (400B Maverick folded code), `fold_walk + fold_finish + fold_next` cost `2,148–2,563 ms` once per batch (vs. `611 ms` predicted in Lean), explaining the `B=1` delta while amortizing cleanly at `B=8` (`319 ms/req`).
2. **`forward.cuh` `T < 256` scalar fallback on `sm_90a` & `table 10 30` slab floor:**
   - At `T=128`, native `sm_90a` hit `forward = 16.54 s` because our PR #35 lowering of `T < 256` to `T < 16` was guarded under `#ifdef FP_COMPACT_SMEM_96K` (not defined on H100). At `T=256`, native cuBLAS INT8 engaged immediately (`forward = 134 ms` — **123× faster**!).
   - At `T=128` and `T=256`, the opening library requested a contiguous `3.422 GB` block for `table 10 30`, exceeding `slab_without_it()` (`3.49–4.56 GB` total slab), whereas `T=512` (`21.1 GB` VRAM) and `T=1024` (`29.8 GB` VRAM) cleared it with room to spare.

---

## 3. Session Boundary & Zero-Loss Off-Pod Mirroring

- At `14:10:23 CET` (~42 min into the pod session), the RunPod H100 pod dropped/terminated right as Step 2B (`Llama-8B c=512` incremental `P=0..1536 → T_kv=2048`) launched Turn 1.
- Because we enforced **Zero-Loss Incremental Off-Pod Mirroring**, **100% of compiled `sm_90a` binaries** (`cp_commit`, `cp_prove`, `cp_verify` in `/home/kasper/zk-inference/prebuilt/sm90a/`) and **all 12 raw `Llama-8B` logs + `results.csv`** were already safely mirrored off-pod.
- **Next 5-minute H100 burst (zero compile time needed!):** SCP prebuilt `sm_90a` binaries (`~10 s`), apply 1-line `T < 16` fix if desired for `c=128` (or run `c=512` directly), and run Step 2B (incremental multi-turn), Step 2C (3 adversarial tamper tests), Step 2D (`T=2048` OOM probe), and Step 3 (`Llama-1B` cross-GPU calibration).

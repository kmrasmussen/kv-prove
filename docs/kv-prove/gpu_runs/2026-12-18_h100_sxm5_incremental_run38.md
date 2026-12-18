# Run #38: Zero-Compile 1× H100 SXM5 `Llama-8B` Incremental KV-Prove + Adversarial Soundness + `T=2048` Probe + `Llama-1B` Cross-GPU Sweep

- **Date:** 2026-12-18
- **GPU:** `NVIDIA H100 80GB HBM3` (`sm_90a`, 81,559 MiB HBM3, Driver `595.112.07`, CUDA `13.2.86`)
- **Host:** 208 CPU threads, 1.4 TiB RAM (fresh RunPod SXM5 pod `jjirqp2dmzwmv1`)
- **Zero-Compile Reuse:** Uploaded prebuilt native Hopper `sm_90a` binaries (`cp_commit` 20 MB, `cp_prove` 65 MB with PR #41 full rectangular `c × (P+c)` attention WHIR sumcheck, `cp_verify` 2.7 MB) from `/home/kasper/zk-inference/prebuilt/sm90a/` (`main @ 577d9cd7`).
- **Raw Logs:** [`gpu_runs/h100_run38/`](./h100_run38/) (29 raw `commit`/`prove`/`verify`/`tamper` logs + CID files).

---

## 1. Headline: `Llama-8B` Real Incremental KV-Prove (`c = 512`) vs. Full-Context (`T = 1024, 2048`)

Single weight commitment (`cid = d1fbf1f7c0feab05f6ce32c5dc71bd3604836589e73f192afa4a57f67c610e03`, `cp_commit = 152.15 s`, `L=32, ll=2, d=4096, H=32, G=8, dh=128, f=16384, fe=8192, NE=2, V=2048`, `sec 128`, `table 10 30`). All incremental turns and warm `-spool` runs used `-memory layer-rebuilt=2,tail-rebuilt=2 -measure` and verified **`YES`** (`128.00` bits with PoW, `96.23` bits without PoW) by `cp_verify -j 16`.

| Config (`Llama-8B`, 1× H100 SXM5) | Mode | `P → T_kv` | `waves` (s) | Per-Req Total | `forward` / `closing` / `attention` (ms) | Peak VRAM | Proof Size | `cp_verify -j 16` | Verdict |
|---|---|---|---:|---:|---|---:|---:|---:|:---:|
| **KV-Prove Turn 1** (`c=512`) | 1-shot (`-kv-out`) | `0 → 512` | `2.976` | **`5.497 s`** | `197 / 544 / 476` | **`21.11 GB`** | `10.66 MiB` (`11,180,420 B`) | `10.14 s` (`11.64 s` all 3) | **YES** |
| **KV-Prove Turn 2** (`c=512`) | 1-shot (`-kv-in` + `-kv-out`) | `512 → 1024` | `3.333` | **`5.788 s`** | `212 / 714 / 584` | **`21.47 GB`** | `10.96 MiB` (`11,494,380 B`) | `11.00 s` (`12.37 s` all 3) | **YES** |
| **KV-Prove `B=1`** (`c=512`) | Warm `-spool` (`-kv-in`) | `512 → 1024` | `2.764` | **`5.079 s`** | `205 / 327 / 554` | **`21.48 GB`** | `10.96 MiB` (`11,491,700 B`) | `11.05 s` (`12.42 s` all 3) | **YES** |
| **KV-Prove `B=8`** (`c=512`) | **Warm `-spool` (`-kv-in`)** | **`512 → 1024`** | `21.640` (`2.705/r`) | **`3.071 s/req`** (`24.57 s` batch) | **`206 / 321 / 558`** | **`22.82 GB`** | `10.97 MiB` (`11,501,236 B`) | `11.11 s` (`12.49 s` all 3) | **YES** |
| *Ref: Unmodified `T=1024, B=8`* (Run #37) | Warm `-spool` | `0 → 1024` | `29.634` (`3.704/r`) | `4.080 s/req` (`32.64 s` batch) | `325 / 468 / 669` | `31.14 GB` | `11.81 MiB` (`12,385,820 B`) | `14.27 s` | **YES** |
| **Unmodified `T=2048, B=1`** (Run #38) | 1-shot (`-test-bits 127`) | `0 → 2048` | `6.152` | **`8.808 s`** | `842 / 764 / 1,215` | **`48.66 GB`** | `15.60 MiB` (`16,357,540 B`) | `26.40 s` *(status 14)* | **NOT-A-VERIF*** |
| *KV-Prove Turn 3 (`c=512, NAf=3`)* | 1-shot (`-kv-in`) | `1024 → 1536` | — | — | — | — | — | — | `policy: 10560 > 8191 cols`† |

- **Direct `T_kv = 1024` (`B=8`) KV-Prove Win on Real H100:** **`3.071 s/req`** vs. **`4.080 s/req`** (**`1.33×` faster** per turn, `forward` `1.58×` faster, `closing` `1.46×` faster), **`-8.32 GB` (`-26.7%`) lower peak VRAM** (`22.82` vs. `31.14 GB`), and **`1.28×` faster `cp_verify -j 16`** (`11.11` vs. `14.27 s`).
- **Hash-Chain Continuity Verified:** Turn 1 emitted `ckpt0.bin` (`67,108,920 B`, `H_kv_out = e40bd5eba998...`), which Turn 2 ingested via `-kv-in ckpt0.bin` and extended to `ckpt1.bin` (`134,217,784 B`, `H_kv_out = 6844a2c75d8b...`); omitting `-kv-out-hash` on `cp_verify` immediately rejected (`NO: proof-refused`), confirming `H_kv_out` is cryptographically bound into `FirstQuery`.
- **\*Why `T=2048` is `NOT-A-VERIFICATION` (`status=14`):** FlashProve's `rotary-table` standard parameter form (`verifier/docs/parameter-file.md:316`) hard-caps single-window `lt <= 10` (`T <= 1024`). Standard `cp_commit` refuses `T=2048` (`cp-commit-not-standard`); bypassing with `-test-bits 127` allowed us to measure exact full-context `T=2048` cost (**`48.66 GB`** peak VRAM, `30.60 GB` slab, `22.85 GB` lookup forest, `8.808 s` prove, `26.40 s` verify) — showing superlinear VRAM growth (`21.1 → 29.8 → 48.7 GB`, extrapolating to `>95 GB` OOM at `T=4096`) while KV-Prove keeps every turn inside `lt <= 10` standard form and `~21–23 GB` VRAM!
- **†Turn 3 (`P=1024 → T_kv=1536`) `KCAP=8191` Engineering Finding:** With `NAf=3, lmaf=16` (sized for `T=512`), `T_kv=1536` grew the rectangular attention folded matrix to `10,560` columns, exceeding FlashProve's `KCAP = 8191` smallness-packing cap (`vf_smallness_packing.h:21`). Setting `lmaf=17, NAf=6` (as in `8b_T2048`) halves column count to `<= 5,280 <= 8191` and unlocks `T_kv >= 2048` under a single commitment.

---

## 2. Adversarial Cryptographic Soundness on H100 `Llama-8B` (`c = 512, P = 512`)

All 3 active attacks were executed on real 1× H100 SXM5 `Llama-8B` (`c=512, P=512`, `ckpt0.bin`, `cp_verify -j 16`, 128-bit security):

| # | Attack | Fault Injected | Prover Behavior | `cp_verify` Exit | Exact Verifier Rejection | Result |
|---:|---|---|---:|---:|---|:---:|
| 1 | **`KV_TAMPER_PREFIX_K=1`** | Flip 1 bit in `K_prefix[0]` after `H_kv_in` binding | Emits full proof (`rc=0`) | **`1`** | `NO: proof-refused` (`BASE: the masked message in the proof does not satisfy the linear claim`) | **CAUGHT** |
| 2 | **`KV_TAMPER_O_NEW=1`** | Flip 1 bit in `O_new[0]` identically in both `G_g.qa` and `A_g.qa` | Emits full proof (`rc=0`) | **`1`** | `NO: proof-refused` (`BASE: the masked message in the proof does not satisfy the linear claim`) | **CAUGHT** |
| 3 | **Corrupted `ckpt0.bin`** | Flip 1 bit in last byte of `ckpt0.bin` | *(existing honest Turn 2 proof)* | **`1`** | `NO: kv-in-corrupt` (`kv-in BLAKE2b hash mismatch`) | **CAUGHT** |

---

## 3. Cross-GPU Comparison: `Llama-1B` (`L=16, d=2048, f=8192`) — RTX 4090 (`sm_89`) vs. H100 SXM5 (`sm_90a`)

All 4 H100 `Llama-1B` warm `-spool` runs (`T=256, 512`, `B=1, 8`) verified **`YES`** (`128.00` bits with PoW, `96.21` bits without PoW, `cp_commit = 30.62 s` at `T=256` and `23.68 s` at `T=512`).

| Config (`Llama-1B`, warm `-spool`) | GPU | `waves` / req | Per-Req Total | `forward` / `closing` / `attention` (ms) | Peak VRAM | Proof Size | `cp_verify -j 16` | Speedup vs. 4090 `B=1` |
|---|---|---:|---:|---|---:|---:|---:|---:|
| **`T=256, B=1`** | RTX 4090 (`sm_89`, Run #35) | — | `2,660 ms` | `49 / 923 / 332` | `11.74 GB` | `9.91 MiB` | `5.05 s` *(1T)* | `1.00×` |
| **`T=256, B=1`** | **H100 SXM5 (`sm_90a`, Run #38)** | `835 ms` | **`1,500 ms`** | **`36 / 118 / 167`** | **`8.51 GB`** | **`6.05 MiB`** | **`3.54 s`** | **`1.77×`** |
| **`T=256, B=8`** | **H100 SXM5 (`sm_90a`, Run #38)** | `836 ms` | **`961 ms/req`** (`7.69 s` batch) | **`36 / 115 / 168`** | **`9.55 GB`** | **`6.06 MiB`** | **`3.51 s`** | **`2.77×`** |
| **`T=512, B=1`** | RTX 4090 (`sm_89`, Run #35) | — | `4,843 ms` | `70 / 2,548 / 733` | `17.09 GB` | `15.09 MiB` | `6.48 s` *(1T)* | `1.00×` |
| **`T=512, B=1`** | **H100 SXM5 (`sm_90a`, Run #38)** | `957 ms` | **`1,601 ms`** | **`49 / 144 / 195`** | **`10.53 GB`** | **`6.52 MiB`** | **`3.71 s`** | **`3.02×`** |
| **`T=512, B=8`** | **H100 SXM5 (`sm_90a`, Run #38)** | `951 ms` | **`1,047 ms/req`** (`8.38 s` batch) | **`49 / 141 / 195`** | **`11.60 GB`** | **`6.54 MiB`** | **`3.69 s`** | **`4.63×`** |

**Key Cross-GPU Insight:** At `Llama-1B T=512`, H100 SXM5 (`sm_90a`, 228 KiB SMEM, 3.35 TB/s HBM3) runs `closing` **`17.7×` faster** (`144 ms` vs. `2,548 ms`) and `attention` **`3.76×` faster** (`195 ms` vs. `733 ms`) than RTX 4090 (`sm_89`, `-DFP_COMPACT_SMEM_96K`, 1.0 TB/s GDDR6X), achieving **sub-second (`961 ms/req`)** 128-bit ZK inference proofs at `T=256, B=8` and **`1.05 s/req`** at `T=512, B=8`!

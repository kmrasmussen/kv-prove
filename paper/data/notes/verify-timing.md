# E0: what the reported client-verify times measure (KVPRV001)

Node E0 of `PLAN-REVIEW1-DAG.md`, referee question Q6: *with `KVPRV001` the client holds the
clear prefix (K,V) checkpoint. Do the 16-thread verify times include hashing and evaluating it, and how
does verify time scale with the prefix length P?* Audit from existing logs only. No paper text changed.

Reproduce every table below with `python3 paper/data/notes/verify_timing_extract.py`. It reads only
committed files. This PR adds the 27 run40 `verify_*.log` files and `run40.py` under
`paper/data/raw_logs/h100_run40/`. Before this PR only the JSON summary of run40 was committed, and the
per-turn breakdown could not be checked.

Code references are given at **`577d9cd7`** (the `main` build named for runs 37–38 in
`docs_kv_prove/gpu_runs/2026-12-18_h100_sxm5_incremental_run38.md:6` and in the H100 lab notebook) and, where
lines moved, at `origin/main` **`b967d56c`**. The KVPRV001 path is structurally identical in both.
`paper-rev` (`000de82d`) has **no** KV-checkpoint code in `verifier/` at all (see gap G8).

---

## Short answers

1. **Evaluation: yes. Hashing and loading: no for the in-process timers, yes for the harness wall.**
   * The clear-prefix MLE evaluation runs inside the **request stage**, so every reported number includes it.
   * Reading the checkpoint file and recomputing its BLAKE2b-256 happen in `cpMain`, *before* the stage
     timer starts, so the stage timers exclude them.
   * The two paper tables use different clocks:
     * the 8-turn table (run40) uses the harness's **subprocess wall clock**, which includes load and hash;
     * the T_gate 8B rows (run38) use a hand-copied figure whose definition is not recorded. It is about
       0.17 s above the request stage. That matches a wall clock including a 64 MiB load and hash, but no
       committed log can confirm it.
2. **Verify time is linear in P**, not Θ(c):
   * wall time grows **+2.86 s per 1024 prefix tokens** (R² 0.998): 7.31 s at P=0 to 17.21 s at P=3584,
     2.35× over the chain;
   * the lookup/matrix sub-proofs (G) stay flat at 3.6 s;
   * all of the growth is in the attention sub-proofs (A, +2.44 s per 1024, 1.63 s → 10.03 s), where
     the prefix MLE is evaluated in a **serial** loop;
   * plus the checkpoint load and hash (+0.356 s per 1024, about 355 MiB/s single-threaded).
3. **Checkpoint size = 56 B + 131,072 B × P** (128 KiB per token at Llama-8B shape). That is 64 MiB per
   512-token turn: the verifier loads **448 MiB at turn 8**, about 41× the 10.97 MiB proof the paper
   reports as "per-turn proof size".
4. **Other gaps (G1–G9 below):**
   * the T_gate table mixes hosts while its caption says "ARM64";
   * the T_gate 8B value is regex-scraped from a write-up, not from a log;
   * "16-thread" is really 2+2+16 concurrent threads;
   * n = 1–2 samples per point, and run40 reports the first sample, not a mean;
   * B=8 verifies ran concurrently with GPU proving and without `-kv-out-hash`, on checkpoints from the
     B=1 chain;
   * checkpoint transfer is excluded from T_wire;
   * the run40 build commit is unrecorded;
   * the turn-9 failure is unreported.

---

## 1. What the timers bracket

### 1.1 Inside `cp_verify`

`cp_verify` runs in this order (line numbers at `577d9cd7`, `verifier/src/cp_verify.cpp`):

| Step | Where | Inside which timer |
|---|---|---|
| Parse args, read cfg/key/req/y/proof files | `cpMain`, from :3289 | none (harness wall only) |
| **Read `-kv-in` checkpoint: `fread` K and V, then recompute BLAKE2b-256 over the whole `[L][P][dkv]` K‖V and compare with the header** | `cpMain` :3363–3376 → `blocks/frame/kv_checkpoint.h:107–149` (`kv_checkpoint_read`), hash at `:142` via `kv_state_hash` `:83–96` (single-threaded, sequential) | **none** (harness wall only) |
| Bind `H_kv_in` and `-kv-out-hash` into the transcript inputs | :3411–3412 | none |
| Start the stage clock `t0`, then `fork()` key, leaf and request children **concurrently** | `cpStagesRun` :2692 (`t0`), :2700 (`fork` in the loop), :3446 (key and leaf on `few` threads, request on `-j`) | each stage's clock starts here |
| A stage's seconds = time from `t0` until that child's stdout reaches EOF | :2737 (`x.secs = now() - t0`), printed at :2801 as `---- stage X ---- n thread(s), s` | per-stage timer |
| Request stage: the attention check evaluates the clear-prefix MLE `Σ_t tokW[t]·Σ_i gcW[i]·K[λ][t][i]` | prefix pointer :1993 (`X.in.kvPrefK = in.kvInCkpt->K.data() + grpOff`); `prefEval` at `verifier/src/vf_attention_check.h:750–767`, a plain `for t < P_pref` loop with no `parFor`; called per layer at :827 (K), :941 (V) and :978 (K), so at least 3 × Lam calls per attention block | **request** stage |

At `origin/main b967d56c` the same steps are at:

* `cp_verify.cpp`: 3444–3474 (checkpoint load), 2763 (`t0`), 2771 (`fork`), 2811 (stage seconds), 2049–2050 (prefix pointers);
* `vf_attention_check.h`: 825–870 (`prefEval`, which now also has the KVPRV002 branch), 928, 1073 and 1110 (call sites).

**So:**

* the stage timers include prefix **evaluation** and exclude checkpoint **load and hash**;
* the stages run concurrently, so the call's in-process time is about `max(key, leaf, request)`, not their sum.

### 1.2 Around `cp_verify` (the harness)

`run40.py` (now committed at `paper/data/raw_logs/h100_run40/run40.py`):

* `:308–310`: `verify_wall_s = time.monotonic()` around `subprocess.run([taskset -c <NUMA0>, cp_verify, …, -j 16, -pos-offset P, -kv-in ckpt_{t-1}.bin, -kv-out-hash H])`. This includes process start, every file read, and the checkpoint load and hash. The checkpoint sits in `/dev/shm`, so the read is from tmpfs, a best case.
* `:330–336`: it also records the `key`, `leaf` and `request` stage seconds parsed from stdout.
* `:477–487` (phase C, B=8): it verifies 2 of the 8 proofs of the last batch **sequentially**, and the top-level `verify_wall_s` is `outs[0]`, the **first** proof only, not a mean.

### 1.3 Which number feeds which paper table

| Paper location | Macro | Source in `paper/scripts/sync_metrics.py` | Clock |
|---|---|---|---|
| `evaluation.tex` 8-turn table, column "Verify 16t (s)" | `\mRunFortyBEightVerifyT{One..Eight}` | :1102–1112 ← `run40_results.json` `phase_c.<turn>.verify.verify_wall_s` | **harness wall**: includes load + hash + eval; first of 2 proofs |
| T_gate table, 8B B=8 and B=1 rows; §5.2 text; headline table "Verify 16t" | `\mHOneEightBIncVerifyBEight` (11.11), `\mHOneEightBIncVerifyBOne` (11.05) | :321–335, a **regex over the run38 Markdown write-up** (`…run38.md:19–20`), not over a log | undocumented. `h100_run38/logs/verify_8b_P512_spool_B{1,8}.log` have no wall line and no command line. The request stage there is 10.881 s / 10.947 s; the write-up's "12.42 / 12.49 s all 3" is exactly key + leaf + request *summed* (0.845 + 0.692 + 10.881 = 12.418), which is not a wall time because the stages run concurrently. The cited 11.05 / 11.11 s is 0.17 s above the request stage, consistent with a wall clock including a 64 MiB load and hash (run40 measures 0.20 s at P=512), but not provable |
| T_gate 1B row | `\mVerifyOneBSixteenT` (2.30) | :799–801 ← `paper/data/cpu_benchmarks.tsv:3`, a hand-entered value on ARM64 (`4447babe`) | unknown. No raw log; P and whether `-kv-in` was used are not stated |
| T_gate 400B row | `\mVerifyFourHundredBDeep` | `cpu_benchmarks.tsv:6` | static FlashProve proof, no checkpoint (not affected) |
| Static T=1024 controls | `\mHOneEightBFullVerifyB{One,Eight}` | :308, :314 ← `h100_run37/results.csv` `verify_s` | no checkpoint (not affected) |

---

## 2. Scaling with P across the 8-turn chain (run40, H100 host, `-j 16`, pinned to NUMA node 0)

Column key:

* **gap** = wall − max(stage): work outside every in-process timer;
* **G / A / H** = summed `read: sub-proof …` seconds inside the request stage (8 lookup/matrix blocks, 8 attention blocks, head).

### Phase B (B=1, chained: turn t loads `ckpt_t{t-1}` and binds `-kv-out-hash`)

| turn | P | kv-in loaded (MiB) | proof (MiB) | wall (s) | key | leaf | request | **gap** | G | **A** | H |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 0 | 0 | 10.67 | 7.314 | 1.030 | 0.826 | 7.286 | 0.028 | 3.518 | 1.634 | 0.132 |
| 2 | 512 | 64 | 10.96 | 8.677 | 1.030 | 0.827 | 8.451 | 0.226 | 3.543 | 2.740 | 0.151 |
| 3 | 1024 | 128 | 11.41 | 10.337 | 1.030 | 0.821 | 9.917 | 0.420 | 3.616 | 4.196 | 0.138 |
| 4 | 1536 | 192 | 11.40 | 11.687 | 1.043 | 0.841 | 11.118 | 0.569 | 3.583 | 5.341 | 0.165 |
| 5 | 2048 | 256 | 12.21 | 13.332 | 1.035 | 0.838 | 12.577 | 0.755 | 3.607 | 6.738 | 0.153 |
| 6 | 2560 | 320 | 12.20 | 14.772 | 1.025 | 0.830 | 13.838 | 0.934 | 3.626 | 7.967 | 0.134 |
| 7 | 3072 | 384 | 12.20 | 15.869 | 1.047 | 0.833 | 14.756 | 1.113 | 3.560 | 8.955 | 0.130 |
| 8 | 3584 | 448 | 12.20 | 17.210 | 1.047 | 0.856 | 15.927 | 1.283 | 3.626 | 10.034 | 0.139 |

Turn 9 (P=4096) **failed at the prover** (`run40_results.json` `phaseB_t09_P4096_ctx4608`: `ok: false`, `rc=1`, prover ends `p258 end 1`; `phase_b_stdout.log:11,27`). Phase B was planned as 16 turns (`phase_b_stdout.log:1`), so the chain stops at 8.

### Phase C (B=8; the column the paper prints)

Both checked proofs per turn are shown. The paper prints `p0`.

| turn | P | wall p0 | wall p1 | request p0 / p1 | gap p0 / p1 | A p0 / p1 |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 0 | **7.271** | 7.422 | 7.241 / 7.395 | 0.030 / 0.027 | 1.612 / 1.664 |
| 2 | 512 | **8.604** | 8.736 | 8.402 / 8.536 | 0.202 / 0.200 | 2.708 / 2.750 |
| 3 | 1024 | **10.376** | 10.320 | 9.981 / 9.938 | 0.395 / 0.382 | 4.239 / 4.245 |
| 4 | 1536 | **11.658** | 11.539 | 11.084 / 10.975 | 0.574 / 0.564 | 5.318 / 5.284 |
| 5 | 2048 | **13.342** | 13.431 | 12.598 / 12.676 | 0.744 / 0.755 | 6.760 / 6.759 |
| 6 | 2560 | **14.722** | 14.631 | 13.809 / 13.728 | 0.913 / 0.903 | 7.903 / 7.889 |
| 7 | 3072 | **16.020** | 15.879 | 14.931 / 14.791 | 1.089 / 1.088 | 9.002 / 8.948 |
| 8 | 3584 | **17.161** | 17.006 | 15.885 / 15.763 | 1.276 / 1.243 | 9.977 / 9.995 |

Phase C matches phase B to within about 1%, as expected: the verifier sees the same shapes. (The macros `\mRunFortyBEightVerifyT*` are these p0 values.)

### Linear fits over phase B (y = a + b·P; slope per 1024 prefix tokens)

| quantity | a (s, at P=0) | slope (s / 1024 tok) | R² |
|---|---:|---:|---:|
| wall | 7.39 | **2.86** | 0.998 |
| request stage | 7.35 | 2.51 | 0.997 |
| gap (load + hash, outside the timers) | 0.04 | **0.356** | 0.999 |
| A (attention sub-proofs) | 1.68 | **2.44** | 0.998 |
| G (lookup/matrix sub-proofs) | 3.55 | 0.02 | 0.41 (flat) |

**What this tells us:**

* **The gap is the checkpoint load and hash.** It is 0.03 s at P=0 (no `-kv-in`) and rises by 0.198 s per 64 MiB, a steady 323–357 MiB/s. That rate fits a single-threaded portable BLAKE2b plus `fread` from tmpfs. At turn 8 it is 1.28 s, **7.5% of the wall time**, and the stage timers never see it.
* **Evaluation is the bulk of the P-dependence.** The attention family grows 6.1× (1.63 → 10.03 s) while G is flat.
  * Rough count at P=3584: `prefEval` does at least 3 calls × 4 layers per block × 8 blocks × P × dkv ≈ 3.5×10⁸ extension-by-base multiply-adds, all in a serial loop. The A growth (8.4 s) works out to about 24 ns per such operation, so a serial clear-prefix evaluation can plausibly account for **all** of it.
  * The logs do not time `prefEval` separately. Other verifier work in the rectangular `c×(P+c)` attention check also grows with P: its sumcheck rounds grow as log(P+c), and building the length-P token-weight vectors (`tokW`, `tokKPref`, `epjPref`) is O(P), though not O(P·dkv). The split is therefore **an estimate, not a measurement**; G1 should instrument it (see §5).
* **Per-turn verify is Θ(P), not Θ(c).** On KVPRV001 each turn costs about 2.8 ms of verify per prefix token at 8B scale. Extrapolated: about 30 s at P=8k and about 100 s at P=32k. This bears on review item S1 ("Θ(c) per turn").

---

## 3. Checkpoint sizes

Format `KVPRV001` (`blocks/frame/kv_checkpoint.h:16`, writer :151–176): an 8 B magic, 4×u32 (L, dkv, P, 0) and a 32 B hash, followed by K and V as int16 `[L][P][dkv]`.

With L=32 and dkv=8×128=1024, the **size is 56 + 2·L·P·dkv·2 = 56 + 131,072·P bytes**, or 128 KiB per token. This is confirmed by `run38.md:26`: `ckpt0.bin` is 67,108,920 B at P=512 and `ckpt1.bin` is 134,217,784 B at P=1024.

| turn | P (loaded) | kv-in loaded by the verifier | kv-out produced (`run40_results.json` `ckpt_mib`) | proof (B=8) | checkpoint / proof |
|---:|---:|---:|---:|---:|---:|
| 1 | 0 | — | 64 MiB | 10.67 MiB | — |
| 2 | 512 | 64 MiB | 128 MiB | 10.97 MiB | 5.8× |
| 3 | 1024 | 128 MiB | 192 MiB | 11.41 MiB | 11.2× |
| 4 | 1536 | 192 MiB | 256 MiB | 11.39 MiB | 16.9× |
| 5 | 2048 | 256 MiB | 320 MiB | 12.20 MiB | 21.0× |
| 6 | 2560 | 320 MiB | 384 MiB | 12.21 MiB | 26.2× |
| 7 | 3072 | 384 MiB | 448 MiB | 12.20 MiB | 31.5× |
| 8 | 3584 | 448 MiB | 512 MiB | 12.20 MiB | 36.7× |

* **Per turn on the wire:** the client must receive at least the 64 MiB delta (c=512 new rows) each turn, or the whole checkpoint. That is 5.8× the proof.
* **Client memory:** at 128k context the checkpoint would be 16 GiB.
* None of this transfer appears in T_wire+PKI (8.9–12.0 ms, localhost), and the T_gate caption says "WAN proof transfer excluded".

---

## 4. Methodology gaps

**Hosts and provenance**

* **G1. T_gate mixes hosts under one caption.**
  * The caption and text (`evaluation.tex:128,133,140`) say T_verify is "16-thread ARM64".
  * Only the 1B and 400B rows come from the 16-core ARM64 Neoverse-N1 (`cpu_benchmarks.tsv`).
  * The 8B rows come from the **H100 host** (run38: x86, 208 vCPUs, `run38.md:5`), and run40 also ran there, pinned to NUMA node 0 (`taskset -c 0-55,112-167`, verify-log line 1).
  * Fix: re-measure 8B on the ARM64 client, or label the host per row.
* **G2. The 8B T_gate value is scraped from prose.**
  * `sync_metrics.py:321–335` regex-matches `run38.md`, and its definition (wall? request? with checkpoint?) is not in any committed log.
  * The same document's "all 3" figure sums stages that run concurrently.
  * Fix: G1 (the node) should emit a JSON per verify with `wall_s` and the stage seconds, the way run40 does, and sync from that.

**What "16 threads" means**

* **G3. "16-thread" is 20 concurrent threads plus a serial part.**
  * Key and leaf run on `few` (2) threads *concurrently* with request on 16 (`cp_verify.cpp:3446`, logs: `2 thread(s)`, `2 thread(s)`, `16 thread(s)`).
  * The checkpoint hash and `prefEval` are single-threaded, so the P-dependent part does not scale with `-j`.
  * Fix: report the thread budget as 2+2+16, and measure `-j 1` and `-j 16` to separate the serial terms.

**Statistics**

* **G4. Sample size and statistic.**
  * Each point is n=1 (B=1) or n=2 (B=8).
  * The paper prints the **first** sample (`run40.py:484` `outs[0]`), with no mean, spread or warm-up policy.
  * Every cell is a single cold-process run with no repetition.
  * Fix: at least 5 repetitions; report the median and min–max.

**Run conditions**

* **G5. Concurrency during measurement.**
  * Every phase B turn after the first (`:398–412`) and every phase C turn (`:473–490`) verifies asynchronously while the next turn proves on the GPU.
  * The pool allows 2 verify jobs at once (`ThreadPoolExecutor(max_workers=2)`, :346, :439), so two `cp_verify` processes (40 threads) can share NUMA node 0.
  * Phase B turn 1 was verified synchronously, with nothing else running.
  * The p0/p1 spread is small (≤1.7%), so the effect looks minor, but the measurement is not isolated.
  * Fix: G1 should verify after proving finishes, on an otherwise idle client.
* **G6. The B=8 column is not a self-chained, output-bound run.**
  * Phase C proves with `kv_out=None` (`run40.py:455`) and loads the **phase B** checkpoints `ckpt_t{t-1}` (:446).
  * Its verifies pass no `-kv-out-hash` (:480; logs show `-kv-in` but no `-kv-out-hash`, see the `-kv-out-hash` column of the extractor output).
  * So the printed B=8 verify times skip the output-digest binding that the paper describes for KVPRV001 (`evaluation.tex:19`). Its cost is negligible (a 32 B transcript input), but the "8-turn chained B=8" wording overstates what was run.
* **G7. Checkpoint I/O is a best case and its transfer is absent.**
  * The load is from `/dev/shm` (tmpfs).
  * The 64 MiB/turn delta or full checkpoint is not in T_wire (§3).
  * Fix: either report the client's per-turn download and resident checkpoint size next to T_gate, or state that the client receives them out of band.

**Code and build provenance**

* **G8. Build provenance.**
  * The run40 binary (`/workspace/run40/bin/cp_verify`) has no recorded commit in `run40.py`, the setup scripts, the stdout logs or the lab notebook.
  * `paper-rev` contains no KVPRV001 verifier code at all (`git grep kv-in` on `paper-rev` finds nothing; the code is on `main`). A reader of the paper branch cannot audit what produced the numbers.
  * Fix: record the commit and binary hash in each run's results JSON.
* **G9. Unreported failure and the scaling range.**
  * The 16-turn phase B stopped at turn 9 (P=4096) with a prover error.
  * The paper's "8-turn" framing is accurate but silent on why it stops there. That matters because the verify slope (2.86 s per 1k tokens) is the quantity a reader would extrapolate.

**Open question (not established here):**

* `-kv-out-hash` is only absorbed into the second transcript chain (`cp_verify.cpp@577d9cd7:3412` → `check_proof_if_tested(..., kvFirst, kvSecond)` :2496).
* The harness takes the hash from the header of the prover-written checkpoint (`run40.py:70–76, 371`) and does not pass `-kv-in-hash` on the next turn. Turn t+1's `kv_checkpoint_read` checks the file only against its own header hash (`kv_checkpoint.h:142–145`).
* I did not trace whether the proof constrains the new c rows of the output checkpoint to the K/V computed in turn t. Worth a look by the Z/C track, since it decides whether the KVPRV001 chain binding is a check or only a label.

## 5. Recommended methodology for G1 (the KVPRV002 benchmark)

1. **Time the right thing.** Report per-turn client verify as the **process wall clock on the stated client host**, and break it down as:
   * (a) state load and hash or opening check;
   * (b) the request stage, with the prefix/KV term timed separately (add a `seconds: prefix eval` line next to `prefEval` or its KVPRV002 opening check);
   * (c) the key and leaf stages.
2. **Sweep P over at least 4 points** (turns 1, 2, 4, 8 at minimum) and report the slope, not only turn 2. P-independence is the claim KVPRV002 needs to show: blinded openings should replace the Θ(L·P·dkv) clear evaluation.
3. **Statistics and isolation.** n ≥ 5 per point, median and min–max, run with the GPU idle and no other verifier running.
4. **Record provenance in each JSON row:** binary commit and hash, host CPU model, `-j`, and the bytes of state the client holds and receives per turn.
5. **Sync from the JSON** via `sync_metrics.py`, never from Markdown write-ups.

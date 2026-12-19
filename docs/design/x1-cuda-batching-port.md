# X1: porting cross-layer batching and pooled lookups into the binary

- **Node:** X1 of `PLAN-REVIEW1-DAG.md` (covers review item M1.4: "contributions bullet 3 is specified and mechanized but not in the CUDA binary").
- **Base:** FlashProve **0.16.0**, as vendored on `main` (`b967d56c`). Section 9 covers 0.20.0.
- **Status:** design, plus one host-side piece implemented and tested on CPU (section 5). Per the lead's instruction of 2026-12-19, **no CUDA change is made** until the base decision (R2: 0.16 vs 0.20) lands.

## 0. The story in one page

The paper (§3.3 and appendix §D.2) presents three stacked optimizations:

1. Virtualized residuals and (K,V) trace deduplication.
2. Cross-layer batched sumchecks and KV openings.
3. Native single-limb packing with a global four-table pooled LogUp.

It credits them with a 47.9–48.6% cut in committed trace per token. The review notes they are "Lean-verified but not in the CUDA binary". X1 was asked to port them and to *measure* that cut.

Reading the three artefacts side by side (paper, Lean, binary) gives a different picture from the one the plan assumed:

- **The Lean M4.8 code is not a protocol one can port.** `verifyTurnM48` draws its evaluation points and then discards them (`_rPastKV`, `_rNewKV`, `_rhoL`, `_rColQKV`, `_rBatch`; `kv-prove/KVProve/Verifier.lean` l.1688–1733).
  - Its "global pooled LogUp" runs a masked sumcheck over a **public synthetic vector** (`aVec = γ^(i+t+1)`, `bVec = (i+1)(t+1)`; `SuccinctLayer.lean`, `proveGlobalPooledLogUpM48`). It never touches a lookup, a table or a multiplicity.
  - The cross-layer KV opening never checks the claimed evaluations against the opened row.
  - The cross-layer sumcheck's final values are never compared with the trace opening.
  - `singleTurnStepSound_m48` takes `acceptImpliesPolicy` as a hypothesis (`M48Sound.lean` l.735). For this verifier that hypothesis is false.
  - What *is* proved are the abstract Schwartz–Zippel and pole-cancellation lemmas. Those are useful, but they are about polynomials, not about this verifier.
- **The binary is not built like the Lean model.** It proves *layer groups* of Λ = 2^ll layers per segment. Lookups use a product-tree "forest" per group, not LogUp. Cells are signed byte limbs. The residual stream and new K,V are committed. And the CUDA prover makes **no blinded prefix-KV openings at all**: it uploads the prefix in the clear (KVPRV001), and its KVPRV002 path only commits a fresh level-0 block.
- **The 47.9–48.6% compares two rows of the Lean cost model** (M4.8 vs M4.7b; `CostModel.lean` `layerTraceElemsSingleLimbM48`). Neither row describes the binary's layout. Most of the cut comes from single-limb packing, which in the binary would mean replacing FlashProve's byte-cell commitments and smallness tests.
- **One piece is both real and urgent: cross-layer batched KV openings.** The host-side KVPRV002 prefix opening (`kv_blinded_prove_pref_eval`) opens q columns of *every* block for *every* (layer, K/V) claim, about 3L claims per turn. The block budget is r_ℓ = (2^ℓ+2)q, so with L > 1 a block runs dry in its first turn. The new test measures this: with L = 3, the existing path completes 3 of the 9 openings one turn needs. Without batching, multi-turn KVPRV002 cannot run at any real L. The paper says as much ("not merely a performance optimization: it is necessary").

So X1 splits into four parts of very different weight (section 3). One of them, the KV-opening batch, is implemented here as a host library with a passing CPU test (section 5). The other three are designed, and the measurement plan replaces "measure 47.9%" with numbers the binary can actually produce (section 7).

## 1. What the binary does today (0.16.0, `main`)

Sources: a survey of `prover/prover/*`, `verifier/src/*` and `blocks/frame/*`. File:line references are against `main` at `b967d56c`.

### 1.1 Proof structure

- **Chains.** Three BLAKE2b chains per request: the request's first chain, the batch's shared chain for weight openings, and the request's second chain (`prover/prover/batch_opening.h:11-15`).
- **Segments.** The first chain walks segments in the order G_0, A_0, G_1, A_1, …, H: layer group g is segment 2g, its attention is 2g+1, and the head comes last (`chain_host.cuh:165-166`; verifier `vf_segments.inc:281-340`).
- **Closing a segment.** Each segment ends with BAT (all claims into one), FOLD and a code switch CS into the next (`blocks/iop/req.h:6-20`). A single proximity test runs at the end.
- **A layer group** (`request.cuh:186-204`, bodies in `layer_prove.cuh`), in order:
  1. commit;
  2. forest product tests;
  3. weight tables;
  4. norm sums;
  5. token sumchecks;
  6. stack;
  7. gated products and weight-claim merge;
  8. row passes;
  9. HiddenTail fold, with its own forest;
  10. walk;
  11. close.
- **Batching inside a group already happens.** Cells and lookup keys carry an ll-bit layer index (`layout.h:141`; `n_c = ll + lJ + lt`, `layer_setup.cuh:191-194`). The Λ layers of a group share one set of sumchecks, challenges and forest, so the binary already does cross-layer batching up to Λ = 2^ll.
- **Limits on ll.** The policy line `ll` takes values 1..6, with at most 28 groups (`prover/common/parameter_file.h:288, 369`). With attention, ll ≤ 4 (`:494`), so at most 16 layers per group.

### 1.2 Lookups

- **Product trees, not LogUp.** The forest uses leaves α − τ(key), a shift θ per call, and one α per forest (`prover/hiding/forest.cuh:6-24`, `lookup_tie.cuh:65-70`).
- **Multiplicities** are 32 bits, committed as bit planes in matrix b.
- **Table kinds:** `K_R16, K_R8, K_FC, K_FS, K_FL, K_FW, K_FE` (`layout.h:118-120`).
- **One forest per segment:** per layer group, per HiddenTail, per attention sub-proof, and in the head.
- **Verifier side:** `vf_lookup_argument.h` (`forestPad` :228-322).
- **No LogUp code is used anywhere.** `blocks/frame/offline_tables.h` has a LogUp over four *different* tables (SiLU, RMSNorm, Softmax, RoPE), but only its own test includes it.

### 1.3 Trace

- **Signed byte limbs:** 16-bit values take 2 limbs, and rounding high parts take 0–2 more bytes per tensor (`layout.h:32-35`).
- **The residual stream is committed** as tensor `xs`, with xl = 4 or 5 limbs (`layout.h:61, 201-213`).
- **New K,V are committed** in `qa` (`layout.h:216-224`). The attention sub-proof commits its own `qa` and checks it against `Aqa` (`layer_prove.cuh:708-713`).

### 1.4 KV

- **CUDA prover.** It reads a clear KVPRV001 checkpoint and uploads the prefix in the clear (`service.cuh:688-714`).
  - With `-kv-blinded` it commits only the new level-0 block and the out-binding (`layer_prove.cuh:612-657`). It never reads a blinded `kv_in`, never appends, and never re-blinds.
  - The LSM bridge exists only on the p2_fused host path (`prover/p2_fused/fused_int_decoder.h`).
- **Blinded prefix openings, prover:** host only, in `kv_blinded_prove_pref_eval` (`blocks/frame/kv_blinded_commit.h:647`).
- **Blinded prefix openings, verifier:** checked per (layer, K/V) inside the attention check (`vf_attention_check.h:822-855`; call sites :928 K, :1073 V, :1110 K max-index). Each call uses a fresh side transcript `KvTranscript("kv-prove-pref-eval-v2")`.
- **Cross-layer γ_L RLC already exists**, but only for the kv_out binding (`kv_verify_out_algebraic_binding`, `kv_blinded_commit.h:952-1062`).
- **The "merge path" C1 will rewrite:** `cp_verify.cpp:1974-1996`, plus `kv_lsm_reblind.h`. `layer_prove.cuh` has no LSM merge yet; its "merge" is the weight-claim merge.

## 2. Defects found on the way (reported, not fixed here)

| # | Defect | Where | Owner |
|---|---|---|---|
| D1 | The Lean M4.8 executable verifier discards its evaluation points. Its pooled LogUp proves a public synthetic identity. `acceptImpliesPolicy` cannot hold for it. | `Verifier.lean` l.1593–1763, `SuccinctLayer.lean` §8, `M48Sound.lean` l.735 | T-track / P0 (the ledger must not cite M4.8 as a verified protocol) |
| D2 | Per-claim prefix openings spend 3L·q of each block's r_ℓ budget per turn. Multi-turn KVPRV002 is not runnable for L > 1. | `kv_blinded_commit.h:647-830` | **X1 (fixed by section 5)** |
| D3 | `mask_eval` is never bound to `mask_row_commit`, so the claimed value is free. | same | Z0 / C1 (review N1) |
| D4 | One static mask row masks every opening over a block's lifetime. Two openings reveal the difference of their KV combinations. | same | Z0 |
| D5 | Prefix-claim values y and the sumcheck messages of the new batch are sent in the clear. | same; new code | Z0 (a masked variant is X1 phase 2) |
| D6 | The 47.9–48.6% figure is a cost-model comparison of two Lean rows. It is not a property of any binary. | `CostModel.lean` l.311-334; paper §3.3, `M48CostProofs.lean` thm 9 | P0 / P3 |

D3–D5 apply equally to the existing per-claim code. The new batch does not fix them. It does reduce D4's exposure, from about 3L combinations per block per turn to 1.

## 3. Scope: four parts, four different natures

| Part | What | Lives in | Decision for 0.16 |
|---|---|---|---|
| **A** | Cross-layer batched prefix-KV opening | `blocks/frame` (host) and the KV side transcript | **Implemented and tested on CPU** (section 5). Integration behind `KV_BATCHED_PREF_OPEN` after C1/C2 (section 6). |
| **B** | Cross-layer batched sumchecks: one set of challenges for all L layers | FlashProve segment frame (`blocks/iop/req.h`, plan rounds) | **Measure first with no code:** sweep `ll` up to the cap (section 7). A code change (deferring segment closes across groups) only if the sweep shows a win that ll ≤ 4 cannot reach. |
| **C** | Pooled lookups across all layers | the forest (`prover/hiding/forest*.cuh`, `vf_lookup_argument.h`) | Within a group, pooling across layers already happens: one forest per group. Global pooling equals B with one forest. Measure with the same `ll` sweep. A LogUp rewrite is **not** proposed (section 9: 0.20 drops lookups). |
| **D** | Native single-limb packing and virtualized residuals / KV dedup | FlashProve's cell encoding and smallness tests | **Out of X1's scope.** Single-limb packing changes the cell encoding and smallness tests the binary relies on; it is a new prover, not a port. KV dedup (`qa` ↔ C_KV) needs C2 first. Recommend that the paper present 47.9–48.6% as a *modelled* figure (P0/P3). |

## 4. Part A protocol: exact transcript

**Setting.** One turn, C prefix claims and B active blocks with equal `dkv` and L. Claim c is (layer_c, kv_c, tokW_c, gcW_c, y_c), where

> y_c = Σ_b Σ_t tokW_c[sp_b + t] · ⟨gcW_c, row_b(layer_c, kv_c, t)⟩.

Let D = dkv rounded up to a power of two and k = log₂ D.

**Transcript.** `KvTranscript("kv-prove-pref-batch-v1")`. It is a side transcript, like the existing `kv-prove-pref-eval-v2`. The main chain is unchanged: every y_c enters the main chain exactly where `prefEval` returns it today.

1. **Statement.**
   - Absorb `num_claims` and `num_blocks`.
   - Per block: `blk.root`, `blk.mask_c`, `blk.level`, `blk.start_pos`, `blk.num_tokens`, `blk.used`.
   - Per claim: `c.layer`, `c.is_v`, `c.tokW`, `c.gcW`, `c.y`.
   - If B = 0 or C = 0: every y_c must be 0 and the proof empty. Stop.
2. **γ ← `gamma`.**
3. **Column sumcheck, k rounds,** for Σ_j Σ_c γ^c gcW_c[j] V_c[j] = Σ_c γ^c y_c, where V_c = Σ_b v_{c,b} and v_{c,b} = Σ_t tokW_c[sp_b+t] row_b(l_c, kv_c, t).
   - Round i: send s(0), s(1), s(2) as `sc.s0..2`; the verifier checks s(0) + s(1) = claim.
   - Draw r_i ← `sc.r`. The low bit of j is folded first.
4. **Per-block values.** Send w_{c,b} = MLE(v_{c,b})(ρ), absorbed as `w` in (c, b) order. The verifier checks
   > Σ_c γ^c · MLE(gcW_c)(ρ) · Σ_b w_{c,b} = final claim.
5. **δ ← `delta`.**
6. **Per block b**, in order:
   - Row r gets coefficient κ_r = Σ_{c hits r} δ^c tokW_c[sp_b + t].
   - The prover sends `blk.me` = ⟨eq(ρ), mask_row_msg⟩ and `blk.cw` = mask + Σ κ_r · codeword_r (n symbols).
   - The verifier decodes `blk.cw` to (msg, tail) and checks ⟨eq(ρ), msg⟩ = `blk.me` + Σ_c δ^c w_{c,b}.
   - Draw q columns with `blk.q`. Check the Merkle opening and the κ-fold at each column.
7. **Budget.** On acceptance, every block's `used_queries` grows by exactly q. On rejection nothing changes.

**Soundness**, beyond RS proximity (which is unchanged per opening): γ gives (C−1)/|E|, the sumcheck 2k/|E|, and δ (C−1)/|E|, with |E| = p³ ≈ 2^192. These are the M48Sound bounds (`crossLayerKVRLC_*`) instantiated to this protocol, plus the standard sumcheck term. **Caveat D3:** until `blk.me` is bound to the committed mask row, the protocol is not sound on its own, exactly like today's code.

**Cost per turn**, compared with today's 3L·B per-claim openings:

- **Codeword symbols:** Σ_b n_b instead of 3L · Σ_b n_b.
- **Merkle column openings:** B·q instead of 3L·B·q.
- **Prover field work:** O(C·Σ_b nt_b·dkv) to form the v_{c,b}, the same order as today, plus O(C·D) for the sumcheck.
- **Verifier work:** O(C·(D + Σ_b nt_b)) plus B decodes, compared with 3L·B decodes today.

## 5. What is implemented in this PR

- **`blocks/frame/kv_batched_pref_open.h`** (new; touches no C1-owned file): `KvPrefClaim`, `KvBatchedPrefProof`, `kv_batched_prove_pref_evals` and `kv_batched_verify_pref_evals`, exactly as in section 4. Wire codec and integration are not in this PR (section 6).
- **`blocks/frame/tests/kv_batched_pref_open_test.cpp`** (new). Setup: L = 3, dkv = 12 (padded to 16), two blocks at levels 1 and 0, 9 claims (K, V and K again per layer). It checks:
  - agreement with the existing per-claim prover's value;
  - the existing path exhausts the level-0 budget after **3 of 9** openings in one turn;
  - an honest batch verifies, and prover and verifier each spend q per block, once;
  - a level-0 block now serves exactly its r₀ = 3q lifetime: 3 batched turns, and the 4th is refused;
  - rejection of: a wrong claimed value, a swapped K/V tag, a tampered round polynomial, a tampered round sum, a tampered per-block value, a value shifted between blocks, a tampered codeword symbol, a tampered column symbol, and a missing round. No budget is spent on any rejected proof;
  - with no prefix: zero claims pass with an empty proof, and a non-zero claim is rejected;
  - codeword symbols sent: per-claim 2304, batched 256 (9×, which is C).
- **Ran:** compiled with g++ 14.3 (nix) using `-std=c++17 -O2 -Wall -Wextra` and no warnings; **ALL PASS**. The build line is in the test's header.
- **Also built:** `verifier/build.sh --field 2` on unmodified `main` with the same g++ succeeds (baseline). The new header is not yet included by `cp_verify`, so the verifier binary is unchanged.

## 6. Integration plan for part A, behind `KV_BATCHED_PREF_OPEN`

The plan is designed to avoid conflicts with C1, which rewrites `cp_verify.cpp:1974-1996`, `kv_lsm_reblind.h` and `kv_blinded_commit.h`, and with C2, which lands KVPRV002 on main.

1. **Verifier, `vf_attention_check.h:822-855` (the `prefEval` lambda).**
   - Under the flag, the lambda takes y from the proof's claim list, in order, and appends (layer, is_v, tokW, gcW, y) to a per-turn pending list. It no longer calls `kv_blinded_verify_pref_eval`.
   - The main chain sees the same y as today.
   - This region is outside C1's.
2. **Verifier, `cp_verify.cpp`: one call, `kv_batched_verify_pref_evals(blocks, pending, proof)`,** placed after all segments and **immediately before** the C1 region at :1974, as its own `if` block. A failure refuses with `kv-batched-pref-open`. It must run before the out-binding and LSM merge, because those change the block list and `used_queries`. C1's region stays untouched.
3. **Wire format.**
   - New proof magic `KVPRF003`. It carries the claim values y_c, then the `KvBatchedPrefProof`, then the existing out-binding and merge sections unchanged.
   - The codec lives in `kv_batched_pref_open.h`. Only a 3-line magic dispatch goes into the reader `kv_blinded_turn_proof_read` (`kv_lsm_reblind.h:642`), and it lands **after** C1 merges.
   - Rust mirror: `crates/kv-prove-verify/src/kv_blinded.rs` (request below).
4. **Prover.** Whoever proves prefix claims collects them for the whole turn and calls `kv_batched_prove_pref_evals` once:
   - today, the p2_fused bridge;
   - after C2, the GPU path in `copy_qkv_for_attention` (`layer_prove.cuh:579-686`), which must then stop uploading the clear prefix.
   - The main-chain prover is unchanged, because it already uses the y values.
5. **Flag.**
   - `-DKV_BATCHED_PREF_OPEN=1` in `verifier/build.sh` and `prover/build.sh`, off by default until C2.
   - Once C2 lands, it becomes the only KVPRV002 mode. Per-claim openings cannot run beyond L = 1, so keeping them has no value.
6. **Phase 2 (after Z0): ZK.**
   - Mask the column sumcheck with a committed mask polynomial: one more mask row per block, or mask rows in the block's tail.
   - Bind `blk.me` (D3) and use a fresh mask row per opening (D4). A level-ℓ block opened once per turn for 2^ℓ + 2 turns needs exactly 2^ℓ + 2 mask rows, the same count as r_ℓ/q, so this fits the budget design.

## 7. Test plan and measurement plan

### 7.1 Tests

| Level | Test | When |
|---|---|---|
| Unit | `kv_batched_pref_open_test` (this PR) | now; CPU |
| Unit | wire codec round-trip and truncation/garbage rejection for `KVPRF003` | with step 6.3 |
| Frame | `blocks/frame/tests/kv_blinded_test.cpp` 8-turn LSM chain driven through the batched path, L ≥ 2 (today it uses L = 2 with per-claim openings and budget headroom) | after C1 |
| Cross-impl | Rust `kv_blinded.rs` accepts and rejects the same proofs | with the Rust mirror |
| Conformance | C4 whole-turn vectors include `KVPRF003` | C4 |
| GPU | 2-turn and 8-turn KVPRV002 chains on the H100 (1B, L = 16) with `-kv-blinded`, plus the tamper suite | after C2, `H-gpu` |
| Compile | `build-cuda-binaries.yml`, `target=tests` | on every push that touches prover/verifier |

### 7.2 Measurement: what "measured" can mean for X1

The acceptance line "the 47.9–48.6% trace reduction is *measured*" cannot be met as written (D6). I propose replacing it with these measured quantities, each from committed raw logs through `paper/scripts/sync_metrics.py`:

1. **KV opening cost per turn** (part A): proof bytes of the KV side proof, `used_queries` per block after each turn, and verifier time. Compare per-claim vs batched at L ∈ {16 (1B), 32 (8B)}. Logged from the proof file size and a `-kv-stats` line.
   - *Expected:* codeword bytes drop by C ≈ 3L (48× at L = 16), and Merkle openings by the same factor.
   - The headline is qualitative: the batched path completes N-turn chains, and the per-claim path cannot pass turn 1.
2. **Committed cells per token per layer** (parts C and D baseline): add a one-line `-stats` print to `cp_prove` that sums the widths of the committed matrices `af`, `ad`, `ar`, `qa`, `b`, `xn` and the tail matrices (`layout.h` `tt[]`, `layer_setup.cuh:226-244`).
   - This gives the binary's *actual* number, which the paper can cite next to the modelled 124,928 / 239,616.
   - It needs a CUDA build and run, so it waits for H100 and the base decision.
3. **Cross-layer batching of sumchecks and lookups** (parts B and C): sweep `ll` ∈ {1, 2, 3, 4} at L = 16 (1B) and record:
   - number of segments (2·L/Λ + 1);
   - proof bytes;
   - prover time per turn;
   - peak VRAM.
   - At ll = 4 the 1B model runs as **one** layer group: one forest and one set of challenges for all 16 layers. This is a measured end-to-end instance of "cross-layer batching plus pooled tables", within 0.16's ll cap.
   - Needs H100.

## 8. Risks

- **The base may move to 0.20.0** (section 9). Part A is unaffected: it is KV-Prove's own layer. Parts B, C and D would be re-planned.
- **Soundness of part A rests on D3 being fixed.** Shipping the batch before Z0/C1 bind the mask makes nothing worse than today, but it must not be described as sound in the paper until they do.
- **Claim order coupling.** The verifier must record claims in exactly the order the prover makes them. Mitigation: each claim carries (layer, is_v), the verifier checks the tag, and both are absorbed.
- **Prover memory.** The prover holds C·B vectors of length D at once. That is about 3L · B · dkv · 24 B; at L = 80, B = 10, dkv = 1024 it is ≈ 59 MB of host RAM. If needed, w_{c,b} can instead be computed by streaming over blocks after ρ.
- **ll sweep limits.** ll ≤ 4 with attention, so models with L > 16 cannot run as a single group without lifting a FlashProve cap. Section 7.2 then measures a trend, not the full L-way batch.
- **Conflicts with C1.** Avoided by placing code in new files and adding the reader dispatch only after C1. The `prefEval` lambda change (6.1) also sits outside C1's region.

## 9. FlashProve 0.20.0: does any of this survive?

Source: a read-only survey of `~/zk-inference/flashprove-v2-upstream` (`VERSION` 0.20.0). The three citations marked ✓ were checked by hand.

0.20.0 is a rewrite ("FlashProve 2"), not 0.16 with changes. `CREDITS.md:5` says it builds on 0.16.0, which it keeps at a tag. Its terms (stages, planes, running folds) replace forests, segments and BAT/FOLD.

| 0.16 part | Counterpart in 0.20.0 | Verdict |
|---|---|---|
| **C: pooled LogUp / forest** | None. Witness tables are bit planes (✓ `spec/PROTOCOL.md:21`), closed in *stages* by parity-check syndromes plus a Gram-matrix sum-check (`PROTOCOL.md:73-90`). Range comes from the number of planes, and smallness from chain/ring tests (§6). Rounding, clamp and floor are laid in planes; exp/sigmoid/SiLU are affine "curves" of input bits (`functions/ints/FUNCTION.md:5-37`). `CREDITS.md:38` (✓) lists key lookups with the note "no function here uses them". The only lookup-like piece left is LONG's label chain for bf16 attention past 8K (`spec/LONG.md:64-111`). | **Moot.** Do not port a pooled LogUp into 0.16 if the base moves. If it stays at 0.16, part C equals part B (one forest per all-layer group). |
| **B: cross-layer sumcheck batching** | Already present and deeper: one running claim, one masked "move" sum-check from outputs to inputs, openings accumulated into one running fold per stack and opened once (`PROTOCOL.md:10, 33-49`). Stages pipeline along the layers: "a layer has about one stage, so its tables close in the stages of later layers" (✓ `PROTOCOL.md:129`). There are no layer-group segments. | **Already done by the base.** Under 0.20 the paper's "cross-layer batched sumcheck" contribution is FlashProve's, not KV-Prove's. |
| **D: single-limb / virtual residuals** | Cells are bit planes, not byte limbs. "Virtual tensors" (sums of products, never committed) exist (`PROTOCOL.md:22, 35`). In ints/exact, only the stream, attention's output and a few words per token are hashed (`PROTOCOL.md:129`). | **Superseded.** The 0.16 byte-limb baseline behind 47.9% does not exist in 0.20. Trace numbers must be re-derived from 0.20's plane counts. |
| **A: cross-layer KV opening batch** | 0.20 has no committed or persisted past KV: "a chat's history is proved again with each reply" (✓ `guide/performance.md:36`). The only exceptions are toy-only nested chats (`spec/ENDS.md:143-154`) and `first_kv` as committed weights. | **Still KV-Prove's own problem, and still needed.** Whatever base is chosen, KV-Prove adds the committed cross-turn KV state. Any per-claim opening of that state hits the same budget wall as D2. The *mechanism* of part A carries over: one opening per block per turn after a reduction to one point. But in 0.20 the natural place for the per-claim values is the base's running claim and running fold, not a side transcript, so the side-transcript version here would be folded into 0.20's accumulation. |

**Net.** If R2 moves the base to 0.20.0, X1 shrinks to part A, re-expressed against 0.20's running-claim/fold interface. B, C and D become "provided by the base" or "not applicable", and the paper's contributions bullet 3 should be rewritten accordingly (P0/P3). If the base stays at 0.16, section 3's plan stands.

## 10. Requests for other nodes

- **Z0:**
  - bind `mask_eval` to the committed mask (D3);
  - a fresh mask row per opening (D4);
  - a masked column sumcheck for the part-A batch (D5).
- **C1:** keep `KvBlindedBlockDesc`, `KvBlindedProverBlock`, `KvColOpening` and `kv_block_row_index` stable, or tell X1. Leave room for a `KVPRF003` dispatch in `kv_blinded_turn_proof_read`.
- **C2:** when the GPU path proves blinded prefix claims, call `kv_batched_prove_pref_evals` once per turn, not per (layer, K/V).
- **P0 / P3:** record the 47.9–48.6% as *modelled (Lean cost model, M4.8 vs M4.7b rows)*, not measured or implemented. Record M4.8's "verified" status per D1. Contributions bullet 3 should say "specified and modelled; the KV-opening batch is implemented, the trace-layout changes are not".
- **T-track (T1/T2):** the M4.8 executable spec (D1) needs a real verifier before it can serve as the reference for C4. Section 4's transcript is a candidate spec for the KV part.
- **Rust (`crates/kv-prove-verify`):** mirror `kv_batched_verify_pref_evals` when the `KVPRF003` codec lands.

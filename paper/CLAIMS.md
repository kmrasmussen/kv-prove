# Claims ledger: what the paper says vs. what is true today

Owner: DAG node **P0** (`~/communication/agent-review/PLAN-REVIEW1-DAG.md`). This file is the single source of truth for what `paper/` claims. Every node that changes a claim's status updates its row in the same PR. `P7` writes the front matter *from* this file, and `P9` reconciles a grep of the `.tex` against it.

**Baseline.**

- Text: `paper-rev` @ `000de82d`.
- Lean and C++: the tree the paper's text cites.
  - That is **`origin/main` @ `b967d56c`** (the repo URL in the abstract), **not** the `paper-rev` tree.
  - The two diverge: `main` has 85 commits that `paper-rev` lacks, including 6 Lean files and the whole KVPRV002 C++ path. Where they differ, the evidence column says `[rev]` or `[main]`.
- Lean was **not** kernel-built for this ledger.
  - "Exists" means that the declaration was found by `rg` at the location given and that its statement was read.
  - Neither tree has a `sorry`, `admit` or `axiom` in proof position in `kv-prove/KVProve` or `kv-prove-soundness/Soundness`.

## Status vocabulary

| Status | Meaning |
|---|---|
| `measured-KVPRV001` | Measured on GPU, from committed raw logs, with the **clear-prefix (non-hiding, non-succinct)** checkpoint format |
| `measured-other` | Measured or observed, but not a KV-Prove GPU timing. Covers static FlashProve baselines, refusals, unit tests, repo facts and the toy backend. |
| `mechanized-unconditional` | A Lean statement with only well-formedness hypotheses, matching the claim as worded |
| `mechanized-conditional(h…)` | A Lean statement that carries the listed hypotheses as **assumptions** (not discharged) |
| `cost-model` | A Lean statement about the analytical cost model (counting functions and calibrated constants), **not** about the implementation. A sub-kind of `mechanized-unconditional`, split out because the paper calls these "machine-checked bounds". |
| `paper-argument` | Prose or citation only; nothing in the repo checks it |
| `false` | Contradicted by the code, the Lean or the logs today |
| `unsupported` | No evidence found in the repo or the logs. It may be true. |

Target statuses refer to the paper after the full DAG lands (decision of 2026-12-19: no version without ZK).

---

## 1. Title and abstract (`paper/main.tex`, `paper/sections/abstract.tex`)

| id | claim (short quote) | file:line | status today | evidence (verified by P0) | fixing node(s) | target |
|---|---|---|---|---|---|---|
| T1 | "KV-Prove: **Zero-Knowledge** Proofs for Multi-Turn Agentic LLM Inference" | main.tex:79 | **false** for the measured system; `mechanized-conditional` for the Lean spec | All GPU numbers come from KVPRV001 (evaluation.tex:19). KVPRV002 merge reveals μ (C++ `blocks/frame/kv_lsm_reblind.h:155-209` [main]; Lean `ReblindMergeProof` `LSMReblind.lean:147-163` [main]). | Z0, Z1, C1, C2, G1, T5, P7 | measured ZK format; mechanized-unconditional HVZK |
| A1 | "agents … benefit from per-turn cryptographic verification before executing external actions" | abstract.tex:2 | paper-argument | Motivation | — | paper-argument |
| A2 | "stateless re-proving … quadratic Θ(N²c) trace and cubic Θ(N³c²) attention" | abstract.tex:3 | cost-model | `naiveFullLayerTrace_eq_scaled_incremental`, `naiveAttnOps_ge_scaled_incremental` (`KVProve/Asymptotics.lean:168,192` [rev,main]); `naive_trace_theta_N_over_kvProve`, `naive_attn_theta_N_over_kvProve` (`KVProve/ThreeRegimes.lean:599,279` [main only]) | P4b (label as cost model) | cost-model |
| A3 | "incremental prover extending FlashProve v1 … with prefix-reusing KV-cache commitments, LSM re-blinding, and cross-layer batched openings" | abstract.tex:4 | **false** as a description of the *built* prover | The GPU prover runs KVPRV001 with clear checkpoints. LSM re-blinding is in C++ on main but leaks and is unsound (plan N1; `C0`). Cross-layer batching exists only as a Lean spec (`verifyTurnM46`/`M48`, `KVProve/Verifier.lean:906,1593` [main]); it is not in CUDA (evaluation.tex:20). | Z0, C1, X1, G1, P7 | measured ZK format with all three features |
| A4 | "reducing per-turn cost to Θ(c) trace, Θ(Nc²) attention" | abstract.tex:4 | cost-model; **amortized only** | `incrementalFullLayerTrace_eq_oneShot`, `incrementalAttnOps_eq_oneShot` (`Asymptotics.lean:161,184`). The model omits LSM merge and re-encode cost, and a carry chain at t=2^k re-encodes Θ(Nc) rows (review S1). | G2, P4b | cost-model with an amortized vs worst-case statement plus measured G2 |
| A5 | "O(1) mask overhead over unbounded horizons" | abstract.tex:4 | mechanized-conditional(arithmetic on the budget formula only; merge protocol broken; r_ℓ formula inconsistent) | `m47a_reblinded_maskRatio_O1` (`Asymptotics.lean:1039`). The r_ℓ formula differs in three places: [rev] `lsmLevelMaskBudget = 2^ℓ·q` (`M32Spec.lean:111`); [main] `(2^ℓ+2)·q` (`M32Spec.lean:112`); but the [main] M4.7a verifier uses `lsmUnbatchedLevelMaskBudget = (2^ℓ·L+2)·q` (`LSMReblind.lean:72,570,595`). | Z0, Z3b, P3 | mechanized-unconditional, one formula |
| A6 | "We formally verify the protocol in Lean for **soundness**" | abstract.tex:5 | mechanized-conditional(`TurnSumchecksSound`, `TurnLookupsSound`, `TurnKVFoldSound`, `TurnLayersAndNormSound`, `hTurn`, `hWeight`, `hSound`; fixed hash `blake2bFam`, no Q_H) | `multiTurnSound_underPolicy` (`MultiTurnSound.lean:1255`), `singleTurnStepSound_of_primitives` (`:860`), `multiTurnSoundBytes_exact` (`OnBytesTurn.lean:3615`, `runEager blake2bFam`). **No single verifier composes all the features** (new finding P0-N10). | T2, T3, T5, (T1/Z1 for one composed verifier), P2, P7 | mechanized-unconditional (ROM, Q_H) |
| A7 | "… **completeness** …" | abstract.tex:5 | mechanized-conditional(**circular**: the honest-session predicate assumes the verifier accepts each turn) | `m47a_complete_on_honest` (`LSMReblindSound.lean:846`) takes `HonestM47aSession` (`:791-806`), which contains `verifyTurnM47a … = (true, stNext)` per turn. The same holds for `HonestM46Session` (`CrossLayerSound.lean:768`), `HonestM47bSession` (`VirtualTraceSound.lean:857`) and `HonestM48Session` (`M48Sound.lean:1385`). Component lemmas are real: `sumcheck_complete`, `logup_complete`, `lsmReblindMerge_complete`, `zkrs_verifyOpening_complete`. (New finding P0-N8.) | Z1, T1, T5 (needs an explicit session-completeness item; see §7) | mechanized-unconditional, with honest = concrete prover output |
| A8 | "… **zero-knowledge** …" | abstract.tex:5 | mechanized-conditional(`hPerTurnSim`, `hRootSim`; `hKVBudget`/`hLeafBudget`/`hRefused` unused) and **false** at the protocol level (merge reveals μ) | `multiTurn_zeroKnowledge` (`ZeroKnowledge.lean:517`); `m47a_multiTurn_zeroKnowledge` (`LSMReblindSound.lean:937`) discharges the budget by redefining `kvMaskBudget` (review M2c) | Z0, Z1, Z3a, T1, T4, T5, L0, P2, P7 | mechanized-unconditional HVZK |
| A9 | "… and bit-for-bit equivalence to full-prefix inference" | abstract.tex:5 | mechanized-unconditional (hypotheses: non-empty turns, in-vocabulary tokens) | `runTurns_eq_model` (`KVProve/Equivalence.lean:991`), `runChunk_eq_model` (`:820`), `sessionMatchesExact_eq_full` (`KVProve/Turn.lean:171`). Scope is narrower than Thm 4.1's wording; see S1. | P4a (wording) | mechanized-unconditional |
| A10 | "On a single NVIDIA H100 80 GB GPU at 8B scale" | abstract.tex:6 | measured-KVPRV001 (synthetic weights) | `paper/data/raw_logs/h100_run40/run40_results.json`; format per evaluation.tex:19 (the run40 log does not name the format) | G1, P5 | measured ZK format |
| A11 | "(128-bit target security)" | abstract.tex:6 | paper-argument (FlashProve per-round parameter; session loses log₂N; no Q_H) | security.tex:21-22 states the per-round and session gap itself | T3, P4a, P7 | paper-argument with per-turn and session bounds stated, derived from T3 |
| A12 | "8 consecutive 512-token turns (4,096 cumulative tokens)" | abstract.tex:6 | measured-KVPRV001 | `run40_results.json` `phase_b/phaseB_t01…t08` (t08: `cum_ctx=4096`, `verify/verdict=YES`, `ckpt_mib=512.0`) | G1, P5 | measured ZK format |
| A13 | "3.01–3.88 s/req" (`\mRunFortyBEightTOne`–`\mRunFortyBEightTEight`) | abstract.tex:6 | measured-KVPRV001 | `run40_results.json:367,850`; `sync_metrics.py --check` AUDIT PASS (235 metrics), re-run by P0 | G1, P5 | measured ZK format |
| A14 | "34.3 GB peak VRAM" (`\mRunFortyBEightVramTEight`) | abstract.tex:6 | measured-KVPRV001 | `run40_results.json:854` | G1, P5 | measured ZK format |
| A15 | "1.53×–1.61× cumulative live-gating tax against post-hoc single-shot at 1,024 tokens" | abstract.tex:6 | measured-KVPRV001, **two builds mixed and unlike formats compared** | 1.53 = `h100_8b_inc_cum_b8_s / h100_8b_t1024_b8_prove_s` (run37, `prove_8b_T1024_spool_B8.log:305`); 1.61 = `run40_b8_cum2_s / run40_static_t1024_b8_s` (run40). The KV-Prove side is the non-ZK KVPRV001; the static side is FlashProve's ZK prover (review M1, S5). The tax covers turns 1–2 only, not the 8-turn chain the same sentence describes. | G1, P5, P7 | one build, measured ZK format |
| A16 | "remaining feasible past static proving's 2,048-token ceiling" | abstract.tex:6 | measured-other (a **configuration** refusal, not a resource limit) | `h100_run38/logs/commit_8b_T2048.log:104,116`: "not the standard parameter form (rotary-table) … at best status 14", `cp_commit: refused`. KV-Prove side: run40 t08 at ctx 4096, YES. | P5, P7 | measured, worded as a configuration ceiling |
| A17 | "… 4,096-token refusal **and memory limits**" | abstract.tex:6 | refusal: measured-other; **memory: unsupported** (no measurement) | `h100_run40/phase_d2_t4096_stdout.log` and `prove_8b_T4096_oom.log` (2 lines each) say only `NO: forest-keys`, with no VRAM reading. The ">80 GB" comes from the calibrated cost model: `h100_8B_single_shot_oom_while_kvProve_fits` (`ThreeRegimes.lean:893` [main only], `by decide`). | G1 (measure, or drop "memory"), P5, P7 | measured, or labelled model-predicted |
| A18 | "We also demonstrate pre-action tool gating in a proof-of-concept agentic harness" | abstract.tex:7 | measured-other (**toy backend**; GPU gate latency composed additively) | `kv-prove/harness/test_e2e_harness.py:7,73` uses `LeanToyBackend`; `FlashProveCUDABackend` exists (`backends.py:354`). Table `evaluation.tex:133` composes T_prove + T_verify + T_wire additively and says so. | P5 (state backend), optionally G1 | measured-other, stated precisely |
| A19 | "code is publicly available at github.com/kmrasmussen/kv-prove" | abstract.tex:7 | measured-other | `gh repo view` → `PUBLIC`. The default branch `main` contains the files the paper cites that `paper-rev` lacks (§8). | P9 (tag the release commit) | measured-other |

## 2. Introduction and contributions (`paper/sections/introduction.tex`)

| id | claim (short quote) | file:line | status today | evidence | fixing node(s) | target |
|---|---|---|---|---|---|---|
| I1 | FlashProve v1/v2 achieve "machine-checked soundness, completeness, and zero-knowledge" in the ROM | introduction.tex:6 | paper-argument (about FlashProve; citation) | `lean/AtFullSide/Face/TheSixLines.lean` exists (FlashProve, [rev,main]); the v2 claims come only from the citation | P1, P6 | paper-argument, citation verified |
| I2 | Anthropic reports "6–16×" and "160–190× vLLM serving time for long agent sessions" | introduction.tex:9 | paper-argument (external citation) | `flashprove2_2026`; repeated four times (review m11) | P1, P6, P7 | paper-argument, cited once in the intro and once in related work |
| I3 | Post-hoc single-shot "provides *zero* pre-action security … hits single-GPU VRAM and window ceilings" | introduction.tex:12 | paper-argument; ceilings are measured-other (A16, A17) | — | P7 | paper-argument |
| I4 | Naive re-proving incurs Θ(N²c) and Θ(N³c²) | introduction.tex:13 | cost-model | as A2 | P4b | cost-model |
| I5 | KV-Prove reuses "**blinded**, append-only commitments" | introduction.tex:14 | **false** for the measured system (KVPRV001 is clear); the Lean/C++ blinded merge leaks | evaluation.tex:19; plan N1 | Z0, C1, C2, G1 | measured ZK format |
| I6 | "Θ(c) per-turn trace, Θ(Nc²) attention" | introduction.tex:14 | cost-model, amortized | as A4 | G2, P4b | cost-model plus worst case |
| I7 | "peak VRAM bounded in c rather than T = Nc" | introduction.tex:14 | **false** as worded | Measured VRAM grows over the chain (run40 t01→t08: 31→34.3 GB; Table 3). The KV state is Θ(Nc·L·d_kv/ρ). The Lean model has an `M_kv` term (`kvProve_peak_vram_exact_savings`, `ThreeRegimes.lean:698` [main]). | P4b, P7 | cost-model with the correct wording |
| I8 | "decisive structural separation … *strictly orthogonal* to static-window prover speedups" | introduction.tex:17 | paper-argument | — | R2, P7 | paper-argument |
| I9 | "stateless static proving hits the 80 GB H100 VRAM wall by T=4096 at 8B scale" | introduction.tex:19 | **unsupported** by measurement (model-predicted) | as A17 | G1, P5, P7 | measured or labelled model |
| I10 | "keeps full-layer witness memory flat in the turn chunk c" | introduction.tex:20 | cost-model (witness only); the measured trend is consistent | `kvProvePeakVRAM` model (ThreeRegimes [main]); run40 VRAM | P4b | cost-model plus measured |
| I11 | "enabling single-GPU multi-turn verification past the static VRAM wall" | introduction.tex:20 | measured-KVPRV001 (past the static *refusal*; the wall is model-only) | run40 t08 ctx 4096 YES; A17 | G1, P5 | measured ZK format |
| I12 | "matches single-shot's asymptotic trace and attention compute identically (Thm 4.4)" | introduction.tex:21 | cost-model | `kvProve_exact_live_gating_tax` (`ThreeRegimes.lean:507` [main only]) | P4b | cost-model |
| I13 | live-gating tax "1.53×" (8B, H100, 2×512, B=8) and "2.74×" (1B, RTX 4090, 8×64) | introduction.tex:21 | measured-KVPRV001 | `\mHOneEightBTaxBEight` from run37; `\mRTXOneBTax` = `rtx_1b_inc_cum_s / full_t512_s` from `data/raw_logs/docs_kv_prove/RTX4090_LAB_NOTEBOOK.md`; run34 log names KVPRV001 (`gpu_runs/2026-12-18_rtx4090_incremental_kvprove_multiturn_run34.md`) | G1, P5 | measured ZK format |
| I14 | "26.7%–2.45× lower peak VRAM" | introduction.tex:21 | measured-KVPRV001 | `\mHOneEightBVramSavePctBEight` (run37 T1024 B8 vs inc p512 B8); `\mRTXOneBVramRatio` (RTX notebook:144) | G1, P5 | measured ZK format |
| I15 | "We implement and empirically evaluate KV-Prove on FlashProve v1 (0.16.0)" | introduction.tex:22 | measured-KVPRV001 | run37–40 logs | G1 | measured ZK format |
| I16 | "it applies directly atop FlashProve 2's bit-trace/checksum prover and holographic verifier stack" | introduction.tex:22 | **unsupported** | review S2; no port and no analysis in the repo | R2, P6, P7 | paper-argument (per R2), or removed |
| I17 | "causal attention at position i reads past positions j < i *exclusively* through clamped 12-bit (K,V)" | introduction.tex:26 | mechanized-unconditional (implied by equivalence) | `runChunk_eq_model` (`Equivalence.lean:820`), from `KVCache.matchesTrace` alone | — | mechanized-unconditional |
| I18 | "(K,V) accounts for only 1.2%–2.4% of the per-token layer trace" | introduction.tex:27 | **unsupported** (no source found) | `rg` over `paper/scripts`, `kv-prove/KVProve` [rev,main] and `docs/` found no derivation of 1.2 or 2.4 % | P5 or P3 (add a sync_metrics entry or a Lean cost lemma) | cost-model with provenance |
| I19 | "we eliminate cross-turn re-computation while preserving soundness, completeness, and zero-knowledge without recursive SNARKs or IVC" | introduction.tex:28 | **false** today (ZK broken by the merge; soundness/completeness conditional) | A6–A8 | Z0…T5, P7 | mechanized-unconditional |
| I20 | "We design, implement, and formally verify KV-Prove as a direct extension (fork) of FlashProve v1's … implementation and Lean formalization" | introduction.tex:31 | mechanized-conditional / measured-KVPRV001; **"extension of the Lean formalization" is misleading** | The KV-Prove verifiers (`KVProve.verifySumcheck`, `verifyLogUp`, `verifyTurn*`) are standalone, outside FlashProve's `compile`, so FlashProve's theorems do not cover them (DAG F0 background) | F0, T5, P7 | per F0 route |
| C1a | Contribution 1: "formalize and construct an incremental multi-turn … protocol that carries only the (K,V) prefix state" | introduction.tex:34-35 | mechanized-unconditional (state sufficiency, via equivalence); "construct" = KVPRV001 on GPU | as A9; run40 | — | unchanged |
| C1b | Contribution 1: "matching post-hoc single-shot's asymptotic Θ(Nc) activation and Θ(N²c²) attention totals" | introduction.tex:35 | cost-model | as A2, A4 | P4b | cost-model |
| C1c | Contribution 1: "bit-for-bit equivalence … across dense GQA and MoE architectures" | introduction.tex:35 | mechanized-unconditional | `runTurns_eq_model` over FlashProve `IntegerTransformer.model` (`lean/IntegerModel/Model.lean:719`), which covers MoE | — | mechanized-unconditional |
| C1d | Contribution 1: "span-adaptive acceptance policies" | introduction.tex:35 | mechanized-conditional (soundness under the A6 hypotheses); verdict *equivalence* is mechanized for exact-match only | `multiTurnSoundBytes_spanAdaptive` (`OnBytesTurn.lean:3823`); `KVProve/Policy.lean` has only `turnMatchesPolicy_exact_iff` and `turnMatchesPolicy_allExact` | T5, P4a | mechanized-unconditional |
| C2a | Contribution 2: "identify the finite opening-budget exhaustion problem" | introduction.tex:37 | paper-argument (a correct observation); the static-cap form is mechanized | `kvBlock_hides_across_turns` hypothesis `hMaskBudget : (N-1)*q ≤ C.b` (`ZeroKnowledge.lean:200`); `m47a_static_kvMask_quadratic` (`Asymptotics.lean:1009`) | — | paper-argument |
| C2b | Contribution 2: "resolve it through geometric binary LSM compaction with explicit re-blinding" | introduction.tex:37 | **false** (the merge reveals μ and is unsound; r_ℓ inconsistent) | plan N1, N3; A5 | Z0, Z0r, Z1, Z2, Z3a, Z3b, C0, C1, C3 | mechanized-unconditional plus a passing C0 |
| C2c | Contribution 2: "achieving O(log t) active roots at turn t" | introduction.tex:37 | cost-model (mechanized-unconditional) | `lsm_perTurn_roots_le_log2` (`Asymptotics.lean:332`) | — | unchanged |
| C2d | Contribution 2: "O(1) amortized mask overhead as N → ∞" | introduction.tex:37 | mechanized-conditional (as A5) | as A5 | Z3b, P3 | mechanized-unconditional |
| C2e | Contribution 2: "with machine-checked multi-turn soundness and zero-knowledge" | introduction.tex:37 | mechanized-conditional (as A6, A8) | as A6, A8 | T5, P7 | mechanized-unconditional |
| C3 | Contribution 3: "cross-layer batched KV polynomial openings and masked sumchecks (collapsing L openings to 1 per turn), virtualized residual additions, (K,V) trace deduplication, … single-limb Goldilocks packing with global four-table pooled LogUp" | introduction.tex:38-39 | mechanized-conditional (Lean spec plus conditional soundness only); **not implemented in CUDA, not measured** | Lean: `verifyTurnM46`/`M47b`/`M48` (`KVProve/Verifier.lean` [main] 906/1362/1593); M48 soundness `M48Sound.lean`. Not in CUDA: evaluation.tex:20. Bad-challenge bounds are genuinely proved (review M2a). | X1, C4, G1, T5, P3, P5 | measured plus mechanized-unconditional |
| C4a | Contribution 4: "extend FlashProve's CUDA prover, C++ verifier … to full rectangular c×(P+c) attention sumchecks" | introduction.tex:41 | measured-KVPRV001 | run37–40 incremental runs (YES verdicts) | — | measured ZK format (G1) |
| C4b | Contribution 4: "… and Lean security formalization … with **verified KV-prefix binding**" | introduction.tex:41 | mechanized-conditional (`kvFold_sound` under its hypotheses); the measured binary binds a **clear** hashed checkpoint | `kvFold_sound` (`KVFoldSound.lean:513`); KVPRV001 per evaluation.tex:19 | T2, T5, C4 | mechanized-unconditional plus conformance |
| C4c | Contribution 4: "benchmark all three proving regimes on … H100 SXM5 (8B) and … RTX 4090 (1B)" | introduction.tex:41 | measured-KVPRV001 (KV-Prove) and measured-other (static baselines) | run37/39/40; RTX notebook | G1 | measured ZK format |
| C4d | Contribution 4: "alongside a 3-vector adversarial tamper suite" | introduction.tex:41 | measured-KVPRV001 (sanity checks, not soundness evidence) | `h100_run38/logs/verify_8b_tamper_{ckpt,o_new,prefix_k}.log` | C0, P5 | measured, framed as sanity checks plus the C0 forgery test |
| C4e | Contribution 4: "demonstrate live pre-action tool gating in a proof-of-concept agentic harness" | introduction.tex:41 | measured-other (toy backend) | as A18 | P5 | as A18 |

## 3. Theorem statements and the formalization claim (`paper/sections/security.tex`)

| id | claim (short quote) | file:line | status today | evidence | fixing node(s) | target |
|---|---|---|---|---|---|---|
| S0 | "three core cryptographic guarantees … in the ROM, **all machine-checked** in Lean" | security.tex:4 | mechanized-conditional; **ROM is not modelled** (fixed hash, no Q_H) | as A6–A8; `runEager blake2bFam` in all byte-level theorems | T3, T5, P4a | mechanized-unconditional (ROM) |
| S1 | Thm 4.1: incremental evaluation "produces bit-for-bit identical **output logits**, integer-domain validity flags, and **policy verdicts at every position**" for dense GQA / MoE, with or without RoPE | security.tex:6-10 | mechanized-unconditional for next-token output (`Option`, so validity is included), KV and per-position `choices`; **policy-verdict equality is proved only for exact-match**; per-position *logits* are not in the statement | `runTurns_eq_model` (`Equivalence.lean:991`; hypotheses `hNonEmpty`, `hVocab`), `runChunk_eq_model` (`:820`, includes `choices`), `sessionMatchesExact_eq_full` (`Turn.lean:171`) | P4a (narrow the wording) or a small Lean lemma for span-adaptive verdicts (no node yet; see §7) | mechanized-unconditional, wording matched |
| S2 | Thm 4.2 "Multi-Turn **Knowledge** Soundness in the ROM": accept all N turns ⇒ policy holds, or Pr[forge] ≤ N·ε_turn(L,B,v,q,\|T\|) + ε_weight, with ε_turn summing the listed Schwartz–Zippel terms | security.tex:12-19 | mechanized-conditional(`TurnSumchecksSound`, `TurnLookupsSound`, `TurnKVFoldSound`, `ExtractedKVBlocksMatchesCache`, `TurnProofRangeBounded`, `TurnOpeningsAndLogUpSpec`, `TurnLayersAndNormSound`, `hWeight`, `hTurn`, `hSound`); **no extractor; no Q_H; ε_turn's terms come from four different milestone verifiers that are never composed** | `multiTurnSound_underPolicy` (`MultiTurnSound.lean:1255`), `singleTurnStepSound_of_primitives` (`:860`), `multiTurnSoundBytes_exact`/`_spanAdaptive` (`OnBytesTurn.lean:3615,3823`), `multiTurnSound_m47a_underPolicy` (`LSMReblindSound.lean:480`). LSM is in `verifyTurnM47a` only; batched KV and pooled LogUp in `verifyTurnM48` only (`SessionStateM32`, no LSM). | T1/Z1 (one composed verifier), T2, T3, T5, P2, P4a | mechanized-unconditional (ROM, Q_H); "soundness", or knowledge soundness with an extractor |
| S3 | New SZ terms "add < 2^-172 per turn (< 2^-162 over N=1,000)"; union bound costs "log₂N" bits; FlashProve's "126.2-bit" and "2^-101 formal compiled-ROM floor" | security.tex:21-22 | paper-argument | Arithmetic on the paper's own bounds; FlashProve figures are cited | T3, P4a | paper-argument derived from T3's statement |
| S4 | Thm 4.3: "every accepted turn proof emits 0 B of clear intermediate activations" | security.tex:26 | **false**: the KVPRV002 merge reveals p = p̂ − μ (Lean and C++), and the measured KVPRV001 ships clear KV | plan N1; `ReblindMergeProof` fields `leftMaskEval/rightMaskEval/mergedMaskEval` (`LSMReblind.lean:161-163` [main]) | Z0, Z1, Z3a, C1, T4, T5 | mechanized-unconditional |
| S5 | Thm 4.3: "every refused turn emits an empty 0 B refusal" | security.tex:26 | mechanized-unconditional | `refusedTurnBytes_empty` (`OnBytesTurn.lean:3315`), `refusedTurnM47aBytes_empty` (`LSMReblindSound.lean:2322`) | — | unchanged |
| S6 | Thm 4.3: "r_ℓ = (2^ℓ+2)q fresh uniform RS mask symbols — strictly covering … birth, … 2^ℓ q active-turn …, and q retirement" | security.tex:27 | **false / inconsistent**: [rev] Lean is `2^ℓ·q`; [main] Lean is `(2^ℓ+2)·q` in `lsmLevelMaskBudget`, but the M4.7a verifier opens per layer and uses `(2^ℓ·L+2)·q`; `(2^ℓ+2)q` suffices only with cross-layer batched KV openings, which live in a different verifier (`verifyTurnM48`) | `M32Spec.lean:111` [rev] / `:112` [main]; `LSMReblind.lean:72,570,595` [main]; `m47a_unbatched_perLayer_kv_openings_fails_general_zk` (`GeneralSecuritySpec.lean:592` [main]) | Z0, Z3b, P3 | mechanized-unconditional, one formula |
| S7 | Thm 4.3: "preserving exact column uniformity … across arbitrarily large KV-cache horizons N → ∞ with no static Turn-1 cap" | security.tex:27 | mechanized-conditional(`hPerTurnSim`, `hRootSim`); the "unbounded" theorem holds by **parameter redefinition** (`ppUnb`), and the block-hiding lemma is never connected to the top-level ZK statement | `m47a_multiTurn_zeroKnowledge` (`LSMReblindSound.lean:937`), `m47a_reblindedBlock_hides_unbounded` (`:883`) | L0, Z3a, Z3b, T4, T5, P2 | mechanized-unconditional |
| S8 | Thm 4.3: "for any session within … N ≤ R_leaf = 688,127 … or up to 4.89×10^11 batches across 710,324 leaf tables" | security.tex:27 | mechanized-unconditional (arithmetic) [main only] | `flashProve_leaf_budget_fits`, `_sharp`, `flashProve_anchor_budget_fits` (`GeneralSecuritySpec.lean:110-125` [main]); FlashProve `lean/AtFullSide/CompletenessAndZeroKnowledge/LifeNumberAt135.lean` | P2 (cite the main file after the rebase) | unchanged |
| S9 | Prop 4.5 (completeness): honest execution is accepted "with probability at least 1 − N·ε_comp, ε_comp ≤ 2^-40" | security.tex:30-32 | **mechanized-conditional (circular)**; the probability bound is paper-argument (inherited from FlashProve) | as A7: `m47a_complete_on_honest` assumes acceptance; no Lean statement has 2^-40 | Z1, T1, T5 (§7) | mechanized-unconditional |
| S10 | Prop 4.5: "Any rare honest rejection triggers an empty 0 B refusal and leaves verifier state unchanged" | security.tex:33 | mechanized-unconditional | `refusedTurnBytes_empty` part 3: `verifyTurnM32BytesROM … ByteArray.empty = PMF.pure (false, st)` | — | unchanged |
| S11 | "We formalize Theorems 4.1–4.3 and Prop 4.5 … in the ROM … importing FlashProve's compiled security library with no additional coding-theory conjectures" | security.tex:37 | **false** in part: KV-Prove verifiers sit outside FlashProve's `compile`, so the imported theorems do not apply to them; there is no ROM (as S0) | DAG F0 background; A6 | F0, T3, T5, P4a | mechanized-unconditional, per the F0 route |
| S12 | "We further validate our CUDA prover … against our executable Lean specification on randomized test vectors across field, sumcheck, transcript, and Merkle primitives" | security.tex:38 | measured-other (**primitives only**, not whole turns) | `prover/tests/cuda_lean_diff_vectors.cu` ↔ `kv-prove/KVProve/DiffTest.lean`; `data/raw_logs/docs_kv_prove/gpu_runs/2026-12-17_l4_m6_diff_vectors_run11.json`; `…_m6_diff_10seed_fuzz_run19.log` | C3, C4 | measured-other plus whole-turn conformance |
| S13 | "enabling machine-checked multi-turn soundness, unbounded-horizon LSM hiding, and differential validation against our production CUDA prover" | security.tex:40 | mechanized-conditional / **false** ("unbounded-horizon LSM hiding": see S7; "production CUDA prover" differential = primitives only) | S7, S12 | T5, C4, P4a | mechanized-unconditional plus conformance |
| S14 | Thm 4.4(1): "C_kv(N,c) = C_single(N,c) + (N−1)F", work-optimal as F→0, post-hoc strictly faster for N≥2, F≥1 | security.tex:76-81 | cost-model [**main only**; `ThreeRegimes.lean` is missing on `paper-rev`] | `kvProve_exact_live_gating_tax` (`ThreeRegimes.lean:507`), `kvProve_rect_live_gating_tax_bound` (`:582`), `kvProve_relative_tax_bound` (`:551`), `postHoc_strictly_faster_when_floor_positive` (`:535`) | P4b (label as cost model), rebase paper-rev onto main | cost-model |
| S15 | Thm 4.4(2): VRAM savings (M_act − M_kv)(N−1)c; a finite OOM horizon exists | security.tex:82 | cost-model [main only] | `kvProve_peak_vram_exact_savings` (`:698`), `single_shot_hits_vram_wall_while_kvProve_fits` (`:741`; hypotheses `2·M_kv ≤ M_act`, `M_base + 2·M_act·c ≤ V_max`) | P4b | cost-model |
| S16 | Thm 4.4(3): naive costs (N+1)/2× more trace and ≥ (N+1)/3× more attention | security.tex:83 | cost-model [main only] | `naive_trace_theta_N_over_kvProve` (`:599`, exact equality), `naive_attn_theta_N_over_kvProve` (`:279`), `kvProve_strictly_dominates_naive` (`:664`) | P4b | cost-model |
| S17 | "Instantiating Thm 4.4 on our empirically calibrated GPU cost parameters in Lean reproduces the exact measured ordering … and post-hoc single-shot exceeding 80 GB HBM3 at T=4096" | security.tex:87 | cost-model (`by decide` on calibrated constants) [main only]; the 4096 OOM is a **model prediction** | `rtx4090_1B_three_regimes_t512` (`:857`), `h100_8B_three_regimes_t1024_c512` (`:873`), `h100_8B_single_shot_oom_while_kvProve_fits` (`:893`) | P4b, P5 | cost-model, labelled as a prediction |
| S18 | Table 2 and the paragraph "machine-checked asymptotic bounds" (O(log t) roots, O(N log N) openings, O(1) mask ratio, cross-layer O(N log d) rounds, O(N) KV openings, Θ(m) weight openings, Ω(N) online lower bounds) | security.tex:69, 89-95, 99 | cost-model | `lsm_perTurn_roots_le_log2`, `lsm_total_roots_le_nlogn`, `m47a_reblinded_maskRatio_O1`, `m46_sumcheckRounds_asymptotic_depth_L`, `m48_kvOpen_depth_asymptotic`, `temporalBatch_constant_factor_bound`, `liveTotalProofBytes_ge_linear_in_N` (`Asymptotics.lean`) | P4b (symmetric table; m6) | cost-model |
| S19 | "47.9%–48.6% fewer committed trace elements" | security.tex:94 | cost-model (not measured; also applies to static proving: review m6) | `M48CostProofs.lean:178`, `CostModel.lean:318` [main], `FusedFramePacking.lean:20` [main only] | X1, P4b, P5 | measured (X1 acceptance) |

## 4. Figure, table and algorithm captions

| id | claim (short quote) | file:line | status today | evidence | fixing node(s) | target |
|---|---|---|---|---|---|---|
| F1 | Fig. 1: "Measured 8-turn scaling … completes all 8 turns … within 34.3 GB … 1.61× live-gating tax … beating naive re-proving from Turn 2 onward"; dotted lines are an "H100-calibrated model" | main.tex:99 | measured-KVPRV001 (solid) plus cost-model (dotted); the format is not named; "beating naive from Turn 2" is measured only at Turn 2 (1k) | run40; static-side curves past 1k are modelled | G1, P5 | measured ZK format, measured points only |
| F2 | Fig. 2: "Per-turn proving time stays nearly flat (3.01–3.88 s/req)"; "cumulative tax … ≈1.6×–2.1× while naive re-proving climbs past 4×" | main.tex:108 | per-turn: measured-KVPRV001; **2.1× and >4×: cost-model** (they use the calibrated single-shot model past 1k, as the caption says) | run40; the caption itself | G1, P5 | measured ZK format |
| F3 | Fig. "KV-Prove overview": "carries a **blinded**, append-only commitment to the past (K,V) prefix" | method.tex:10 | **false** for the measured system; the blinded design leaks at merge | as I5 | Z0, C1, P3 | true for the shipped format |
| Tb1 | Table 1 caption: "KV-Prove is the first post-quantum hash-based system supporting live incremental multi-turn KV-cache proving with **machine-checked ROM security**" | background.tex:73 | "first": paper-argument; "machine-checked ROM security": **false** today (conditional, no ROM; S0) | — | P1, P6, T3, T5 | paper-argument plus mechanized-unconditional |
| Tb1r | Table 1 KV-Prove row "Max Scale: **400B-arch.**†" | background.tex:87 | **unsupported** as a scale result (largest measured: 8B synthetic) | review S3 | P6 | "8B (measured)" |
| Tb2 | Table 2 caption: "active roots … O(1) mask ratio come from re-blinded LSM compaction, O(N) KV openings from cross-layer batching, weight openings drop … to Θ(m)" | security.tex:99 | cost-model | as S18 | P4b | cost-model |
| Tb3 | Table 3 caption (H100 three-regime, 2-turn c=512, B ∈ {8,1}; T=2048 "Refused by … rotary-table ceiling (ℓ_T ≤ 10, status 14)"; "3-vector adversarial soundness") | evaluation.tex:39 | measured-KVPRV001 / measured-other; the format is not named; "adversarial soundness" overstates sanity tamper tests | run37 logs; `h100_run38/logs/commit_8b_T2048.log:104,116`; `verify_8b_tamper_*.log` | G1, C0, P5 | measured ZK format |
| Tb4 | Table 4 caption (8-turn chain): "27/27 verified YES"; static T=1024 numbers; "static T=4096 fails with NO: forest-keys **and >80 GB VRAM**" | evaluation.tex:87 | measured-KVPRV001; static T=1024 measured-other (`run40_results.json:921-970`); **">80 GB VRAM" unsupported** (A17) | run40 | G1, P5 | measured ZK format; memory claim measured or removed |
| Tb5 | Table (gate latency): "T_gate = T_prove + T_verify + T_wire+PKI … composed additively from measured GPU proving, 16-thread ARM64 CPU verification, and live localhost … harness timings (WAN … excluded)" | evaluation.tex:133 | measured-KVPRV001 plus measured-other, **composed, not end-to-end** (the caption says so) | sync_metrics; review Q6 (verify-time methodology) | E0, G1, P5 | measured ZK format, method per E0 |
| Ta1 | Appendix A artifact map: cites `GeneralSecuritySpec.lean`, `ThreeRegimes.lean`, `SparseMoEOpening.lean`, `FusedExactServing.lean`, `crates/kv-prove-verify/`, and KVPRV002 "10/10 tests, 5/5 tamper rejections"; DiffTest "52/52 checks" | appendix.tex:9-25 | paths: **exist on main, missing on paper-rev** (§8). KVPRV002 tests: measured-other, but the suite misses the μ_M forgery (C0) | `git cat-file` on both trees; `blocks/frame/tests/kv_blinded_test.cpp` [main] | C0, P3, rebase | measured-other plus a passing C0 |
| Ta2 | Appendix A soundness-module table: "10 machine-checked formal security modules" (bounds per module) | appendix.tex:32-48 | mechanized-conditional (10 files exist [rev,main]). The `LSMReblindSound.lean` row's "Degree-1 merge binding ≤ 1/\|E\|" is about arbitrary field elements and is **not connected to the verifier** (plan N1). | `lsmReblindMerge_linearConsistency_badCount_le` (`LSMReblindSound.lean:95`), `lsmReblindMerge_binding` (`:200`) | Z2, P2 | mechanized-unconditional |
| Ta3 | Table (RTX 4090 three-regime, 8×64): "Every proof passes end-to-end C++ verification" | appendix.tex:71 | measured-KVPRV001 | RTX notebook; `gpu_runs/…run34.md` (names KVPRV001) | G1 (RTX rerun) | measured ZK format |
| Ta4 | Table (RTX incremental): "All 9/9 honest runs pass, and 3/3 adversarial tampering attacks … are rejected" | appendix.tex:89 | measured-KVPRV001 (sanity tamper) | as Ta3 | G1, C0, P5 | measured ZK format |
| Ta5 | Tables "Analytical Model Projection" (5-regime; optimization ablation): "Every stage is backed by an extrinsic Lean dominance theorem" | appendix.tex:137, 156 | cost-model (stage theorems not enumerated in the caption; `M31/M32/M46/M47a/M47b/M48CostProofs.lean` exist [rev,main]) | `kv-prove/KVProve/*CostProofs.lean` | P4b, P5 (name the theorems) | cost-model |
| Ta6 | Algorithm 1 "Explicit LSM Re-Blinding Merge": open (p̂, μ) for L, R, M and check p̂_M + (μ_L + αμ_R) = μ_M + (p̂_L + αp̂_R) | appendix.tex:188-197 | **false** (leaks μ; trivial identity; misdescribes the split fold) | review M3; plan N1; `verifyLSMReblindMerge` (`LSMReblind.lean:368-426` [main]) | Z0, Z1, P3 | replaced by the Z0 design |
| Ta7 | sm_89 audit table: "All sites produce bit-for-bit identical proof bytes" | appendix.tex:233 | measured-other | `data/raw_logs/docs_kv_prove/gpu_runs/2026-12-17_l4_flashprove_sm89_smem_audit.md`, `…_sm89_build_and_tests.log` | — | unchanged |
| Ta8 | Weight-budget table: R_leaf = 688,127; M_max = 710,324; 1.17×10^13 | appendix.tex:328 | mechanized-unconditional (arithmetic) [main only] | as S8 | P2 | unchanged |

## 5. Conclusion (`paper/sections/discussion.tex`)

| id | claim (short quote) | file:line | status today | evidence | fixing node(s) | target |
|---|---|---|---|---|---|---|
| K1 | "Verifying autonomous, tool-calling LLM agents is fundamentally an *online* problem …" | discussion.tex:51 | paper-argument | — | — | paper-argument |
| K2 | "live pre-action cryptographic verification does not require heavyweight recursive SNARKs or hardware enclaves" | discussion.tex:52 | paper-argument; holds only once the ZK format works | depends on A3, A8 | Z0…G1 | paper-argument plus measured |
| K3 | "by persisting **blinded** (K,V) prefix commitments with geometric LSM re-blinding and cross-layer batching" | discussion.tex:52 | **false** for the built system (as A3) | A3 | C1, X1, G1 | measured ZK format |
| K4 | "matches post-hoc single-shot's asymptotic trace and attention complexity" | discussion.tex:52 | cost-model | as I12 | P4b | cost-model |
| K5 | "keeping peak GPU memory bounded in chunk size c" | discussion.tex:52 | **false** as worded (as I7) | I7 | P4b, P7 | correct wording |
| K6 | "preserving machine-checked soundness, completeness, zero-knowledge, and full-prefix equivalence in Lean" | discussion.tex:52 | soundness/ZK: mechanized-conditional; completeness: circular; equivalence: mechanized-unconditional | A6–A9 | T5, P7 | mechanized-unconditional |
| K7 | "a modest cumulative GPU proving tax (1.53× at 8B on H100 SXM5, 2.74× at 1B on RTX 4090) for live pre-action gating … and 26.7%–2.45× lower peak VRAM" | discussion.tex:53 | measured-KVPRV001 | as I13, I14 | G1, P5, P7 | measured ZK format |
| K8 | "beyond single-GPU static ceilings, it stays feasible where single-GPU single-shot fails" | discussion.tex:53 | measured-KVPRV001 (KV side) / measured-other (static refusal) | A16, A17 | G1, P5 | measured |
| K9 | Combining with FlashProve 2 "offers a direct path to eliminating both the 160–190× multi-turn agentic proving blowup and the client verification bottleneck" | discussion.tex:54 | **unsupported** (review S2) | — | R2, P6, P7 | paper-argument per R2, as future work |

## 6. LLM-use statement (`paper/main.tex`)

| id | claim (short quote) | file:line | status today | evidence | fixing node(s) | target |
|---|---|---|---|---|---|---|
| U1 | "fully agent-driven workflow orchestrated in Google Antigravity using Gemini 4 Neon …" | main.tex:129 | paper-argument (self-report). **Becomes incomplete**: the revision DAG is executed by Claude (Claude Code) agents, and v1 must disclose that too. | This PR's attribution | P7 | paper-argument, updated |
| U2 | Human author's role, "takes full responsibility" | main.tex:132 | paper-argument | — | P7 | paper-argument |
| U3 | Agents wrote "all Lean specifications …, all CUDA/C++ … (`prover/`, `verifier/`, `blocks/`, `crates/kv-prove-verify/`) …" | main.tex:133 | paper-argument; `crates/kv-prove-verify/` exists only on main | §8 | P7, rebase | paper-argument |
| U4 | "every theorem is mechanically verified by Lean's kernel" | main.tex:135 | type-checking is plausible (no `sorry`/`axiom`; **not kernel-built by P0**); the **implied cryptographic content is mechanized-conditional** (review M2 req. 4) | grep on both trees | P2 (`#check` script), P9 (CI build), P7 (wording) | mechanized, wording per P2 |
| U5 | "every prover/verifier modification is tested against honest and adversarial tamper inputs on real GPUs" | main.tex:135 | **false**: KVPRV002 C++ has CPU unit tests only (no GPU run), and its tamper suite misses the μ_M forgery | evaluation.tex:20 ("GPU timing benchmarks planned next"); C0 expected-fail | C0, G1a, G1 | measured-other |
| U6 | "every bibliography entry is verified against its primary source" | main.tex:135 | unsupported (review m10 could not verify several 2026 entries) | — | P1 | measured-other (P1 audit log) |

---

## 7. Claim problems not already in the review or plan (new findings, P0)

| tag | finding | rows | suggested owner |
|---|---|---|---|
| **P0-N8** | Session completeness is circular. Every `*_complete_on_honest` theorem (M46, M47a, M47b, M48) takes an `Honest*Session` predicate that already contains `verifyTurn… = (true, stNext)` for each turn, so the conclusion "the verifier accepts" is assumed. No Lean statement bounds honest rejection (2^-40). The DAG has merge completeness (`Z1`) but no node for session completeness from component lemmas over a concrete prover. | A7, S9, K6 | extend `T1`/`T5` acceptance: "honest = `T1` prover output; completeness derived from `sumcheck_complete`, `logup_complete`, `zkrs_verifyOpening_complete` and the new merge completeness" |
| **P0-N9** | The plan's code facts were checked against the **paper branch**, not `main`. On `origin/main` @ `b967d56c`: (a) **KVPRV002 is on main**: dc8c1057 is an ancestor, and `cp_verify.cpp:1263,3460` and `layer_prove.cuh` are wired, so plan N2 is wrong and `C2` is a rework-and-reland, not a first landing. (b) `GeneralSecuritySpec.lean`, `ThreeRegimes.lean`, `SparseMoEOpening.lean`, `FusedExactServing.lean` and `crates/kv-prove-verify/` **exist on main**, so plan N4 ("file does not exist") holds only for `paper-rev`. (c) `lsmLevelMaskBudget` is already `(2^ℓ+2)q` on main. | Ta1, S6, S8, S14–S17, A5 | integrator: rebase `paper-rev` onto `main` early, and re-baseline the plan's N2/N4 |
| **P0-N10** | No single Lean verifier has the paper's full feature set. LSM re-blinding is only in `verifyTurnM47a` (per-layer KV openings, so its budget is `(2^ℓ·L+2)q`). Cross-layer batched KV plus pooled LogUp are only in `verifyTurnM48` (`SessionStateM32`, no LSM). Thm 4.2's ε_turn adds terms from both as if they were one protocol, and the paper's `(2^ℓ+2)q` is valid only for the never-built combination. `GeneralSecuritySpec.lean` [main] even proves the per-layer M4.7a openings break `(2^ℓ+2)q` (`m47a_unbatched_perLayer_kv_openings_fails_general_zk`). | A6, S2, S6, C3 | `Z1` (the new KV layer's verifier must include batching) and `T1`; P8a's protocol box must describe the composed verifier |
| **P0-N11** | `GeneralSecuritySpec.lean` [main] proves the budget over an **abstract event-trace model** (`AdaptiveProtocol`, `patchedKVProveProtocol`), not over `verifyTurnM47a`. Its "sharpness" is one counterexample (`old_2powl_budget_fails_general_zk`: ℓ=0, two turns), not minimality for all ℓ. The paper's "exact and sharp across arbitrary N-turn adaptive carry-chain traces" (appendix.tex:308) overstates it. | S6, Ta1 | `Z3b` (connect to the real verifier), `P2` |
| **P0-N12** | The "4,096-token … memory limits" / ">80 GB VRAM" for static proving is **not measured**: both run40 artifacts say only `NO: forest-keys`. The 80 GB wall is the calibrated Lean cost model (`h100_8B_single_shot_oom_while_kvProve_fits`). The review's S4 covers the dotted lines in Fig. 1, but not this abstract, intro and Table 4 wording. | A17, I9, Tb4 | `G1` (measure or attribute), `P5`/`P7` |
| **P0-N13** | Thm 4.1's wording exceeds `runTurns_eq_model`: it claims identical "output logits" and "policy verdicts at every position". Lean proves next-token output, KV and `choices`, and verdict equality only for exact-match (`sessionMatchesExact_eq_full`). It says nothing for clipped-gap/span-adaptive verdicts. | S1, C1d | `P4a` (narrow), or a small Lean lemma |
| **P0-N14** | The "1.2%–2.4% of per-token layer trace" figure (intro:27) has no source in `sync_metrics.py`, the Lean or the docs. | I18 | `P5` (add provenance) |
| **P0-N15** | The pre-action gating "demonstration" runs on `LeanToyBackend` (`test_e2e_harness.py`). The GPU gate latency is composed additively, not measured end-to-end. | A18, C4e, Tb5 | `P5` |
| **P0-N16** | The abstract's tax range attaches a 2-turn (1k-token) tax to an "8 consecutive 512-token turns" sentence. Neither number is an 8-turn tax. (The review's S5 covers the build mix, not this.) | A15 | `P7` |
| **P0-N17** | The LLM-use statement names only Gemini/Antigravity agents. The revision is being done by Claude Code agents, so v1's statement must disclose that. | U1 | `P7` |

## 8. Index of Lean names and artifact paths cited in the paper

"rev" = `paper-rev` @ `000de82d`; "main" = `origin/main` @ `b967d56c`; "FP" = FlashProve tree `lean/` (identical on both). Every name was found with `rg` at the location given.

### Lean files

| cited as | rev | main | location / note |
|---|---|---|---|
| `KVProve/Equivalence.lean` | yes | yes | `kv-prove/KVProve/` |
| `KVProve/Verifier.lean` | yes | yes | |
| `KVProve/CostModel.lean`, `KVProve/Asymptotics.lean`, `KVProve/DiffTest.lean` | yes | yes | |
| `KVProve/GeneralSecuritySpec.lean` | **no** | yes | added d2c3a511; proves budget lemmas on an abstract trace model (P0-N11) |
| `ThreeRegimes.lean` | **no** | yes | added a6ae9c20; source of Thm 4.4 |
| `SparseMoEOpening.lean` | **no** | yes | added 7df4238b |
| `FusedExactServing.lean` | **no** | yes | added ad8805d9/ed5a646f |
| `Bridges.lean`, `KVFoldSound.lean`, `MultiTurnSound.lean`, `ZeroKnowledge.lean`, `OnBytesKV.lean`, `OnBytesTurn.lean`, `CrossLayerSound.lean`, `LSMReblindSound.lean`, `VirtualTraceSound.lean`, `M48Sound.lean` | yes | yes | `kv-prove-soundness/Soundness/` (10 modules, as claimed) |
| `TheSixLines.lean` | FP | FP | `lean/AtFullSide/Face/TheSixLines.lean` |
| `ZeroKnowledgeBeforeHashing.lean` | FP | FP | `lean/VerifiableInference/Final/` |
| `LifeNumberAt135.lean` | FP | FP | `lean/AtFullSide/CompletenessAndZeroKnowledge/` |

### Lean declarations

| cited name | exists | location | hypotheses / note |
|---|---|---|---|
| `runTurns_eq_model` | rev, main | `Equivalence.lean:991` | `hNonEmpty`, `hVocab` only |
| `runChunk_eq_model` | rev, main | `Equivalence.lean:820` | `hMatch`, `hNonEmpty`, `hPastVocab` |
| `intToE_injective_of_abs_lt` | rev, main | `MultiTurnSound.lean:386` | range bounds |
| `singleTurnStepSound_of_primitives` | rev, main | `MultiTurnSound.lean:860` | `hWeights`, `hSumcheck: TurnSumchecksSound` (deterministic), `hLookup: TurnLookupsSound`, `hKVFold`, `hKVMatch`, `hRange`, `hRecOpenings`, `hTurnArith` |
| `multiTurnSound_underPolicy` | rev, main | `MultiTurnSound.lean:1255` | `hWeight`, `hTurn`, `hSound` (union bound only) |
| `SessionKVBound` | rev, main | `MultiTurnSound.lean:107` | def |
| `multiTurnSoundBytes_exact` | rev, main | `OnBytesTurn.lean:3615` | as above plus `hExact`; `runEager blake2bFam` (fixed hash) |
| `multiTurnSoundBytes_spanAdaptive` | rev, main | `OnBytesTurn.lean:3823` | same shape |
| `refusedTurnBytes_empty` | rev, main | `OnBytesTurn.lean:3315` | none (unconditional) |
| `decodeU64_encodeU64`, `decodeF_encodeF`, `decodeE_encodeE`, `decodeDigest_encodeDigest`, `decodeZKRSFoldedKVOpening_encodeZKRSFoldedKVOpening` | rev, main | `OnBytesKV.lean:247,291,335,358,1413` | codec roundtrips |
| `decodeSuccinctTurnProof_encodeSuccinctTurnProof`, `decodeTurnVerdict_encodeTurnVerdict` | rev, main | `OnBytesTurn.lean:1539,1717` | codec roundtrips |
| `kvFoldBytes_sound` | rev, main | `OnBytesKV.lean:2055` | |
| `kvFold_sound` | rev, main | `KVFoldSound.lean:513` | |
| `kvBlock_hides_across_turns` | rev, main | `ZeroKnowledge.lean:200` | `hMaskBudget : (N-1)*q ≤ C.b` (the static cap) |
| `maskedSumcheck_and_logup_hvzk` | rev, main | `ZeroKnowledge.lean:235` | instantiates FP `masked_sc_on`, `masked_hZY/hUV/hRs` |
| `multiTurn_zeroKnowledge` | rev, main | `ZeroKnowledge.lean:517` | `hKVBudget` (unused), `hLeafBudget`, `hRefused`, **`hPerTurnSim`**, **`hRootSim`** |
| `m47a_multiTurn_zeroKnowledge` | rev, main | `LSMReblindSound.lean:937` | `hPerTurnSim`, `hRootSim`, `hLeafBudget`, `hRefused`; budget discharged by redefining `kvMaskBudget` |
| `m47a_reblindedBlock_hides_unbounded` | rev, main | `LSMReblindSound.lean:883` | budget arithmetic plus `hides_table`; docstring says `2^ℓ*q` [rev] |
| `reblindedLSM_never_exhausts_mask_budget` | rev, main | `KVProve/LSMReblind.lean:1322` [rev] | |
| `mle_add_linearity_three` | rev, main | `VirtualTraceSound.lean:79` | |
| `refusedHandsOutNoProof` | rev, main | `KVProve/M32Spec.lean:568` | def |
| `SuccinctTurnProof`, `TurnVerdict` (`.refusedEmpty`) | rev, main | `M32Spec.lean:480,548,550` | |
| `SessionState` | rev, main | `KVProve/Protocol.lean:290` | |
| `verifySumcheck`, `verifyLogUp` | rev, main | `KVProve/Sumcheck.lean:69`, `KVProve/Lookup.lean:99` | KV-Prove's own verifiers, not FlashProve's |
| `SpanPolicy` (`.exact`, `.clippedGap`) | rev, main | `KVProve/Policy.lean:30-32` | |
| `mergedOpening`, `leftOpening`, `rightOpening` | rev, main | `ReblindMergeProof` fields, `LSMReblind.lean:150-152` [rev] / `:173-175` [main] | structure fields |
| `newKVCommit` | rev, main | field: `M32Spec.lean:491` [rev], `Verifier.lean:59` [main] | structure field |
| `weightCommitRoot` | rev, main | field: `KVProve/Verifier.lean:415` | structure field |
| `Code.Enc.Props.hides_table` | FP | `lean/Code/Facts.lean:239` (`Enc.Props.hides_table`) | |
| `Blocks.SC.Prover.masked_sc_on` | FP | `lean/Blocks/SumCheckBlock.lean:476` | |
| `Blocks.LookupHon` | FP | module `lean/Blocks/LookupHon.lean` | module, not a declaration |
| `BCHKS46RowsAt` | FP | `lean/Cb/Gen/CodeListRSAt.lean:95` | |
| `MerklePure` | FP | module `lean/Hash/MerklePure.lean` | module |
| `RoundFormat.count_bad_le` | FP | `lean/Alg/SumCheck.lean:356` | |
| `Alg.Lookup` | FP | module `lean/Alg/Lookup.lean` | |
| `Compile.climbF` | FP | `lean/Compile/MerkleList.lean:134` | |
| `Cb.Gl.E` | FP | `lean/Cb/Gl/GlField.lean:108` (`abbrev E`, namespace `Cb.Gl`) | |
| `OnBytes.E` | FP | `lean/OnBytes/Base.lean:54` | |
| `IntegerModel.Model` | FP | module `lean/IntegerModel/Model.lean` | |
| `IntegerTransformer.model` | FP | `lean/IntegerModel/Model.lean:719` | |
| `EnvF` | FP | `lean/Hiop/Seeded/Form.lean:89` | |

Names that the paper does **not** cite but that this ledger relies on: `sessionMatchesExact_eq_full` (`Turn.lean:171`), `m47a_complete_on_honest` (`LSMReblindSound.lean:846`), `HonestM47aSession` (`:791`), `lsmLevelMaskBudget`, `lsmUnbatchedLevelMaskBudget` [main], `verifyTurnM47a`, `verifyTurnM48`, the `ThreeRegimes.lean` theorems listed in S14–S17, and the `Asymptotics.lean` theorems in S18.

### Non-Lean artifact paths

| cited path | rev | main |
|---|---|---|
| `blocks/frame/kv_blinded_commit.h`, `blocks/frame/kv_lsm_reblind.h` (KVPRV002) | **no** | yes |
| `crates/kv-prove-verify/` | **no** | yes |
| `prover/tests/cuda_lean_diff_vectors.cu` | yes | yes |
| `kv-prove/harness/crypto_pq_sig.py` | yes | yes |
| `docs/figures.tsv`, `docs/what-is-not-hidden.md` | yes | yes |

## 9. Counts (today)

The 107 rows in §1–§6 are counted by **primary** (first-listed) status. The two right-hand columns count rows that have a `false` or `unsupported` part *anywhere* in their status cell.

| status | primary count |
|---|---|
| measured-KVPRV001 | 21 |
| measured-other | 8 |
| mechanized-unconditional | 9 |
| cost-model (a sub-kind of mechanized-unconditional) | 17 |
| mechanized-conditional (including 4 rows that are circular or only type-checked) | 18 |
| paper-argument | 14 |
| false | 14 |
| unsupported | 6 |
| **total** | **107** |

| has a part that is | rows |
|---|---|
| `false` | 17: T1, A3, A8, I5, I7, I19, C2b, S4, S6, S11, S13, F3, Tb1, Ta6, K3, K5, U5 |
| `unsupported` | 8: A17, I9, I16, I18, Tb1r, Tb4, K9, U6 |

## How to update

- When a node lands, change the row's status and evidence in the same PR, then re-run the counts.
- New claims added by P-nodes get a new row before merge.
- `P9` fails if any row with target ≠ today's status remains, unless the integrator has signed it off.

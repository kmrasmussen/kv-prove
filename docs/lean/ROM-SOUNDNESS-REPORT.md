# KV-Prove Multi-Turn Soundness in Lean 4 on FlashProve 2 — Structural Scout & Proof Report

**Date:** 2026-12-19
**Location:** `fp2-ext/lean/`
**Verdict:** a **conditional** multi-stack and multi-turn composition theorem, built on FlashProve 2's Lean ROM compiler and `KL.Eval.Transformer` (`lake build KVSound` exit 0; 107 stated theorems; no `sorry`; only the standard three axioms). It assumes per-turn circuit soundness (`batchSound`), models no safeguard, assumes distinct stack labels (false for the current prover), and does not show non-vacuity. See "Corrections" at the end.

---

## 1. Did We Get Lucky, or Is It a Multi-Week Wall?

**Both — cleanly separated at an exact architectural seam inside FlashProve 2 (`0.20.0`).**

*(First, a quick codebase clarification: `OnBytes/Tie/Session.lean` and `Johnson/LateWorld/Session.lean` do not exist in FlashProve 2 (`flashprove-v2-upstream/lean/`). Those directories belong to FlashProve `0.16.0` (`wt-L1/lean/`), which had an older `kv-prove-soundness/` suite. FlashProve 2's Lean proof stack lives in `flashprove-v2-upstream/lean/` (`KL/`, `Library/Face/`, `Library/FaceProof/`, `Library/HashCore/`, `Library/HashCoreProof/`, `Library/VerifiableInference/`) and `flashprove-v2-upstream/lean-spec/` (`Statements/`, `Proofs/`).)*

### Where We Got Lucky (100% Generic Over Arbitrary Committed Stacks)

FlashProve 2's **core cryptographic ROM & Fiat-Shamir compiler layer** is **completely generic over arbitrary committed stacks**:

| Component | Exact Location | Why It Reuses Cleanly for `kv1..kvT` |
|---|---|---|
| Single committed stack (`Committed Name Secret`) | `lean/Library/Face/Compiler.lean:23-44` | Parameterized by `frame`, `configuration`, `publicFiles`, `label`, `sampleLabel`, `anchor`, `copy`, `rounds`, `linked`. Zero mention of `weights` or `safeguard`. |
| Single-stack check (`Committed.check`) | `lean/Library/Face/Compiler.lean:140-165` | Verifies commitment, unsealing, OOD sample, one-time tie rounds, and copy-tree Merkle path for any `Committed Name Secret`, returning a 96-byte `Link Name`. |
| ROM commitment binding (`Proof.commit_binds`) | `lean/Library/FaceProof/RoundBind.lean:70-90` | Proves `BindsWith` at `collisionError (q + queries)` for any `Committed Name Secret` under its tree extractor `part.extractor extract`. |
| Checked-stack soundness (`check_linked`, `LinkForm`) | `lean/Library/FaceProof/RoundLink.lean:65-72, 237-260` | Proves that any accepted `part.check` in a good log `H` costs `≤ sampleError + (errors options).sum` and binds the named copy to the anchor under `c`. |
| Generic Fiat-Shamir fairness (`Family.fair`) | `lean/Library/FaceProof/RoundFair.lean` | Generic over any `Family Name` (`X`, `bound`, `start`) and any `Rounds Name Result` querying an arbitrary `List (Name × TreeShape × Bytes)` via `Z.start_sound`. |
| Generic ROM game (`fair_prob_le`) | `lean/Library/FaceProof/RoundGame.lean:34-116` | Generic over any `X : Bytes → List Dig` with `(X x).length ≤ k` for **any** `k : ℕ` (not hardcoded to 5!) and any `FairMean Φ Ψ`. |
| Slot sealing (`SealedAt`, `sealed_stable`) | `lean/Library/FaceProof/RoundSeal.lean:96-151` | Generic over `PromptForm`, `slots`, `maskLength`. |
| Collision-resistance uniqueness (`Good.pre`) | `lean/Library/HashCoreProof/FS/Log.lean:159` | Proves `(x, r) ∈ H → pre r H = some x`, immediately yielding cross-turn uniqueness of extracted KV caches under the same commitment `C_KV j` across turns `j` and `t > j`. |
| Algebraic kernel (`KL.enforce`) | `lean/KL/Enforce.lean` | Generic over any `State` with an arbitrary `oracles : List ℕ`. |

### Where the Genuine Multi-Week Wall Lives (Two-Stack Hardcoding Everywhere Above the Compiler)

Everything **above** `Committed` / `Family` / `fair_prob_le` in FlashProve 2 hardcodes **at most 2 committed stacks** (`model` + `Option safeguard`):

1. **Kernel leaf IDs & `Pair` (`lean/KL/Guard.lean:19-24, 67-97, 176`):**
   - Reserves fixed leaf IDs `0..7` (`dom..mask`) and `8..12` (`guardWord, guardAns, guardZ, guardVal, guardWts`).
   - `structure Pair extends Programs where guard : Programs` hardcodes `oracles := [given, guardWord]` (line 86) and `[.good S.word 0 S.rows, .good S.other 0 S.guard.rows] ⊆ g.debts` (line 97).
   - `guardWord|guardWts|guardVal|guardAns|guardZ` appears in **78 files** in `lean/KL/`.
2. **Schedule parser & `klv` verifier (`lean/KL/Klv.lean:46-47, 183`):**
   - `structure Papers where (model guard : Half)` (hardcoded 2 `Half`s).
   - `copy := (if guard then guardWord else given, ...)` (Boolean `guard : Bool`).
3. **Domain-separation label whitelist (`lean/KL/Ahead.lean:262`, `lean/KL/AheadShy.lean:26`, `lean/KL/KeysStack.lean:26`):**
   - Hardcodes `["batch", "link", "link2", "weights", "safeguard", "sample", "sample2"]`.
   - Missing KV-Prove's `"kv"`, `"kv-link"`, `"kv-sample"` (from `cpu/commit.cpp:317,352`).
4. **Upper IOP / Compiler / Batch glue (`lean/Library/Face/Iop.lean:108-191`, `lean/Library/Face/Compiler.lean:47-83, 172-180`, `lean/Library/FaceProof/RoundBatch.lean:71-114`, `lean/Library/FaceProof/RoundSound.lean:133`):**
   - Hardcodes `model : Committed` + `safeguard : Option (Committed)`, `KeptDigests := Option Digest × Option Digest`, `commitments : Commitment × Commitment`, 2-link byte offsets (`protocol.at + 32, 64, 98, 194, 226`), and `game₂ one two`.
   - Blast radius of `safeguard` across the upstream tree: **934 files** in `lean/KL/`, **145 files** in `lean/Library/`, **605 files** in `lean-spec/`.

### Concrete Protocol Finding Surfaced by Formalization

In KV-Prove patch `0002-S1` (`cpu/commit.cpp:317,352`), all session KV stacks `kv1, kv2, ...` currently emit the **same** transcript label strings `"kv"` / `"kv-link"` / `"kv-sample"`, relying on `frame_of(stack)` / `plan()` inside the hashed bytes for domain separation. FlashProve 2's Fiat-Shamir `spot` dispatcher (`FaceProof/RoundFamily.lean:22`, `Starts label x`) dispatches solely on the transcript `label` prefix. To instantiate `KVSession.allSessionLabelsNodup` cleanly against the concrete prover/verifier, either:
- **(Recommended, 2-line C++/Rust change)** emit stack-specific labels `"kv<t>"` / `"kv<t>-link"` / `"kv<t>-sample"`, OR
- extend `Starts` and `sessionSpot` to parse `sampleFrame`/`configuration` after the label prefix.

---

## 2. What We Actually Proved and Compiled Right Now

We built a self-contained Lean 4 library in `fp2-ext/lean/` reusing the precompiled `.olean` caches in `<workspace>/fp2-lean-L4/` (zero upstream or archived worktree files modified):

- [KVSound/MultiStack.lean](file://fp2-ext/lean/KVSound/MultiStack.lean) — **1,021 lines, 47 theorems**
- [KVSound/MultiTurnKV.lean](file://fp2-ext/lean/KVSound/MultiTurnKV.lean) — **1,443 lines, 60 theorems**
- [KVSound/AxiomsCheck.lean](file://fp2-ext/lean/KVSound/AxiomsCheck.lean) — `#print axioms` audit of every headline theorem

### Build & Axiom Verification (Reproducible)

Command:
```bash
cd <workspace>/evidence-lean-soundness && lake build KVSound
```
- **Exit code:** `0` (`Build completed successfully (9113 jobs)`)
- **Zero `sorry`, zero `admit`, zero custom `axiom`s** (verified by `grep` and `#print axioms`)
- **Exact `#print axioms` output:**
```text
'KVSound.gameN' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.MultiStackProtocol.compile_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.MultiStackProtocol.stack_binds' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.multiTurn_kv_agree' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.turnRunFromCache_eq_of_agree' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.KVSession.committed_under_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.KVSession.multiTurn_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.fullRunSatisfies_greedy' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Headline Theorems Proved

1. **`KVSound.gameN`** ([MultiStack.lean:69](file://fp2-ext/lean/KVSound/MultiStack.lean#L69-L143))
   Generalizes FlashProve 2's `game₂` (`RoundGame.lean:186`) to an arbitrary list of `≤ m` commitments and arbitrary extra-places bound `k : ℕ`, using a single silent even-length query `commitBytes (coms c)` and `fair_prob_le`.

2. **`KVSound.MultiStackProtocol.compile_sound`** ([MultiStack.lean:915](file://fp2-ext/lean/KVSound/MultiStack.lean#L915-L962))
   Generalizes FlashProve 2's 2-stack `Proof.compile_sound` (`RoundSound.lean:148`) to an **arbitrary `n : ℕ` committed stacks** `stack : ∀ i : Fin n, Committed Name (Secret i)`. Directly reuses `Committed.check`, `check_linked`, `Family.fair`, `Z.start_sound`, `SealedAt`, `Ended.extractor`, and proves ROM soundness with simultaneous extraction of all `n` secrets:
   $$\Pr[\text{verify accepts} \land \neg \exists \text{secrets},\ (\forall i,\ \mathcal{E}_i(C_i, \text{log}) = \text{some}(\text{secrets}_i)) \land \text{claim}(\text{secrets}, \text{prompt}, \text{output})]$$
   $$\le \varepsilon_{\text{string}} + \frac{(2n + 13)\binom{q_c + q_p + V + 2}{2}}{2^{256}} + (q_c + q_p)\varepsilon_{\text{round}} + \varepsilon_{\text{total}}.$$
   Companion **`KVSound.MultiStackProtocol.stack_binds`** ([MultiStack.lean:971](file://fp2-ext/lean/KVSound/MultiStack.lean#L971-L979)) directly instantiates `Proof.commit_binds` for every stack at `collisionError (q + queries)`.

3. **`KVSound.multiTurn_kv_agree` & `KVSound.turnRunFromCache_eq_of_agree`** ([MultiTurnKV.lean:245-315](file://fp2-ext/lean/KVSound/MultiTurnKV.lean#L245-L315))
   Pure algebraic multi-turn C14 induction over FlashProve 2's actual `KL.Eval.Transformer` (`Network scheme`, `evalTurn`, `turnTap`, `kvOf`, `N.run`), proving that if each turn's exported KV chunk satisfies single-turn export equality (`TurnExportEq`) on `[offset t, offset t + turnLen t)` (which never sees earlier turn tokens), then by induction on `t = 0 .. T`:
   - The spliced KV cache agrees with `kvOf N (histOf texts t) L` on all positions `< (histOf texts t).length`, and
   - `turnRunFromCache N greatest (histOf texts t) (spliceCache ...) = N.run greatest` (literal equality of `KL.Eval.Run`).

4. **`KVSound.KVSession.committed_under_unique`** ([MultiTurnKV.lean:1196](file://fp2-ext/lean/KVSound/MultiTurnKV.lean#L1196-L1204))
   Proves cross-turn cryptographic binding from FlashProve 2's ROM collision resistance (`Good.pre`): within a good log `H`, any commitment `c` under the same `Committed` stack `part` extracts identically across turn `j` (export) and every later turn `t > j` (read).

5. **`KVSound.KVSession.multiTurn_sound`** ([MultiTurnKV.lean:1233](file://fp2-ext/lean/KVSound/MultiTurnKV.lean#L1233-L1410)) — **THE MAIN MULTI-TURN ROM SOUNDNESS THEOREM (`C14`)**
   In one unified ROM game (`sessionFamily`, covering `modelPart`, all `T` stacks `kvPart 0 .. kvPart (T-1)`, and all `T` turn batch proofs):
   - A cheating `committer` (budget `cq`) outputs `C_W` and query log `log₀`.
   - An **adaptive** cheating `prover` (budget `pq`) outputs **adaptive KV commitments `C_KV : Fin T → Commitment`** (NOT forced to be committed before turn 0!) and proofs `(prompts t, outputs t, files t)` for all `T` turns.
   - The session verifier `verifySession C_W π` checks all `T` turns (`(S.turnProto t).verify`), wiring `C_W` as stack `0`, `C_KV 0 .. C_KV (t-1)` as past KV stacks, and `C_KV t` as turn `t`'s exported KV stack.
   - **Proved bound:**
     $$\Pr\!\left[\text{verifySession accepts} \land \neg \exists N,\ \mathcal{E}_W(C_W, \text{log}_0) = \text{some}\, N \land \forall t < T,\ \text{FullRunSatisfies}(\text{spec}_t, N, \text{greatest}, \text{hist}_t, \text{prompt}_t, \text{output}_t)\right]$$
     $$\le \varepsilon_{\text{string}} + \frac{(2T + 14)\binom{q_c + q_p + \sum_t V_t + 2}{2}}{2^{256}} + (q_c + q_p)\varepsilon_{\text{round}} + \sum_{t=0}^{T-1} \varepsilon_{\text{total}}(t).$$
   - Notice: `cq + pq` is charged **once** across the whole `T`-turn session (not `T` times), `C_KV[t]` is never assumed honest, cross-turn consistency is proved via `Good.pre`, and the final predicate speaks of FlashProve 2's **plain full-conversation `N.run greatest`** on `hist_t ++ prompt_t`!

6. **`KVSound.fullRunSatisfies_greedy`** ([MultiTurnKV.lean:1426](file://fp2-ext/lean/KVSound/MultiTurnKV.lean#L1426-L1441))
   Concrete instantiation for exact greedy decoding (`score = 0`): every reply token `output[k]` of turn `t` is unsaturated and achieves the maximum logit of FlashProve 2's plain full-conversation `(N.run greatest).logits (hist_t ++ prompt_t ++ output_t.take k)`.

---

## 3. Brutally Honest Accounting of Hypotheses & Remaining Gap

### Explicitly Declared Hypotheses of `KVSession.multiTurn_sound` (What Is NOT Yet Proved)

Our theorem is **non-circular** (it never assumes honest provers, honest KV caches, or cross-turn KV equality), **but it does take the following structured hypotheses** inside `KVSession`:

1. **Per-turn Round-by-Round IOP soundness & regularity (`batchSound`, `modelTies`, `kvTies`, `batchReg`, `modelReg`, `kvReg`):**
   We assume that each turn `t`'s concrete `(t + 2)`-stack IOP (the actual schedule/circuit generated by `plan/` + `functions/ints/{rules,session}.py`) is round-by-round sound and regular for the single-turn `TurnStepClaim` (computing `evalTurn` with `turnLen t` and enforcing `TurnExportEq`).
   - *Why not discharged yet:* Discharging `batchSound` from a concrete schedule file requires generalizing the 2-stack-hardcoded `KL/Guard.lean` (`Pair`, `guardWord..guardWts`), `KL/GuardSound.lean`, `KL/Klv.lean` (`Papers`), `KL/Ahead.lean`, and the `KL/Eval*` DSL-to-circuit bridge to `t + 2` stacks.
2. **Label distinctness (`allSessionLabelsNodup`):**
   Assumes `modelPart`, all `kvPart j`, and all `T` batch proofs have pairwise distinct short transcript labels (see the `cpu/commit.cpp:317,352` finding above).
3. **Model scheme scope (`KL.Eval.Transformer` / `int_transformer` only):**
   Covers FlashProve 2's `int_transformer` scheme (`KL/TurnEquiv.lean`), not `bf16`, `hybrid`, or `general`.
4. **Safeguard scope: none.** The turn protocols contain no safeguard stack at all (FlashProve 2's optional safeguard is not modelled), and each turn's `spec` is evaluated only at that turn's positions. The theorem does not cover FlashProve 2's safeguard, neither per turn nor over the whole conversation.
5. **Rust verifier / `klv` correspondence & ROM heuristic:**
   Even upstream FlashProve 2 does not verify its Rust verifier (`verifier/src/`) in Lean; upstream proves `klv` (Lean executable) equivalence via `KL/FinalTop.lean`, which is currently 2-stack hardcoded.

### Exact Remaining Gap & Realistic Effort to Reach FlashProve 2's Full `klv keep` Bar

| Remaining Milestone | What Must Be Built / Generalized | Realistic Effort |
|---|---|---|
| **M1 — Multi-stack `KL.Pair` & `KL.GuardSound` (`N`-stack kernel)** | Generalize `KL/Guard.lean` (`Pair`, leaf IDs `8..12` → dynamic `5 * k` slots for `k` extra committed stacks) and `KL/GuardSound.lean` (`batch_enforces` for `n` oracles in `KL.enforce`). Reuses `KL/Enforce.lean` directly! | **3–5 days** (medium, localized: ~600–1,000 lines, no changes to `Enforce.lean` or `FaceProof`) |
| **M2 — Multi-stack `klv keep` (`KL/Klv*.lean` + label whitelist)** | Generalize `KL/Klv.lean` (`Papers`: `model/guard : Half` → `List Half` / `kv : List Half`), update `KL/Ahead.lean:262` / `AheadShy.lean:26` label whitelist for `"kv<t>"` / `"kv<t>-sample"`, and wire `kv` stacks into `klv keep` + `cpu/commit.cpp` label fix. | **1–2 weeks** (touches ~15–25 `KL/Klv*` and `KL/Ahead*` files) |
| **M3 — Concrete KV-circuit-to-`evalTurn` lowering (`KL/Eval*` + `DslTie`)** | Prove that the concrete arithmetic rules emitted by `functions/ints/rules.py` (RoPE offset, `past` attention tiles, `export_mask * writes[k/v]`) imply `TurnStepClaim` (both `TurnExportEq` and `turnTap` logits/scores) — mirroring how upstream's `KL/EvalInt*.lean` + `KL/EvalTransformer*.lean` + `KL/DslTie.lean` tie single-turn circuits to `KL.Eval.Transformer`. | **2–4 weeks per this report; an independent bottom-up estimate gives 5–9 weeks** (the heaviest single piece; depends on how much of `KL/EvalTransformer*.lean` is modularized vs. monolithic) |
| **M4 — Full `lean-spec` / `FinalTop` integration (optional: ZK + links + `spec-check`)** | Generalize `KL/FinalTop.lean`, `KL/IopIndexed*.lean`, and `lean-spec/Proofs/` (605+ files mentioning `safeguard`) if full zero-knowledge, renewals/links, and `lean-spec` parity are required. | **3–6 weeks** (only needed for full upstream parity; NOT needed for soundness alone) |

### Bottom Line for the Paper & Engineering Roadmap

- **What is proved:** FlashProve 2's Lean ROM compiler pieces (`Committed`, `check_linked`, `Family.fair`, `fair_prob_le`, `Proof.commit_binds`, `Good.pre`) and `KL/TurnEquiv.lean` compose into a conditional multi-turn theorem (`KVSession.multiTurn_sound`): adaptive KV commitments, cross-turn binding proved from the ROM, and agreement with FlashProve 2's full-conversation `N.run` — all under the hypotheses listed above.
- **We did NOT defeat the concrete-schedule/`klv keep` wall** — connecting concrete `functions/ints/rules.py` schedules and `klv` to `KVSession` remains a real **3–6 week** formalization effort (M1 + M2 + M3), and full `lean-spec` / ZK parity is an additional **3–6 weeks** (M4).
- **Accurate claim:** assuming each turn's concrete proof is round-by-round sound for `TurnStepClaim` (unproved), and for a protocol without a safeguard and with distinct stack labels (not the current prover), an accepted T-turn session is sound with respect to FlashProve 2's full-conversation evaluation; cross-turn binding is proved, not assumed. This is not a proof that KV-Prove as implemented is sound.


## Corrections (added in review, 2026-12-20)

An independent review (build, axioms, statement-vs-docstring, vacuity, safeguard) found, and this revision corrects:
1. **Docstring vs statement:** `multiTurn_sound`'s docstring listed a "KV cache fails to agree with `kvOf`" failure case that the statement does not contain. The docstring now matches the statement; KV agreement is the separate lemma `multiTurn_kv_agree`, used inside the proof.
2. **Overclaiming language** ("partial jackpot", "real multi-turn ROM soundness", "honest paper claim right now") is withdrawn. The accurate claim: *assuming each turn's proof is sound for `TurnStepClaim`, an accepted T-turn session is sound with respect to FlashProve 2's full-conversation evaluation; cross-turn binding is proved from the ROM.*
3. **No safeguard is modelled** (not "turn-local": absent).
4. **`allSessionLabelsNodup` is false for the current prover** (every KV stack has the same labels); the theorem does not apply to the shipped code until that changes.
5. **Non-vacuity is not shown**: no `KVSession` is constructed, not even for T = 1.
6. **Effort:** an independent bottom-up estimate puts M1–M3 at **9–16 focused weeks** (central ~12), against this report's 3–6. FlashProve 2's program-to-relation proof is generic, but over Lean-written rules for a closed set of line-ups with exactly two stacks, so KV-Prove needs new Lean rules and a new forcing proof, not just `klv keep`.
7. `fullRunSatisfies_greedy_iff` proved one direction only; renamed `fullRunSatisfies_greedy`.

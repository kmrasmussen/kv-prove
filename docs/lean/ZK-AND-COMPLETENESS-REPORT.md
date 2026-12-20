# KVSound: conditional multi-turn completeness and an idealised salted-leaf ZK step

**Date:** 2026-12-20 (revised in review; see "Corrections" at the end)
**Location:** `fp2-ext/lean/KVSound/` (no upstream FlashProve 2 file is edited)
**Modules:** `MultiTurnComplete.lean` (PR #51), `MultiTurnZK.lean` (PR #52), on top of `MultiStack.lean` and `MultiTurnKV.lean` (PR #50)

---

## What this is (read first)

Two results, both **conditional**, and neither a statement about KV-Prove as implemented.

**Completeness (`MultiTurnComplete.lean`).** A composition of completeness. FlashProve 2's compiled completeness (`CompileCompleteWhereFound`) is generalised from two committed stacks to `n`, then composed over a T-turn `KVSession` of the #50 shape, with `C_W` and each `C_kv[t]` released once. The headline theorem (`KVSession.multiTurn_complete_rom`) says: *if* every stack's committed IOP strategy is accepted and every turn's batch proof is accepted, and the byte-format conditions hold, *then* the Lean-defined session prover `proveHonest` is accepted by `verifySession` at every `SearchesFind h`, and with probability at least 1 − 2^-250 over the random oracle.

- **Per-turn circuit completeness is assumed**: `HonestProver.turnComplete`, whose `batchAccepted` states `AcceptedWhereFound` with `P.holds … = true`. **Per-stack IOP acceptance is assumed** too: `CommittedHonestComplete.attemptsAccepted`. Both are assumed at the compiled level. FlashProve 2's KL layer derives this compiled-level fact from IOP acceptance (`laidOutFoundBatch`, `KL/WorkIop.lean`); this module does not reduce to that level.
- **It inherits #50's hypotheses.** Every theorem is stated over `S : KVSession T`, so an instance must supply #50's `KVSession` fields. These include `allSessionLabelsNodup`, which is false for the current prover.
- **The honest prover's outputs are arbitrary.** Nothing requires them to satisfy `spec`; acceptance comes from the assumed `turnComplete`. `honest_turnStepClaim_iff_fullRun` is proved but not used by the headline theorems. The `turnTap = N.run` conjunct of `multiTurn_complete_whereFound` is a functional identity, independent of the protocol.
- **No instance is constructed**, and `proveHonest` is not shown to match KV-Prove's prover.

**Zero-knowledge (`MultiTurnZK.lean`).** An idealised salted-leaf step, conditional on per-turn HVZK.

- **Per-turn zero-knowledge is assumed.** Every `ε t` comes from the hypothesis `hTurnHVZK`. FlashProve 2's `compilerHides` (`Face/Final/FurtherCompilerHides.lean`) is not used.
- **The model is idealised and separate from the #50/#51 protocol.**
  - Every leaf digest is published. There is no Merkle tree, no seal and no Fiat-Shamir.
  - The verifier is passive: it queries the oracle and samples, but sends the prover nothing.
  - Payloads are fixed functions of the secret, so masking randomness is not expressible.
- **`Sim` is unrestricted in `multiTurn_rom_zk`.** It may be built from `R`, giving `ε = 0`. So "the simulator never sees N or K" is not enforced by that theorem.
  - Only `multiTurn_rom_indistinguishable`, where one `Sim` must serve two executions with equal leak, has content.
  - The bound holds trivially at `ε = 1`.
- **What is genuinely proved:** the salted-leaf deferral step (real → `lrealK` → `idealF` via `deferS`), with error (q + |ι|)·|ι|/2^256, and the hybrid over turns.
- **The read budget R4 is a hypothesis of the model, and KV-Prove's prover does not implement it.** See §3.
- **The leakage is narrower than the real system's.** See §3.
- **No instance is constructed** (no `SessionStackLayout`, `RealKVSession` or `KVSessionSim`), and `hTurnHVZK` is never discharged.

---

## 1. Completeness: what is proved and what is assumed

**Proved**
- `prob_false_le_of_searchesFind`. Any deterministic boolean oracle algorithm that is `true` whenever `SearchesFind h` holds fails with probability ≤ 1/2^250 under `uniformRandomOracle`. This follows from FlashProve 2's `endRule_rare` and `searchesFind_on`.
- `committed_release_check`. Given `CommittedHonestComplete`, `part.release` produces files that `part.check` accepts for every copy `1 ≤ copy ≤ part.copies` at every `SearchesFind h`.
- `MultiStackProtocol.complete_whereFound` / `complete_under_endRule` / `complete_rom`. Given `HonestComplete`, the `n`-stack prover is accepted at every `SearchesFind h`, and fails with probability ≤ 1/2^250. This is a real `n`-stack generalisation of FlashProve 2's 2-stack `CompileCompleteWhereFound`.
- Functional facts about the incremental KV blocks `honestKVBlocks`:
  - `honestKVBlocks_export_eq`: they satisfy `TurnExportEq`.
  - `honestKVBlocks_evalTurn_eq_fullRun`: they reproduce the full-conversation `N.run`.
  - `honest_turnStepClaim_iff_fullRun`: with them as secrets, `TurnStepClaim` ↔ `FullRunSatisfies`.
- `KVSession.multiTurn_complete_whereFound` / `_under_endRule` / `_rom`: the composition, under the hypotheses below.

**Assumed (fields of `KVSession.HonestProver`)**
- `turnComplete : BatchHonestComplete …`, containing `batchAccepted`. This is per-turn circuit completeness.
- `modelComplete`, `kvComplete : CommittedHonestComplete`. These contain `attemptsAccepted` (stack IOP acceptance) and byte-length and format facts.
- `modelSecretEq`, `kvSecretEq`, `seatPromptEq`, `seatOutputEq`, `lenOk`.
- Through `S : KVSession T`, #50's fields: `batchSound`, `kvTies`, `kvReg`, `kvSample`, `batchReg`, `allSessionLabelsNodup` and others. They are unused in the completeness proofs, but any instance must supply them.

**Not shown**
- That `turnProver`/`holds` relate to `honestKVBlocks` or to `TurnStepClaim`.
- That the outputs satisfy `spec`.
- That the copies used are distinct across turns: `copy` is an unconstrained field.
- Non-vacuity.
- Correspondence of `proveHonest` with KV-Prove's prover. `proveHonest` draws one random string, releases every stack before any turn, and knows every prompt and output up front.

## 2. Zero-knowledge: what is proved and what is assumed

**Proved (on FlashProve 2's generic ROM engine: `HashCoreProof/ZK/{Lazy,Game,DeferS}.lean`, `Hide/Twin2/{Sealed,Top,Tags,SealedKeys}.lean`)**
- `sd_lrealK_idealF`: a two-sided bound `(n + q + |ι|) · |ι|/|S|` between `lrealK` and `idealF`. It combines `deferS` and `idealF_le_lrealK`.
- `leafSaltKey_input` (with `leafSaltKey_other_tag`, `leafSaltKey_even`): the salt is recovered from FlashProve 2's tag-1 `LeafRule.salted` leaf input.
- `prob_realSessionROA_eq_lrealK`, `wfs_realSessionG`, `opensOnce_realSessionG`: the model's eager-ROM experiment equals its `lrealK` form, and it satisfies the premises of `deferS`. `OpensOnce` follows from R4.
- `refToIdx_inj_across_turns`: cross-turn disjointness of the model's own copy assignment.
- `simSessionExp_consistent`: the simulator's query log is consistent with probability 1.
- `multiTurn_rom_zk`: SD(real, simulated) ≤ Σ_t ε_t + (q + |ι|)·|ι|/2^256, *given* `hTurnHVZK`.
- `multiTurn_rom_indistinguishable`: two executions with the same leak, whose per-turn views are ε-close to one common simulator, are 2(Σ_t ε_t + (q + |ι|)·|ι|/2^256)-close.

**Assumed**
- `hTurnHVZK`: for each turn, SD(real opened view, `Sim.simTurn t (R.leak t)`) ≤ ε t.
  - It is not derived from FlashProve 2's `compilerHides`/`Honest.Hides`.
  - In this model payloads are fixed functions of the secret, and positions and the proof message depend on the tape only. So `hTurnHVZK` cannot express a masking-based argument: averaging over masks is outside the theorem.
- R4 (`SessionStackLayout.budgetModel`: T ≤ modelCopies; `budgetKV`: T − j ≤ kvCopies j), and the model-defined `refToIdx`: turn t opens copy t of `C_W` and copy t − j of `C_kv[j]`.
- `realTurnNodup`, `V.QueryBound q`, and, for the corollary, `R₁.leak = R₂.leak`.

**What the model leaves out**
- Fiat-Shamir, Merkle trees and roots, seals, slots and PoW. Every leaf digest is published directly.
- An active verifier. The verifier sends nothing to the prover, and prompts and leaks are fixed in advance.
- Any link to `KVSession`, `verifySession`, `MultiStackProtocol` or `Committed`. The only link to #51 is the constructor `realKVSessionOfHonest`, which uses `honestKVBlocks`.

## 3. Where the ZK model differs from KV-Prove on FlashProve 2

These points refer to the FlashProve 2 version of KV-Prove: the session driver and the planner's `session` record, see `functions/ints/session.py` and `spike/session.py` in the FlashProve 2 integration branch.

- **Read budget.** KV-Prove's prover does not use one copy per turn.
  - A turn's batch reads every earlier turn's KV stack again: the `past` list of the turn's record. So a KV stack is opened in every later turn that reads it.
  - Those reads are counted against FlashProve 2's per-copy budget. FlashProve 2 states that one copy serves about 16,000 batches before a link renews it (guide/performance.md, guide/weight-hiding.md).
  - There is no rule that a copy is read at most once, which is what R4 and `OpensOnce` require here.
- **Shared model commitment.** `C_W` is committed once per provider and reused across sessions: the model's setups are "made once and kept". This model commits `C_W` fresh in each session and samples its digests in the simulator.
- **Leakage.** In `realKVSessionOfHonest`, `R.leak` is (prompt, output, turnLen), and the view also shows the stack layout and which stack each turn opens. The real system shows more:
  - KV stack names, frames and roots, and the chain hash, which link a session's turns;
  - the shared `C_W`, which links sessions;
  - batch-mates, under cross-session batching. This linkability is declared.

## 4. FlashProve 2's 2-stack ZK proof (context)

- FlashProve 2's compiled ZK assembly (`Hide/Twin2/`, `Face/Final/FurtherCompilerHides.lean`) is written for a fixed pair of stacks: model and optional safeguard.
  - Generalising it to `1 + T` growing KV stacks, with Fiat-Shamir programming, Merkle and seal accounting and PoW retries, is separate work. This PR's earlier text estimated it at 2–4 weeks; that estimate has not been checked independently.
  - Even for two stacks, FlashProve 2 takes `Honest.Hides`/`Honest.Form` as premises of `compilerHides`.
- The generic engine (`deferS`, `lrealK`, `idealF`, `OpensOnce`) does not depend on the number of stacks. That is what `MultiTurnZK.lean` uses.

## 5. Module inventory and checks

| File | Lines | Theorems | Scope |
|---|---:|---:|---|
| `MultiStack.lean` | 1,021 | 47 | `n`-stack ROM compiler soundness (#50) |
| `MultiTurnKV.lean` | 1,457 | 60 | conditional T-turn composition of soundness (#50) |
| `MultiTurnComplete.lean` | 1,127 | 18 | conditional `n`-stack and T-turn completeness (#51) |
| `MultiTurnZK.lean` | 1,664 | 56 | idealised salted-leaf ZK step, conditional on per-turn HVZK (#52) |

Build: `lake build KVSound.AxiomsCheck` exits 0, with one Lean process (`LEAN_NUM_THREADS=4`). There is no `sorry`, no `admit` and no custom axiom.

All 28 `#print axioms` lines show `[propext, Classical.choice, Quot.sound]`, except `KVSound.refToIdx_inj_across_turns`, which shows `[propext, Quot.sound]`.

```text
'KVSound.gameN' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.MultiStackProtocol.compile_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.MultiStackProtocol.stack_binds' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.multiTurn_kv_agree' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.turnRunFromCache_eq_of_agree' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.KVSession.committed_under_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.KVSession.multiTurn_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.fullRunSatisfies_greedy' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.prob_false_le_of_searchesFind' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.committed_release_check' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.MultiStackProtocol.complete_whereFound' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.MultiStackProtocol.complete_under_endRule' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.MultiStackProtocol.complete_rom' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.honestKVBlocks_export_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.honestKVBlocks_evalTurn_eq_fullRun' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.honest_turnStepClaim_iff_fullRun' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.KVSession.multiTurn_complete_whereFound' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.KVSession.multiTurn_complete_under_endRule' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.KVSession.multiTurn_complete_rom' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.sd_lrealK_idealF' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.leafSaltKey_input' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.refToIdx_inj_across_turns' depends on axioms: [propext, Quot.sound]
'KVSound.simSessionExp_consistent' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.prob_realSessionROA_eq_lrealK' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.wfs_realSessionG' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.opensOnce_realSessionG' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.multiTurn_rom_zk' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.multiTurn_rom_indistinguishable' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 6. Accurate claims

**Completeness.** We generalise FlashProve 2's compiled completeness from two committed stacks to `n`, and compose it over a T-turn session of the #50 `KVSession` shape. Three things are required:
- each stack's and each turn's committed IOP strategy is accepted (assumed);
- the byte-format conditions hold;
- the #50 `KVSession` hypotheses hold.

Under those, the Lean-defined session prover is accepted at every `SearchesFind h`, and with probability at least 1 − 2^-250 over the random oracle. Per-turn circuit completeness is assumed, no instance is constructed, and the Lean prover is not shown to match KV-Prove's.

**Zero-knowledge.** The model publishes every salted leaf digest of 1 + T stacks, opens payloads at never-reused positions chosen from per-turn randomness, and uses FlashProve 2's tag-1 salted-leaf encoding. In it, the view of a passive q-query verifier is within Σ_t ε_t + (q + |ι|)·|ι|/2^256 of a simulated one, *given* that each turn's opened view is ε_t-simulable (`hTurnHVZK`, assumed). This is the salted-commitment deferral step only. It does not cover:
- Fiat-Shamir, Merkle, seal or PoW programming;
- per-turn IOP zero-knowledge;
- the #50/#51 protocol.

Its read-once copy discipline (R4) and its fresh per-session `C_W` do not match KV-Prove on FlashProve 2.

---

## Corrections (added in review, 2026-12-20)

An independent review (build, axioms, assumed-vs-proved, vacuity, comparison with the real system) found these problems in the earlier text, and this revision corrects them:
1. **Overclaiming language is withdrawn**: "JACKPOT (Level A++)", "full, end-to-end compiled completeness", "matching the actual KV-Prove protocol", "DONE & COMPILED", "Strong Level B+", "real multi-turn ROM Zero-Knowledge", "enforces the exact KV-Prove read budget (R4)", and "non-circular" offered as a selling point. The ε are hypotheses.
2. **Completeness assumes per-turn circuit completeness** (`turnComplete`/`batchAccepted`) and per-stack IOP acceptance (`attemptsAccepted`), at the compiled level. The earlier verdict did not say so.
3. **Completeness inherits #50's `KVSession` hypotheses**, including `allSessionLabelsNodup`, which is false for the current prover.
4. **The honest prover's outputs are arbitrary.** The `turnTap = N.run` conjunct is a functional identity. `honest_turnStepClaim_iff_fullRun` is not used by the headline theorems.
5. **"For any honest prover"** was too broad: it needs `CommittedHonestComplete`.
6. **"Reusing distinct copies across turns"**: copies are an unconstrained field, and KV-Prove does not use per-turn copies.
7. **Per-turn ZK is assumed** (`hTurnHVZK`), and the model is idealised: no Merkle tree, seals or Fiat-Shamir; a passive verifier; payloads fixed functions of the secret, so the earlier justification by fresh masking polynomials is not expressible in the model.
8. **"The simulator never receives N or K"** is not enforced by `multiTurn_rom_zk`: `Sim` may be built from `R`.
9. **R4 is a hypothesis that KV-Prove's prover does not implement.** On FlashProve 2, KV stacks are re-opened in every later turn under a per-copy batch budget, and `C_W` is shared across sessions.
10. **The leakage is narrower than the real system's**: KV stack names, frames, roots and the chain, the shared `C_W`, and batch-mates are not in `R.leak`.
11. **No instance is constructed**, for completeness or for ZK.
12. **"0 warnings" is withdrawn**: the build prints FlashProve 2 replay warnings, and KVSound's own warnings were not re-checked. The lemma `fullRunSatisfies_greedy_iff` is now `fullRunSatisfies_greedy` (#50: one direction only).

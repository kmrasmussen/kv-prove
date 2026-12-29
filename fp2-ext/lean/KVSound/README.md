# KVSound: multi-stack and multi-turn composition (conditional) on FlashProve 2

This directory adds machine-checked Lean 4 soundness proofs directly on top of FlashProve 2 (`0.20.0`, commit `c0b901329435f3060a9b98720529ef1d5575ae69`) and `fp2-ext/lean/KL/{TurnEquiv,TurnRun}.lean` (PR #43). No upstream FlashProve 2 file is modified.

## Modules

- `MultiStack.lean` — Generalizes FlashProve 2's 2-stack ROM compiler soundness (`Face/Compiler.lean`, `FaceProof/RoundGame.lean`, `RoundBind.lean`, `RoundLink.lean`, `RoundFair.lean`, `RoundSeal.lean`, `RoundSound.lean`) from 2 stacks (`weights`, `safeguard`) to an arbitrary number `n : ℕ` of committed stacks (`KVSound.gameN`, `KVSound.MultiStackProtocol.compile_sound`, `KVSound.MultiStackProtocol.stack_binds`).
- `MultiTurnKV.lean` — Proves a conditional adaptive multi-turn composition theorem (`KVSound.KVSession.multiTurn_sound`) over FlashProve 2's `KL.Eval.Transformer` (`N.run`, `evalTurn`, `kvOf`):
  - Model commitment `C_W` is extracted once from the committer's query log via `modelPart.extractor`.
  - KV-cache commitments `C_KV : Fin T → Commitment` may be chosen **adaptively** across turns by a cheating prover.
  - Cross-turn cryptographic binding (`K_j` exported at turn `j` equals `K_j` read at every turn `t > j`) is proved from ROM collision resistance (`Good.pre`), not assumed (`KVSound.KVSession.committed_under_unique`).
  - Turn `t`'s single-turn claim (`TurnStepClaim`) never reads earlier turns' tokens; induction proves exported KV caches equal `kvOf N (hist ++ turn)` and turn outputs match FlashProve 2's full-conversation `N.run greatest`.
- `MultiTurnComplete.lean` — A **conditional** completeness composition (see "MultiTurnComplete: what it is" below): FlashProve 2's compiled completeness (`FaceProof.ProverGeneral`, `CompileCompleteWhereFound`, `WorkEnd`) generalised from two committed stacks to `n` (`MultiStackProtocol.complete_rom`), and composed over a `T`-turn `KVSession` (`KVSession.multiTurn_complete_rom`), assuming per-turn circuit completeness and per-stack IOP acceptance. Failure probability over the random oracle is at most `1 / 2^250`.
- `MultiTurnZK.lean` — An **idealised** salted-leaf zero-knowledge step for `1 + T` stacks, **conditional on per-turn HVZK** (see "MultiTurnZK: what it is" below), on FlashProve 2's generic ROM ZK engine (`HashCoreProof/ZK/{Lazy,Game,DeferS}.lean`, `Hide/Twin2/{Sealed,Top,Tags}.lean`) and its tag-1 `LeafRule.salted` encoding (`multiTurn_rom_zk`, `multiTurn_rom_indistinguishable`). The model is separate from the #50/#51 protocol, and its read budget R4 does not match KV-Prove.
- `AxiomsCheck.lean` — `#print axioms` audit verifying only Lean's standard three axioms (`propext`, `Classical.choice`, `Quot.sound`) across all headline theorems.

## What this is (read first)

**A conditional composition theorem.** `KVSession.multiTurn_sound` says: *if* each turn's concrete
proof is sound for the single-turn claim (`TurnStepClaim`), *then* an accepted T-turn session is
sound with respect to FlashProve 2's plain full-conversation evaluation `N.run`. Cross-turn binding
of the KV commitments is proved from ROM collision resistance; it is not assumed.

**It is not a proof that KV-Prove as implemented is sound.** Specifically:
1. **The core per-turn circuit soundness is assumed** (`batchSound`, together with `batchReg`,
   `kvTies`, `kvReg`, `kvSample` and the model-side analogues). Discharging it means extending
   FlashProve 2's own Lean (new line-up, rules and forcing proof for the export rule and past reads);
   an independent estimate puts that at 9–16 focused weeks (`docs/lean/ROM-SOUNDNESS-REPORT.md`, M1–M3).
2. **No safeguard.** Each turn's protocol has the model stack and KV stacks only; FlashProve 2's
   optional safeguard stack is not modelled. Each turn's `spec` is evaluated on that turn's positions.
3. **`allSessionLabelsNodup` is false for the current prover**, which gives every KV stack the same
   transcript labels. The theorem applies to the shipped code only after those labels are made unique.
4. **Non-vacuity is not shown**: no `KVSession` is constructed, not even for T = 1.
5. Turn lengths and `greatest` are fixed in advance; only the KV commitments are adaptive.
6. The theorem's conclusion is about the extracted model satisfying each turn's spec on the full run.
   Agreement of the exported KV caches with `kvOf` is proved as the separate lemma
   `multiTurn_kv_agree` and used inside the proof; it is not part of the theorem's statement.

Checked independently: `lake build KVSound` exits 0; `#print axioms` on all headline theorems gives
only `propext`, `Classical.choice`, `Quot.sound`; no `sorry`; 107 stated theorems (47 + 60).

## MultiTurnComplete: what it is (read first)

**A conditional composition of completeness.** `KVSession.multiTurn_complete_rom` says: *if* every
stack's committed IOP strategy is accepted and every turn's batch proof is accepted (both assumed),
and the byte-format conditions hold, *then* the Lean-defined session prover `proveHonest` is
accepted by `verifySession` at every `SearchesFind h`, and with probability at least 1 − 2^-250
over the random oracle. The generalisation of FlashProve 2's compiled completeness from two
stacks to `n` is proved.

**It is not a proof that KV-Prove as implemented is complete.** Specifically:
1. **Per-turn circuit completeness is assumed** (`HonestProver.turnComplete`, whose
   `batchAccepted` states `AcceptedWhereFound` with `P.holds … = true`), and so is per-stack IOP
   acceptance (`CommittedHonestComplete.attemptsAccepted`). Both are assumed at the compiled
   level. FlashProve 2's KL layer derives the compiled-level fact from IOP acceptance
   (`laidOutFoundBatch`, `KL/WorkIop.lean`); this file does not reduce to that level.
2. **It inherits #50's hypotheses.** Every theorem is stated for `S : KVSession T`, so an instance
   must supply the `KVSession` fields, including `allSessionLabelsNodup`, which is false for the
   current prover. The theorems therefore cannot be instantiated for the shipped prover today.
3. **The honest prover's outputs are arbitrary.** Nothing requires them to satisfy `spec`;
   acceptance comes entirely from the assumed `turnComplete`. `honest_turnStepClaim_iff_fullRun` is
   proved but not used by the headline theorems. The `turnTap = N.run` conjunct of
   `multiTurn_complete_whereFound` is a functional identity, independent of the protocol.
4. **Non-vacuity is not shown**: no `KVSession`, `HonestProver`, `CommittedHonestComplete` or
   `MultiStackProtocol.HonestComplete` is constructed, not even for T = 1.
5. **`proveHonest` is a Lean model**, not shown to match KV-Prove's prover. It draws one random
   string, releases every stack before any turn, knows every prompt and output up front, and
   chooses copies through an unconstrained `copy` field.

Also proved, as a functional fact: incremental KV blocks computed with `evalTurn`
(`honestKVBlocks`) satisfy the export equation and reproduce the full-conversation `N.run`
(`honestKVBlocks_evalTurn_eq_fullRun`).

Checked: `lake build KVSound.AxiomsCheck` exits 0 with this module; `#print axioms` on its
headline names gives only `propext`, `Classical.choice`, `Quot.sound`; no `sorry`.

## MultiTurnZK: what it is (read first)

**An idealised salted-leaf ZK step, conditional on per-turn HVZK.** `multiTurn_rom_zk` says: in a
model that publishes every salted leaf digest of `1 + T` stacks and opens payloads at never-reused
positions, the view of a passive `q`-query verifier is within
Σ_t ε_t + (q + |ι|)·|ι|/2^256 of a simulated one, *given* that each turn's opened view is
ε_t-simulable (`hTurnHVZK`). What is genuinely proved is the salted-leaf deferral step
(real → `lrealK` → `idealF` via `deferS`, error (q + |ι|)·|ι|/2^256) and the hybrid over turns.

**It is not a proof that KV-Prove hides anything.** Specifically:
1. **Per-turn zero-knowledge is assumed**: every `ε t` comes from `hTurnHVZK`. FlashProve 2's
   `compilerHides` is not used.
2. **The model is idealised and separate** from the #50/#51 protocol: every leaf digest is
   published, with no Merkle tree, seals or Fiat-Shamir; the verifier is passive; payloads are
   fixed functions of the secret, so masking randomness is not expressible.
3. **`Sim` is unrestricted in `multiTurn_rom_zk`.** It may be built from `R`, giving ε = 0, so
   "the simulator never sees N or K" is not enforced by that theorem. Only
   `multiTurn_rom_indistinguishable` (one `Sim` for two executions with the same leak) has content,
   and the bound holds trivially at ε = 1.
   **Restricted variant (`MultiTurnZKSim.lean`):** `KVScheme.multiTurn_rom_zk_restricted` and
   `KVScheme.exists_restricted_sim` restate the theorem for a family `exec : Secret → RealKVSession`
   with ONE simulator fixed before the secret (`∃ Sim, ∀ secret`), which sees only the leak. A
   one-turn toy scheme (`Toy.turnHVZK`, ε = 0; `Toy.hides_model`) shows the hypothesis is
   satisfiable with a varying secret: two model secrets with the same public KV leaf are within
   2·(q+2)·2/2^256. The toy opens no secret-dependent payload; real per-turn HVZK is still assumed.
4. **The read budget R4 is a hypothesis that KV-Prove's prover does not implement.** On FlashProve 2
   a KV stack is opened again in every later turn that reads it, under FlashProve 2's per-copy
   budget (about 16,000 batches a copy); there is no rule that a copy is read at most once. The
   model commitment `C_W` is shared across sessions, but this model commits it fresh per session.
5. **The leak is narrower than the real system's.** `R.leak` is (prompt, output, turnLen) plus
   the layout. The real system also exposes KV stack names, frames, roots and the chain (linking a
   session's turns), the shared `C_W` (linking sessions), and batch-mates under cross-session
   batching (declared linkability).
6. **No instance is constructed** (`SessionStackLayout`, `RealKVSession`, `KVSessionSim`), and
   `hTurnHVZK` is never discharged.

See `docs/lean/ZK-AND-COMPLETENESS-REPORT.md` for details. Checked: `lake build KVSound.AxiomsCheck`
exits 0; all 28 `#print axioms` lines give only standard axioms (`refToIdx_inj_across_turns`:
`propext`, `Quot.sound`; the rest also `Classical.choice`); no `sorry`.

## How to Build

```sh
# Given a FlashProve 2 @ c0b9013 lean/ checkout with PR #43's KL/TurnEquiv.lean & KL/TurnRun.lean built:
mkdir kvsound-build && cd kvsound-build
cp -a <kv-prove>/fp2-ext/lean/KVSound .
cp <FlashProve-2 @ c0b9013>/lean/lean-toolchain .
cp <kv-prove>/fp2-ext/lean/KVSound/lakefile.example.toml lakefile.toml   # replace <FP2_LEAN> with your FlashProve 2 lean/ path
lake build KVSound
lake env lean KVSound/AxiomsCheck.lean
```

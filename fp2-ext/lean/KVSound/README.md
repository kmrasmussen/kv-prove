# KVSound: Multi-Stack & Adaptive Multi-Turn ROM Soundness on FlashProve 2

This directory adds machine-checked Lean 4 soundness proofs directly on top of FlashProve 2 (`0.20.0`, commit `c0b901329435f3060a9b98720529ef1d5575ae69`) and `fp2-ext/lean/KL/{TurnEquiv,TurnRun}.lean` (PR #43). No upstream FlashProve 2 file is modified.

## Modules

- `MultiStack.lean` — Generalizes FlashProve 2's 2-stack ROM compiler soundness (`Face/Compiler.lean`, `FaceProof/RoundGame.lean`, `RoundBind.lean`, `RoundLink.lean`, `RoundFair.lean`, `RoundSeal.lean`, `RoundSound.lean`) from 2 stacks (`weights`, `safeguard`) to an arbitrary number `n : ℕ` of committed stacks (`KVSound.gameN`, `KVSound.MultiStackProtocol.compile_sound`, `KVSound.MultiStackProtocol.stack_binds`).
- `MultiTurnKV.lean` — Proves adaptive multi-turn KV-Prove ROM soundness (`KVSound.KVSession.multiTurn_sound`) over FlashProve 2's `KL.Eval.Transformer` (`N.run`, `evalTurn`, `kvOf`):
  - Model commitment `C_W` is extracted once from the committer's query log via `modelPart.extractor`.
  - KV-cache commitments `C_KV : Fin T → Commitment` may be chosen **adaptively** across turns by a cheating prover.
  - Cross-turn cryptographic binding (`K_j` exported at turn `j` equals `K_j` read at every turn `t > j`) is proved from ROM collision resistance (`Good.pre`), not assumed (`KVSound.KVSession.committed_under_unique`).
  - Turn `t`'s single-turn claim (`TurnStepClaim`) never reads earlier turns' tokens; induction proves exported KV caches equal `kvOf N (hist ++ turn)` and turn outputs match FlashProve 2's full-conversation `N.run greatest`.
- `MultiTurnComplete.lean` — Proves single-stack (`committed_release_check`), arbitrary `n`-stack (`MultiStackProtocol.complete_rom`), and end-to-end `T`-turn KV-Prove completeness (`KVSession.multiTurn_complete_rom`) on FlashProve 2's `FaceProof.ProverGeneral`, `CompileCompleteWhereFound`, and `WorkEnd`, with error 0 under `endRule.on h` and ROM failure probability `≤ 1 / 2^250` across all `T` turns simultaneously.
- `MultiTurnZK.lean` — Proves quantitative `1 + T`-stack multi-turn ROM zero-knowledge (`multiTurn_rom_zk`) and model/KV-cache indistinguishability (`multiTurn_rom_indistinguishable`) directly on FlashProve 2's `HashCoreProof/ZK/{Lazy,Game,DeferS}.lean`, `Hide/Twin2/{Sealed,Top,Tags}.lean`, `VerifiableInference.Prob`, and exact `LeafRule.salted` hash inputs, with explicit `R4` read-budget enforcement (`OpensOnce`) and an explicit stateful simulator (`KVSessionSim`) that never observes `N` or `K_0..K_{T-1}`.
- `AxiomsCheck.lean` — `#print axioms` audit verifying only Lean's standard three axioms (`propext`, `Classical.choice`, `Quot.sound`) across all headline theorems.

## Explicitly Declared Hypotheses (Scope Boundary)

`KVSession.multiTurn_sound` reduces adaptive multi-turn ROM soundness cleanly to:
1. Per-turn round-by-round IOP soundness and regularity of each concrete `(t + 2)`-stack schedule (`batchSound`, `modelTies`, `kvTies`, `batchReg`, `modelReg`, `kvReg`);
2. Pairwise-distinct short transcript labels across `modelPart`, `kvPart j`, and batch proofs (`allSessionLabelsNodup`);
3. FlashProve 2's `int_transformer` scheme (`KL.Eval.Transformer`);
4. Model outputs and KV caches over the full conversation (honestly omitting full-history safeguards, which the current prototype checks on the active turn only).

See `docs/lean/ROM-SOUNDNESS-REPORT.md` for the complete architectural scout, exact upstream `file:line` walls for concrete-schedule `klv keep` integration (M1–M4), and the `cpu/commit.cpp` per-stack transcript label note.

## How to Build

```sh
# Given a FlashProve 2 @ c0b9013 lean/ checkout with PR #43's KL/TurnEquiv.lean & KL/TurnRun.lean built:
mkdir kvsound-build && cd kvsound-build
cp -a <kv-prove>/fp2-ext/lean/KVSound .
cp <FlashProve-2 @ c0b9013>/lean/lean-toolchain .
# Add a lakefile.toml requiring `kl` at path = "../<fp2-lean-dir>" and defining `lean_lib KVSound`
lake build KVSound
lake env lean KVSound/AxiomsCheck.lean
```

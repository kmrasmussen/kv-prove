# KVSound: multi-stack and multi-turn composition (conditional) on FlashProve 2

This directory adds machine-checked Lean 4 soundness proofs directly on top of FlashProve 2 (`0.20.0`, commit `c0b901329435f3060a9b98720529ef1d5575ae69`) and `fp2-ext/lean/KL/{TurnEquiv,TurnRun}.lean` (PR #43). No upstream FlashProve 2 file is modified.

## Modules

- `MultiStack.lean` — Generalizes FlashProve 2's 2-stack ROM compiler soundness (`Face/Compiler.lean`, `FaceProof/RoundGame.lean`, `RoundBind.lean`, `RoundLink.lean`, `RoundFair.lean`, `RoundSeal.lean`, `RoundSound.lean`) from 2 stacks (`weights`, `safeguard`) to an arbitrary number `n : ℕ` of committed stacks (`KVSound.gameN`, `KVSound.MultiStackProtocol.compile_sound`, `KVSound.MultiStackProtocol.stack_binds`).
- `MultiTurnKV.lean` — Proves a conditional adaptive multi-turn composition theorem (`KVSound.KVSession.multiTurn_sound`) over FlashProve 2's `KL.Eval.Transformer` (`N.run`, `evalTurn`, `kvOf`):
  - Model commitment `C_W` is extracted once from the committer's query log via `modelPart.extractor`.
  - KV-cache commitments `C_KV : Fin T → Commitment` may be chosen **adaptively** across turns by a cheating prover.
  - Cross-turn cryptographic binding (`K_j` exported at turn `j` equals `K_j` read at every turn `t > j`) is proved from ROM collision resistance (`Good.pre`), not assumed (`KVSound.KVSession.committed_under_unique`).
  - Turn `t`'s single-turn claim (`TurnStepClaim`) never reads earlier turns' tokens; induction proves exported KV caches equal `kvOf N (hist ++ turn)` and turn outputs match FlashProve 2's full-conversation `N.run greatest`.
- `MultiTurnComplete.lean` — Proves single-stack (`committed_release_check`), arbitrary `n`-stack (`MultiStackProtocol.complete_rom`), and end-to-end `T`-turn KV-Prove completeness (`KVSession.multiTurn_complete_rom`) on FlashProve 2's `FaceProof.ProverGeneral`, `CompileCompleteWhereFound`, and `WorkEnd`, with error 0 under `endRule.on h` and ROM failure probability `≤ 1 / 2^250` across all `T` turns simultaneously.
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

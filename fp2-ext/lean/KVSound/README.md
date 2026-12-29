# KVSound: multi-stack and multi-turn composition (conditional) on FlashProve 2

This directory adds machine-checked Lean 4 soundness proofs directly on top of FlashProve 2 (`0.20.0`, commit `c0b901329435f3060a9b98720529ef1d5575ae69`) and `fp2-ext/lean/KL/{TurnEquiv,TurnRun}.lean` (PR #43). No upstream FlashProve 2 file is modified.

## Modules

- `MultiStack.lean` — Generalizes FlashProve 2's 2-stack ROM compiler soundness (`Face/Compiler.lean`, `FaceProof/RoundGame.lean`, `RoundBind.lean`, `RoundLink.lean`, `RoundFair.lean`, `RoundSeal.lean`, `RoundSound.lean`) from 2 stacks (`weights`, `safeguard`) to an arbitrary number `n : ℕ` of committed stacks (`KVSound.gameN`, `KVSound.MultiStackProtocol.compile_sound`, `KVSound.MultiStackProtocol.stack_binds`).
- `MultiTurnKV.lean` — Proves a conditional adaptive multi-turn composition theorem (`KVSound.KVSession.multiTurn_sound`) over FlashProve 2's `KL.Eval.Transformer` (`N.run`, `evalTurn`, `kvOf`):
  - Model commitment `C_W` is extracted once from the committer's query log via `modelPart.extractor`.
  - KV-cache commitments `C_KV : Fin T → Commitment` may be chosen **adaptively** across turns by a cheating prover.
  - Cross-turn cryptographic binding (`K_j` exported at turn `j` equals `K_j` read at every turn `t > j`) is proved from ROM collision resistance (`Good.pre`), not assumed (`KVSound.KVSession.committed_under_unique`).
  - Turn `t`'s single-turn claim (`TurnStepClaim`) never reads earlier turns' tokens; induction proves exported KV caches equal `kvOf N (hist ++ turn)` and turn outputs match FlashProve 2's full-conversation `N.run greatest`.
- `Safeguard.lean` — FlashProve 2's optional safeguard in the multi-turn model, at the model level. Defines the turn-only safeguard relation (`TurnVerdict`: the safeguard judges the turn's prompt and reads the model through `turnTap` from the spliced past cache) and FlashProve 2's whole-conversation relation (`WholeVerdict`: the safeguard judges `hist ++ prompt` under `N.run`). Gap lemmas: with a correct cache the turn-only verdict is the safeguard under the full run seen from after the history (`turnVerdict_iff_after`); the two agree on the first turn (`turnVerdict_iff_whole_nil`) and for shift-invariant safeguards (`turnVerdict_iff_whole`), which include every safeguard that reads only the model's run on extensions of its text (`modelReading_shift`, FlashProve 2's probe and question bits); they differ for raw-text safeguards such as pattern search (`patternGuard_turn_not_whole`, `turn_not_implies_whole`), so turn-only does not imply whole-conversation. Extends the claims (`TurnStepClaimSG`, `FullRunSatisfiesSG`) and composes them over turns (`multiTurn_claimSG`, `multiTurn_claimSG_whole`).
- `SafeguardSession.lean` — `KVSession.multiTurn_soundSG`: `multiTurn_sound` with each turn's batch enforcing `TurnStepClaimSG` (`BatchSoundSG`, which implies `batchSound`), concluding also the safeguard verdict on the full run (and `WholeVerdict` for shift-invariant safeguards with non-empty prompts). **The safeguard secret is a public session parameter, not a committed stack**; committing it as a `t + 2`-th stack is open.
- `SafeguardAxioms.lean` — `#print axioms` for the safeguard theorems (standard three only).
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
2. **Safeguard only partly modelled.** `multiTurn_sound` has no safeguard. `Safeguard.lean` /
   `SafeguardSession.lean` add the safeguard verdict to each turn's claim and prove where the turn-only
   relation matches FlashProve 2's whole-conversation one (and that it does not in general, e.g. for
   pattern bits), but the safeguard secret is a public parameter, not a committed stack.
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

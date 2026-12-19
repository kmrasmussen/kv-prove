# fp2-ext: KV-Prove turns on top of FlashProve 2's Lean

This directory holds **new Lean files** that sit on top of FlashProve 2's Lean trees. No upstream file is edited.

- **Upstream:** FlashProve 2, version `0.20.0`, commit `c0b901329435f3060a9b98720529ef1d5575ae69`. Its `lean/` and `lean-spec/` trees.
- **Toolchain:** `leanprover/lean4:v4.33.1`, upstream's `lean-toolchain`. Mathlib is pinned by upstream's `lakefile.toml`.

## What is here

| File | Goes into | Lane | What it proves |
|-|-|-|-|
| `lean/KL/TurnEquiv.lean` | upstream `lean/KL/` | L4 | Evaluating a turn incrementally equals the plain `eval` on the joined text. `evalTurn` reads the prefix's KV cache `kvOf`. Main results: `evalTurn_eq` (streams and caches), `tap_eq_turnTap`, `run_eq_turn` (logits, saturation, activations), and `blockKV_zero` (row 0 does not depend on the text). See `docs/L4-results.md`. |
| `lean/KL/TurnRun.lean` | upstream `lean/KL/` | L1 | Defines `turnRun`, the run of a turn after a history, read off `evalTurn`, and proves it equals `Network.run`. Defines `evalAfter`. Restates `IsValid` and `IsValidWithJudgeModels` with the evaluation as a parameter (`…By`, which equal upstream's by `rfl`). |
| `lean-spec-patch/Statements/TurnSpecs.lean` | upstream `lean-spec/Statements/` | L1 | Defines `SessionValues` (= `ConstraintValues` + `history`) and `turnRelation`, and proves `turnRelation_isValid_iff`, `turnRelation_holds_iff`, `turnRelation_isValid_nil` and `SessionValues.next_cache`. |

Every theorem is proved. There is no `sorry` and no new axiom: `#print axioms` gives only `propext`, `Classical.choice` and `Quot.sound`.

## How to build

```sh
# a scratch tree laid out like upstream: lean/ and lean-spec/ side by side
mkdir fp2 && cd fp2
cp -a <FlashProve-2 @ c0b9013>/lean      lean
cp -a <FlashProve-2 @ c0b9013>/lean-spec lean-spec
cp <kv-prove>/fp2-ext/lean/KL/*.lean                          lean/KL/
cp <kv-prove>/fp2-ext/lean-spec-patch/Statements/*.lean       lean-spec/Statements/

cd lean
lake exe cache get                                   # Mathlib oleans
LEAN_NUM_THREADS=4 lake build KL.TurnEquiv KL.TurnRun
cd ../lean-spec                                      # requires kl at ../lean
LEAN_NUM_THREADS=4 lake build Statements.TurnSpecs
```

- `KL` and `Statements` pick up the new modules through their globs (`KL.+`, `Statements.+`), so no lakefile edit is needed.
- Do **not** run `spec-check` for this. It is the description checker and needs 27–282 GiB. These files do not change what it checks.

## Where the statement layer changes (F1's piggyback route)

F1 (`docs/design/fp2-lean-extension.md` §2.3 on the F1 branch) proposes putting the session's history in the constraints secret. If this is done **in place** in upstream's `Statements/Specs.lean` rather than beside it, the whole change is:

1. `ConstraintValues` gets a field `history : List ℕ`.
2. In `specRelation.IsValid`:
   - replace `Eval.IsValidWithJudgeModels` with `Eval.IsValidWithJudgeModelsBy (Eval.evalAfter values.history)`;
   - replace the request `r.toRequest` with `(r.after values.history).toRequest`.
3. `IsModel` and `AreConstraints` are unchanged.

`TurnSpecs.lean` makes this change as a separate relation, so upstream's proofs are untouched. `turnRelation_holds_iff` is the transfer: any statement made of `specRelation.Holds` on the joined request is equally a statement about the turn. The types of `IndexedRelation`, `SecretKind`, `PreprocessingArgument` and the headline theorems do not change.

**Not done here.** These are F1's L-sized items.
- The tensor readers (`SpecOnTensors.lean:25-28`, `TensorReaders.constraints`) would have to read the history, or the committed KV rows, out of the safeguard tensors.
- There is no proof that the committed rows *are* `kvOf N history`. That is the export binding, L2.
- The keep, the IOP and the circuits that compute `evalTurn` are not touched.

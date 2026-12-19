# L1: the turn relation on FlashProve 2's statement layer

- **Node:** L1 of `PLAN-FP2-DAG.md`, the statement-layer step. It builds on L4 (`docs/L4-results.md`).
- **Base:** FlashProve 2 0.20.0 at `c0b9013`.
- **Files:**
  - `fp2-ext/lean/KL/TurnRun.lean`;
  - `fp2-ext/lean-spec-patch/Statements/TurnSpecs.lean`.
- **No upstream file is edited.**
- **Status:** everything is proved. There is no `sorry`, and the only axioms are `propext`, `Classical.choice` and `Quot.sound`.
- **Build:** `lake build KL.TurnRun` and `lake build Statements.TurnSpecs` both pass without warnings. `spec-check` was not run.

## The observation that makes it cheap

Upstream validity (`Eval.IsValid`, `Eval.IsValidWithJudgeModels`) reads the served model only through its evaluation, `eval spec M : Run`. So a turn relation only needs a different *run* for the same joined request. L4's `run_eq_turn` already says that run can be computed by `evalTurn` from the history's KV cache.

## Theorems

```lean
-- KL/TurnRun.lean
theorem Transformer.turnRun_eq (N : Network scheme) (greatest : ℕ) (hist : List ℕ) :
    turnRun N greatest hist = N.run greatest
theorem evalAfter_eq (hist : List ℕ) : evalAfter hist = eval
theorem isValidBy_eval : IsValidBy eval = IsValid                                   -- rfl
theorem isValidWithJudgeModelsBy_eval : IsValidWithJudgeModelsBy eval = IsValidWithJudgeModels  -- rfl
theorem isValidWithJudgeModels_after hist spec specOf M B X r bits :
    IsValidWithJudgeModelsBy (evalAfter hist) spec specOf M B X (r.after hist) bits ↔
      IsValidWithJudgeModels spec specOf M B X (r.after hist) bits

-- Statements/TurnSpecs.lean
theorem turnRelation_isValid_iff s M (values : SessionValues) r :
    turnRelation.IsValid s M values r ↔
      specRelation.IsValid s M values.toConstraintValues (r.after values.history)
theorem turnRelation_holds_iff s M values r :
    turnRelation.Holds s M values r ↔
      specRelation.Holds s M values.toConstraintValues (r.after values.history)
theorem turnRelation_isValid_nil s M (values : ConstraintValues) r :
    turnRelation.IsValid s M { values with history := [] } r ↔ specRelation.IsValid s M values r
theorem SessionValues.next_cache values r N i :
    kvOf N (values.next r).history i =
      (evalTurn N values.history.length (kvOf N values.history i) r.text i).2
```

## Definitions

- **`turnRun N greatest hist`** is a run. On a text `hist ++ x` with `x ≠ []`, its logits, activations and saturation bit are those of `turnTap`, which is `evalTurn` at absolute positions from `hist.length`, reading the cache `kvOf N hist`. On every other text it is the plain run.
- **`evalAfter hist`** uses `turnRun` for int_transformer models. For hybrid, general and bf16 it is plain `eval`, because L4 covers int_transformer only.
- **`SessionValues`** is `ConstraintValues` plus `history : List ℕ`.
- **`turnRelation`** has `specRelation`'s model classes, models, requests and memberships. Its `IsValid` is upstream's validity with judge models, applied to the joined request (`Request.after`: history ++ prompt) and with `evalAfter values.history` as the evaluation.
- **`SessionValues.next`** appends the turn's text (prompt and reply) to the history.

## What changes in the statement layer, if done in place

In `Statements/Specs.lean`:
- `ConstraintValues` gains `history : List ℕ`;
- `specRelation.IsValid` evaluates with `Eval.evalAfter values.history` (through `IsValidWithJudgeModelsBy`) on `(r.after values.history)`.

Nothing else changes: not `IsModel`, not `AreConstraints`, and not the types of `IndexedRelation`, `SecretKind`, `PreprocessingArgument` or the headline theorems. By `turnRelation_holds_iff`, any statement built from `Holds` on the joined request is equally a statement about the turn.

## Gaps (named, none inside a theorem)

1. **Fallback branch.** `turnRun` is the plain run on texts that do not extend the history. The theorems do not depend on this. A stronger claim would be "validity reads the run only on extensions of the request's prompt", so that the fallback could be junk. That needs a locality lemma over `CorrectlyScored`, `revealed` and `bitOfName`, which is **not proved**.
2. **Judge models** keep the plain `eval` on the whole joined text. They are other models, and no cache is offered to them.
3. **History versus committed KV.** The secret holds the history *tokens*, and the cache is `kvOf N history`, which is determined by them. The committed object in a real proof is the KV rows. The statement that they equal `kvOf` is L2's export binding and is absent here. `TensorReaders.constraints` (`SpecOnTensors.lean`) is not extended either.
4. **Schemes.** Only int_transformer has a turn semantics. For the other schemes `evalAfter` equals `eval` by definition.
5. **No circuit, keep or IOP work.** Alignment and length limits (R5) belong to those layers.

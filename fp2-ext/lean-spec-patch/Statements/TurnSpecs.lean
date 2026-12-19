-- SPDX-License-Identifier: Apache-2.0
/- Statements/TurnSpecs.lean (KV-Prove lane L1): the turn relation of a session.

   Not part of FlashProve 2 upstream; a new file beside `Statements/Specs.lean` (0.20.0, c0b9013).
   No upstream file is edited.

   F1's piggyback route (`docs/design/fp2-lean-extension.md` §2.3): the constraints secret of a
   session carries the session's history, and validity of a turn reads the served model from the
   history's KV cache. Here that is a second indexed relation, `turnRelation`, beside
   `specRelation`, with the same model classes, models and requests; its constraints are
   `SessionValues` = `ConstraintValues` + `history`. The theorems say that a turn is valid
   (resp. satisfied) for `turnRelation` iff the joined request (history ++ prompt, same reply)
   is valid (resp. satisfied) for `specRelation`, so every statement about `specRelation` on the
   joined request is one about the turn. -/
import Statements.Specs
import KL.TurnRun
set_option autoImplicit false
noncomputable section
open scoped Classical
open KL
namespace Statements

/-! **Session constraint secrets.** _Session constraint secrets_ are constraint secrets
(`ConstraintValues`) together with the _history_ of the session: the tokens of its earlier turns,
prompts and replies, in order. The history is committed with the constraints, once per session
state; the KV cache that a turn reads is the history's (`KL.Eval.Transformer.kvOf`), a function of
the model and the history. -/
structure SessionValues extends ConstraintValues where
  history : List ℕ

/-! **Requests after a history.** The _joined request_ of a request after a history has the history
followed by the request's prompt as its prompt, and the same reply, seed, temperature, score and
safeguard bits. -/
def Request.after (hist : List ℕ) (r : Request) : Request :=
  { r with prompt := hist ++ r.prompt }

theorem Request.after_toRequest (hist : List ℕ) (r : Request) :
    (r.after hist).toRequest = r.toRequest.after hist := rfl

/-! **The turn relation.** This indexed relation (`IndexedRelation`) has the model classes, models
and requests of `specRelation`, and session constraint secrets (`SessionValues`) as constraints.

- The models are the members of `specRelation`.
- The constraints are members if their constraint secrets are members of `specRelation`. The
  history is free (a format check on it would go here; validity already checks the tokens of the
  joined request, `KL.Eval.Request.WellFormed`).
- A request is valid if its joined request (`Request.after`) is valid with judge models
  (`KL.Eval.IsValidWithJudgeModelsBy`) where the served model is evaluated _after the history_
  (`KL.Eval.evalAfter`): for int_transformer, logits, activations and saturation bits come from
  the turn eval (`KL.Eval.Transformer.evalTurn`) reading the history's KV cache. -/
abbrev turnRelation : IndexedRelation where
  Spec := Spec
  Model := Eval.LanguageModel
  Constraints := SessionValues
  Request := Request
  IsModel := specRelation.IsModel
  AreConstraints s values := specRelation.AreConstraints s values.toConstraintValues
  IsValid s M values r :=
    Eval.IsValidWithJudgeModelsBy (Eval.evalAfter values.history)
      (Eval.resolve s.toSpec s.contents) s.judgeModel M values.set values.judges
      (r.after values.history).toRequest r.bits

/-! **Valid turns.** A turn is valid for the turn relation iff its joined request is valid for the
relation of model classes, with the constraint secrets alone. -/
theorem turnRelation_isValid_iff (s : Spec) (M : Eval.LanguageModel) (values : SessionValues)
    (r : Request) :
    turnRelation.IsValid s M values r ↔
      specRelation.IsValid s M values.toConstraintValues (r.after values.history) := by
  show Eval.IsValidWithJudgeModelsBy _ _ _ _ _ _ (r.toRequest.after values.history) _ ↔ _
  exact Eval.isValidWithJudgeModels_after _ _ _ _ _ _ _ _

/-! **Satisfied turns.** A turn is satisfied for the turn relation iff its joined request is
satisfied for the relation of model classes. So a soundness statement for `specRelation` (e.g.
through `SpecOnTensors.Holds`) on the joined request is one for the turn. -/
theorem turnRelation_holds_iff (s : Spec) (M : Eval.LanguageModel) (values : SessionValues)
    (r : Request) :
    turnRelation.Holds s M values r ↔
      specRelation.Holds s M values.toConstraintValues (r.after values.history) := by
  unfold IndexedRelation.Holds
  rw [turnRelation_isValid_iff]

/-! **The first turn.** With an empty history the turn relation is the relation of model
classes. -/
theorem turnRelation_isValid_nil (s : Spec) (M : Eval.LanguageModel) (values : ConstraintValues)
    (r : Request) :
    turnRelation.IsValid s M { values with history := [] } r ↔ specRelation.IsValid s M values r := by
  rw [turnRelation_isValid_iff]
  rfl

/-! **The next session state.** After a turn, the history grows by the turn's prompt and reply.
For int_transformer, the KV cache of the new history is the one that the turn eval returns from
the old history's cache (L4's `evalTurn_eq`), so the next turn's cache is the output of this
one. -/
def SessionValues.next (values : SessionValues) (r : Request) : SessionValues :=
  { values with history := values.history ++ r.text }

theorem SessionValues.next_cache (values : SessionValues) (r : Request)
    (N : Eval.Network Eval.Transformer.scheme) (i : ℕ) :
    Eval.Transformer.kvOf N (values.next r).history i =
      (Eval.Transformer.evalTurn N values.history.length
        (Eval.Transformer.kvOf N values.history i) r.text i).2 :=
  ((Eval.Transformer.evalTurn_eq N values.history r.text i).2).symm

/-! The joined request of the next turn is the history of the next state followed by its
prompt. -/
theorem SessionValues.next_after (values : SessionValues) (r r' : Request) :
    r'.after (values.next r).history = r'.after (values.history ++ r.text) := rfl

end Statements

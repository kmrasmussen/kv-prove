-- SPDX-License-Identifier: Apache-2.0
/- KL/TurnRun.lean (KV-Prove lane L1): the run of a turn after a history, and validity read off it.

   Not part of FlashProve 2 upstream; a new file on top of `KL.TurnEquiv` (L4) and
   `KL.EvalOuter` (0.20.0, c0b9013). No upstream file is edited.

   Validity (`Eval.IsValid`, `Eval.IsValidWithJudgeModels`) reads the model only through its
   evaluation `eval spec M : Run`. This file
   * defines `Transformer.turnRun N greatest hist`: the run whose logits, activations and
     saturation bit on a text `hist ++ x` (with `x ≠ []`) are those of the turn eval
     (`evalTurn`, via `turnTap`) at absolute positions from `hist.length`, reading the cache
     `kvOf N hist` of the history;
   * proves `turnRun_eq : turnRun N greatest hist = N.run greatest` (from L4's `run_eq_turn`);
   * restates `IsValid` and `IsValidWithJudgeModels` with the evaluation as a parameter
     (`IsValidBy`, `IsValidWithJudgeModelsBy`), equal to upstream's by `rfl`;
   * defines `evalAfter hist`, the evaluation that reads the history's cache, and proves it equal
     to `eval`. -/
import KL.TurnEquiv
import KL.EvalOuter

namespace KL.Eval
open Dsl (Spec)
open scoped Classical

namespace Transformer

/-- A text extends the history `hist` by at least one token. -/
def Extends (hist text : List ℕ) : Prop := hist <+: text ∧ hist.length < text.length

/-- **The run of a turn after a history.** On a text `hist ++ x` with `x ≠ []`, the logits,
    activations and saturation bit at the last token are read off the turn eval of `x` at
    absolute positions from `P = hist.length` (`turnTap`, local index `x.length - 1`), with the
    history's KV cache `kvOf N hist` as the only input besides `x` and the weights. On texts that
    do not extend the history the run is the plain one (validity never reads those for a request
    whose prompt extends the history; that locality is not needed for the theorems below). -/
noncomputable def turnRun (N : Network scheme) (greatest : ℕ) (hist : List ℕ) : Run :=
  let L := N.layers.length
  let P := hist.length
  { N.run greatest with
    logits := fun text => if Extends hist text then
        scheme.logits N.ends
          (turnTap N greatest P (kvOf N hist L) (text.drop P) L (text.length - P - 1)).1
      else (N.run greatest).logits text
    activation := fun text i => if Extends hist text then
        scheme.activation
          (turnTap N greatest P (kvOf N hist i) (text.drop P) i (text.length - P - 1)).1
      else (N.run greatest).activation text i
    saturated := fun text => if Extends hist text then
        (turnTap N greatest P (kvOf N hist L) (text.drop P) L (text.length - P - 1)).2
      else (N.run greatest).saturated text }

/-- A text that extends the history is the history followed by the first `j + 1` tokens of its
    remainder, with `j < ` the remainder's length: the shape `run_eq_turn` speaks of. -/
theorem extends_split {hist text : List ℕ} (h : Extends hist text) :
    hist ++ (text.drop hist.length).take (text.length - hist.length - 1 + 1) = text ∧
      text.length - hist.length - 1 < (text.drop hist.length).length := by
  obtain ⟨p, l⟩ := h
  have k : text.length - hist.length - 1 + 1 = (text.drop hist.length).length := by
    simp only [List.length_drop]; omega
  refine ⟨?_, ?_⟩
  · rw [k, List.take_length]; obtain ⟨t, rfl⟩ := p; simp
  · simp only [List.length_drop]; omega

/-- **L1, the run.** The run of a turn after any history is the plain run: every logit,
    activation and saturation bit that the plain eval gives on a text extending the history is
    computed by the turn eval from the history's KV cache. -/
theorem turnRun_eq (N : Network scheme) (greatest : ℕ) (hist : List ℕ) :
    turnRun N greatest hist = N.run greatest := by
  have hl : (fun text => if Extends hist text then
        scheme.logits N.ends (turnTap N greatest hist.length (kvOf N hist N.layers.length)
          (text.drop hist.length) N.layers.length (text.length - hist.length - 1)).1
      else (N.run greatest).logits text) = (N.run greatest).logits := by
    funext text; split_ifs with h
    · obtain ⟨e, hj⟩ := extends_split h
      have := (run_eq_turn N greatest hist (text.drop hist.length) _ hj).1
      rw [e] at this; exact this.symm
    · rfl
  have ha : (fun text i => if Extends hist text then
        scheme.activation (turnTap N greatest hist.length (kvOf N hist i)
          (text.drop hist.length) i (text.length - hist.length - 1)).1
      else (N.run greatest).activation text i) = (N.run greatest).activation := by
    funext text i; split_ifs with h
    · obtain ⟨e, hj⟩ := extends_split h
      have := (run_eq_turn N greatest hist (text.drop hist.length) _ hj).2.2 i
      rw [e] at this; exact this.symm
    · rfl
  have hs : (fun text => if Extends hist text then
        (turnTap N greatest hist.length (kvOf N hist N.layers.length)
          (text.drop hist.length) N.layers.length (text.length - hist.length - 1)).2
      else (N.run greatest).saturated text) = (N.run greatest).saturated := by
    funext text; split_ifs with h
    · obtain ⟨e, hj⟩ := extends_split h
      have := (run_eq_turn N greatest hist (text.drop hist.length) _ hj).2.1
      rw [e] at this; exact this.symm
    · rfl
  unfold turnRun
  simp only [hl, ha, hs]

end Transformer

/-! ## Validity with the evaluation as a parameter -/

/-- Upstream's `IsValid` with the evaluation `ev` in place of `eval` (same body). -/
def IsValidBy (ev : Spec → LanguageModel → Run) (spec : Spec) (M : LanguageModel)
    (B : ConstraintSet) (r : Request) (bits : List (String × Bool)) : Prop :=
  let R := ev spec M
  r.WellFormed R B.start_token B.addedTokens ∧ B.CorrectlyScored R r ∧
    bits = B.revealed R r ∧
    ((∀ name D, (name, .scored D) ∉ B.items) →
      r.score = { sum_level := none, outlier_level := none
                  end_bit := false } ∧ r.temperature = 0)

theorem isValidBy_eval : IsValidBy eval = IsValid := rfl

/-- Upstream's `IsValidWithJudgeModels` with the evaluation `ev` of the served model in place of
    `eval`. Judge models are other models and keep the plain `eval` (they read the whole text,
    from their own private prompt on; no cache is offered to them). -/
def IsValidWithJudgeModelsBy (ev : Spec → LanguageModel → Run) (spec : Spec)
    (specOf : String → Spec) (M : LanguageModel) (B : ConstraintSet) (X : JudgeModels)
    (r : Request) (bits : List (String × Bool)) : Prop :=
  ∃ inner, IsValidBy ev spec.inner M B r inner ∧
    bits = inOrder spec (withOuterFlag spec
      (B.bitOfName (ev spec M) r)
      (inner ++ X.bits spec specOf r))

theorem isValidWithJudgeModelsBy_eval :
    IsValidWithJudgeModelsBy eval = IsValidWithJudgeModels := rfl

/-! ## The evaluation after a history -/

/-- **The evaluation after a history.** An int_transformer model is evaluated by the turn run
    (`Transformer.turnRun`), reading the history's KV cache. The other schemes (hybrid, general,
    bf16) have no turn semantics yet (L4 covers int_transformer only) and are evaluated on the
    joined text as before. -/
noncomputable def evalAfter (hist : List ℕ) (spec : Spec) : LanguageModel → Run
  | .transformer N => Transformer.turnRun N spec.depth hist
  | M => eval spec M

theorem evalAfter_eq (hist : List ℕ) : evalAfter hist = eval := by
  funext spec M
  cases M <;> simp only [evalAfter, eval, Transformer.turnRun_eq]

/-- A request whose prompt is preceded by a history. -/
def Request.after (hist : List ℕ) (r : Request) : Request := { r with prompt := hist ++ r.prompt }

/-- **L1, validity of a turn.** A turn (prompt `r.prompt`, reply `r.reply`) after the history
    `hist` is valid with judge models, evaluating the served model from the history's KV cache
    (`evalAfter`), iff the joined request (`Request.after`) is valid with judge models in
    upstream's sense. -/
theorem isValidWithJudgeModels_after (hist : List ℕ) (spec : Spec) (specOf : String → Spec)
    (M : LanguageModel) (B : ConstraintSet) (X : JudgeModels) (r : Request)
    (bits : List (String × Bool)) :
    IsValidWithJudgeModelsBy (evalAfter hist) spec specOf M B X (r.after hist) bits ↔
      IsValidWithJudgeModels spec specOf M B X (r.after hist) bits := by
  rw [evalAfter_eq, isValidWithJudgeModelsBy_eval]

end KL.Eval

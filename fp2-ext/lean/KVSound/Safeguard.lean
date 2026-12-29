/-
KVSound/Safeguard.lean: FlashProve 2's optional safeguard in the multi-turn model.

FlashProve 2's protocol (`Face/Compiler.lean`, `Protocol.safeguard : Option (Committed Name Safeguard)`) may commit a
safeguard beside the model. Its relation (`IsVerdict weights safeguard text reply bits`, e.g. `KL/Bf16Ends.lean`,
`Whole.Flag` / `IsRight`) judges one request: the probes and the appended question read the model's run on the request's
text, and the pattern bits read the text itself. In a conversation served by FlashProve 2 the request's text is the whole
conversation so far, `hist ++ prompt`.

A KV-Prove turn circuit sees only the turn. This file states, at the level of PR #50's `TurnStepClaim` /
`FullRunSatisfies`, the two relations side by side and proves where they agree and where they do not:

* `WholeVerdict`: FlashProve 2's relation, the safeguard on `hist ++ prompt` under the plain run `N.run greatest`.
* `TurnVerdict`: the turn-only relation, the safeguard on `prompt` under the turn's run (`turnOnlyRun`), which reads
  the model through `turnTap` from the turn's offset and its (spliced) past cache. It never names history tokens.

Results:
* `turnVerdict_iff_after`: with a correct past cache, the turn-only verdict is exactly the safeguard judging `prompt`
  under the full run seen from after the history (`runAfter`).
* `turnVerdict_iff_whole_nil`: on the first turn the two relations agree for every safeguard.
* `turnVerdict_iff_whole`: they agree for every turn when the safeguard is `ShiftInvariant`; every safeguard that
  reads only the model's run on extensions of its text is (`modelReading_shift`), as FlashProve 2's probe and
  question bits do.
* `patternGuard_turn_not_whole`: they differ for a safeguard that reads the raw text (FlashProve 2's pattern bits
  are of this kind): even with the honest KV cache, the turn-only verdict holds and FlashProve 2's does not. So the
  turn-only relation does not imply FlashProve 2's whole-conversation one.
* `multiTurn_safeguard`, `multiTurn_claimSG`: the composition. If every turn's (extended) claim holds and the exported
  caches satisfy `TurnExportEq`, every turn satisfies `FullRunSatisfies` and the safeguard holds of the full run seen
  from after the history; for a `ShiftInvariant` safeguard this is FlashProve 2's `WholeVerdict`.

Scope (honest): this is the algebraic, model-level part. The safeguard secret `g` is a parameter here; it is not yet a
committed stack of `KVSession`'s per-turn `MultiStackProtocol`, so `multiTurn_sound` (the ROM theorem) is not extended.
-/
import KVSound.MultiTurnKV

noncomputable section
open scoped Classical

namespace KVSound
open VerifiableInference
open KL.Eval.Transformer

/-! ## 1. Runs seen from a turn -/

/-- The run `R` seen from after `hist`: on a non-empty text `x` it gives `R`'s values on `hist ++ x`.
(On the empty text it gives `R`'s values on `[]`, which no turn of a non-empty prompt reads.) -/
def runAfter (R : KL.Eval.Run) (hist : List ℕ) : KL.Eval.Run :=
  { R with
    logits := fun x => if x = [] then R.logits [] else R.logits (hist ++ x)
    activation := fun x i => if x = [] then R.activation [] i else R.activation (hist ++ x) i
    saturated := fun x => if x = [] then R.saturated [] else R.saturated (hist ++ x) }

theorem runAfter_nil (R : KL.Eval.Run) : runAfter R [] = R := by
  have hl : (fun x : List ℕ => if x = [] then R.logits [] else R.logits ([] ++ x)) = R.logits := by
    funext x; by_cases hx : x = [] <;> simp [hx]
  have ha : (fun (x : List ℕ) (i : ℕ) => if x = [] then R.activation [] i else R.activation ([] ++ x) i) =
      R.activation := by
    funext x i; by_cases hx : x = [] <;> simp [hx]
  have hs : (fun x : List ℕ => if x = [] then R.saturated [] else R.saturated ([] ++ x)) = R.saturated := by
    funext x; by_cases hx : x = [] <;> simp [hx]
  unfold runAfter
  rw [hl, ha, hs]

/-- **The turn's run.** What a turn circuit reads of the model: on a non-empty text `x`, taken as the turn's tokens at
absolute positions `P, P + 1, …`, the logits, saturation bit and activations at `x`'s last token, computed by `turnTap`
from the supplied past `cache`. It names no history token. (On `[]` it gives the plain run's values on `[]`.) -/
def turnOnlyRun (N : KL.Eval.Network scheme) (greatest P : ℕ) (cache : List KV) : KL.Eval.Run :=
  { N.run greatest with
    logits := fun x => if x = [] then (N.run greatest).logits [] else
      scheme.logits N.ends (turnTap N greatest P cache x N.layers.length (x.length - 1)).1
    activation := fun x i => if x = [] then (N.run greatest).activation [] i else
      scheme.activation (turnTap N greatest P cache x i (x.length - 1)).1
    saturated := fun x => if x = [] then (N.run greatest).saturated [] else
      (turnTap N greatest P cache x N.layers.length (x.length - 1)).2 }

private theorem take_pred_succ {x : List ℕ} (hx : x ≠ []) : x.take (x.length - 1 + 1) = x := by
  have : 0 < x.length := List.length_pos_of_ne_nil hx
  rw [show x.length - 1 + 1 = x.length by omega, List.take_length]

private theorem pred_lt {x : List ℕ} (hx : x ≠ []) : x.length - 1 < x.length := by
  have : 0 < x.length := List.length_pos_of_ne_nil hx
  omega

/-- With a past cache that agrees with `kvOf N hist` below `|hist|`, the turn's run at offset `|hist|` is the plain
full-conversation run seen from after `hist`. -/
theorem turnOnlyRun_eq_after (N : KL.Eval.Network scheme) (greatest : ℕ) (hist : List ℕ) (cache : List KV)
    (hC : ∀ ℓ < (N.layers.take N.layers.length).flatten.length,
      Agree hist.length (cache.getD ℓ default) ((kvOf N hist N.layers.length).getD ℓ default)) :
    turnOnlyRun N greatest hist.length cache = runAfter (N.run greatest) hist := by
  have e := fun (x : List ℕ) (hx : x ≠ []) =>
    run_eq_turn_of_agree N greatest hist x (x.length - 1) (pred_lt hx) cache hC
  have hl : (fun x : List ℕ => if x = [] then (N.run greatest).logits [] else
        scheme.logits N.ends (turnTap N greatest hist.length cache x N.layers.length (x.length - 1)).1) =
      fun x => if x = [] then (N.run greatest).logits [] else (N.run greatest).logits (hist ++ x) := by
    funext x; by_cases hx : x = []
    · simp [hx]
    · have h := (e x hx).1; rw [take_pred_succ hx] at h; simp [hx, h]
  have ha : (fun (x : List ℕ) (i : ℕ) => if x = [] then (N.run greatest).activation [] i else
        scheme.activation (turnTap N greatest hist.length cache x i (x.length - 1)).1) =
      fun x i => if x = [] then (N.run greatest).activation [] i else (N.run greatest).activation (hist ++ x) i := by
    funext x i; by_cases hx : x = []
    · simp [hx]
    · have h := (e x hx).2.2 i; rw [take_pred_succ hx] at h; simp [hx, h]
  have hs : (fun x : List ℕ => if x = [] then (N.run greatest).saturated [] else
        (turnTap N greatest hist.length cache x N.layers.length (x.length - 1)).2) =
      fun x => if x = [] then (N.run greatest).saturated [] else (N.run greatest).saturated (hist ++ x) := by
    funext x; by_cases hx : x = []
    · simp [hx]
    · have h := (e x hx).2.1; rw [take_pred_succ hx] at h; simp [hx, h]
  unfold turnOnlyRun runAfter
  rw [hl, ha, hs]

/-! ## 2. The two safeguard relations -/

/-- A safeguard relation in FlashProve 2's shape (`IsVerdict weights safeguard text reply bits`): the safeguard's
secret `g`, the model's run, the text that is judged, the reply, and the verdict's bits. -/
abbrev SafeguardRel (G : Type) : Type :=
  G → KL.Eval.Run → (text reply : List Token) → (bits : ℕ) → Prop

variable {G : Type}

/-- **FlashProve 2's relation for a turn of a conversation**: the request's text is the whole conversation
`hist ++ prompt`, and the model is the plain run. -/
def WholeVerdict (sg : SafeguardRel G) (g : G) (N : KL.Eval.Network scheme) (greatest : ℕ)
    (hist prompt output : List Token) (bits : ℕ) : Prop :=
  sg g (N.run greatest) (hist ++ prompt) output bits

/-- **The turn-only relation**: the safeguard judges the turn's own prompt, and reads the model through the turn's run
from offset `P` and the past `cache`. No history token appears. -/
def TurnVerdict (sg : SafeguardRel G) (g : G) (N : KL.Eval.Network scheme) (greatest P : ℕ) (cache : List KV)
    (prompt output : List Token) (bits : ℕ) : Prop :=
  sg g (turnOnlyRun N greatest P cache) prompt output bits

/-- With a correct past cache, the turn-only verdict is the safeguard judging the turn's prompt under the full run
seen from after the history. This is exactly what the turn-only relation certifies. -/
theorem turnVerdict_iff_after (sg : SafeguardRel G) (g : G) (N : KL.Eval.Network scheme) (greatest : ℕ)
    (hist : List ℕ) (cache : List KV)
    (hC : ∀ ℓ < (N.layers.take N.layers.length).flatten.length,
      Agree hist.length (cache.getD ℓ default) ((kvOf N hist N.layers.length).getD ℓ default))
    (prompt output : List Token) (bits : ℕ) :
    TurnVerdict sg g N greatest hist.length cache prompt output bits ↔
      sg g (runAfter (N.run greatest) hist) prompt output bits := by
  unfold TurnVerdict
  rw [turnOnlyRun_eq_after N greatest hist cache hC]

/-- **First turn.** With no history the two relations agree, for every safeguard and every cache. -/
theorem turnVerdict_iff_whole_nil (sg : SafeguardRel G) (g : G) (N : KL.Eval.Network scheme) (greatest : ℕ)
    (cache : List KV) (prompt output : List Token) (bits : ℕ) :
    TurnVerdict sg g N greatest 0 cache prompt output bits ↔ WholeVerdict sg g N greatest [] prompt output bits := by
  have hC : ∀ ℓ < (N.layers.take N.layers.length).flatten.length,
      Agree ([] : List ℕ).length (cache.getD ℓ default) ((kvOf N [] N.layers.length).getD ℓ default) :=
    fun _ _ pos hpos => absurd hpos (Nat.not_lt_zero _)
  have h := turnVerdict_iff_after sg g N greatest [] cache hC prompt output bits
  rw [runAfter_nil] at h
  simpa [WholeVerdict] using h

/-- A safeguard is **shift-invariant** when judging a non-empty text under a run seen from after `hist` is the same
as judging `hist ++ text` under the run itself. -/
def ShiftInvariant (sg : SafeguardRel G) : Prop :=
  ∀ g R (hist text reply : List Token) bits, text ≠ [] →
    (sg g (runAfter R hist) text reply bits ↔ sg g R (hist ++ text) reply bits)

/-- **When they agree.** For a shift-invariant safeguard, a non-empty prompt and a correct past cache, the turn-only
verdict is FlashProve 2's whole-conversation verdict. -/
theorem turnVerdict_iff_whole {sg : SafeguardRel G} (hS : ShiftInvariant sg) (g : G) (N : KL.Eval.Network scheme)
    (greatest : ℕ) (hist : List ℕ) (cache : List KV)
    (hC : ∀ ℓ < (N.layers.take N.layers.length).flatten.length,
      Agree hist.length (cache.getD ℓ default) ((kvOf N hist N.layers.length).getD ℓ default))
    {prompt : List Token} (hp : prompt ≠ []) (output : List Token) (bits : ℕ) :
    TurnVerdict sg g N greatest hist.length cache prompt output bits ↔
      WholeVerdict sg g N greatest hist prompt output bits :=
  (turnVerdict_iff_after sg g N greatest hist cache hC prompt output bits).trans
    (hS g (N.run greatest) hist prompt output bits hp)

/-- A safeguard that reads only the model, and only on extensions of the text it judges: `ψ` sees the run's logits,
saturation bits and activations on `text ++ x` for each `x` (e.g. `x = reply ++ question`). FlashProve 2's probe bits
and its question bit (`Whole.Flag`, bits 0 and 1, on `withQuestion g text`) have this shape. -/
def modelReading (ψ : G → (List Token → KL.Eval.Vec ℤ) → (List Token → Bool) → (List Token → ℕ → KL.Eval.Vec ℚ) →
    List Token → ℕ → Prop) : SafeguardRel G :=
  fun g R text reply bits =>
    ψ g (fun x => R.logits (text ++ x)) (fun x => R.saturated (text ++ x)) (fun x i => R.activation (text ++ x) i)
      reply bits

theorem modelReading_shift (ψ : G → (List Token → KL.Eval.Vec ℤ) → (List Token → Bool) →
    (List Token → ℕ → KL.Eval.Vec ℚ) → List Token → ℕ → Prop) : ShiftInvariant (modelReading ψ) := by
  intro g R hist text reply bits ht
  have hne : ∀ x : List Token, text ++ x ≠ [] := fun x h => ht (List.append_eq_nil_iff.1 h).1
  simp only [modelReading, runAfter, hne, ↓reduceIte, List.append_assoc]

/-- A safeguard that reads the raw text: it fires (verdict `1`) iff the token `bad` occurs in the judged text.
FlashProve 2's pattern bits (`Whole.Flag`, `Model.Finds g k` on the prompt or the reply) have this shape. -/
def patternGuard (bad : Token) : SafeguardRel Unit :=
  fun _ _ text _ bits => bits = if bad ∈ text then 1 else 0

/-- **Turn-only is weaker.** For the pattern safeguard, with the history `[bad]` and the prompt `[p]` (`p ≠ bad`),
the turn-only relation accepts the verdict `0` ("nothing found") even when the circuit reads the *honest* KV cache
of the history, while FlashProve 2's whole-conversation relation rejects it (the conversation contains `bad`). -/
theorem patternGuard_turn_not_whole (bad p : Token) (hp : p ≠ bad) (N : KL.Eval.Network scheme) (greatest : ℕ) :
    TurnVerdict (patternGuard bad) () N greatest 1 (kvOf N [bad] N.layers.length) [p] [] 0 ∧
      ¬ WholeVerdict (patternGuard bad) () N greatest [bad] [p] [] 0 := by
  refine ⟨?_, ?_⟩
  · simp [TurnVerdict, patternGuard, Ne.symm hp]
  · simp [WholeVerdict, patternGuard]

/-- The pattern safeguard is not shift-invariant (a run, here any network's, is the only witness needed). -/
theorem patternGuard_not_shift (bad : Token) (N : KL.Eval.Network scheme) : ¬ ShiftInvariant (patternGuard bad) := by
  intro h
  have := (h () (N.run 0) [bad] [bad + 1] [] 0 (by simp)).1 (by simp [patternGuard])
  simp [patternGuard] at this

/-- So the turn-only relation does not imply FlashProve 2's, even with the honest cache: there is a safeguard, a
history and a turn for which every model's turn-only verdict holds and its whole-conversation verdict fails. -/
theorem turn_not_implies_whole (N : KL.Eval.Network scheme) (greatest : ℕ) :
    ∃ (sg : SafeguardRel Unit) (hist prompt output : List Token) (bits : ℕ),
      TurnVerdict sg () N greatest hist.length (kvOf N hist N.layers.length) prompt output bits ∧
        ¬ WholeVerdict sg () N greatest hist prompt output bits :=
  ⟨patternGuard 0, [0], [1], [], 0, patternGuard_turn_not_whole 0 1 (by decide) N greatest⟩

/-! ## 3. The extended turn claim and its multi-turn composition -/

/-- `FullRunSatisfies` extended by FlashProve 2's safeguard: the turn's spec on the plain full run, and the safeguard's
verdict `bits` on the request `(hist ++ prompt, output)`. -/
def FullRunSatisfiesSG (spec : TurnOutputSpec) (sg : SafeguardRel G) (g : G) (N : KL.Eval.Network scheme)
    (greatest : ℕ) (hist prompt output : List Token) (bits : ℕ) : Prop :=
  FullRunSatisfies spec N greatest hist prompt output ∧ WholeVerdict sg g N greatest hist prompt output bits

/-- `TurnStepClaim` extended by the turn-only safeguard: PR #50's single-turn claim, and the safeguard's verdict on
the turn, read through `turnTap` from the turn's offset and the spliced past cache. It names no earlier turn's tokens. -/
def TurnStepClaimSG {T : ℕ} (turnLen : Fin T → ℕ) (greatest : ℕ) (spec : Fin T → TurnOutputSpec)
    (sg : SafeguardRel G) (g : G) (verdict : Fin T → ℕ)
    (t : Fin T) (secrets : ∀ i : Fin (t.val + 2), TurnSecret t.val i) (prompt output : List Token) : Prop :=
  let N := turnModel secrets
  let B := (N.layers.take N.layers.length).flatten.length
  TurnStepClaim turnLen greatest spec t secrets prompt output ∧
    TurnVerdict sg g N greatest (offsetOf turnLen t.val) (spliceCache B turnLen (turnKVs secrets) t.val)
      prompt output (verdict t)

variable {T : ℕ}

/-- The spliced cache of turn `t` agrees with the history's KV cache, once every turn's export is right. -/
theorem splice_agree {turnLen : Fin T → ℕ} {texts : Fin T → List ℕ} (N : KL.Eval.Network scheme)
    (K : Fin T → List KV) (hlen : ∀ j : Fin T, (texts j).length = turnLen j)
    (hexp : ∀ j : Fin T, TurnExportEq turnLen N j K (K j) (texts j)) (t : Fin T) :
    ∀ ℓ < (N.layers.take N.layers.length).flatten.length,
      Agree (histOf texts t.val).length
        ((spliceCache (N.layers.take N.layers.length).flatten.length turnLen K t.val).getD ℓ default)
        ((kvOf N (histOf texts t.val) N.layers.length).getD ℓ default) := fun ℓ hℓ => by
  rw [spliceCache_getD hℓ]
  exact multiTurn_kv_agree N K hlen hexp t.val (Nat.le_of_lt t.isLt) ℓ hℓ

/-- **Multi-turn composition of the safeguard.** If every turn's exported cache is right and every turn's turn-only
verdict holds, then at every turn the safeguard holds of the turn's prompt under FlashProve 2's full-conversation run
seen from after the history. -/
theorem multiTurn_safeguard (sg : SafeguardRel G) (g : G) {turnLen : Fin T → ℕ}
    {prompts outputs : Fin T → List Token} (N : KL.Eval.Network scheme) (greatest : ℕ) (K : Fin T → List KV)
    (verdict : Fin T → ℕ)
    (hlen : ∀ j : Fin T, (prompts j ++ outputs j).length = turnLen j)
    (hexp : ∀ j : Fin T, TurnExportEq turnLen N j K (K j) (prompts j ++ outputs j))
    (hv : ∀ t : Fin T, TurnVerdict sg g N greatest (offsetOf turnLen t.val)
      (spliceCache (N.layers.take N.layers.length).flatten.length turnLen K t.val) (prompts t) (outputs t) (verdict t))
    (t : Fin T) :
    sg g (runAfter (N.run greatest) (histOf (fun j => prompts j ++ outputs j) t.val)) (prompts t) (outputs t)
      (verdict t) := by
  have hP := histOf_length (texts := fun j => prompts j ++ outputs j) hlen t.val
  have h := hv t
  rw [← hP] at h
  exact (turnVerdict_iff_after sg g N greatest _ _ (splice_agree N K hlen hexp t) _ _ _).1 h

/-- For a shift-invariant safeguard and non-empty prompts, the multi-turn composition gives FlashProve 2's
whole-conversation verdict at every turn. -/
theorem multiTurn_safeguard_whole {sg : SafeguardRel G} (hS : ShiftInvariant sg) (g : G) {turnLen : Fin T → ℕ}
    {prompts outputs : Fin T → List Token} (N : KL.Eval.Network scheme) (greatest : ℕ) (K : Fin T → List KV)
    (verdict : Fin T → ℕ)
    (hlen : ∀ j : Fin T, (prompts j ++ outputs j).length = turnLen j)
    (hexp : ∀ j : Fin T, TurnExportEq turnLen N j K (K j) (prompts j ++ outputs j))
    (hv : ∀ t : Fin T, TurnVerdict sg g N greatest (offsetOf turnLen t.val)
      (spliceCache (N.layers.take N.layers.length).flatten.length turnLen K t.val) (prompts t) (outputs t) (verdict t))
    (hp : ∀ t : Fin T, prompts t ≠ []) (t : Fin T) :
    WholeVerdict sg g N greatest (histOf (fun j => prompts j ++ outputs j) t.val) (prompts t) (outputs t) (verdict t) :=
  (hS g (N.run greatest) _ (prompts t) (outputs t) (verdict t) (hp t)).1
    (multiTurn_safeguard sg g N greatest K verdict hlen hexp hv t)

/-- The spec half: PR #50's transfer of a turn's spec from `turnTap` to the plain full run, as a standalone lemma
(the same steps as inside `KVSession.multiTurn_sound`). -/
theorem fullRunSatisfies_of_turn {turnLen : Fin T → ℕ} {prompts outputs : Fin T → List Token}
    (N : KL.Eval.Network scheme) (greatest : ℕ) (K : Fin T → List KV) (spec : Fin T → TurnOutputSpec)
    (hlen : ∀ j : Fin T, (prompts j ++ outputs j).length = turnLen j)
    (hexp : ∀ j : Fin T, TurnExportEq turnLen N j K (K j) (prompts j ++ outputs j)) (t : Fin T)
    (hSpec : let P := offsetOf turnLen t.val
      let cache := spliceCache (N.layers.take N.layers.length).flatten.length turnLen K t.val
      let turnText := prompts t ++ outputs t
      spec t (prompts t) (outputs t)
        (fun j => scheme.logits N.ends (turnTap N greatest P cache turnText N.layers.length j.val).1)
        (fun j => (turnTap N greatest P cache turnText N.layers.length j.val).2)
        (fun j i => scheme.activation (turnTap N greatest P cache turnText i j.val).1)) :
    FullRunSatisfies (spec t) N greatest (histOf (fun j => prompts j ++ outputs j) t.val) (prompts t) (outputs t) := by
  let texts : Fin T → List Token := fun j => prompts j ++ outputs j
  have hP : (histOf texts t.val).length = offsetOf turnLen t.val := histOf_length hlen t.val
  have hA := splice_agree (texts := texts) N K hlen hexp t
  unfold FullRunSatisfies
  have hL : (fun j : Fin (texts t).length => (N.run greatest).logits (histOf texts t.val ++ (texts t).take (j.val + 1))) =
      fun j : Fin (texts t).length => scheme.logits N.ends
        (turnTap N greatest (offsetOf turnLen t.val)
          (spliceCache (N.layers.take N.layers.length).flatten.length turnLen K t.val)
          (texts t) N.layers.length j.val).1 := by
    funext j
    rw [← hP]
    exact (run_eq_turn_of_agree N greatest (histOf texts t.val) (texts t) j.val j.isLt _ hA).1
  have hSat : (fun j : Fin (texts t).length => (N.run greatest).saturated (histOf texts t.val ++ (texts t).take (j.val + 1))) =
      fun j : Fin (texts t).length =>
        (turnTap N greatest (offsetOf turnLen t.val)
          (spliceCache (N.layers.take N.layers.length).flatten.length turnLen K t.val)
          (texts t) N.layers.length j.val).2 := by
    funext j
    rw [← hP]
    exact (run_eq_turn_of_agree N greatest (histOf texts t.val) (texts t) j.val j.isLt _ hA).2.1
  have hAct : (fun (j : Fin (texts t).length) (i : ℕ) =>
        (N.run greatest).activation (histOf texts t.val ++ (texts t).take (j.val + 1)) i) =
      fun (j : Fin (texts t).length) (i : ℕ) => scheme.activation
        (turnTap N greatest (offsetOf turnLen t.val)
          (spliceCache (N.layers.take N.layers.length).flatten.length turnLen K t.val)
          (texts t) i j.val).1 := by
    funext j i
    rw [← hP]
    exact (run_eq_turn_of_agree N greatest (histOf texts t.val) (texts t) j.val j.isLt _ hA).2.2 i
  dsimp only [texts] at hL hSat hAct
  dsimp only
  rw [hL, hSat, hAct]
  exact hSpec

/-- **The extended claim composes.** Suppose every turn's secrets carry the same model `N` and, for every past or
current KV index, the same cache `K` (what `multiTurn_sound` derives from ROM binding), and every turn's
`TurnStepClaimSG` holds. Then every turn satisfies `FullRunSatisfies`, and the safeguard holds of the full run seen
from after the history; for a shift-invariant safeguard with non-empty prompts this is `FullRunSatisfiesSG`. -/
theorem multiTurn_claimSG {turnLen : Fin T → ℕ} {greatest : ℕ} {spec : Fin T → TurnOutputSpec}
    {sg : SafeguardRel G} {g : G} {verdict : Fin T → ℕ} {prompts outputs : Fin T → List Token}
    (N : KL.Eval.Network scheme) (K : Fin T → List KV)
    (secrets : ∀ t : Fin T, ∀ i : Fin (t.val + 2), TurnSecret t.val i)
    (hN : ∀ t, turnModel (secrets t) = N)
    (hK : ∀ (t j : Fin T) (hj : j.val ≤ t.val), turnKV (secrets t) j hj = K j)
    (hclaim : ∀ t, TurnStepClaimSG turnLen greatest spec sg g verdict t (secrets t) (prompts t) (outputs t)) :
    ∀ t : Fin T,
      FullRunSatisfies (spec t) N greatest (histOf (fun j => prompts j ++ outputs j) t.val) (prompts t) (outputs t) ∧
        sg g (runAfter (N.run greatest) (histOf (fun j => prompts j ++ outputs j) t.val)) (prompts t) (outputs t)
          (verdict t) := by
  have hCache : ∀ t : Fin T,
      spliceCache (N.layers.take N.layers.length).flatten.length turnLen (turnKVs (secrets t)) t.val =
        spliceCache (N.layers.take N.layers.length).flatten.length turnLen K t.val := fun t =>
    spliceCache_congr fun j hj => by
      simp only [turnKVs, show j.val ≤ t.val by omega, ↓reduceDIte]
      exact hK t j (by omega)
  have hlen : ∀ t : Fin T, (prompts t ++ outputs t).length = turnLen t := fun t => (hclaim t).1.1
  have hexp : ∀ t : Fin T, TurnExportEq turnLen N t K (K t) (prompts t ++ outputs t) := fun t => by
    have hs := (hclaim t).1.2.1
    have hk := hK t t le_rfl
    rw [hN t] at hs
    dsimp only [TurnExportEq] at hs ⊢
    rw [hCache t, hk] at hs
    exact hs
  intro t
  refine ⟨fullRunSatisfies_of_turn N greatest K spec hlen hexp t ?_, ?_⟩
  · have hs := (hclaim t).1.2.2
    rw [hN t, hCache t] at hs
    exact hs
  · refine multiTurn_safeguard sg g N greatest K verdict hlen hexp (fun τ => ?_) t
    have hv := (hclaim τ).2
    rw [hN τ, hCache τ] at hv
    exact hv

theorem multiTurn_claimSG_whole {turnLen : Fin T → ℕ} {greatest : ℕ} {spec : Fin T → TurnOutputSpec}
    {sg : SafeguardRel G} (hS : ShiftInvariant sg) {g : G} {verdict : Fin T → ℕ}
    {prompts outputs : Fin T → List Token}
    (N : KL.Eval.Network scheme) (K : Fin T → List KV)
    (secrets : ∀ t : Fin T, ∀ i : Fin (t.val + 2), TurnSecret t.val i)
    (hN : ∀ t, turnModel (secrets t) = N)
    (hK : ∀ (t j : Fin T) (hj : j.val ≤ t.val), turnKV (secrets t) j hj = K j)
    (hclaim : ∀ t, TurnStepClaimSG turnLen greatest spec sg g verdict t (secrets t) (prompts t) (outputs t))
    (hp : ∀ t : Fin T, prompts t ≠ []) :
    ∀ t : Fin T, FullRunSatisfiesSG (spec t) sg g N greatest (histOf (fun j => prompts j ++ outputs j) t.val)
      (prompts t) (outputs t) (verdict t) := fun t =>
  let h := multiTurn_claimSG N K secrets hN hK hclaim t
  ⟨h.1, (hS g (N.run greatest) _ (prompts t) (outputs t) (verdict t) (hp t)).1 h.2⟩

end KVSound

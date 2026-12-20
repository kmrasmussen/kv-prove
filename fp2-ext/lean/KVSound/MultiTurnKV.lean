-- SPDX-License-Identifier: Apache-2.0
/-
KVSound/MultiTurnKV.lean:
End-to-end Multi-Turn KV-Prove Soundness (`C14`) in FlashProve 2's Random Oracle Model!

Composes:
1. `KVSound.MultiStack` — our `n`-stack ROM compiler soundness built directly on FlashProve 2's
   `Face/Compiler.lean`, `FaceProof/RoundLink.lean`, `FaceProof/RoundFair.lean`,
   `FaceProof/RoundGame.lean`, `FaceProof/RoundBind.lean`, `FaceProof/RoundSeal.lean`.
2. `KL.TurnEquiv` — FlashProve 2's `KL.Eval.Transformer` (`Network scheme`, `KV`, `Agree`,
   `kvOf`, `evalTurn`, `turnTap`, `turnBlocks_eq`, `kvOf_prefix`, `run_eq_turn`).

Key non-circularity properties proved (ZERO `sorry`, ZERO custom axioms):
- The model commitment `C_W` is fixed by the committer (log `log₀`); the model `N : Network scheme`
  is extracted ONCE from `log₀` via FlashProve 2's tree extractor `modelPart.extractor`.
- The `T` KV-cache commitments `C_KV : Fin T → Commitment` may be chosen **ADAPTIVELY** by the
  cheating prover across turns (NOT required to be committed before turn 0).
- Cross-turn cryptographic binding (`K_j` exported at turn `j` equals `K_j` read at every later
  turn `t > j`) is **PROVED from ROM collision resistance (`Good.pre`)** — NOT assumed.
- Turn `t`'s single-turn circuit relation (`TurnStep`) NEVER receives the tokens of earlier turns
  `0..t-1`; it only sees `N`, `offset t`, the past KV caches `K_0..K_{t-1}`, the exported KV cache
  `K_t`, and turn `t`'s own `(prompt_t, output_t)`.
- By induction on `t = 0 .. T-1` using `turnBlocks_eq`, `kvOf_prefix`, and `run_eq_turn`:
  every accepted turn's exported KV cache equals `kvOf N (hist_t ++ turn_t)` on all positions,
  and every accepted turn's logits, saturation bit, and layer activations equal FlashProve 2's
  ACTUAL plain full-conversation `N.run greatest` on `hist_t ++ turn_t.take (j + 1)`!
- Safeguard scope honesty: proves full-conversation model-output & KV-cache soundness (and
  `CorrectlyScored` transfer for the model run) without overclaiming full-history safeguards
  when safeguards run only on a turn's own tokens.
-/
import KVSound.MultiStack
import KL.TurnEquiv
import KL.TurnRun
import KL.EvalOuter

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace KVSound
open VerifiableInference FlashProve.Compiler HashCore.Game
open HashCore hiding Bytes
open KL.Eval.Transformer
open MeasureTheory

/-! ## 1. Multi-Turn KV Cache Splicing & Inductive Equivalence (`KL.Eval.Transformer`) -/

section AlgebraicInduction
variable {T : ℕ}

/-- Cumulative offset (number of prior tokens) before turn `t`, from fixed per-turn lengths `turnLen`. -/
def offsetOf (turnLen : Fin T → ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if h : t < T then offsetOf turnLen t + turnLen ⟨t, h⟩ else offsetOf turnLen t

/-- Concatenated token history of turns strictly before `t`. -/
def histOf (texts : Fin T → List ℕ) : ℕ → List ℕ
  | 0 => []
  | t + 1 => if h : t < T then histOf texts t ++ texts ⟨t, h⟩ else histOf texts t

theorem histOf_length {turnLen : Fin T → ℕ} {texts : Fin T → List ℕ}
    (hlen : ∀ j : Fin T, (texts j).length = turnLen j) :
    ∀ t : ℕ, (histOf texts t).length = offsetOf turnLen t
  | 0 => rfl
  | t + 1 => by
    unfold histOf offsetOf
    split_ifs with h
    · simp only [List.length_append, histOf_length hlen t, hlen ⟨t, h⟩]
    · exact histOf_length hlen t

/-- Piecewise spliced KV block across turns `0 .. t - 1`, using fixed turn lengths `turnLen`.
Crucially depends ONLY on `turnLen` and the caches `K j` for `j < t` (NOT on earlier turn tokens!). -/
def spliceBlock (turnLen : Fin T → ℕ) (K : Fin T → List KV) : ℕ → ℕ → KV
  | 0, _ => default
  | t + 1, ℓ =>
      if h : t < T then
        { k := fun pos =>
            if pos < offsetOf turnLen t then (spliceBlock turnLen K t ℓ).k pos
            else ((K ⟨t, h⟩).getD ℓ default).k pos
          v := fun pos =>
            if pos < offsetOf turnLen t then (spliceBlock turnLen K t ℓ).v pos
            else ((K ⟨t, h⟩).getD ℓ default).v pos }
      else spliceBlock turnLen K t ℓ

/-- Spliced cache list of length `numBlocks` for turns `0 .. t - 1`. -/
def spliceCache (numBlocks : ℕ) (turnLen : Fin T → ℕ) (K : Fin T → List KV) (t : ℕ) : List KV :=
  List.ofFn fun ℓ : Fin numBlocks => spliceBlock turnLen K t ℓ.val

theorem spliceBlock_congr {turnLen : Fin T → ℕ} {K K' : Fin T → List KV} :
    ∀ (t : ℕ), (∀ j : Fin T, j.val < t → K j = K' j) →
    ∀ ℓ, spliceBlock turnLen K t ℓ = spliceBlock turnLen K' t ℓ
  | 0, _, _ => rfl
  | t + 1, hK, ℓ => by
    unfold spliceBlock
    split_ifs with h
    · have ih := spliceBlock_congr (turnLen := turnLen) t (fun j hj => hK j (by omega)) ℓ
      have ht := hK ⟨t, h⟩ (Nat.lt_succ_self t)
      simp only [ih, ht]
    · exact spliceBlock_congr (turnLen := turnLen) t (fun j hj => hK j (by omega)) ℓ

theorem spliceCache_congr {numBlocks : ℕ} {turnLen : Fin T → ℕ} {K K' : Fin T → List KV}
    {t : ℕ} (hK : ∀ j : Fin T, j.val < t → K j = K' j) :
    spliceCache numBlocks turnLen K t = spliceCache numBlocks turnLen K' t := by
  unfold spliceCache
  congr 1; funext ℓ
  exact spliceBlock_congr t hK ℓ.val

theorem spliceCache_getD {numBlocks : ℕ} {turnLen : Fin T → ℕ} {K : Fin T → List KV}
    {t ℓ : ℕ} (hℓ : ℓ < numBlocks) :
    (spliceCache numBlocks turnLen K t).getD ℓ default = spliceBlock turnLen K t ℓ := by
  simp [spliceCache, List.getD_eq_getElem?_getD, hℓ]

/-- Prefix stability of `kvsFrom`: computing extra trailing blocks does not change earlier blocks' KV caches. -/
theorem kvsFrom_append_getD (N : KL.Eval.Network scheme) :
    ∀ (bs₁ bs₂ : List scheme.Block) (s : KL.Eval.Vec (KL.Eval.Marked KL.Eval.Int.Row))
      {ℓ : ℕ}, ℓ < bs₁.length →
      (kvsFrom N (bs₁ ++ bs₂) s).getD ℓ default = (kvsFrom N bs₁ s).getD ℓ default
  | [], _, _, _, hℓ => by simp at hℓ
  | b :: bs₁, bs₂, s, 0, _ => rfl
  | b :: bs₁, bs₂, s, ℓ + 1, hℓ => by
    simp only [List.cons_append, kvsFrom, List.getD_cons_succ]
    exact kvsFrom_append_getD N bs₁ bs₂ (N.step s b) (by simpa using hℓ)

/-- `kvOf N text i` agrees with `kvOf N text N.layers.length` on all blocks of the first `i` layers. -/
theorem kvOf_getD_eq_full (N : KL.Eval.Network scheme) (text : List ℕ) (i : ℕ)
    {ℓ : ℕ} (hℓ : ℓ < (N.layers.take i).flatten.length) :
    (kvOf N text i).getD ℓ default = (kvOf N text N.layers.length).getD ℓ default := by
  by_cases hi : i ≤ N.layers.length
  · have hsplit : N.layers.take i ++ N.layers.drop i = N.layers := List.take_append_drop i N.layers
    have hfull : (N.layers.take N.layers.length).flatten =
        (N.layers.take i).flatten ++ (N.layers.drop i).flatten := by
      rw [List.take_length, ← List.flatten_append, hsplit]
    unfold kvOf
    rw [hfull, kvsFrom_append_getD N _ _ _ hℓ]
  · have hge : N.layers.length ≤ i := by omega
    unfold kvOf
    rw [List.take_of_length_le hge, List.take_length]

theorem flatten_take_le (N : KL.Eval.Network scheme) (i : ℕ) :
    (N.layers.take i).flatten.length ≤ (N.layers.take N.layers.length).flatten.length := by
  by_cases hi : i ≤ N.layers.length
  · have hsplit : N.layers.take i ++ N.layers.drop i = N.layers := List.take_append_drop i N.layers
    have hfull : (N.layers.take N.layers.length).flatten =
        (N.layers.take i).flatten ++ (N.layers.drop i).flatten := by
      rw [List.take_length, ← List.flatten_append, hsplit]
    rw [hfull, List.length_append]; omega
  · rw [List.take_of_length_le (by omega), List.take_length]

/-- Generalized `evalTurn_eq`: works for ANY supplied cache `cache` that agrees with `kvOf N pre i` below `|pre|`. -/
theorem evalTurn_eq_of_agree (N : KL.Eval.Network scheme) (pre turn : List ℕ) (i : ℕ)
    (cache : List KV)
    (hC : ∀ ℓ < (N.layers.take i).flatten.length,
      Agree pre.length (cache.getD ℓ default) ((kvOf N pre i).getD ℓ default)) :
    (∀ j, (evalTurn N pre.length cache turn i).1 j = N.streams (pre ++ turn) i (pre.length + j)) ∧
      (evalTurn N pre.length cache turn i).2 = kvOf N (pre ++ turn) i := by
  refine turnBlocks_eq N pre.length _ _ _ _ (start_right N pre turn) fun ℓ hℓ => ?_
  intro pos hpos
  have h1 := hC ℓ hℓ pos hpos
  have h2 := kvOf_prefix N pre turn i ℓ pos hpos
  exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

/-- Generalized `tap_eq_turnTap`: works for ANY cache agreeing with `kvOf N pre i` below `|pre|`. -/
theorem tap_eq_turnTap_of_agree (N : KL.Eval.Network scheme) (greatest : ℕ)
    (pre turn : List ℕ) (i j : ℕ) (hj : j < turn.length) (cache : List KV)
    (hC : ∀ ℓ < (N.layers.take i).flatten.length,
      Agree pre.length (cache.getD ℓ default) ((kvOf N pre i).getD ℓ default)) :
    N.tap greatest (pre ++ turn.take (j + 1)) i =
      turnTap N greatest pre.length cache turn i j := by
  have ne : pre ++ turn.take (j + 1) ≠ [] := fun e => by
    have := congrArg List.length e
    simp only [List.length_append, List.length_take, List.length_nil] at this; omega
  have pf : pre ++ turn.take (j + 1) <+: pre ++ turn :=
    (List.prefix_append_right_inj pre).2 (List.take_prefix _ _)
  rw [← KL.Eval.Network.pass_tap KL.Eval.Transformer.causal ne pf i, KL.Eval.Network.pass_taps]
  have len : (pre ++ turn.take (j + 1)).length - 1 = pre.length + j := by simp; omega
  rw [len]
  have e := (evalTurn_eq_of_agree N pre turn i cache hC).1 j
  unfold KL.Eval.Network.tapped turnTap
  simp only [e]
  generalize N.layers[i]?.bind (·.head?) = o
  cases o <;> simp [scheme]

/-- Generalized `run_eq_turn`: logits, saturation bit, and every layer's activation on
`pre ++ turn.take (j + 1)` are computed by `turnTap` from ANY agreeing `cache`. -/
theorem run_eq_turn_of_agree (N : KL.Eval.Network scheme) (greatest : ℕ)
    (pre turn : List ℕ) (j : ℕ) (hj : j < turn.length) (cache : List KV)
    (hC : ∀ ℓ < (N.layers.take N.layers.length).flatten.length,
      Agree pre.length (cache.getD ℓ default) ((kvOf N pre N.layers.length).getD ℓ default)) :
    let L := N.layers.length
    (N.run greatest).logits (pre ++ turn.take (j + 1)) =
        scheme.logits N.ends (turnTap N greatest pre.length cache turn L j).1 ∧
      (N.run greatest).saturated (pre ++ turn.take (j + 1)) =
        (turnTap N greatest pre.length cache turn L j).2 ∧
      ∀ i, (N.run greatest).activation (pre ++ turn.take (j + 1)) i =
        scheme.activation (turnTap N greatest pre.length cache turn i j).1 := by
  have hCi : ∀ i, ∀ ℓ < (N.layers.take i).flatten.length,
      Agree pre.length (cache.getD ℓ default) ((kvOf N pre i).getD ℓ default) := fun i ℓ hℓ => by
    rw [kvOf_getD_eq_full N pre i hℓ]
    exact hC ℓ (lt_of_lt_of_le hℓ (flatten_take_le N i))
  refine ⟨?_, ?_, fun i => ?_⟩
  · simp only [KL.Eval.Network.run, tap_eq_turnTap_of_agree N greatest pre turn N.layers.length j hj cache (hCi _)]
  · simp only [KL.Eval.Network.run, tap_eq_turnTap_of_agree N greatest pre turn N.layers.length j hj cache (hCi _)]
  · simp only [KL.Eval.Network.run, tap_eq_turnTap_of_agree N greatest pre turn i j hj cache (hCi i)]

/-- Turn-evaluated `Eval.Run` reading from an arbitrary supplied `cache : List KV`
(without assuming `cache = kvOf N hist`). -/
def turnRunFromCache (N : KL.Eval.Network scheme) (greatest : ℕ) (hist : List ℕ)
    (cache : List KV) : KL.Eval.Run :=
  let L := N.layers.length
  let P := hist.length
  { N.run greatest with
    logits := fun text => if Extends hist text then
        scheme.logits N.ends
          (turnTap N greatest P cache (text.drop P) L (text.length - P - 1)).1
      else (N.run greatest).logits text
    activation := fun text i => if Extends hist text then
        scheme.activation
          (turnTap N greatest P cache (text.drop P) i (text.length - P - 1)).1
      else (N.run greatest).activation text i
    saturated := fun text => if Extends hist text then
        (turnTap N greatest P cache (text.drop P) L (text.length - P - 1)).2
      else (N.run greatest).saturated text }

/-- If `cache` agrees with `kvOf N hist L` below `|hist|`, then `turnRunFromCache` equals
FlashProve 2's ACTUAL plain full-conversation `N.run greatest`. -/
theorem turnRunFromCache_eq_of_agree (N : KL.Eval.Network scheme) (greatest : ℕ)
    (hist : List ℕ) (cache : List KV)
    (hC : ∀ ℓ < (N.layers.take N.layers.length).flatten.length,
      Agree hist.length (cache.getD ℓ default) ((kvOf N hist N.layers.length).getD ℓ default)) :
    turnRunFromCache N greatest hist cache = N.run greatest := by
  have hl : (fun text => if Extends hist text then
        scheme.logits N.ends (turnTap N greatest hist.length cache
          (text.drop hist.length) N.layers.length (text.length - hist.length - 1)).1
      else (N.run greatest).logits text) = (N.run greatest).logits := by
    funext text; split_ifs with h
    · obtain ⟨e, hj⟩ := extends_split h
      have := (run_eq_turn_of_agree N greatest hist (text.drop hist.length) _ hj cache hC).1
      rw [e] at this; exact this.symm
    · rfl
  have ha : (fun text i => if Extends hist text then
        scheme.activation (turnTap N greatest hist.length cache
          (text.drop hist.length) i (text.length - hist.length - 1)).1
      else (N.run greatest).activation text i) = (N.run greatest).activation := by
    funext text i; split_ifs with h
    · obtain ⟨e, hj⟩ := extends_split h
      have := (run_eq_turn_of_agree N greatest hist (text.drop hist.length) _ hj cache hC).2.2 i
      rw [e] at this; exact this.symm
    · rfl
  have hs : (fun text => if Extends hist text then
        (turnTap N greatest hist.length cache
          (text.drop hist.length) N.layers.length (text.length - hist.length - 1)).2
      else (N.run greatest).saturated text) = (N.run greatest).saturated := by
    funext text; split_ifs with h
    · obtain ⟨e, hj⟩ := extends_split h
      have := (run_eq_turn_of_agree N greatest hist (text.drop hist.length) _ hj cache hC).2.1
      rw [e] at this; exact this.symm
    · rfl
  unfold turnRunFromCache
  simp only [hl, ha, hs]

/-- **Single-turn KV export equality (`R2`)**: turn `t`'s exported cache `K_exp` agrees on
turn `t`'s own absolute positions `[offset t, offset t + turnLen t)` with the KV cache computed by
`evalTurn` from `N` and the spliced past cache `spliceCache B turnLen K t`.
Notice this NEVER mentions earlier turns' tokens! -/
def TurnExportEq (turnLen : Fin T → ℕ) (N : KL.Eval.Network scheme) (t : Fin T)
    (K_past : Fin T → List KV) (K_exp : List KV) (turnText : List ℕ) : Prop :=
  let L := N.layers.length
  let B := (N.layers.take L).flatten.length
  let P := offsetOf turnLen t.val
  let computed := (evalTurn N P (spliceCache B turnLen K_past t.val) turnText L).2
  ∀ ℓ < B, ∀ pos, P ≤ pos → pos < P + turnLen t →
    (K_exp.getD ℓ default).k pos = (computed.getD ℓ default).k pos ∧
    (K_exp.getD ℓ default).v pos = (computed.getD ℓ default).v pos

/-- **Pure Algebraic C14 Induction.**
If for every turn `t : Fin T`, `(texts t).length = turnLen t` and `TurnExportEq` holds for `K t`,
then for EVERY `t ≤ T`, the spliced KV cache `spliceCache B turnLen K t` agrees with
`kvOf N (histOf texts t) L` on EVERY position `< (histOf texts t).length`. -/
theorem multiTurn_kv_agree {turnLen : Fin T → ℕ} {texts : Fin T → List ℕ}
    (N : KL.Eval.Network scheme) (K : Fin T → List KV)
    (hlen : ∀ j : Fin T, (texts j).length = turnLen j)
    (hexp : ∀ j : Fin T, TurnExportEq turnLen N j K (K j) (texts j)) :
    ∀ t : ℕ, t ≤ T →
      ∀ ℓ < (N.layers.take N.layers.length).flatten.length,
        Agree (histOf texts t).length (spliceBlock turnLen K t ℓ)
          ((kvOf N (histOf texts t) N.layers.length).getD ℓ default)
  | 0, _, _, _, pos, hpos => by simp [histOf] at hpos
  | t + 1, hle, ℓ, hℓ, pos, hpos => by
    have ht : t < T := by omega
    have ih := multiTurn_kv_agree N K hlen hexp t (by omega)
    have hP : (histOf texts t).length = offsetOf turnLen t := histOf_length hlen t
    have hC : ∀ ℓ' < (N.layers.take N.layers.length).flatten.length,
        Agree (histOf texts t).length
          ((spliceCache (N.layers.take N.layers.length).flatten.length turnLen K t).getD ℓ' default)
          ((kvOf N (histOf texts t) N.layers.length).getD ℓ' default) := fun ℓ' hℓ' => by
      rw [spliceCache_getD hℓ']
      exact ih ℓ' hℓ'
    have hev := (evalTurn_eq_of_agree N (histOf texts t) (texts ⟨t, ht⟩) N.layers.length _ hC).2
    have hhist : histOf texts (t + 1) = histOf texts t ++ texts ⟨t, ht⟩ := by simp [histOf, ht]
    rw [hhist] at hpos ⊢
    simp only [spliceBlock, ht, ↓reduceDIte]
    by_cases hlt : pos < offsetOf turnLen t
    · simp only [hlt, ↓reduceIte]
      have h1 := ih ℓ hℓ pos (hP.symm ▸ hlt)
      have h2 := kvOf_prefix N (histOf texts t) (texts ⟨t, ht⟩) N.layers.length ℓ pos (hP.symm ▸ hlt)
      exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
    · simp only [hlt, ↓reduceIte]
      have hge : offsetOf turnLen t ≤ pos := by omega
      have hlt' : pos < offsetOf turnLen t + turnLen ⟨t, ht⟩ := by
        rw [List.length_append, hP, hlen ⟨t, ht⟩] at hpos; exact hpos
      have hex := hexp ⟨t, ht⟩ ℓ hℓ pos hge hlt'
      rw [← hP] at hex
      rw [hev] at hex
      exact hex

end AlgebraicInduction

/-! ## 2. Sequential Multi-Turn Verifier Helper (`verifyFin`) -/

section VerifyFin

/-- Runs `m` deterministic verifiers in sequence, returning `true` iff all `m` accept. -/
def verifyFin : ∀ {m : ℕ}, (Fin m → DeterministicOracleAlgorithm Bool) → DeterministicOracleAlgorithm Bool
  | 0, _ => pure true
  | m + 1, f => do
      let b0 ← f 0
      let b1 ← verifyFin fun i : Fin m => f i.succ
      pure (b0 && b1)

theorem verifyFin_evaluate {h : Hash} : ∀ {m : ℕ} {f : Fin m → DeterministicOracleAlgorithm Bool},
    (verifyFin f).evaluate h = true ↔ ∀ i : Fin m, (f i).evaluate h = true
  | 0, _ => by simp [verifyFin, evaluate_pure]
  | m + 1, f => by
    simp only [verifyFin, evaluate_bind, evaluate_pure, Bool.and_eq_true, verifyFin_evaluate]
    exact ⟨fun ⟨h0, htl⟩ i => Fin.cases h0 htl i, fun hall => ⟨hall 0, fun i => hall i.succ⟩⟩

theorem verifyFin_logged_and_sum {h : Hash} {H : Log} :
    ∀ {m : ℕ} {f : Fin m → DeterministicOracleAlgorithm Bool},
      Logged h H (asks h (verifyFin f)) →
      (∀ i : Fin m, Logged h H (asks h (f i))) ∧
      ∀ w : Bytes → ℝ≥0∞, ((asks h (verifyFin f)).map w).sum = ∑ i : Fin m, ((asks h (f i)).map w).sum
  | 0, _, _ => ⟨fun i => i.elim0, fun _ => by simp [verifyFin, asks_pure]⟩
  | m + 1, f, lg => by
    simp only [verifyFin, asks_bind, asks_pure, List.append_nil, logged_append] at lg ⊢
    obtain ⟨hsub, hsum⟩ := verifyFin_logged_and_sum (f := fun i : Fin m => f i.succ) lg.2
    refine ⟨fun i => Fin.cases lg.1 hsub i, fun w => ?_⟩
    rw [List.map_append, List.sum_append, hsum w, Fin.sum_univ_succ]

theorem queryBound_mono_local {α : Type} : ∀ (a : RandomizedOracleAlgorithm α) {m n : ℕ},
    m ≤ n → a.QueryBound m → a.QueryBound n
  | .done _, _, _, _, _ => trivial
  | .sample _ k, _, _, hle, h => fun x => queryBound_mono_local (k x) hle (h x)
  | .query _ k, 0, _, _, h => nomatch h
  | .query _ k, m + 1, n, hle, h => by
    cases n with
    | zero => omega
    | succ n' => exact fun d => queryBound_mono_local (k d) (Nat.le_of_succ_le_succ hle) (h d)

theorem queryBound_bind_det {α β : Type} {a : DeterministicOracleAlgorithm α}
    {f : α → DeterministicOracleAlgorithm β} {n₁ n₂ : ℕ}
    (ha : a.asExperimentStep.QueryBound n₁)
    (hf : ∀ x, (f x).asExperimentStep.QueryBound n₂) :
    (a >>= f).asExperimentStep.QueryBound (n₁ + n₂) := by
  induction a generalizing n₁ with
  | done x =>
    exact queryBound_mono_local _ (Nat.le_add_left n₂ n₁) (hf x)
  | query q k ih =>
    cases n₁ with
    | zero => exact nomatch ha
    | succ n₁' =>
      rw [Nat.succ_add]
      exact fun d => ih d (ha d)

theorem verifyFin_queryBound : ∀ {m : ℕ} {f : Fin m → DeterministicOracleAlgorithm Bool} {V : Fin m → ℕ},
    (∀ i : Fin m, (f i).asExperimentStep.QueryBound (V i)) →
    (verifyFin f).asExperimentStep.QueryBound (∑ i : Fin m, V i)
  | 0, _, _, _ => trivial
  | m + 1, f, V, hv => by
    rw [Fin.sum_univ_succ]
    refine queryBound_bind_det (hv 0) fun b0 => ?_
    have ih := verifyFin_queryBound (f := fun i : Fin m => f i.succ) (V := fun i => V i.succ) (fun i => hv i.succ)
    have hdone : ∀ b1 : Bool, (pure (b0 && b1) : DeterministicOracleAlgorithm Bool).asExperimentStep.QueryBound 0 :=
      fun _ => trivial
    simpa [Nat.add_zero] using queryBound_bind_det ih hdone

end VerifyFin

/-! ## 3. Multi-Turn KV-Prove Session Architecture & Real ROM Soundness (`C14`) -/

/-- Secret type of stack `i : Fin (t + 2)` in turn `t`:
stack `0` is the model `Network scheme`; stacks `1 .. t + 1` are KV caches `List KV`
(`1 .. t` are past KV stacks `kv_0 .. kv_{t-1}`, and `t + 1` is turn `t`'s exported KV stack `kv_t`). -/
abbrev TurnSecret (t : ℕ) : Fin (t + 2) → Type :=
  fun i => if i.val = 0 then KL.Eval.Network scheme else List KV

/-- Extract the model `Network scheme` from stack `0` of turn `t`'s secrets. -/
abbrev turnModel {t : ℕ} (secrets : ∀ i : Fin (t + 2), TurnSecret t i) : KL.Eval.Network scheme :=
  secrets 0

/-- Extract KV stack `j` (`j.val ≤ t`) from turn `t`'s secrets (index `j.val + 1`). -/
abbrev turnKV {T : ℕ} {t : Fin T} (secrets : ∀ i : Fin (t.val + 2), TurnSecret t.val i)
    (j : Fin T) (hj : j.val ≤ t.val) : List KV :=
  secrets ⟨j.val + 1, by omega⟩

/-- Extend turn `t`'s extracted KV stacks `0 .. t` to a total function `Fin T → List KV` (default `[]` beyond `t`). -/
def turnKVs {T : ℕ} {t : Fin T} (secrets : ∀ i : Fin (t.val + 2), TurnSecret t.val i) : Fin T → List KV :=
  fun j => if h : j.val ≤ t.val then turnKV secrets j h else []

/-- **Single-turn output observation** computed strictly from `evalTurn` / `turnTap` (NO history tokens!). -/
structure TurnEvalView (N : KL.Eval.Network scheme) (greatest P : ℕ) (cache : List KV) (turnText : List ℕ) where
  logits : ℕ → KL.Eval.Vec ℤ :=
    fun j => scheme.logits N.ends (turnTap N greatest P cache turnText N.layers.length j).1
  saturated : ℕ → Bool :=
    fun j => (turnTap N greatest P cache turnText N.layers.length j).2
  activation : ℕ → ℕ → KL.Eval.Vec ℚ :=
    fun j i => scheme.activation (turnTap N greatest P cache turnText i j).1

/-- A **turn-local output specification** `TurnOutputSpec`: a predicate on a turn's
`(prompt, output)` and the model's `(logits, saturated, activation)` evaluations on each in-turn
prefix `j : Fin (prompt ++ output).length`.
Crucially, `TurnOutputSpec` depends ONLY on the model's outputs at positions inside the turn —
matching what the turn circuit proves (and NOT overclaiming full-history safeguards). -/
abbrev TurnOutputSpec : Type :=
  (prompt output : List Token) →
    (Fin (prompt ++ output).length → KL.Eval.Vec ℤ) →
    (Fin (prompt ++ output).length → Bool) →
    (Fin (prompt ++ output).length → ℕ → KL.Eval.Vec ℚ) → Prop

/-- Evaluating `TurnOutputSpec` against the plain full-conversation `N.run greatest` after history `hist`. -/
def FullRunSatisfies (spec : TurnOutputSpec) (N : KL.Eval.Network scheme) (greatest : ℕ)
    (hist prompt output : List Token) : Prop :=
  let turnText := prompt ++ output
  spec prompt output
    (fun j => (N.run greatest).logits (hist ++ turnText.take (j.val + 1)))
    (fun j => (N.run greatest).saturated (hist ++ turnText.take (j.val + 1)))
    (fun j i => (N.run greatest).activation (hist ++ turnText.take (j.val + 1)) i)

/-- **Single-turn circuit claim (`TurnStepClaim`)** enforced by turn `t`'s `(t + 2)`-stack IOP.
Notice it NEVER references any earlier turn's prompt or output tokens!
It only checks:
1. `(prompt ++ output).length = turnLen t`
2. `TurnExportEq`: turn `t`'s exported KV stack `K_t` matches `evalTurn` on `[offset t, offset t + turnLen t)`
3. `spec` holds on turn `t`'s `(prompt, output)` evaluated via `turnTap` from `N` and `spliceCache` of `K_0 .. K_{t-1}`. -/
def TurnStepClaim {T : ℕ} (turnLen : Fin T → ℕ) (greatest : ℕ) (spec : Fin T → TurnOutputSpec)
    (t : Fin T) (secrets : ∀ i : Fin (t.val + 2), TurnSecret t.val i)
    (prompt output : List Token) : Prop :=
  let N := turnModel secrets
  let L := N.layers.length
  let B := (N.layers.take L).flatten.length
  let P := offsetOf turnLen t.val
  let K := turnKVs secrets
  let cache := spliceCache B turnLen K t.val
  let turnText := prompt ++ output
  turnText.length = turnLen t ∧
  TurnExportEq turnLen N t K (turnKV secrets t le_rfl) turnText ∧
  spec t prompt output
    (fun j => scheme.logits N.ends (turnTap N greatest P cache turnText L j.val).1)
    (fun j => (turnTap N greatest P cache turnText L j.val).2)
    (fun j i => scheme.activation (turnTap N greatest P cache turnText i j.val).1)

/-- The `t + 2` commitments passed into turn `t`'s verifier: `C_W` at index `0`, and `C_KV 0 .. C_KV t` at indices `1 .. t + 1`. -/
def turnCommits {T : ℕ} (C_W : Commitment) (C_KV : Fin T → Commitment) (t : Fin T) :
    Fin (t.val + 2) → Commitment :=
  fun i => if h : i.val = 0 then C_W else C_KV ⟨i.val - 1, by omega⟩

-- To keep `Name` definitionally equal across all `T` turns with zero `HEq` casts,
-- we package each turn directly over the shared `Name`, `randomString`, `modelPart`, and `kvPart`.

/-- Turn `t`'s batch-specific data on top of the session's shared `modelPart` and `kvPart`. -/
structure TurnBatch (Name : Type) [DecidableEq Name] (T : ℕ) (t : Fin T) where
  Outcome : Type
  configuration : Bytes
  label : String
  slots : ℕ
  prompts : PromptForm
  rounds : List Bytes → Bytes → (Fin (t.val + 2) → Bytes × Bytes) → Rounds Name Outcome
  maskLength : Outcome → ℕ
  holds : Bool → Outcome → ℕ → Bytes → Option Bytes → List Token → List Token → Bool

/-- Turn `t`'s `(t + 2)`-stack `MultiStackProtocol`, with `stack 0 = modelPart` and
`stack (j + 1) = kvPart j` **definitionally** (`rfl`). -/
def sessionTurnProtocol {Name : Type} [DecidableEq Name] {T : ℕ}
    (randomString : List Bytes)
    (modelPart : Committed Name (KL.Eval.Network scheme))
    (kvPart : Fin T → Committed Name (List KV))
    (t : Fin T) (B : TurnBatch Name T t) :
    MultiStackProtocol (t.val + 2) (TurnSecret t.val) where
  Name := Name
  Outcome := B.Outcome
  names := inferInstance
  randomString := randomString
  stack := fun i =>
    if h : i.val = 0 then by
      have ht : TurnSecret t.val i = KL.Eval.Network scheme := by simp [TurnSecret, h]
      exact ht ▸ modelPart
    else by
      have ht : TurnSecret t.val i = List KV := by simp [TurnSecret, h]
      exact ht ▸ kvPart ⟨i.val - 1, by omega⟩
  configuration := B.configuration
  label := B.label
  slots := B.slots
  prompts := B.prompts
  rounds := B.rounds
  maskLength := B.maskLength
  holds := B.holds

/-- Turn `t`'s extractor vector: `extractW` at index `0`, `extractKV (i - 1)` at `i > 0`. -/
def sessionTurnExtract {T : ℕ}
    (extractW : Oracle → Option (KL.Eval.Network scheme))
    (extractKV : Fin T → Oracle → Option (List KV))
    (t : Fin T) : ∀ i : Fin (t.val + 2), Oracle → Option (TurnSecret t.val i) :=
  fun i =>
    if h : i.val = 0 then by
      have ht : TurnSecret t.val i = KL.Eval.Network scheme := by simp [TurnSecret, h]
      exact ht ▸ extractW
    else by
      have ht : TurnSecret t.val i = List KV := by simp [TurnSecret, h]
      exact ht ▸ extractKV ⟨i.val - 1, by omega⟩

/-- Complete specification and soundness assumptions for a `T`-turn KV-Prove session.
Every hypothesis here is explicitly stated:
- Shared `modelPart` and `kvPart 0 .. kvPart (T-1)` with regular one-time proofs & sampling;
- Shared `GoodString` event on `randomString` (error ≤ `stringError`);
- Each turn `t`'s batch IOP is round-by-round sound and regular for `TurnStepClaim`
  (single-turn `evalTurn` + `TurnExportEq`, WITHOUT assuming past KV honesty or history access!);
- Pairwise distinct labels across `modelPart`, all `kvPart j`, and all `T` turn batch proofs. -/
structure KVSession (T : ℕ) where
  Name : Type
  [names : DecidableEq Name]
  greatest : ℕ
  turnLen : Fin T → ℕ
  spec : Fin T → TurnOutputSpec
  randomString : List Bytes
  pieces : ∀ piece ∈ randomString, piece.length ≤ 62
  modelPart : Committed Name (KL.Eval.Network scheme)
  kvPart : Fin T → Committed Name (List KV)
  extractW : Oracle → Option (KL.Eval.Network scheme)
  extractKV : Fin T → Oracle → Option (List KV)
  batch : (t : Fin T) → TurnBatch Name T t
  -- Shared ROM error parameters
  maxRound : ℝ≥0∞
  stringError : ℝ≥0∞
  GoodString : List Bytes → Prop
  stringChance : chance randomString (¬ GoodString ·) ≤ stringError
  -- Model commitment soundness & regularity (shared across all T turns)
  FixesW : List Bytes → Bytes × Bytes → Oracle → KL.Eval.Network scheme → Prop
  SeparatesW : Oracle → Bytes → Prop
  modelSampleError : ℝ≥0∞
  modelErrors : Bytes → List ℝ≥0∞
  modelSample : modelPart.Samples SeparatesW modelSampleError
  modelReg : modelPart.Regular maxRound modelErrors
  modelSampleLe : modelSampleError ≤ maxRound
  modelTies : ∀ string, GoodString string → ∀ anchor point,
    modelPart.anchor.2.Holds anchor → point.length = 32 → SeparatesW anchor point →
    modelPart.TiesAt string modelErrors
      (fun anchor data copy => ∃ N ∈ extractW anchor, FixesW string data copy N) anchor point
  -- Per-turn KV commitment soundness & regularity (shared between export at turn j and reads at t > j)
  FixesKV : Fin T → List Bytes → Bytes × Bytes → Oracle → List KV → Prop
  SeparatesKV : Fin T → Oracle → Bytes → Prop
  kvSampleError : Fin T → ℝ≥0∞
  kvErrors : Fin T → Bytes → List ℝ≥0∞
  kvSample : ∀ j : Fin T, (kvPart j).Samples (SeparatesKV j) (kvSampleError j)
  kvReg : ∀ j : Fin T, (kvPart j).Regular maxRound (kvErrors j)
  kvSampleLe : ∀ j : Fin T, kvSampleError j ≤ maxRound
  kvTies : ∀ j : Fin T, ∀ string, GoodString string → ∀ anchor point,
    (kvPart j).anchor.2.Holds anchor → point.length = 32 → SeparatesKV j anchor point →
    (kvPart j).TiesAt string (kvErrors j)
      (fun anchor data copy => ∃ K ∈ extractKV j anchor, FixesKV j string data copy K) anchor point
  -- Per-turn batch IOP soundness & regularity
  batchErrors : Fin T → Bytes → List ℝ≥0∞
  turnTotal : Fin T → ℝ≥0∞
  turnTotalBound : ∀ (t : Fin T) (os : Fin (t.val + 2) → Bytes) (ob : Bytes),
    (modelSampleError + (modelErrors (os 0)).sum) +
    (∑ j : Fin (t.val + 1), (kvSampleError ⟨j.val, by omega⟩ + (kvErrors ⟨j.val, by omega⟩ (os j.succ)).sum)) +
    (batchErrors t ob).sum ≤ turnTotal t
  batchReg : ∀ (t : Fin T) string options datas,
    ((batch t).rounds string options datas).Regular maxRound (batchErrors t options) 0 0
  batchMasks : ∀ t : Fin T, ∃ short long, ∀ options, ∃ length ∈ [short, long],
    ∀ string datas oracles,
      ((batch t).rounds string options datas).Enforces ((batch t).maskLength · = length) oracles []
  batchWords : ∀ t : Fin T, ∃ Fits, (batch t).prompts.Parses Fits ∧
    ∀ textOnly outcome slot masks replyMask prompt output,
      (batch t).holds textOnly outcome slot masks replyMask prompt output →
        Fits prompt ∧
        ∀ word ∈ ((batch t).prompts.text prompt).length :: output.length ::
            (batch t).prompts.text prompt ++ output, word < 2 ^ 32
  batchSound : ∀ (t : Fin T) string, GoodString string → ∀ options
    (datas : Fin (t.val + 2) → Bytes × Bytes) (copies : Fin (t.val + 2) → Oracle) (slots : ℕ → Sealed),
    modelPart.copy.2.Holds (copies 0) →
    (∀ j : Fin (t.val + 1), (kvPart ⟨j.val, by omega⟩).copy.2.Holds (copies j.succ)) →
    ((batch t).rounds string options datas).Enforces
      (fun outcome => ∀ secrets : (∀ i : Fin (t.val + 2), TurnSecret t.val i),
        FixesW string (datas 0) (copies 0) (turnModel secrets) →
        (∀ j : Fin (t.val + 1),
          FixesKV ⟨j.val, by omega⟩ string (datas j.succ) (copies j.succ) (secrets j.succ)) →
        ∀ slot < (batch t).slots,
          (sessionTurnProtocol randomString modelPart kvPart t (batch t)).replyGoal
            (TurnStepClaim turnLen greatest spec t) secrets outcome slot (slots slot))
      (List.ofFn fun i : Fin (t.val + 2) =>
        (((sessionTurnProtocol randomString modelPart kvPart t (batch t)).stack i).copy.1, copies i))
      (batchErrors t options)
  -- Label hygiene across the entire T-turn session
  batchLabelShort : ∀ t : Fin T, ShortLabel (batch t).label
  allSessionLabelsNodup :
    (modelPart.label :: modelPart.sampleLabel ::
      ((List.finRange T).flatMap fun j => [(kvPart j).label, (kvPart j).sampleLabel]) ++
      (List.finRange T).map fun t => (batch t).label).Nodup

attribute [instance] KVSession.names

namespace KVSession
variable {T : ℕ} (S : KVSession T)

/-- Turn `t`'s `MultiStackProtocol`. -/
def turnProto (t : Fin T) : MultiStackProtocol (t.val + 2) (TurnSecret t.val) :=
  sessionTurnProtocol S.randomString S.modelPart S.kvPart t (S.batch t)

/-- Turn `t`'s extractors. -/
def turnExt (t : Fin T) : ∀ i : Fin (t.val + 2), Oracle → Option (TurnSecret t.val i) :=
  sessionTurnExtract S.extractW S.extractKV t

/-- Turn `t`'s error triple. -/
def turnErr (t : Fin T) : Errors := ⟨S.maxRound, S.turnTotal t, S.stringError⟩

/-- **A `T`-turn session transcript** produced by the prover (adaptive over turns!). -/
structure SessionProof (T : ℕ) where
  kvCommitments : Fin T → Commitment
  prompts : Fin T → List Token
  outputs : Fin T → List Token
  files : (t : Fin T) → MultiStackFiles (t.val + 2)

/-- **The multi-turn session verifier**: checks ALL `T` turns `0 .. T - 1` sequentially,
enforcing that turn `t` checks the shared model commitment `C_W`, all prior KV commitments
`C_KV 0 .. C_KV (t-1)`, and turn `t`'s exported KV commitment `C_KV t`. -/
def verifySession (C_W : Commitment) (π : SessionProof T) : DeterministicOracleAlgorithm Bool :=
  verifyFin fun t : Fin T =>
    (S.turnProto t).verify (turnCommits C_W π.kvCommitments t) (π.prompts t) (π.outputs t) (π.files t)

/-! ### Helper lemmas for dependent `Fin (t + 2)` stack indexing -/

theorem turnProto_stack_zero (t : Fin T) :
    (S.turnProto t).stack 0 = S.modelPart := rfl

theorem turnProto_stack_succ (t : Fin T) (j : Fin (t.val + 1)) :
    (S.turnProto t).stack j.succ = S.kvPart ⟨j.val, by omega⟩ := rfl

theorem turnExt_zero (t : Fin T) : S.turnExt t 0 = S.extractW := rfl

theorem turnExt_succ (t : Fin T) (j : Fin (t.val + 1)) :
    S.turnExt t j.succ = S.extractKV ⟨j.val, by omega⟩ := rfl

theorem turnCommits_zero (C_W : Commitment) (C_KV : Fin T → Commitment) (t : Fin T) :
    turnCommits C_W C_KV t 0 = C_W := rfl

theorem turnCommits_succ (C_W : Commitment) (C_KV : Fin T → Commitment) (t : Fin T) (j : Fin (t.val + 1)) :
    turnCommits C_W C_KV t j.succ = C_KV ⟨j.val, by omega⟩ := rfl

/-! ### Constructing `MultiStackProtocol.RoundByRound` & `Regular` for each turn `t` -/

theorem rounds_enforces_mono {Name α : Type} [DecidableEq Name] {claim claim' : α → Prop}
    (imp : ∀ a, claim a → claim' a) (r : Rounds Name α) :
    ∀ {o errors}, r.Enforces claim o errors → r.Enforces claim' o errors := by
  induction r with
  | accept => exact imp _
  | reject => exact id
  | message _ _ ih | query _ _ _ _ ih => exact fun h m l => ih m (h m l)
  | oracle _ _ _ ih => exact fun h m l => ih (h m l)
  | coins _ _ ih | draw _ _ ih =>
    exact fun h => (chance_le_of_imp fun c _ no yes => no (ih c yes)).trans h
  | work _ _ ih => exact ih

def turnRBR (t : Fin T) :
    (S.turnProto t).RoundByRound (S.turnExt t)
      ((S.turnProto t).replyGoal (TurnStepClaim S.turnLen S.greatest S.spec t)) (S.turnErr t) where
  Good := S.GoodString
  Fixes := fun i =>
    if h : i.val = 0 then by
      have ht : TurnSecret t.val i = KL.Eval.Network scheme := by simp [TurnSecret, h]
      exact ht ▸ S.FixesW
    else by
      have ht : TurnSecret t.val i = List KV := by simp [TurnSecret, h]
      exact ht ▸ S.FixesKV ⟨i.val - 1, by omega⟩
  Separates := fun i =>
    if i.val = 0 then S.SeparatesW else S.SeparatesKV ⟨i.val - 1, by omega⟩
  sampleError := fun i =>
    if i.val = 0 then S.modelSampleError else S.kvSampleError ⟨i.val - 1, by omega⟩
  sample := fun i => Fin.cases S.modelSample (fun j => S.kvSample ⟨j.val, by omega⟩) i
  stackErrors := fun i =>
    if i.val = 0 then S.modelErrors else S.kvErrors ⟨i.val - 1, by omega⟩
  batchErrors := S.batchErrors t
  string := S.stringChance
  total := fun os ob => by
    rw [Fin.sum_univ_succ]
    exact S.turnTotalBound t os ob
  ties := fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · intro string hg anchor point ha hp hsep
      exact S.modelTies string hg anchor point ha hp hsep
    · intro string hg anchor point ha hp hsep
      exact S.kvTies ⟨j.val, by omega⟩ string hg anchor point ha hp hsep
  batch := fun string hg options datas copies slots hcopies => by
    have hbase := S.batchSound t string hg options datas copies slots (hcopies 0) (fun j => hcopies j.succ)
    exact rounds_enforces_mono
      (fun outcome hout secrets hfix slot hslot => hout secrets (hfix 0) (fun j => hfix j.succ) slot hslot)
      _ hbase

/-! ### Label distinctness across the entire `T`-turn session -/

/-- Helper: extract pairwise distinctness from `S.allSessionLabelsNodup`. -/
def sessionKVLabels : List String :=
  (List.finRange T).flatMap fun j => [(S.kvPart j).label, (S.kvPart j).sampleLabel]

def sessionBatchLabels : List String :=
  (List.finRange T).map fun t => (S.batch t).label

theorem model_ne_modelSample : S.modelPart.label ≠ S.modelPart.sampleLabel := by
  have h := (List.nodup_cons.1 S.allSessionLabelsNodup).1
  intro he; apply h; simp [he]

theorem model_not_mem_kv : S.modelPart.label ∉ S.sessionKVLabels := by
  have h := (List.nodup_cons.1 S.allSessionLabelsNodup).1
  intro hm; apply h; exact List.mem_cons_of_mem _ (List.mem_append_left _ hm)

theorem model_not_mem_batch : S.modelPart.label ∉ S.sessionBatchLabels := by
  have h := (List.nodup_cons.1 S.allSessionLabelsNodup).1
  intro hm; apply h; exact List.mem_cons_of_mem _ (List.mem_append_right _ hm)

theorem modelSample_not_mem_kv : S.modelPart.sampleLabel ∉ S.sessionKVLabels := by
  have h := (List.nodup_cons.1 (List.nodup_cons.1 S.allSessionLabelsNodup).2).1
  intro hm; apply h; exact List.mem_append_left _ hm

theorem modelSample_not_mem_batch : S.modelPart.sampleLabel ∉ S.sessionBatchLabels := by
  have h := (List.nodup_cons.1 (List.nodup_cons.1 S.allSessionLabelsNodup).2).1
  intro hm; apply h; exact List.mem_append_right _ hm

theorem kv_nodup : S.sessionKVLabels.Nodup :=
  (List.nodup_append.1 (List.nodup_cons.1 (List.nodup_cons.1 S.allSessionLabelsNodup).2).2).1

theorem batch_nodup : S.sessionBatchLabels.Nodup :=
  (List.nodup_append.1 (List.nodup_cons.1 (List.nodup_cons.1 S.allSessionLabelsNodup).2).2).2.1

theorem kv_disjoint_batch : List.Disjoint S.sessionKVLabels S.sessionBatchLabels :=
  List.disjoint_iff_ne.2
    (List.nodup_append.1 (List.nodup_cons.1 (List.nodup_cons.1 S.allSessionLabelsNodup).2).2).2.2

theorem kv_disjoint_of_ne {i j : Fin T} (hij : i ≠ j) :
    List.Disjoint [(S.kvPart i).label, (S.kvPart i).sampleLabel]
      [(S.kvPart j).label, (S.kvPart j).sampleLabel] := by
  have hpair := (List.nodup_flatMap.1 S.kv_nodup).2
  have hpw := List.pairwise_iff_getElem.1 hpair
  have hget : ∀ (k : Fin T) (hk : k.val < (List.finRange T).length), (List.finRange T)[k.val]'hk = k :=
    fun k _ => by simp [Fin.ext_iff]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · have h := hpw i.val j.val (by simp) (by simp) hlt
    simp only [Function.onFun, hget] at h; exact h
  · have h := hpw j.val i.val (by simp) (by simp) hgt
    simp only [Function.onFun, hget] at h; exact h.symm

theorem kv_label_ne_sample (i j : Fin T) : (S.kvPart i).label ≠ (S.kvPart j).sampleLabel := by
  by_cases hij : i = j
  · subst hij
    have h1 := (List.nodup_flatMap.1 S.kv_nodup).1 i (List.mem_finRange i)
    exact (List.nodup_cons.1 h1).1 ∘ fun e => by simp [e]
  · intro he
    exact S.kv_disjoint_of_ne hij (a := (S.kvPart i).label) (by simp) (by simp [he])

theorem kv_label_inj {i j : Fin T} (h : (S.kvPart i).label = (S.kvPart j).label) : i = j := by
  by_contra hij
  exact S.kv_disjoint_of_ne hij (a := (S.kvPart i).label) (by simp) (by simp [h])

theorem kv_sample_inj {i j : Fin T} (h : (S.kvPart i).sampleLabel = (S.kvPart j).sampleLabel) : i = j := by
  by_contra hij
  exact S.kv_disjoint_of_ne hij (a := (S.kvPart i).sampleLabel) (by simp) (by simp [h])

theorem batch_label_inj {t₁ t₂ : Fin T} (h : (S.batch t₁).label = (S.batch t₂).label) : t₁ = t₂ :=
  (List.nodup_map_iff_inj_on (List.nodup_finRange T)).1 S.batch_nodup
    t₁ (List.mem_finRange t₁) t₂ (List.mem_finRange t₂) h

theorem turnRegular (t : Fin T) : (S.turnRBR t).Regular where
  stackReg := fun i => Fin.cases S.modelReg (fun j => S.kvReg ⟨j.val, by omega⟩) i
  sample := fun i => Fin.cases S.modelSampleLe (fun j => S.kvSampleLe ⟨j.val, by omega⟩) i
  batch := S.batchReg t
  masks := S.batchMasks t
  words := S.batchWords t
  label := S.batchLabelShort t
  pieces := S.pieces
  labels := by
    unfold MultiStackProtocol.allLabels
    rw [List.nodup_cons]
    have hflat : ((List.finRange (t.val + 2)).flatMap fun i =>
        [((S.turnProto t).stack i).label, ((S.turnProto t).stack i).sampleLabel]) =
        S.modelPart.label :: S.modelPart.sampleLabel ::
        ((List.finRange (t.val + 1)).flatMap fun j =>
          [(S.kvPart ⟨j.val, by omega⟩).label, (S.kvPart ⟨j.val, by omega⟩).sampleLabel]) := by
      rw [List.finRange_succ, List.flatMap_cons]
      simp only [turnProto_stack_zero, List.flatMap_map, Function.comp_def, turnProto_stack_succ,
        List.cons_append, List.nil_append]
    rw [hflat]
    have hsubKV : ∀ x ∈ ((List.finRange (t.val + 1)).flatMap fun j =>
        [(S.kvPart ⟨j.val, by omega⟩).label, (S.kvPart ⟨j.val, by omega⟩).sampleLabel]),
        x ∈ S.sessionKVLabels := by
      intro x hx
      obtain ⟨j, _, hx⟩ := List.mem_flatMap.1 hx
      exact List.mem_flatMap.2 ⟨⟨j.val, by omega⟩, List.mem_finRange _, hx⟩
    constructor
    · intro hm
      rcases List.mem_cons.1 hm with h0 | hm
      · exact S.model_not_mem_batch (h0 ▸ List.mem_map.2 ⟨t, List.mem_finRange t, rfl⟩)
      · rcases List.mem_cons.1 hm with h1 | hm
        · exact S.modelSample_not_mem_batch (h1 ▸ List.mem_map.2 ⟨t, List.mem_finRange t, rfl⟩)
        · exact S.kv_disjoint_batch (hsubKV _ hm) (List.mem_map.2 ⟨t, List.mem_finRange t, rfl⟩)
    · rw [List.nodup_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, fun hm => S.modelSample_not_mem_kv (hsubKV _ hm), ?_⟩
      · rcases List.mem_cons.1 hm with h0 | hm
        · exact S.model_ne_modelSample h0
        · exact S.model_not_mem_kv (hsubKV _ hm)
      · rw [List.nodup_flatMap]
        refine ⟨fun j _ => (List.nodup_flatMap.1 S.kv_nodup).1 ⟨j.val, by omega⟩ (List.mem_finRange _), ?_⟩
        rw [List.pairwise_iff_getElem]
        intro a b ha hb hlt
        have hga : (List.finRange (t.val + 1))[a]'ha = ⟨a, by simpa using ha⟩ := by simp [Fin.ext_iff]
        have hgb : (List.finRange (t.val + 1))[b]'hb = ⟨b, by simpa using hb⟩ := by simp [Fin.ext_iff]
        simp only [Function.onFun, hga, hgb]
        exact S.kv_disjoint_of_ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega)

/-! ### Unified Session `Family` covering ALL `T` turns, `modelPart`, and all `kvPart j` simultaneously -/

theorem shortModel : ShortLabel S.modelPart.label := S.modelReg.2.2.2 _ (by simp)
theorem shortModelSample : ShortLabel S.modelPart.sampleLabel := S.modelReg.2.2.2 _ (by simp)
theorem shortKV (j : Fin T) : ShortLabel (S.kvPart j).label := (S.kvReg j).2.2.2 _ (by simp)
theorem shortKVSample (j : Fin T) : ShortLabel (S.kvPart j).sampleLabel := (S.kvReg j).2.2.2 _ (by simp)

/-- Unified extra digest places `sessionPlaces` for all `T` turns simultaneously.
Length is bounded by `2 * T + 3` for every `x : Bytes`! -/
def sessionPlaces (x : Bytes) : List Dig :=
  if use x = 7 then
    digAt x S.modelPart.rootAt :: List.ofFn fun j : Fin T => digAt x (S.kvPart j).rootAt
  else if use x = 9 then [digAt x 4]
  else if use x = 6 then
    (List.finRange T).flatMap fun t =>
      [replyAt (S.batch t).prompts (S.turnRegular t).words.choose (S.turnRegular t).masks.choose x,
       replyAt (S.batch t).prompts (S.turnRegular t).words.choose (S.turnRegular t).masks.choose_spec.choose x]
  else if use x = 0 then
    (List.range (T + 2)).map fun i => digAt x (32 * i)
  else match (List.finRange T).find? fun t => decide (Starts (S.batch t).label x) with
    | some t =>
      digAt x ((S.turnProto t).batchAt + 96 * (t.val + 2) + 2) ::
        (List.finRange (t.val + 2)).flatMap fun i =>
          [digAt x ((S.turnProto t).batchAt + 96 * i.val + 32),
           digAt x ((S.turnProto t).batchAt + 96 * i.val + 64)]
    | none =>
      if Starts S.modelPart.label x then
        [digAt x (S.modelPart.at + 2), digAt x (S.modelPart.at + 34)]
      else if Starts S.modelPart.sampleLabel x then
        [digAt x S.modelPart.pointAt]
      else match (List.finRange T).find? fun j => decide (Starts (S.kvPart j).label x) with
        | some j => [digAt x ((S.kvPart j).at + 2), digAt x ((S.kvPart j).at + 34)]
        | none => match (List.finRange T).find? fun j => decide (Starts (S.kvPart j).sampleLabel x) with
          | some j => [digAt x (S.kvPart j).pointAt]
          | none => []

theorem sessionPlaces_few (x : Bytes) : (S.sessionPlaces x).length ≤ 2 * T + 3 := by
  unfold sessionPlaces
  by_cases h7 : use x = 7
  · rw [if_pos h7]; simp; omega
  rw [if_neg h7]
  by_cases h9 : use x = 9
  · rw [if_pos h9]; simp
  rw [if_neg h9]
  by_cases h6 : use x = 6
  · rw [if_pos h6]
    simp only [List.length_flatMap, List.length_cons, List.length_nil, Nat.reduceAdd]
    have : ((List.finRange T).map (fun _ : Fin T => 2)).sum = 2 * T := by
      rw [List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]; omega
    rw [this]; omega
  rw [if_neg h6]
  by_cases h0 : use x = 0
  · rw [if_pos h0]; simp; omega
  rw [if_neg h0]
  split
  · next t _ =>
    simp only [List.length_cons, List.length_flatMap, List.length_cons, List.length_nil, Nat.reduceAdd]
    have : ((List.finRange (t.val + 2)).map (fun _ : Fin (t.val + 2) => 2)).sum = 2 * (t.val + 2) := by
      rw [List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]; omega
    rw [this]; omega
  · by_cases hm : Starts S.modelPart.label x
    · rw [if_pos hm]; simp
    rw [if_neg hm]
    by_cases hms : Starts S.modelPart.sampleLabel x
    · rw [if_pos hms]; simp
    rw [if_neg hms]
    split
    · simp
    · split <;> simp

theorem sessionPlaces_zero (x : Bytes) (u : use x = 0) (i : ℕ) (hi : i < 1) :
    digAt x (32 * i) ∈ S.sessionPlaces x := by
  unfold sessionPlaces
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos u]
  exact List.mem_map.2 ⟨i, List.mem_range.2 (by omega), rfl⟩

theorem sessionPlaces_seven_model (y : Bytes) (u : use y = 7) :
    digAt y S.modelPart.rootAt ∈ S.sessionPlaces y := by
  simp [sessionPlaces, u]

/-! ### Dispatch lemmas for `sessionPlaces` and `sessionSpot` -/

theorem findBatch_first (t : Fin T) (st : Bytes) :
    ((List.finRange T).find? fun t' => decide (Starts (S.batch t').label (firstInput (S.batch t).label st))) = some t := by
  have hfind : ∃ t', ((List.finRange T).find? fun t' =>
      decide (Starts (S.batch t').label (firstInput (S.batch t).label st))) = some t' := by
    rw [← Option.isSome_iff_exists, List.find?_isSome]
    exact ⟨t, List.mem_finRange t, decide_eq_true (starts_first _ _)⟩
  obtain ⟨t', ht'⟩ := hfind
  have hst' := List.find?_some ht'
  have heq : t' = t := S.batch_label_inj (eq_of_starts (S.batchLabelShort t') (S.batchLabelShort t) (of_decide_eq_true hst'))
  rwa [heq] at ht'

theorem findBatch_none_of_not_batch {lbl : String} (hs : ShortLabel lbl)
    (hnot : lbl ∉ S.sessionBatchLabels) (st : Bytes) :
    ((List.finRange T).find? fun t' => decide (Starts (S.batch t').label (firstInput lbl st))) = none := by
  rw [List.find?_eq_none]
  intro t' _ h
  have heq := eq_of_starts (S.batchLabelShort t') hs (of_decide_eq_true h)
  exact hnot (heq ▸ List.mem_map.2 ⟨t', List.mem_finRange t', rfl⟩)

theorem findKV_first (j : Fin T) (st : Bytes) :
    ((List.finRange T).find? fun j' => decide (Starts (S.kvPart j').label (firstInput (S.kvPart j).label st))) = some j := by
  have hfind : ∃ j', ((List.finRange T).find? fun j' =>
      decide (Starts (S.kvPart j').label (firstInput (S.kvPart j).label st))) = some j' := by
    rw [← Option.isSome_iff_exists, List.find?_isSome]
    exact ⟨j, List.mem_finRange j, decide_eq_true (starts_first _ _)⟩
  obtain ⟨j', hj'⟩ := hfind
  have hst' := List.find?_some hj'
  have heq : j' = j := S.kv_label_inj (eq_of_starts (S.shortKV j') (S.shortKV j) (of_decide_eq_true hst'))
  rwa [heq] at hj'

theorem findKV_sample_none (j : Fin T) (st : Bytes) :
    ((List.finRange T).find? fun j' => decide (Starts (S.kvPart j').label (firstInput (S.kvPart j).sampleLabel st))) = none := by
  rw [List.find?_eq_none]
  intro j' _ h
  exact S.kv_label_ne_sample j' j (eq_of_starts (S.shortKV j') (S.shortKVSample j) (of_decide_eq_true h))

theorem findKVSample_first (j : Fin T) (st : Bytes) :
    ((List.finRange T).find? fun j' => decide (Starts (S.kvPart j').sampleLabel (firstInput (S.kvPart j).sampleLabel st))) = some j := by
  have hfind : ∃ j', ((List.finRange T).find? fun j' =>
      decide (Starts (S.kvPart j').sampleLabel (firstInput (S.kvPart j).sampleLabel st))) = some j' := by
    rw [← Option.isSome_iff_exists, List.find?_isSome]
    exact ⟨j, List.mem_finRange j, decide_eq_true (starts_first _ _)⟩
  obtain ⟨j', hj'⟩ := hfind
  have hst' := List.find?_some hj'
  have heq : j' = j := S.kv_sample_inj (eq_of_starts (S.shortKVSample j') (S.shortKVSample j) (of_decide_eq_true hst'))
  rwa [heq] at hj'

theorem starts_inj_on {x : Bytes} {a b : String} (ha : ShortLabel a) (hb : ShortLabel b)
    (sa : Starts a x) (sb : Starts b x) : a = b := by
  have hlen_a : (labelBytes a).length < 256 ^ 4 := by
    rw [labelBytes, List.length_map, String.length_toList]; exact ha.1
  have hlen_b : (labelBytes b).length < 256 ^ 4 := by
    rw [labelBytes, List.length_map, String.length_toList]; exact hb.1
  unfold Starts at sa sb
  have h4a := congrArg (List.take 4) sa
  have h4b := congrArg (List.take 4) sb
  rw [List.take_take, Nat.min_eq_left (by omega), List.take_left' (length_littleEndian _ _)] at h4a
  rw [List.take_take, Nat.min_eq_left (by omega), List.take_left' (length_littleEndian _ _)] at h4b
  have hel := le_inj hlen_a hlen_b (h4a.symm.trans h4b)
  have hsame : labelBytes a = labelBytes b :=
    List.append_cancel_left (sa.symm.trans (by rw [hel]; exact sb))
  apply String.toList_inj.1
  refine List.ext_getElem (by simpa [labelBytes] using hel) fun k hk1 hk2 => ?_
  have hget := congrArg (fun l : Bytes => (l[k]?).map UInt8.toNat) hsame
  simp only [labelBytes, List.getElem?_map, List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2,
    Option.map_some, Option.some.injEq, Nat.toUInt8_eq, UInt8.toNat_ofNat'] at hget
  rw [Nat.mod_eq_of_lt (ha.2 _ (List.getElem_mem _)), Nat.mod_eq_of_lt (hb.2 _ (List.getElem_mem _))] at hget
  exact Char.toNat_inj.1 hget

/-- Every turn `t`'s `places` is a subset of `S.sessionPlaces`!
This gives `Good (S.turnRegular t).places H` directly from `Good S.sessionPlaces H` via `good_mono_X`! -/
theorem turnPlaces_sub_sessionPlaces (t : Fin T) (x : Bytes) :
    (S.turnRegular t).places x ⊆ S.sessionPlaces x := by
  intro d hd
  unfold MultiStackProtocol.RoundByRound.Regular.places at hd
  unfold sessionPlaces
  split_ifs at hd with h7 h9 h6 h0 hbatch
  · rw [if_pos h7]
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hd
    refine Fin.cases ?_ (fun j => ?_) i
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨⟨j.val, by omega⟩, rfl⟩)
  · rw [if_neg h7, if_pos h9]; exact hd
  · rw [if_neg h7, if_neg h9, if_pos h6]
    exact List.mem_flatMap.2 ⟨t, List.mem_finRange t, hd⟩
  · rw [if_neg h7, if_neg h9, if_neg h6, if_pos h0]
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hd
    exact List.mem_map.2 ⟨i, List.mem_range.2 (by rw [List.mem_range] at hi; omega), rfl⟩
  · rw [if_neg h7, if_neg h9, if_neg h6, if_neg h0]
    have hfind : ∃ t', ((List.finRange T).find? fun t' => decide (Starts (S.batch t').label x)) = some t' := by
      rw [← Option.isSome_iff_exists, List.find?_isSome]
      exact ⟨t, List.mem_finRange t, decide_eq_true hbatch⟩
    obtain ⟨t', ht'⟩ := hfind
    have hst'0 := List.find?_some ht'
    have hst' : Starts (S.batch t').label x := of_decide_eq_true hst'0
    have heq : t' = t := S.batch_label_inj (starts_inj_on (S.batchLabelShort t') (S.batchLabelShort t) hst' hbatch)
    subst heq
    rw [ht']
    exact hd
  · rw [if_neg h7, if_neg h9, if_neg h6, if_neg h0]
    cases hst : (List.finRange (t.val + 2)).find? fun i => decide (Starts ((S.turnProto t).stack i).label x) with
    | some i =>
      rw [hst] at hd
      have hSi0 := List.find?_some hst
      have hSi : Starts ((S.turnProto t).stack i).label x := of_decide_eq_true hSi0
      have hnb : ((List.finRange T).find? fun t' => decide (Starts (S.batch t').label x)) = none := by
        rw [List.find?_eq_none]; intro t' _ h
        have heq := starts_inj_on (S.batchLabelShort t') ((S.turnRegular t).shortStack i) (of_decide_eq_true h) hSi
        refine Fin.cases (fun heq => ?_) (fun j heq => ?_) i heq
        · change (S.batch t').label = S.modelPart.label at heq
          apply S.model_not_mem_batch
          rw [← heq]; exact List.mem_map.2 ⟨t', List.mem_finRange t', rfl⟩
        · change (S.batch t').label = (S.kvPart ⟨j.val, by omega⟩).label at heq
          exact S.kv_disjoint_batch (a := (S.kvPart ⟨j.val, by omega⟩).label)
            (List.mem_flatMap.2 ⟨⟨j.val, by omega⟩, List.mem_finRange _, by simp⟩)
            (by rw [← heq]; exact List.mem_map.2 ⟨t', List.mem_finRange t', rfl⟩)
      rw [hnb]
      refine Fin.cases (fun hSi hd => ?_) (fun j hSi hd => ?_) i hSi hd
      · change Starts S.modelPart.label x at hSi
        rw [if_pos hSi]; exact hd
      · change Starts (S.kvPart ⟨j.val, by omega⟩).label x at hSi
        have hnm : ¬ Starts S.modelPart.label x := fun hm => by
          have heq := starts_inj_on S.shortModel (S.shortKV ⟨j.val, by omega⟩) hm hSi
          apply S.model_not_mem_kv
          rw [heq]; exact List.mem_flatMap.2 ⟨⟨j.val, by omega⟩, List.mem_finRange _, by simp⟩
        have hnms : ¬ Starts S.modelPart.sampleLabel x := fun hm => by
          have heq := starts_inj_on S.shortModelSample (S.shortKV ⟨j.val, by omega⟩) hm hSi
          apply S.modelSample_not_mem_kv
          rw [heq]; exact List.mem_flatMap.2 ⟨⟨j.val, by omega⟩, List.mem_finRange _, by simp⟩
        rw [if_neg hnm, if_neg hnms]
        have hf : ((List.finRange T).find? fun j' => decide (Starts (S.kvPart j').label x)) = some ⟨j.val, by omega⟩ := by
          have hex : ∃ j', ((List.finRange T).find? fun j' => decide (Starts (S.kvPart j').label x)) = some j' := by
            rw [← Option.isSome_iff_exists, List.find?_isSome]
            exact ⟨⟨j.val, by omega⟩, List.mem_finRange _, decide_eq_true hSi⟩
          obtain ⟨j', hj'⟩ := hex
          have hj'0 := List.find?_some hj'
          have heq := S.kv_label_inj (starts_inj_on (S.shortKV j') (S.shortKV ⟨j.val, by omega⟩)
            (of_decide_eq_true hj'0) hSi)
          rwa [heq] at hj'
        rw [hf]; exact hd
    | none =>
      rw [hst] at hd
      cases hsp : (List.finRange (t.val + 2)).find? fun i => decide (Starts ((S.turnProto t).stack i).sampleLabel x) with
      | none => rw [hsp] at hd; cases hd
      | some i =>
        rw [hsp] at hd
        have hSi0 := List.find?_some hsp
        have hSi : Starts ((S.turnProto t).stack i).sampleLabel x := of_decide_eq_true hSi0
        have hnb : ((List.finRange T).find? fun t' => decide (Starts (S.batch t').label x)) = none := by
          rw [List.find?_eq_none]; intro t' _ h
          have heq := starts_inj_on (S.batchLabelShort t') ((S.turnRegular t).shortSample i) (of_decide_eq_true h) hSi
          refine Fin.cases (fun heq => ?_) (fun j heq => ?_) i heq
          · change (S.batch t').label = S.modelPart.sampleLabel at heq
            apply S.modelSample_not_mem_batch
            rw [← heq]; exact List.mem_map.2 ⟨t', List.mem_finRange t', rfl⟩
          · change (S.batch t').label = (S.kvPart ⟨j.val, by omega⟩).sampleLabel at heq
            exact S.kv_disjoint_batch (a := (S.kvPart ⟨j.val, by omega⟩).sampleLabel)
              (List.mem_flatMap.2 ⟨⟨j.val, by omega⟩, List.mem_finRange _, by simp⟩)
              (by rw [← heq]; exact List.mem_map.2 ⟨t', List.mem_finRange t', rfl⟩)
        rw [hnb]
        refine Fin.cases (fun hSi hd => ?_) (fun j hSi hd => ?_) i hSi hd
        · change Starts S.modelPart.sampleLabel x at hSi
          have hnm : ¬ Starts S.modelPart.label x := fun hm =>
            S.model_ne_modelSample (starts_inj_on S.shortModel S.shortModelSample hm hSi)
          rw [if_neg hnm, if_pos hSi]; exact hd
        · change Starts (S.kvPart ⟨j.val, by omega⟩).sampleLabel x at hSi
          have hnm : ¬ Starts S.modelPart.label x := fun hm => by
            have heq := starts_inj_on S.shortModel (S.shortKVSample ⟨j.val, by omega⟩) hm hSi
            apply S.model_not_mem_kv
            rw [heq]; exact List.mem_flatMap.2 ⟨⟨j.val, by omega⟩, List.mem_finRange _, by simp⟩
          have hnms : ¬ Starts S.modelPart.sampleLabel x := fun hm => by
            have heq := starts_inj_on S.shortModelSample (S.shortKVSample ⟨j.val, by omega⟩) hm hSi
            apply S.modelSample_not_mem_kv
            rw [heq]; exact List.mem_flatMap.2 ⟨⟨j.val, by omega⟩, List.mem_finRange _, by simp⟩
          have hnkv : ((List.finRange T).find? fun j' => decide (Starts (S.kvPart j').label x)) = none := by
            rw [List.find?_eq_none]; intro j' _ h
            exact S.kv_label_ne_sample j' ⟨j.val, by omega⟩
              (starts_inj_on (S.shortKV j') (S.shortKVSample ⟨j.val, by omega⟩) (of_decide_eq_true h) hSi)
          have hf : ((List.finRange T).find? fun j' => decide (Starts (S.kvPart j').sampleLabel x)) = some ⟨j.val, by omega⟩ := by
            have hex : ∃ j', ((List.finRange T).find? fun j' => decide (Starts (S.kvPart j').sampleLabel x)) = some j' := by
              rw [← Option.isSome_iff_exists, List.find?_isSome]
              exact ⟨⟨j.val, by omega⟩, List.mem_finRange _, decide_eq_true hSi⟩
            obtain ⟨j', hj'⟩ := hex
            have hj'0 := List.find?_some hj'
            have heq := S.kv_sample_inj (starts_inj_on (S.shortKVSample j') (S.shortKVSample ⟨j.val, by omega⟩)
              (of_decide_eq_true hj'0) hSi)
            rwa [heq] at hj'
          rw [if_neg hnm, if_neg hnms, hnkv, hf]; exact hd

/-- Unified spot dispatch across all `T` turns, `modelPart`, and all `kvPart j`. -/
def sessionSpot (string : List Bytes) (L : Log) (x : Bytes) : Spot S.Name :=
  match (List.finRange T).find? fun t => decide (Starts (S.batch t).label x) with
  | some t => (S.turnRegular t).batchSpot string L x
  | none =>
    if Starts S.modelPart.label x then
      S.modelPart.spot string S.modelErrors
        (fun anchor data copy => ∃ N ∈ S.extractW anchor, S.FixesW string data copy N) L x
    else if Starts S.modelPart.sampleLabel x then
      S.modelPart.sampleSpot string S.modelSampleError S.modelErrors
        (fun anchor data copy => ∃ N ∈ S.extractW anchor, S.FixesW string data copy N) L x
    else match (List.finRange T).find? fun j => decide (Starts (S.kvPart j).label x) with
      | some j =>
        (S.kvPart j).spot string (S.kvErrors j)
          (fun anchor data copy => ∃ K ∈ S.extractKV j anchor, S.FixesKV j string data copy K) L x
      | none => match (List.finRange T).find? fun j => decide (Starts (S.kvPart j).sampleLabel x) with
        | some j =>
          (S.kvPart j).sampleSpot string (S.kvSampleError j) (S.kvErrors j)
            (fun anchor data copy => ∃ K ∈ S.extractKV j anchor, S.FixesKV j string data copy K) L x
        | none => ⟨Unit, fun _ => True, .reject, [], []⟩

/-- The single unified `Family S.Name` governing all `T` turns simultaneously. -/
def sessionFamily : Family S.Name where
  X := S.sessionPlaces
  bound := S.maxRound
  start g τ := S.sessionSpot (stringAt g S.randomString) τ (site τ)
  string g g' e := by
    have : stringAt g S.randomString = stringAt g' S.randomString :=
      List.map_congr_left fun piece _ => by rw [e _ (use_tagged (by omega) _)]
    simp only [this]

/-! ### Exact `sessionFamily` dispatch lemmas for `batch_sound_in` -/

theorem sessionSpot_batch (t : Fin T) (string : List Bytes) (L : Log) (st : Bytes) :
    S.sessionSpot string L (firstInput (S.batch t).label st) =
      (S.turnRegular t).batchSpot string L (firstInput (S.batch t).label st) := by
  unfold sessionSpot
  rw [S.findBatch_first t st]

theorem sessionSpot_model (string : List Bytes) (L : Log) (st : Bytes) :
    S.sessionSpot string L (firstInput S.modelPart.label st) =
      S.modelPart.spot string S.modelErrors
        (fun anchor data copy => ∃ N ∈ S.extractW anchor, S.FixesW string data copy N) L
        (firstInput S.modelPart.label st) := by
  unfold sessionSpot
  rw [S.findBatch_none_of_not_batch S.shortModel S.model_not_mem_batch st, if_pos (starts_first _ _)]

theorem sessionSpot_modelSample (string : List Bytes) (L : Log) (st : Bytes) :
    S.sessionSpot string L (firstInput S.modelPart.sampleLabel st) =
      S.modelPart.sampleSpot string S.modelSampleError S.modelErrors
        (fun anchor data copy => ∃ N ∈ S.extractW anchor, S.FixesW string data copy N) L
        (firstInput S.modelPart.sampleLabel st) := by
  unfold sessionSpot
  have hnm : ¬ Starts S.modelPart.label (firstInput S.modelPart.sampleLabel st) := fun h =>
    S.model_ne_modelSample (eq_of_starts S.shortModel S.shortModelSample h)
  rw [S.findBatch_none_of_not_batch S.shortModelSample S.modelSample_not_mem_batch st,
    if_neg hnm, if_pos (starts_first _ _)]

theorem sessionSpot_kv (j : Fin T) (string : List Bytes) (L : Log) (st : Bytes) :
    S.sessionSpot string L (firstInput (S.kvPart j).label st) =
      (S.kvPart j).spot string (S.kvErrors j)
        (fun anchor data copy => ∃ K ∈ S.extractKV j anchor, S.FixesKV j string data copy K) L
        (firstInput (S.kvPart j).label st) := by
  unfold sessionSpot
  have hnb : (S.kvPart j).label ∉ S.sessionBatchLabels := fun hm =>
    S.kv_disjoint_batch (List.mem_flatMap.2 ⟨j, List.mem_finRange j, by simp⟩) hm
  have hnm : ¬ Starts S.modelPart.label (firstInput (S.kvPart j).label st) := fun h =>
    S.model_not_mem_kv (eq_of_starts S.shortModel (S.shortKV j) h ▸
      List.mem_flatMap.2 ⟨j, List.mem_finRange j, by simp⟩)
  have hnms : ¬ Starts S.modelPart.sampleLabel (firstInput (S.kvPart j).label st) := fun h =>
    S.modelSample_not_mem_kv (eq_of_starts S.shortModelSample (S.shortKV j) h ▸
      List.mem_flatMap.2 ⟨j, List.mem_finRange j, by simp⟩)
  rw [S.findBatch_none_of_not_batch (S.shortKV j) hnb st, if_neg hnm, if_neg hnms, S.findKV_first j st]

theorem sessionSpot_kvSample (j : Fin T) (string : List Bytes) (L : Log) (st : Bytes) :
    S.sessionSpot string L (firstInput (S.kvPart j).sampleLabel st) =
      (S.kvPart j).sampleSpot string (S.kvSampleError j) (S.kvErrors j)
        (fun anchor data copy => ∃ K ∈ S.extractKV j anchor, S.FixesKV j string data copy K) L
        (firstInput (S.kvPart j).sampleLabel st) := by
  unfold sessionSpot
  have hnb : (S.kvPart j).sampleLabel ∉ S.sessionBatchLabels := fun hm =>
    S.kv_disjoint_batch (List.mem_flatMap.2 ⟨j, List.mem_finRange j, by simp⟩) hm
  have hnm : ¬ Starts S.modelPart.label (firstInput (S.kvPart j).sampleLabel st) := fun h =>
    S.model_not_mem_kv (eq_of_starts S.shortModel (S.shortKVSample j) h ▸
      List.mem_flatMap.2 ⟨j, List.mem_finRange j, by simp⟩)
  have hnms : ¬ Starts S.modelPart.sampleLabel (firstInput (S.kvPart j).sampleLabel st) := fun h =>
    S.modelSample_not_mem_kv (eq_of_starts S.shortModelSample (S.shortKVSample j) h ▸
      List.mem_flatMap.2 ⟨j, List.mem_finRange j, by simp⟩)
  rw [S.findBatch_none_of_not_batch (S.shortKVSample j) hnb st, if_neg hnm, if_neg hnms,
    S.findKV_sample_none j st, S.findKVSample_first j st]

/-! ### Cross-turn uniqueness of `Committed.Under` from ROM collision resistance (`Good.pre`) -/

/-- **Cross-turn cryptographic commitment binding in a good log `H`:**
Because `Good X H` guarantees collision resistance (`Good.pre`), if the same commitment `c`
under the same `Committed` stack `part` opens to `found₁` in one turn and `found₂` in another
turn within the same log `H`, then `found₁ = found₂`! -/
theorem committed_under_unique {Name Secret : Type} {part : Committed Name Secret}
    {X : Bytes → List Dig} {H : Log} (good : Game.Good X H)
    {c : Commitment} {ext : Oracle → Option Secret} {found₁ found₂ : Option Secret}
    (u₁ : part.Under H c ext found₁) (u₂ : part.Under H c ext found₂) :
    found₁ = found₂ := by
  obtain ⟨y₁, m₁, -, e₁⟩ := u₁
  obtain ⟨y₂, m₂, -, e₂⟩ := u₂
  have hy : y₁ = y₂ := Option.some.inj ((good.pre m₁).symm.trans (good.pre m₂))
  subst hy
  exact e₁.symm.trans e₂

/-! ## 4. MAIN THEOREM: End-to-End Multi-Turn KV-Prove ROM Soundness (`C14`) -/

/-- **MAIN THEOREM (`KVSession.multiTurn_sound`, C14 in FlashProve 2's Real ROM).**

Consider ANY cheating committer (budget `cq`, outputting model commitment `C_W` and state, leaving
query log `log₀`) and ANY adaptive multi-turn prover (budget `pq`, outputting adaptive KV commitments
`C_KV : Fin T → Commitment` and proofs `(prompts t, outputs t, files t)` for all `T` turns).

Then in FlashProve 2's Random Oracle Model, the probability that:
1. ALL `T` turn verifiers accept (`verifySession C_W π = true`), AND
2. EITHER `modelPart.extractor extractW C_W log₀` fails to extract a model `N : Network scheme`,
   OR for SOME turn `t : Fin T`, letting `hist_t := histOf (fun j => prompts j ++ outputs j) t.val`:
   turn `t`'s accepted `(prompts t, outputs t)` fails `FullRunSatisfies (spec t) N greatest hist_t`
   (i.e. fails under FlashProve 2's plain full-conversation `N.run greatest`).

(The statement does NOT include a clause about the exported KV caches. Agreement of the
exported caches with `kvOf` is used inside the proof, via the separate lemma `multiTurn_kv_agree`,
but it is not part of this theorem's conclusion.)

is **at most**:
`stringError + multiCollisionError (2 * T + 3) (cq + pq + (∑ t, V t) + 1) + (cq + pq) * maxRound + ∑ t, turnTotal t`.

Note:
- `cq + pq` is charged ONCE across the entire `T`-turn session (not `T` times).
- `C_KV 0 .. C_KV (T-1)` are chosen ADAPTIVELY by `prover` (NOT committed before turn 0).
- Cross-turn consistency of `C_KV j` between export at turn `j` and reads at every turn `t > j`
  is **PROVED from ROM collision resistance (`committed_under_unique` / `Good.pre`)**.
- Multi-turn inductive soundness composes directly with `KL.TurnEquiv` (`evalTurn`, `turnTap`, `kvOf`, `N.run`).

**Scope: this is a conditional composition theorem.** It assumes, as fields of `KVSession`:
- `batchSound`: each turn's concrete batch proof enforces the single-turn claim `TurnStepClaim`.
  This is the core per-turn circuit soundness, and it is NOT proved here (see the README, M1–M3).
- `kvTies`, `kvReg`, `kvSample` (and the model-side analogues): commitment-level properties of each
  KV stack, mirroring what FlashProve 2 assumes for its own stacks.
- `allSessionLabelsNodup`: all stack labels distinct. The current prover gives every KV stack the same
  labels, so this hypothesis does NOT hold for the shipped prover until those labels are made unique.
It covers a protocol with NO safeguard stack (FlashProve 2's optional safeguard is not modelled), and
turn lengths and `greatest` are fixed in advance (only the KV commitments are adaptive).
No `KVSession` instance is constructed, so non-vacuity of these hypotheses is not shown. -/
theorem multiTurn_sound (hT : 0 < T) {V : Fin T → ℕ}
    (hv : ∀ (t : Fin T) cs prompt output files,
      ((S.turnProto t).verify cs prompt output files).asExperimentStep.QueryBound (V t)) :
    ∀ (cq pq : ℕ) (State : Type)
      (committer : Alg (Commitment × State))
      (prover : State → Alg (SessionProof T)),
      committer.QueryBound cq → (∀ s, (prover s).QueryBound pq) →
      Prob (committer.withQueryLog.bind fun a => (prover a.1.2).bind fun π =>
          (S.verifySession a.1.1 π).asExperimentStep.bind fun accepted =>
            .done (S.modelPart.extractor S.extractW a.1.1 a.2, π.prompts, π.outputs, accepted))
        {(extracted, prompts, outputs, accepted) |
          accepted = true ∧
          ¬ ∃ N : KL.Eval.Network scheme,
            extracted = some N ∧
            ∀ t : Fin T,
              let hist_t := histOf (fun j => prompts j ++ outputs j) t.val
              FullRunSatisfies (S.spec t) N S.greatest hist_t (prompts t) (outputs t)}
        ≤ S.stringError +
          (multiCollisionError (2 * T + 3) (cq + pq + (∑ t : Fin T, V t) + 1) +
            (((cq + pq : ℕ) : ℝ≥0∞) * S.maxRound + ∑ t : Fin T, S.turnTotal t)) := by
  intro cq pq State committer prover hc hp
  obtain ⟨Φ, Ψ, fair, bound, bad⟩ := S.sessionFamily.fair
    (((cq + pq : ℕ) : ℝ≥0∞) * S.maxRound + ∑ t : Fin T, S.turnTotal t)
  refine (gameN (fun c : Commitment => [c]) (m := 1) (fun _ => by simp)
    S.sessionPlaces_few S.sessionPlaces_zero fair bound
    {g | ¬ S.GoodString (stringAt g S.randomString)}
    (second := prover) (third := fun c π => S.verifySession c π)
    (res := fun c log π accepted =>
      (S.modelPart.extractor S.extractW c log, π.prompts, π.outputs, accepted))
    (E := {(extracted, prompts, outputs, accepted) |
      accepted = true ∧
      ¬ ∃ N : KL.Eval.Network scheme,
        extracted = some N ∧
        ∀ t : Fin T,
          let hist_t := histOf (fun j => prompts j ++ outputs j) t.val
          FullRunSatisfies (S.spec t) N S.greatest hist_t (prompts t) (outputs t)})
    hc hp (fun c π => verifyFin_queryBound fun t => hv t _ _ _ _)
    fun h C_W log π H good of logged acc ends fine ⟨yes, no⟩ => ?_).trans ?_
  · have hAllYes : ∀ t : Fin T,
        ((S.turnProto t).verify (turnCommits C_W π.kvCommitments t) (π.prompts t) (π.outputs t) (π.files t)).evaluate h = true :=
      verifyFin_evaluate.1 yes
    obtain ⟨hLogTurn, hSumTurn⟩ := verifyFin_logged_and_sum logged
    -- Apply `batch_sound_in` + `clientRest_sealed` to EACH turn `t : Fin T` inside the SAME good log `H`!
    have hTurn : ∀ t : Fin T,
        ((asks h ((S.turnProto t).verify (turnCommits C_W π.kvCommitments t) (π.prompts t) (π.outputs t) (π.files t))).map
          (S.sessionFamily.weight (short (fn h)) H)).sum ≤ S.turnTotal t ∧
        ((∀ τ, τ <:+ H → ¬ S.sessionFamily.Bad (short (fn h)) τ) →
          ∃ secrets : (∀ i : Fin (t.val + 2), TurnSecret t.val i),
            (∀ i : Fin (t.val + 2),
              ((S.turnProto t).stack i).Under H (turnCommits C_W π.kvCommitments t i)
                (S.turnExt t i) (some (secrets i))) ∧
            TurnStepClaim S.turnLen S.greatest S.spec t secrets (π.prompts t) (π.outputs t)) := by
      intro t
      have htYes := hAllYes t
      have htLog := hLogTurn t
      simp only [MultiStackProtocol.verify, evaluate_bind, evaluate_pure, asks_bind, asks_pure,
        List.append_nil] at htYes htLog ⊢
      obtain ⟨⟨⟩, htYes⟩ := Option.isSome_iff_exists.1 htYes
      have run := Check.does_of_at htYes
      generalize asks h _ = qs at run htLog ⊢
      unfold MultiStackProtocol.checkClient at run
      rw [Check.does_bind] at run
      obtain ⟨⟨root, outcome⟩, q1, q2, r1, r2, rfl⟩ := run
      obtain ⟨l1, l2⟩ := logged_append.1 htLog
      have goodKt : Game.Good (S.turnRegular t).places H :=
        MultiStackProtocol.good_mono_X (S.turnPlaces_sub_sessionPlaces t) good
      obtain ⟨cost, sound⟩ := (S.turnRegular t).batch_sound_in S.sessionFamily good goodKt rfl of
        (not_not.1 fine)
        (fun st _ _ => S.sessionSpot_batch t _ _ st)
        (fun i st _ _ => Fin.cases (S.sessionSpot_model _ _ st)
          (fun j => S.sessionSpot_kv ⟨j.val, by omega⟩ _ _ st) i)
        (fun i st =>
          let hsub := S.turnPlaces_sub_sessionPlaces t
          let hp := (S.turnRegular t).stack_places i st
          ⟨hsub _ hp.1, hsub _ hp.2⟩)
        (fun i st _ _ => Fin.cases (S.sessionSpot_modelSample _ _ st)
          (fun j => S.sessionSpot_kvSample ⟨j.val, by omega⟩ _ _ st) i)
        (fun i st => S.turnPlaces_sub_sessionPlaces t _ ((S.turnRegular t).sample_place i st))
        r1 l1
      obtain ⟨quiet, lt, masks, mask, reply, verdict, holds, full, sealed⟩ :=
        (S.turnProto t).clientRest_sealed good r2 l2
      refine ⟨by rwa [List.map_append, List.sum_append, S.sessionFamily.weight_silent _ H quiet, add_zero],
        fun nb => ?_⟩
      obtain ⟨secrets, options, hunder, hm, all⟩ := sound nb
      exact ⟨secrets, hunder, all _ lt _ (hm ▸ sealed ((S.turnRegular t).words_sealed holds)) _ rfl (full rfl ▸ holds)⟩
    have hTotalCost : ((asks h (S.verifySession C_W π)).map (S.sessionFamily.weight (short (fn h)) H)).sum ≤
        ∑ t : Fin T, S.turnTotal t := by
      rw [verifySession, hSumTurn]
      exact Finset.sum_le_sum fun t _ => (hTurn t).1
    have spent := (acc _ _ _ (S.sessionFamily.price_le _) (fun _ => S.sessionFamily.price_silent _)
      fun _ => S.sessionFamily.price_le_weight _).trans (add_le_add le_rfl hTotalCost)
    by_contra nbad
    have nb : ∀ τ, τ <:+ H → ¬ S.sessionFamily.Bad (short (fn h)) τ := fun τ s b => nbad (bad _ _ τ spent s b)
    -- Extract every turn's secrets from `hTurn t`
    choose secrets hunder hstep using fun t : Fin T => (hTurn t).2 nb
    -- 1. Extract the SINGLE model `N` from turn 0 and prove `modelPart.extractor extractW C_W log = some N`
    let t0 : Fin T := ⟨0, hT⟩
    let N : KL.Eval.Network scheme := turnModel (secrets t0)
    have hUnderN0 : S.modelPart.Under H C_W S.extractW (some N) := hunder t0 0
    have hExtractN : S.modelPart.extractor S.extractW C_W log = some N := by
      obtain ⟨y0, my0, uy0, heq0⟩ := hUnderN0
      have endedW := ends C_W List.mem_cons_self
      exact (endedW.extractor S.modelPart S.extractW S.modelReg.1 my0 (S.sessionPlaces_seven_model y0 uy0)).trans heq0
    -- 2. Cross-turn model binding: EVERY turn `t` extracted the EXACT SAME model `N` (by ROM `Good.pre`)!
    have hSameN : ∀ t : Fin T, turnModel (secrets t) = N := fun t =>
      Option.some.inj (committed_under_unique good (hunder t 0) hUnderN0)
    -- 3. Define the canonical exported KV cache `K_canon j` from turn `j`'s export stack (`j + 1`)
    let K_canon : Fin T → List KV := fun j => turnKV (secrets j) j le_rfl
    -- 4. Cross-turn KV commitment binding (PROVED from ROM `Good.pre`, NOT assumed!):
    --    For EVERY turn `t` and EVERY past/current KV index `j ≤ t`,
    --    the KV cache read by turn `t` at stack `j + 1` EQUALS `K_canon j` exported at turn `j`!
    have hSameKV : ∀ (t j : Fin T) (hj : j.val ≤ t.val),
        turnKV (secrets t) j hj = K_canon j := fun t j hj => by
      have h1 := hunder t (Fin.succ ⟨j.val, by omega⟩)
      have h2 := hunder j (Fin.succ ⟨j.val, by omega⟩)
      rw [turnProto_stack_succ, turnCommits_succ, turnExt_succ] at h1 h2
      have u1 : (S.kvPart j).Under H (π.kvCommitments j) (S.extractKV j) (some (turnKV (secrets t) j hj)) := h1
      have u2 : (S.kvPart j).Under H (π.kvCommitments j) (S.extractKV j) (some (K_canon j)) := h2
      exact Option.some.inj (committed_under_unique good u1 u2)
    -- 5. Rewrite every turn's `TurnStepClaim` into the SINGLE model `N` and canonical `K_canon`
    let texts : Fin T → List Token := fun j => π.prompts j ++ π.outputs j
    have hLen : ∀ t : Fin T, (texts t).length = S.turnLen t := fun t => (hstep t).1
    have hCacheEq : ∀ t : Fin T,
        spliceCache (N.layers.take N.layers.length).flatten.length S.turnLen (turnKVs (secrets t)) t.val =
          spliceCache (N.layers.take N.layers.length).flatten.length S.turnLen K_canon t.val := fun t =>
      spliceCache_congr fun j hj => by
        simp only [turnKVs, show j.val ≤ t.val by omega, ↓reduceDIte]
        exact hSameKV t j (by omega)
    have hExp : ∀ t : Fin T, TurnExportEq S.turnLen N t K_canon (K_canon t) (texts t) := fun t => by
      have hs := (hstep t).2.1
      rw [hSameN t] at hs
      dsimp only [TurnExportEq] at hs ⊢
      rw [hCacheEq t] at hs
      exact hs
    -- 6. Apply pure algebraic C14 induction (`multiTurn_kv_agree` + `run_eq_turn_of_agree`)!
    have hKVAgree := multiTurn_kv_agree N K_canon hLen hExp
    refine no ⟨N, hExtractN, fun t => ?_⟩
    have hSpec := (hstep t).2.2
    rw [hSameN t, hCacheEq t] at hSpec
    have hP : (histOf texts t.val).length = offsetOf S.turnLen t.val := histOf_length hLen t.val
    have hAgreeT : ∀ ℓ < (N.layers.take N.layers.length).flatten.length,
        Agree (histOf texts t.val).length
          ((spliceCache (N.layers.take N.layers.length).flatten.length S.turnLen K_canon t.val).getD ℓ default)
          ((kvOf N (histOf texts t.val) N.layers.length).getD ℓ default) := fun ℓ hℓ => by
      rw [spliceCache_getD hℓ]
      exact hKVAgree t.val (Nat.le_of_lt t.isLt) ℓ hℓ
    -- Transfer `spec t` from `turnTap` to FlashProve 2's plain full-conversation `N.run S.greatest`!
    unfold FullRunSatisfies
    have hL : (fun j : Fin (texts t).length => (N.run S.greatest).logits (histOf texts t.val ++ (texts t).take (j.val + 1))) =
        fun j : Fin (texts t).length => scheme.logits N.ends
          (turnTap N S.greatest (offsetOf S.turnLen t.val)
            (spliceCache (N.layers.take N.layers.length).flatten.length S.turnLen K_canon t.val)
            (texts t) N.layers.length j.val).1 := by
      funext j
      rw [← hP]
      exact (run_eq_turn_of_agree N S.greatest (histOf texts t.val) (texts t) j.val j.isLt _ hAgreeT).1
    have hSat : (fun j : Fin (texts t).length => (N.run S.greatest).saturated (histOf texts t.val ++ (texts t).take (j.val + 1))) =
        fun j : Fin (texts t).length =>
          (turnTap N S.greatest (offsetOf S.turnLen t.val)
            (spliceCache (N.layers.take N.layers.length).flatten.length S.turnLen K_canon t.val)
            (texts t) N.layers.length j.val).2 := by
      funext j
      rw [← hP]
      exact (run_eq_turn_of_agree N S.greatest (histOf texts t.val) (texts t) j.val j.isLt _ hAgreeT).2.1
    have hAct : (fun (j : Fin (texts t).length) (i : ℕ) => (N.run S.greatest).activation (histOf texts t.val ++ (texts t).take (j.val + 1)) i) =
        fun (j : Fin (texts t).length) (i : ℕ) => scheme.activation
          (turnTap N S.greatest (offsetOf S.turnLen t.val)
            (spliceCache (N.layers.take N.layers.length).flatten.length S.turnLen K_canon t.val)
            (texts t) i j.val).1 := by
      funext j i
      rw [← hP]
      exact (run_eq_turn_of_agree N S.greatest (histOf texts t.val) (texts t) j.val j.isLt _ hAgreeT).2.2 i
    dsimp only [texts] at hL hSat hAct
    dsimp only
    rw [hL, hSat, hAct]
    exact hSpec
  · have s := (lintegral_string S.pieces fun s => ¬ S.GoodString s).le.trans S.stringChance
    exact add_le_add (le_trans (le_of_eq (by congr!)) s) le_rfl

end KVSession

/-! ## 5. Concrete Instantiation: Exact Greedy Decoding (`score = 0`) Over Full Conversation -/

/-- Turn-local specification of exact greedy decoding: every reply token `output[k]` maximizes
the model's logits at prefix `prompt ++ output.take k` (no saturation). -/
def greedyTurnSpec : TurnOutputSpec :=
  fun prompt output logits saturated _ =>
    ∃ hne : prompt ≠ [],
      ∀ (k : ℕ) (hk : k < output.length),
        let idx : Fin (prompt ++ output).length :=
          ⟨prompt.length - 1 + k, by simp only [List.length_append]; have := List.length_pos_of_ne_nil hne; omega⟩
        saturated idx = false ∧
        ∀ v < (logits idx).size, (logits idx) v ≤ (logits idx) output[k]

/-- (One direction only.) Under `FullRunSatisfies greedyTurnSpec`, every reply token `output[k]` of turn `t` achieves
the maximum logit of FlashProve 2's ACTUAL plain full-conversation `N.run greatest` on
`hist ++ prompt ++ output.take k`! -/
theorem fullRunSatisfies_greedy (N : KL.Eval.Network scheme) (greatest : ℕ)
    (hist prompt output : List Token) :
    FullRunSatisfies greedyTurnSpec N greatest hist prompt output →
    ∀ (k : ℕ) (hk : k < output.length),
      (N.run greatest).saturated (hist ++ prompt ++ output.take k) = false ∧
      ∀ v < ((N.run greatest).logits (hist ++ prompt ++ output.take k)).size,
        ((N.run greatest).logits (hist ++ prompt ++ output.take k)) v ≤
        ((N.run greatest).logits (hist ++ prompt ++ output.take k)) output[k] := by
  intro ⟨hne, hall⟩ k hk
  have hpos : 0 < prompt.length := List.length_pos_of_ne_nil hne
  have htake : (prompt ++ output).take (prompt.length - 1 + k + 1) = prompt ++ output.take k := by
    rw [show prompt.length - 1 + k + 1 = prompt.length + k by omega, List.take_append]
    simp
  have h := hall k hk
  simpa only [List.append_assoc, htake] using h

end KVSound

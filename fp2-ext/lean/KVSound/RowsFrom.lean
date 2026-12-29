/- KVSound/RowsFrom.lean: FlashProve 2's attention-by-chunks forcing, with key and value cells read
   from a source (the request's own rows, or a past stack) instead of fixed own-slot cells.

   FlashProve 2's `KL.Every.Rows` (EveryRules.lean) pins the keys and values of row t to the cells
   `"k"` / `"v"` of the same layer and slot, rows `[a, s, r, …]`, and the rules `Device.score` /
   `Device.mix` read them through `ofKeys`, which reads those same cells. KV-Prove reads past keys
   from other committed tensors. This file:

   * `Src`, `RowsFrom`: a key r's cells come from `src r` (a name for "k"/"v" and an index prefix);
     `rows_iff_own`: FlashProve 2's `Rows` is `RowsFrom` at the own-slot source (both directions).
   * `scoreK` … `joiningK`: FlashProve 2's piece rules with the key reader `ofKeys Z i q` made a
     parameter `K`; at `K := ofKeys Z i q` they are FlashProve 2's rules by `rfl` (`laidK_own`, …).
   * `Reads K src`: what `K` must satisfy (its value is the source's cell); `reads_own`: FlashProve 2's
     `ofKeys` reads the own source.
   * `pair_forcedK`, `pair_atK`, `plain_atK`, `join_forcedK`: FlashProve 2's `pair_forced`, `pair_at`,
     `plain_at`, `join_forced`, re-proved for any `K` and `src` with `Reads K src` and `RowsFrom src`.
   * `pair_at_again` etc.: FlashProve 2's own theorems recovered from the generalised ones.
   * `pastK`, `reads_past`: a key reader from a committed weight tensor of another layer (a past
     stack), which `Reads` admits, so the generalisation is not vacuous.

   The key layout (`keyAt`, `lastAt`, the tile triangle of `Site`) is NOT generalised here: the past
   keys must sit at the same key positions as FlashProve 2's own keys. See the evidence file. -/
import KL.EveryJoin

namespace KVSound.RowsFrom
open Finset Function KL KL.Spec KL.Ints KL.Every KL.Every.Device
open KL.Nemotron hiding cell
open KL.Llama (pA cA)
open KL.Ten (Dims gA hA Soft Join)
set_option linter.unusedSectionVars false

/-- Where key r's cells live: the tensor for "k" and "v", and the index before `[h, p, c]`. -/
structure Src where
  name : String → Nm
  ixs : List ℕ

/-- FlashProve 2's source: the same layer i, card a and slot s, row r. -/
def own (i a s : ℕ) (r : ℕ) : Src := ⟨fun key => ⟨.cell, i, key⟩, [a, s, r]⟩

/-- The world holds what row t of a head reads, with key r's cells at `src r`. -/
structure RowsFrom (W : World) (boost : ℤ) (i a s t g h : ℕ) (S : ℕ → ℤ) (V : ℕ → ℕ → ℕ → ℤ) (src : ℕ → Src) (last : ℕ := t) : Prop where
  score : ∀ r ≤ last, boost * ∑ p ∈ range 2, ∑ c ∈ range 64, W ⟨.cell, i, "q"⟩ [a, s, t, g, h, p, c] * W ((src r).name "k") ((src r).ixs ++ [h, p, c]) = S r ∧ |S r| ≤ 2 ^ 126
  value : ∀ r ≤ last, ∀ p < 2, ∀ c < 64, W ((src r).name "v") ((src r).ixs ++ [h, p, c]) = V r p c ∧ |V r p c| ≤ 2 ^ 15

/-- **The embedding.** FlashProve 2's `Rows` is `RowsFrom` at the own source. -/
theorem rows_iff_own {W b i a s t g h S V last} : Rows W b i a s t g h S V last ↔ RowsFrom W b i a s t g h S V (own i a s) last :=
  ⟨fun R => ⟨R.score, R.value⟩, fun R => ⟨R.score, R.value⟩⟩

/-! ## The piece rules, with the key reader a parameter -/
section
variable [Dims] (D : Device) (Z : Site) (i k : ℕ) (q : Piece) (K : String → Ex)
def scoreK : Ex := .num D.boost * (Z.both q.own * toRows Z q (held i "q" (Q Z)) * K "k").sums [Z.row, Z.column, pA, cA]
def scoresK : Tab := let A := D.curve q.own; let t := table Z i k q; let top x := Ex.sum Z.row (Z.inRow q.own * x); let under := top (D.level Z i k q - .num A.ceiling)
  tab t A.width [] ((if q.own then [.num A.ceiling + under - Z.later * under - scoreK D Z i q K - A.argument t, t.plane A.late - Z.later] else [top (D.level Z i k q) - scoreK D Z i q K - A.argument t]) ++ A.entry t)
def laidK : Rules := let A := D.curve q.own; let t := table Z i k q; let ot := onTile Z i k q
  .all [(scoresK D Z i k q K).own, {zero := [ot "piece/coarse" - A.stepOf t, ot "piece/fine" - A.factorOf t, D.marked Z i k q - t.plane A.mark, ot "piece/P" - ot "piece/coarse" * ot "piece/fine"]}]
def mixK : Ex := (Z.both q.own * onTile Z i k q "piece/P" * K "v").sums [Z.tile q.own, Z.column, Axis.key]
def joiningK (J : Join) : Rules := let t := tops Z i k q; let n := J.weights.length; let a := (32 * Z.spans).size; let b := a - 1; let past := t.number (n + 1) D.past
  { bits := [(t, n + 1 + D.past + a + b)]
    zero := [count Z q (pow2 a * D.marked Z i k q + D.close Z i k q) - (pow2 a * D.atTop Z i k q J + 1 + t.number (n + 1 + D.past + a) b), D.atTop Z i k q J * (1 - t.plane 0), past * (1 - t.plane n),
      oneOf t n - 1, onLine Z i k q "piece/top" - (toRows Z q (held i "row_top" (words Z i).ixs) - .num D.soft.octave * (.upTo (n + 1) (fun e => .num e * t.plane e) + past)),
      onLine Z i k q "piece/total" - total Z i k q, held (i.pair k) "piece/mix" (lined Z q [pA, cA]) - mixK Z i k q K] }

/-- At FlashProve 2's key reader, these are FlashProve 2's rules, by definition. -/
theorem scoreK_own : scoreK D Z i q (ofKeys Z i q) = D.score Z i q := rfl
theorem scoresK_own : scoresK D Z i k q (ofKeys Z i q) = D.scores Z i k q := rfl
theorem laidK_own : laidK D Z i k q (ofKeys Z i q) = D.laid Z i k q := rfl
theorem mixK_own : mixK Z i k q (ofKeys Z i q) = mix Z i k q := rfl
theorem joiningK_own (J : Join) : joiningK D Z i k q (ofKeys Z i q) J = D.joining Z i k q J := rfl
end

/-- The key reader K reads, at any good point, the cell of the source of the point's key. -/
def Reads [Dims] (Z : Site) (q : Piece) (K : String → Ex) (src : ℕ → ℕ → ℕ → Src) (W : World) : Prop :=
  ∀ key e, Ok e → (K key).val W e = W ((src (e Z.B.card) (e Z.B.slot) (32 * Z.spans * (q.chunks (e q.entry)).2 + (32 * e Z.column + e Axis.key))).name key)
    ((src (e Z.B.card) (e Z.B.slot) (32 * Z.spans * (q.chunks (e q.entry)).2 + (32 * e Z.column + e Axis.key))).ixs ++ [e hA, e pA, e cA])

variable {D : Device} {Z : Site} {W : World} {e : Env} {i k u j : ℕ} {Kr : ℕ} {pieces : List Piece} {q : Piece} {x : Ex} {F : ℕ → ℤ}
  {K : String → Ex} {src : ℕ → ℕ → ℕ → Src}

/-- FlashProve 2's `ofKeys` reads the own source. -/
theorem reads_own [Dims] (C : Z.Cover Kr pieces) (m : q ∈ pieces) (hW : Based (Z.data pieces) W) : Reads Z q (ofKeys Z i q) (own i) W :=
  fun key _ he => val_ofKeys C m hW he key

/-- A past stack: keys and values from a committed weight tensor of layer `j`, under the names
    `pre ++ "k"` / `pre ++ "v"`, laid like FlashProve 2's own cells. -/
def pastK [Dims] (Z : Site) (q : Piece) (j : ℕ) (pre : String) (key : String) : Ex :=
  .sum (Axis.keyspan Z.B) (Z.columns q * .leaf ⟨.weight, j, pre ++ key⟩ (earlier Z.B [hA, pA, cA]))
def past (j : ℕ) (pre : String) (a s r : ℕ) : Src := ⟨fun key => ⟨.weight, j, pre ++ key⟩, [a, s, r]⟩
theorem reads_past [Dims] (C : Z.Cover Kr pieces) (m : q ∈ pieces) (hW : Based (Z.data pieces) W) (j : ℕ) (pre : String) : Reads Z q (pastK Z q j pre) (past j pre) W := by
  intro key e he
  rw [pastK, (Site.reads C hW m).toColumns C m he]; simp [past, earlier, mul_add, mul_assoc, add_assoc]

section
variable [Dims] (C : Z.Cover Kr pieces) (m : q ∈ pieces) (hW : Based (Z.data pieces) W) (he : Ok e) (hK : Reads Z q K src W)
include C m hW he hK
theorem val_scoreK : let s := Z.spot q.own (e (Z.tile q.own)); let ρ := 32 * Z.spans * (q.chunks (e q.entry)).2 + keyAt Z q (e (Z.tile q.own)) (e Axis.key)
    (scoreK D Z i q K).val W e = D.boost * ∑ p ∈ range 2, ∑ c ∈ range 64,
    W ⟨.cell, i, "q"⟩ [e Z.B.card, e Z.B.slot, rowAt Z q (update e Z.row s.1), e gA, e hA, p, c] * W ((src (e Z.B.card) (e Z.B.slot) ρ).name "k") ((src (e Z.B.card) (e Z.B.slot) ρ).ixs ++ [e hA, p, c]) := by
  intro s ρ
  have a := Site.spot_le C.ok (he (Z.tile q.own)); have := C.ok.sizes
  simp only [scoreK, Ex.val_mul, Ex.val_num, Ex.sums_cons, Ex.sums_nil, Ex.val_sum]
  congr 1
  have f (r) (hr : r ∈ range (Z.row.top + 1)) (c) (hc : c ∈ range (Z.column.top + 1)) (p) (hp : p ∈ range (pA.top + 1)) (d) (hd : d ∈ range (cA.top + 1)) :=
    (((he.update (Nat.le_of_lt_succ (mem_range.1 hr))).update (Nat.le_of_lt_succ (mem_range.1 hc))).update (Nat.le_of_lt_succ (mem_range.1 hp))).update (Nat.le_of_lt_succ (mem_range.1 hd))
  rw [sum_congr rfl fun r hr => sum_congr rfl fun c hc => sum_congr rfl fun p hp => sum_congr rfl fun d hd => by
    rw [(Site.reads C hW m).both _ (f r hr c hc p hp d hd), val_toRows C m hW (f r hr c hc p hp d hd), hK _ _ (f r hr c hc p hp d hd)]]
  rw [sum_eq_single s.1 (fun r _ n => by simp [s, Prod.ext_iff, n.symm]) (by simp only [mem_range, s]; omega), sum_eq_single s.2 (fun r _ n => by simp [s, Prod.ext_iff, n.symm]) (by simp only [mem_range, s]; omega)]
  simp [s, ρ, rowAt, keyAt, row, mul_add, add_assoc]
end

section
variable [Dims] (C : Z.Cover Kr pieces) (m : q ∈ pieces) (hW : Based (Z.data pieces) W) (he : Ok e) (hK : Reads Z q K src W)
include C m hW he hK
theorem val_mixK (H : Sees Z q e (fun u j => (onTile Z i k q "piece/P").val W (onKey Z q e u j)) F) : (mixK Z i k q K).val W e =
    ∑ r ∈ range (lastAt Z q e + 1), F r * W ((src (e Z.B.card) (e Z.B.slot) (32 * Z.spans * (q.chunks (e q.entry)).2 + r)).name "v") ((src (e Z.B.card) (e Z.B.slot) (32 * Z.spans * (q.chunks (e q.entry)).2 + r)).ixs ++ [e hA, e pA, e cA]) := by
  refine .trans (by simp [mixK, mul_assoc]) (val_seen (x := onTile Z i k q "piece/P" * K "v") C m hW he fun u hu s j hj => ?_)
  have a := Site.spot_le C.ok hu; have := C.ok.sizes; have H := H u hu s j hj
  simp only [onTile, val_held, vals_onKey] at H
  simp only [Ex.val_mul, hK _ _ (onKey_ok (he.update (v := Z.column) (i := (Z.spot q.own u).2) (by omega)) hu hj), onTile, val_held, vals_onKey]
  simp [onKey, H, keyAt]
end

/-! ## A piece's forcing, for any key reader that reads its source -/
theorem pair_forcedK [Dims] (ok : D.ok) (C : Z.Cover D.run pieces) (m : q ∈ pieces) (hW : Based (Z.data pieces) W) (hK : Reads Z q K src W) (h : (laidK D Z i k q K).Hold W) (he : Ok e) {S V}
    (R : RowsFrom W D.boost i (e Z.B.card) (e Z.B.slot) (rowAt Z q e) (e gA) (e hA) S V (src (e Z.B.card) (e Z.B.slot))) {ρ} (hρ : (D.level Z i k q).val W e = ρ ∧ |ρ| ≤ 2 ^ 64) :
    let n := 32 * Z.spans; let j := (q.chunks (e q.entry)).2; let l := upTo n (rowAt Z q e) j; let gap r := ρ - S (n * j + r)
    (∀ r ≤ l, 0 ≤ gap r ∧ |D.soft.weight (gap r)| ≤ 2 ^ 32 ∧ (D.join.isSome → 0 ≤ D.soft.weight (gap r))) ∧
      (count Z q (D.marked Z i k q)).val W e = ∑ r ∈ range (l + 1), (if gap r = 0 then 1 else 0) ∧
      (D.join.isSome → (count Z q (D.close Z i k q)).val W e = ∑ r ∈ range (l + 1), if gap r ≤ D.soft.octave then 1 else 0) ∧
      (total Z i k q).val W e = ∑ r ∈ range (l + 1), D.soft.weight (gap r) ∧ (mixK Z i k q K).val W e = ∑ r ∈ range (l + 1), D.soft.weight (gap r) * V (n * j + r) (e pA) (e cA) := by
  intro n j l gap
  have ok' := curve_ok ok q.own; obtain ⟨s1, s2, s3⟩ := curve_same D q.own; have ce := abs_le.1 (show |(D.curve q.own).ceiling| ≤ _ from (of_decide_eq_true ok').2.2.2.2.1); have la := lastAt_le C m he; have hρ' := abs_le.1 hρ.2
  have entry (u) (hu : u ≤ (Z.tile q.own).top) (hs : (Z.spot q.own u).1 = e Z.row) (c) (hc : c < 32) : let r := keyAt Z q u c; let e' := onKey Z q e u c
      (onTile Z i k q "piece/P").val W e' = (if r ≤ lastAt Z q e then D.soft.weight (gap r) else 0) ∧ (D.marked Z i k q).val W e' = (if r ≤ lastAt Z q e then if gap r = 0 then 1 else 0 else 0) ∧
      (D.join.isSome → (D.close Z i k q).val W e' = if r ≤ lastAt Z q e then if gap r ≤ D.soft.octave then 1 else 0 else 0) ∧
      (r ≤ lastAt Z q e → 0 ≤ gap r ∧ |D.soft.weight (gap r)| ≤ 2 ^ 32 ∧ (D.join.isSome → 0 ≤ D.soft.weight (gap r))) := by
    intro r e'
    have he' : Ok e' := onKey_ok he hu hc
    obtain ⟨b, z⟩ := tab_at ((h _ he').of_all (.head _))
    have y : Zero _ W _ := ((h _ he').of_all (.tail _ (.head _))).zero
    obtain ⟨z, ze⟩ := zero_append.1 z
    obtain ⟨g, ⟨c1, c2⟩, ⟨f1, f2⟩, mk, lt⟩ := Soft.laid ok' b ze rfl
    change (Soft.stepOf (D.curve q.own) _).val W e' = (D.curve q.own).step ((Soft.argument (D.curve q.own) _).val W e') at c1
    change (Soft.factorOf (D.curve q.own) _).val W e' = (D.curve q.own).factor ((Soft.argument (D.curve q.own) _).val W e') at f1
    change |(D.curve q.own).step ((Soft.argument (D.curve q.own) _).val W e')| ≤ _ at c2
    change |(D.curve q.own).factor ((Soft.argument (D.curve q.own) _).val W e')| ≤ _ at f2
    change Cell.bits _ W e' (D.curve q.own).mark = if (Soft.argument (D.curve q.own) _).val W e' = 0 then 1 else 0 at mk
    change Cell.bits _ W e' (D.curve q.own).late = 0 ∨ Cell.bits _ W e' (D.curve q.own).late = 1 ∧ (D.curve q.own).step ((Soft.argument (D.curve q.own) _).val W e') = 0 ∧ (Soft.argument (D.curve q.own) _).val W e' ≠ 0 at lt
    change 0 ≤ (Soft.argument (D.curve q.own) _).val W e' ∧ (Soft.argument (D.curve q.own) _).val W e' ≤ _ at g
    have cl (J : D.join.isSome) := let ⟨c, a, d⟩ := cells_ok ok J
      have v := close_laid ok' (s2.trans a) d.1 b ze rfl
      And.intro (And.intro v.1 v.2.1) (show 0 ≤ (D.curve q.own).weight _ from g.1.eq_or_lt.elim (fun u => by rw [← u, s1]; simpa [Soft.weight, Soft.step, Soft.factor, a] using d.2.1) fun u => List.forall_mem_cons.2 ⟨le_rfl, d.2.2⟩ _ (v.2.2 u))
    have tu : e' (Z.tile q.own) = u := by simp [e', onKey]
    have sc := val_scoreK (D := D) (i := i) C m hW he' hK
    have un (x) := val_under (x := x) C m hW he'
    have lv := level_onKey (D := D) (i := i) (k := k) C m hW he hu hc
    simp only [tu, hs] at sc un
    have sc : r ≤ lastAt Z q e → (scoreK D Z i q K).val W e' = S (n * j + r) ∧ |S (n * j + r)| ≤ 2 ^ 126 := fun v => by
      have := R.score (n * j + r) (by simp only [n, j]; omega)
      exact ⟨sc.trans (.trans (by simp [e', onKey, rowAt, n, j, r]) this.1), this.2⟩
    simp only [zero_cons, Ex.val_sub, Ex.val_mul, c1, f1, Cell.val_plane, mk, close, s3] at y cl ⊢
    have key : if r ≤ lastAt Z q e then ((D.curve q.own).argument (table Z i k q)).val W e' = gap r else (table Z i k q).bits W e' (D.curve q.own).late = 1 := by
      by_cases own : q.own
      · have lt' := val_later C m hW he' own
        simp only [tu, hs] at lt'
        rw [show lastAt Z q _ = lastAt Z q e by simp [lastAt, rowAt, e', onKey], show e' Axis.key = c by simp [e', onKey]] at lt'
        rw [if_pos own] at z
        simp only [zero_cons, Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_num, un, lt', show Ex.val W _ (update e' _ _) = _ from lv, hρ.1, Cell.val_plane] at z
        split_ifs at z ⊢ with v
        · have s := sc v; have := abs_le.1 s.2; rw [s.1] at z; have := zero_of_le z.1 (by omega) (by omega); simp only [gap]; omega
        · have := zero_of_le z.2.1 (by omega) (by omega); omega
      · have a := Site.spot_le C.ok hu; have v : r ≤ lastAt Z q e := by rw [lastAt_eq C m he, if_neg own]; simp only [r, keyAt]; omega
        rw [if_neg own] at z
        simp only [zero_cons, Ex.val_sub, un, show Ex.val W _ (update e' _ _) = _ from lv, hρ.1] at z
        have s := sc v; have := abs_le.1 s.2; rw [s.1] at z; have := zero_of_le z.1 (by omega) (by omega); simp only [gap, if_pos v]; omega
    generalize ((D.curve q.own).argument (table Z i k q)).val W e' = x at *
    have P' := abs_mul_le c2 f2
    have P := y.2.2.2.1
    rw [eq_of_small y.1 (hW.small ..) (c2.trans (by norm_num)), eq_of_small y.2.1 (hW.small ..) (f2.trans (by norm_num))] at P
    have P := eq_of_small P (hW.small ..) (P'.trans (by norm_num))
    have tp := eq_of_small y.2.2.1 (by unfold marked; dsimp only; split_ifs <;> exact hW.small ..) (by split_ifs <;> norm_num)
    rw [← s1, P, tp]
    split_ifs at key with v <;> simp only [v, if_true, if_false]
    · subst key; exact ⟨rfl, rfl, fun J => (cl J).1.1, fun _ => ⟨g.1, P', fun J => (cl J).2⟩⟩
    · exact ⟨mul_eq_zero_of_left (by omega) _, if_neg (by omega), fun J => (cl J).1.1.trans (if_neg ((cl J).1.2 key).not_ge), nofun⟩
  refine ⟨fun r hr => ?_, val_count C m hW he fun u a b c d => (entry u a b c d).2.1, fun J => val_count C m hW he fun u a b c d => (entry u a b c d).2.2.1 J,
    val_total C m hW he fun u a b c d => (entry u a b c d).1, (val_mixK (F := fun r => D.soft.weight (gap r)) C m hW he hK fun u a b c d => (entry u a b c d).1).trans (sum_congr rfl fun r hr => ?_)⟩
  · obtain ⟨u, a, b, c⟩ := key_onto C m he hr
    have := (entry u a b _ (Nat.mod_lt r (by omega))).2.2.2
    rw [c] at this; exact this hr
  · rw [(R.value _ (by have : r < lastAt Z q e + 1 := mem_range.1 hr; omega) _ (Nat.lt_succ_of_le (he pA)) _ (Nat.lt_succ_of_le (he cA))).1]

/-- FlashProve 2's `pair_forced`, recovered at the own source. -/
theorem pair_forced_again [Dims] (ok : D.ok) (C : Z.Cover D.run pieces) (m : q ∈ pieces) (hW : Based (Z.data pieces) W) (h : (D.laid Z i k q).Hold W) (he : Ok e) {S V}
    (R : Rows W D.boost i (e Z.B.card) (e Z.B.slot) (rowAt Z q e) (e gA) (e hA) S V) {ρ} (hρ : (D.level Z i k q).val W e = ρ ∧ |ρ| ≤ 2 ^ 64) :
    let n := 32 * Z.spans; let j := (q.chunks (e q.entry)).2; let l := upTo n (rowAt Z q e) j; let gap r := ρ - S (n * j + r)
    (∀ r ≤ l, 0 ≤ gap r ∧ |D.soft.weight (gap r)| ≤ 2 ^ 32 ∧ (D.join.isSome → 0 ≤ D.soft.weight (gap r))) ∧
      (count Z q (D.marked Z i k q)).val W e = ∑ r ∈ range (l + 1), (if gap r = 0 then 1 else 0) ∧
      (D.join.isSome → (count Z q (D.close Z i k q)).val W e = ∑ r ∈ range (l + 1), if gap r ≤ D.soft.octave then 1 else 0) ∧
      (total Z i k q).val W e = ∑ r ∈ range (l + 1), D.soft.weight (gap r) ∧ (mix Z i k q).val W e = ∑ r ∈ range (l + 1), D.soft.weight (gap r) * V (n * j + r) (e pA) (e cA) :=
  pair_forcedK (src := own i) ok C m hW (reads_own C m hW) h he (rows_iff_own.1 R) hρ

/-! ## Entering a piece, and the segments -/
theorem RowsFrom.enter [Dims] {a s t} {S V b} {src : ℕ → Src} (ok : Z.ok) (he : Here Z.B a s t e) (R : RowsFrom W b i a s t (e gA) (e hA) S V src) (hc : (q.chunks u).1 = t / (32 * Z.spans)) : let E := Z.enter q e u
    RowsFrom W b i (E Z.B.card) (E Z.B.slot) (rowAt Z q E) (E gA) (E hA) S V src := by
  dsimp only; rw [Site.enter_row ok he hc]
  simpa [show Z.enter q e u Z.B.card = a by simp [Site.enter, he.card], show Z.enter q e u Z.B.slot = s by simp [Site.enter, he.slot], show Z.enter q e u gA = e gA by simp [Site.enter],
    show Z.enter q e u hA = e hA by simp [Site.enter]] using R

section
variable {a s t : ℕ} {J : Join} (ok : D.ok) (C : Z.Cover D.run pieces) (hW : Based (Z.data pieces) W)
include ok C hW
theorem pair_atK [Dims] (m : q ∈ pieces) (hK : Reads Z q K src W) (h : (laidK D Z i k q K).Hold W) (he : Here Z.B a s t e) {S V} (R : RowsFrom W D.boost i a s t (e gA) (e hA) S V (src a s)) (hu : u < q.count) (hc : (q.chunks u).1 = t / (32 * Z.spans))
    {ρ} (hρ : (D.level Z i k q).val W (Z.enter q e u) = ρ ∧ |ρ| ≤ 2 ^ 64) : let n := 32 * Z.spans; let j := (q.chunks u).2; let l := upTo n t j; let gap r := ρ - S (n * j + r); let E := Z.enter q e u
    (∀ r ≤ l, 0 ≤ gap r ∧ |D.soft.weight (gap r)| ≤ 2 ^ 32 ∧ (D.join.isSome → 0 ≤ D.soft.weight (gap r))) ∧ (count Z q (D.marked Z i k q)).val W E = ∑ r ∈ range (l + 1), (if gap r = 0 then 1 else 0) ∧
      (D.join.isSome → (count Z q (D.close Z i k q)).val W E = ∑ r ∈ range (l + 1), if gap r ≤ D.soft.octave then 1 else 0) ∧
      (total Z i k q).val W E = ∑ r ∈ range (l + 1), D.soft.weight (gap r) ∧ (mixK Z i k q K).val W E = ∑ r ∈ range (l + 1), D.soft.weight (gap r) * V (n * j + r) (e pA) (e cA) := by
  have ca : Z.enter q e u Z.B.card = a := by simp [Site.enter, he.card]
  have sl : Z.enter q e u Z.B.slot = s := by simp [Site.enter, he.slot]
  have R' := R.enter (q := q) (u := u) C.ok he hc
  rw [← ca, ← sl] at R'
  simpa only [Site.enter_row C.ok he hc, show Z.enter q e u q.entry = u by simp [Site.enter], show Z.enter q e u pA = e pA by simp [Site.enter], show Z.enter q e u cA = e cA by simp [Site.enter]] using
    pair_forcedK ok C m hW hK h (Site.enter_here C.ok he hu).ok R' hρ

/-- A piece without a join, under the row's top T. -/
theorem plain_atK [Dims] (hJ : D.join = none) (m : q ∈ pieces) (hK : Reads Z q K src W) (h : (laidK D Z i k q K).Hold W) (he : Here Z.B a s t e) {S V} (R : RowsFrom W D.boost i a s t (e gA) (e hA) S V (src a s))
    {T} (hT : W ⟨.cell, i, "row_top"⟩ [a, s, t, e gA, e hA] = T ∧ |T| ≤ 2 ^ 61) (hu : u < q.count) (hc : (q.chunks u).1 = t / (32 * Z.spans)) :
    let n := 32 * Z.spans; let j := (q.chunks u).2; let l := upTo n t j; let gap r := T - S (n * j + r); let E := Z.enter q e u
    (∀ r ≤ l, 0 ≤ gap r ∧ |D.soft.weight (gap r)| ≤ 2 ^ 32) ∧ (count Z q (D.marked Z i k q)).val W E = ∑ r ∈ range (l + 1), (if gap r = 0 then 1 else 0) ∧
      (total Z i k q).val W E = ∑ r ∈ range (l + 1), D.soft.weight (gap r) ∧ (mixK Z i k q K).val W E = ∑ r ∈ range (l + 1), D.soft.weight (gap r) * V (n * j + r) (e pA) (e cA) :=
  have P := pair_atK ok C hW m hK h he R hu hc (ρ := T) ⟨by
    rw [Device.level, hJ]; refine (Site.val_toRows C hW he m hu hc).trans ?_; rw [val_held, words, heads, ixs_cell, (Site.enter_here C.ok he hu).tok]; simpa [Site.enter] using hT.1, hT.2.trans (by norm_num)⟩
  ⟨fun r y => (P.1 r y).imp_right And.left, P.2.1, P.2.2.2⟩

/-- **A segment's words are forced** under the row's top T, for any key reader that reads its source. -/
theorem join_forcedK [Dims] (hJ : D.join = some J) (m : q ∈ pieces) (hK : Reads Z q K src W) (h : (laidK D Z i k q K).Hold W) (h' : (joiningK D Z i k q K J).Hold W) (he : Here Z.B a s t e) {S V} (R : RowsFrom W D.boost i a s t (e gA) (e hA) S V (src a s))
    {T} (hT : W ⟨.cell, i, "row_top"⟩ [a, s, t, e gA, e hA] = T ∧ |T| ≤ 2 ^ 61) (hu : u < q.count) (hc : (q.chunks u).1 = t / (32 * Z.spans)) :
    let n := 32 * Z.spans; let j := (q.chunks u).2; let l := upTo n t j; let E := Z.enter q e u
    ∃ d : ℕ, let gap r := T - d * D.soft.octave - S (n * j + r)
      (∀ r ≤ l, 0 ≤ gap r ∧ (gap r = 0 → d = 0) ∧ 0 ≤ D.soft.weight (gap r) ∧ D.soft.weight (gap r) ≤ 2 ^ 32) ∧ (∃ r ≤ l, gap r ≤ D.soft.octave) ∧
      (D.atTop Z i k q J).val W E = ∑ r ∈ range (l + 1), (if T - S (n * j + r) = 0 then 1 else 0) ∧ (share Z i k q J * onLine Z i k q "piece/total").val W E = J.weight d * ∑ r ∈ range (l + 1), D.soft.weight (gap r) * 1 ∧
      (share Z i k q J * held (i.pair k) "piece/mix" (lined Z q [pA, cA])).val W E = J.weight d * ∑ r ∈ range (l + 1), D.soft.weight (gap r) * V (n * j + r) (e pA) (e cA) := by
  dsimp only
  have o := ((of_decide_eq_true ok).2 J hJ).1; have H := Site.enter_here C.ok he hu; have oc := octave_le ok; have op := octave_pos D.soft
  have sp := C.ok.2.2.2; have n0 : 0 < 32 * Z.spans ∧ 32 * Z.spans ≤ 2 ^ 13 := by omega
  have jl : (q.chunks u).2 ≤ t / (32 * Z.spans) := by have := ((C.entry q m).2.2 u hu).2.1; split_ifs at this <;> omega
  have ll := (upTo_is n0.1 jl).1 le_rfl
  have b := (h' _ H.ok).bitsOf (.head _); have z : Zero _ W _ := (h' _ H.ok).zero
  simp only [joiningK, zero_cons] at z
  have n1 : 0 < J.weights.length := Nat.pos_of_ne_zero fun v => (two_pow_pos J.live).ne (by rw [← o.2.2.2.1, Join.weight, List.getD_eq_default _ _ v.le])
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, -⟩ := z
  have top := Site.val_toRows C hW he m hu hc (x := held i "row_top" (words Z i).ixs)
  rw [Ex.val_sub, count_add] at z1; rw [Ex.val_sub, Ex.val_sub, top] at z5
  values [atTop, val_oneOf] at z1 z2 z3 z4 z5
  obtain ⟨d, d1, d2, d3, d4⟩ := words_level rfl b (by omega) (by omega) z3 z4
  have : (d : ℤ) ≤ 2 ^ 21 := by have := Nat.pow_le_pow_right two_pos o.2.2.1; omega
  have dd : |D.soft.octave * d| ≤ 2 ^ 41 * 2 ^ 21 := abs_mul_le (by rw [abs_le]; omega) (by rw [abs_le]; omega)
  have ht : W ⟨.cell, i, "row_top"⟩ (vals (Z.enter q e u) (words Z i).ixs) = T := by rw [words, heads, ixs_cell, H.tok]; simpa [Site.enter] using hT.1
  rw [d2, ht] at z5; have := abs_le.1 dd; have := abs_le.1 hT.2
  have lv : (D.level Z i k q).val W (Z.enter q e u) = T - d * D.soft.octave := by rw [Device.level, hJ, mul_comm]; exact eq_of_small z5 (hW.small ..) (by rw [abs_le]; omega)
  have P := pair_atK ok C hW m hK h he R hu hc ⟨lv, by rw [mul_comm, abs_le]; omega⟩
  simp only [hJ, Option.isSome_some, forall_const] at P
  obtain ⟨p1, p2, p3, p4, p5⟩ := P
  simp only [atTop]; clear hc h' top
  generalize (q.chunks u).2 = j at *; generalize 32 * Z.spans = n at *; generalize upTo n t j = l at *
  have k0 : 0 < n.size ∧ n.size ≤ 20 ∧ (l : ℤ) + 1 < 2 ^ n.size := ⟨Nat.size_pos.2 n0.1, Nat.size_le.2 (by omega), by have := n.lt_size_self; exact_mod_cast (show l + 1 < 2 ^ n.size by omega)⟩
  have f1 := sum_flags (fun r => T - d * D.soft.octave - S (n * j + r) = 0) (l + 1); have f2 := sum_flags (fun r => T - d * D.soft.octave - S (n * j + r) ≤ D.soft.octave) (l + 1)
  rw [p2, p3] at z1
  obtain ⟨c1, c2, c3⟩ := words_count b le_rfl ⟨k0.1, k0.2.1⟩ ⟨f1.1, by push_cast at f1; omega⟩ ⟨f2.1, by push_cast at f2; omega⟩ z1 z2
  have hit (r) (y : r ≤ l) (x : T - d * D.soft.octave - S (n * j + r) = 0) : d = 0 := d4 (c3 fun v => by
    have := (sum_eq_zero_iff_of_nonneg fun _ _ => by split_ifs <;> simp).1 v r (mem_range.2 (by omega)); simp [x] at this)
  obtain ⟨r, hr, near⟩ := exists_of_sum_ne c2
  have s1 := (abs_sum_le (n := l + 1) fun r y => (p1 r (by omega)).2.1).trans (show _ ≤ 2 ^ 126 by omega)
  have s2 := (abs_sum_le (n := l + 1) fun r y => abs_mul_le (p1 r (by omega)).2.1 ((R.value (n * j + r) (by omega) _ (Nat.lt_succ_of_le (he.ok pA)) _ (Nat.lt_succ_of_le (he.ok cA))).2)).trans (show _ ≤ 2 ^ 126 by omega)
  rw [Ex.val_sub, p4] at z6; rw [Ex.val_sub, p5] at z7
  refine ⟨d, fun r y => ⟨(p1 r y).1, hit r y, (p1 r y).2.2, (le_abs_self _).trans (p1 r y).2.1⟩, ⟨r, by omega, by simpa using near⟩, ?_, ?_, ?_⟩
  · refine (Cell.val_number ..).trans (c1.trans (sum_congr rfl fun r y => if_congr ⟨fun x => ?_, fun x => ?_⟩ rfl rfl))
    · rw [hit r (Nat.le_of_lt_succ (mem_range.1 y)) x] at x; simpa using x
    · have := (p1 r (Nat.le_of_lt_succ (mem_range.1 y))).1; have := mul_nonneg (Int.natCast_nonneg d) op.le; omega
  · rw [Ex.val_mul, eq_of_small z6 (hW.small ..) s1, ← d3]; values [Device.share, mul_one]
  · rw [Ex.val_mul, eq_of_small z7 (hW.small ..) s2, ← d3]; values [Device.share]

/-- FlashProve 2's `join_forced`, recovered at the own source. -/
theorem join_forced_again [Dims] (hJ : D.join = some J) (m : q ∈ pieces) (h : (D.laid Z i k q).Hold W) (h' : (D.joining Z i k q J).Hold W) (he : Here Z.B a s t e) {S V} (R : Rows W D.boost i a s t (e gA) (e hA) S V)
    {T} (hT : W ⟨.cell, i, "row_top"⟩ [a, s, t, e gA, e hA] = T ∧ |T| ≤ 2 ^ 61) (hu : u < q.count) (hc : (q.chunks u).1 = t / (32 * Z.spans)) :
    let n := 32 * Z.spans; let j := (q.chunks u).2; let l := upTo n t j; let E := Z.enter q e u
    ∃ d : ℕ, let gap r := T - d * D.soft.octave - S (n * j + r)
      (∀ r ≤ l, 0 ≤ gap r ∧ (gap r = 0 → d = 0) ∧ 0 ≤ D.soft.weight (gap r) ∧ D.soft.weight (gap r) ≤ 2 ^ 32) ∧ (∃ r ≤ l, gap r ≤ D.soft.octave) ∧
      (D.atTop Z i k q J).val W E = ∑ r ∈ range (l + 1), (if T - S (n * j + r) = 0 then 1 else 0) ∧ (share Z i k q J * onLine Z i k q "piece/total").val W E = J.weight d * ∑ r ∈ range (l + 1), D.soft.weight (gap r) * 1 ∧
      (share Z i k q J * held (i.pair k) "piece/mix" (lined Z q [pA, cA])).val W E = J.weight d * ∑ r ∈ range (l + 1), D.soft.weight (gap r) * V (n * j + r) (e pA) (e cA) :=
  join_forcedK (src := own i) ok C hW hJ m (reads_own C m hW) h h' he (rows_iff_own.1 R) hT hu hc

/-- FlashProve 2's `plain_at`, recovered at the own source. -/
theorem plain_at_again [Dims] (hJ : D.join = none) (m : q ∈ pieces) (h : (D.laid Z i k q).Hold W) (he : Here Z.B a s t e) {S V} (R : Rows W D.boost i a s t (e gA) (e hA) S V)
    {T} (hT : W ⟨.cell, i, "row_top"⟩ [a, s, t, e gA, e hA] = T ∧ |T| ≤ 2 ^ 61) (hu : u < q.count) (hc : (q.chunks u).1 = t / (32 * Z.spans)) :
    let n := 32 * Z.spans; let j := (q.chunks u).2; let l := upTo n t j; let gap r := T - S (n * j + r); let E := Z.enter q e u
    (∀ r ≤ l, 0 ≤ gap r ∧ |D.soft.weight (gap r)| ≤ 2 ^ 32) ∧ (count Z q (D.marked Z i k q)).val W E = ∑ r ∈ range (l + 1), (if gap r = 0 then 1 else 0) ∧
      (total Z i k q).val W E = ∑ r ∈ range (l + 1), D.soft.weight (gap r) ∧ (mix Z i k q).val W E = ∑ r ∈ range (l + 1), D.soft.weight (gap r) * V (n * j + r) (e pA) (e cA) :=
  plain_atK (src := own i) ok C hW hJ m (reads_own C m hW) h he (rows_iff_own.1 R) hT hu hc

/-- A past stack's keys, read by `pastK`, are forced like FlashProve 2's own (the non-vacuous case). -/
theorem join_forced_past [Dims] (hJ : D.join = some J) (m : q ∈ pieces) (j' : ℕ) (pre : String) (h : (laidK D Z i k q (pastK Z q j' pre)).Hold W) (h' : (joiningK D Z i k q (pastK Z q j' pre) J).Hold W) (he : Here Z.B a s t e) {S V}
    (R : RowsFrom W D.boost i a s t (e gA) (e hA) S V (past j' pre a s)) {T} (hT : W ⟨.cell, i, "row_top"⟩ [a, s, t, e gA, e hA] = T ∧ |T| ≤ 2 ^ 61) (hu : u < q.count) (hc : (q.chunks u).1 = t / (32 * Z.spans)) :
    let n := 32 * Z.spans; let j := (q.chunks u).2; let l := upTo n t j; let E := Z.enter q e u
    ∃ d : ℕ, let gap r := T - d * D.soft.octave - S (n * j + r)
      (∀ r ≤ l, 0 ≤ gap r ∧ (gap r = 0 → d = 0) ∧ 0 ≤ D.soft.weight (gap r) ∧ D.soft.weight (gap r) ≤ 2 ^ 32) ∧ (∃ r ≤ l, gap r ≤ D.soft.octave) ∧
      (D.atTop Z i k q J).val W E = ∑ r ∈ range (l + 1), (if T - S (n * j + r) = 0 then 1 else 0) ∧ (share Z i k q J * onLine Z i k q "piece/total").val W E = J.weight d * ∑ r ∈ range (l + 1), D.soft.weight (gap r) * 1 ∧
      (share Z i k q J * held (i.pair k) "piece/mix" (lined Z q [pA, cA])).val W E = J.weight d * ∑ r ∈ range (l + 1), D.soft.weight (gap r) * V (n * j + r) (e pA) (e cA) :=
  join_forcedK (src := past j' pre) ok C hW hJ m (reads_past C m hW j' pre) h h' he R hT hu hc
end

end KVSound.RowsFrom

/- KVSound/TurnAttend.lean: a turn's attention, read in the circuit's key order, is FlashProve 2's
   plain attention at the turn's absolute position.

   KV-Prove's turn circuit (functions/ints/rules.py, `session_axes`) lays a query's keys as the
   turn's own rows first (row 0 is position 0, row r > 0 is position P + r), then the past keys
   (positions 1 .. P, read from earlier turns' stacks). FlashProve 2's semantics
   (`KL.Ten.Soft.attend`, KL/Soft.lean) reads keys 0 .. t in position order. This file proves:

   * `attend_congr`: `attend` reads score and value on keys 0 .. n alone;
   * `attend_comp`: `attend` is unchanged by any bijection of keys 0 .. n;
   * `turn_attend`: with `turnPos P τ` the circuit's order, a turn's attention at its own row τ,
     over τ + P + 1 keys, is plain attention at position P + τ.

   This is the semantic half of the past-key step of M3 (docs: evidence-pr50/effort-estimate.md).
   It says nothing yet of the rules: that `Soft.attention`'s rules force these keys in that order
   (SoftRules.lean, SoftAttend.lean) is the open circuit half. -/
import KL.Soft

namespace KVSound.TurnAttend
open Finset KL.Ints KL.Ten

/-! ## The largest score -/

theorem first_le (f : ℕ → ℤ) : ∀ n, first f n ≤ n
  | 0 => by simp [first]
  | n + 1 => by
    simp only [first]
    split
    · exact le_rfl
    · exact (first_le f n).trans (Nat.le_succ n)

theorem le_largest (f : ℕ → ℤ) : ∀ n, ∀ r ≤ n, f r ≤ largest f n
  | 0, r, h => by simp [largest, first, Nat.le_zero.mp h]
  | n + 1, r, h => by
    have ih := le_largest f n
    unfold largest at ih ⊢
    simp only [first]
    split
    · rename_i hlt
      rcases Nat.lt_or_ge r (n + 1) with hr | hr
      · exact (ih r (by omega)).trans hlt.le
      · rw [show r = n + 1 by omega]
    · rename_i hge
      rcases Nat.lt_or_ge r (n + 1) with hr | hr
      · exact ih r (by omega)
      · rw [show r = n + 1 by omega]; exact not_lt.mp hge

/-- `first` reads f on 0 .. n alone. -/
theorem first_congr {f g : ℕ → ℤ} : ∀ n, (∀ r ≤ n, f r = g r) → first f n = first g n
  | 0, _ => rfl
  | n + 1, h => by
    have ih := first_congr n fun r hr => h r (by omega)
    simp only [first, ih, h _ (Nat.le_succ_of_le (first_le g n)), h (n + 1) le_rfl]

theorem largest_congr {f g : ℕ → ℤ} {n : ℕ} (h : ∀ r ≤ n, f r = g r) : largest f n = largest g n := by
  unfold largest; rw [first_congr n h]; exact h _ (first_le g n)

/-- The largest of f on 0 .. n is unchanged by a bijection σ of 0 .. n (σ' its inverse there). -/
theorem largest_comp {f : ℕ → ℤ} {n : ℕ} {σ σ' : ℕ → ℕ} (hσ : ∀ r ≤ n, σ r ≤ n) (hσ' : ∀ r ≤ n, σ' r ≤ n)
    (inv : ∀ r ≤ n, σ (σ' r) = r) : largest (f ∘ σ) n = largest f n := by
  apply le_antisymm
  · show f (σ (first (f ∘ σ) n)) ≤ largest f n
    exact le_largest f n _ (hσ _ (first_le _ n))
  · show f (first f n) ≤ largest (f ∘ σ) n
    have := le_largest (f ∘ σ) n (σ' (first f n)) (hσ' _ (first_le _ n))
    simpa only [Function.comp, inv _ (first_le f n)] using this

/-! ## Sums and attention -/

theorem sum_comp {g : ℕ → ℤ} {n : ℕ} {σ σ' : ℕ → ℕ} (hσ : ∀ r ≤ n, σ r ≤ n) (hσ' : ∀ r ≤ n, σ' r ≤ n)
    (inv : ∀ r ≤ n, σ (σ' r) = r) (inv' : ∀ r ≤ n, σ' (σ r) = r) :
    ∑ r ∈ range (n + 1), g (σ r) = ∑ r ∈ range (n + 1), g r :=
  Finset.sum_nbij' σ σ' (fun a ha => by simp only [mem_range] at ha ⊢; have := hσ a (by omega); omega)
    (fun a ha => by simp only [mem_range] at ha ⊢; have := hσ' a (by omega); omega)
    (fun a ha => inv' a (by simp only [mem_range] at ha; omega)) (fun a ha => inv a (by simp only [mem_range] at ha; omega))
    (fun _ _ => rfl)

/-- **Attention reads keys 0 .. n alone.** -/
theorem attend_congr (A : Soft) (scale : ℤ) {S S' V V' : ℕ → ℤ} {n : ℕ} (hS : ∀ r ≤ n, S r = S' r)
    (hV : ∀ r ≤ n, V r = V' r) : A.attend scale S V n = A.attend scale S' V' n := by
  unfold Soft.attend
  rw [largest_congr hS]
  have e1 : ∑ r ∈ range (n + 1), A.weight (largest S' n - S r) = ∑ r ∈ range (n + 1), A.weight (largest S' n - S' r) :=
    sum_congr rfl fun r hr => by rw [hS r (by simp only [mem_range] at hr; omega)]
  have e2 : ∑ r ∈ range (n + 1), A.weight (largest S' n - S r) * V r = ∑ r ∈ range (n + 1), A.weight (largest S' n - S' r) * V' r :=
    sum_congr rfl fun r hr => by have := (mem_range.mp hr); rw [hS r (by omega), hV r (by omega)]
  simp only [e1, e2]

/-- **Attention is unchanged by any order of keys 0 .. n.** -/
theorem attend_comp (A : Soft) (scale : ℤ) (S V : ℕ → ℤ) {n : ℕ} {σ σ' : ℕ → ℕ} (hσ : ∀ r ≤ n, σ r ≤ n)
    (hσ' : ∀ r ≤ n, σ' r ≤ n) (inv : ∀ r ≤ n, σ (σ' r) = r) (inv' : ∀ r ≤ n, σ' (σ r) = r) :
    A.attend scale (S ∘ σ) (V ∘ σ) n = A.attend scale S V n := by
  unfold Soft.attend
  rw [largest_comp hσ hσ' inv]
  have e1 := sum_comp (g := fun r => A.weight (largest S n - S r)) hσ hσ' inv inv'
  have e2 := sum_comp (g := fun r => A.weight (largest S n - S r) * V r) hσ hσ' inv inv'
  simp only [Function.comp] at e1 e2 ⊢
  simp only [e1, e2]

/-! ## A turn's keys -/

/-- The absolute position of key r of a turn's query, in the circuit's order: the turn's own rows
0 .. τ (row 0 is position 0, row r > 0 is position P + r), then the past keys 1 .. P. -/
def turnPos (P τ r : ℕ) : ℕ := if r ≤ τ then (if r = 0 then 0 else P + r) else r - τ

/-- Its inverse: the circuit's key of an absolute position. -/
def turnIdx (P τ h : ℕ) : ℕ := if h = 0 then 0 else if h ≤ P then τ + h else h - P

theorem turnPos_le {P τ r : ℕ} (h : r ≤ τ + P) : turnPos P τ r ≤ τ + P := by unfold turnPos; split_ifs <;> omega
theorem turnIdx_le {P τ r : ℕ} (h : r ≤ τ + P) : turnIdx P τ r ≤ τ + P := by unfold turnIdx; split_ifs <;> omega
theorem turnPos_idx {P τ r : ℕ} (h : r ≤ τ + P) : turnPos P τ (turnIdx P τ r) = r := by
  unfold turnPos turnIdx; split_ifs <;> omega
theorem turnIdx_pos {P τ r : ℕ} (h : r ≤ τ + P) : turnIdx P τ (turnPos P τ r) = r := by
  unfold turnPos turnIdx; split_ifs <;> omega

/-- **A turn's attention is plain attention at its absolute position.** If the circuit's key r
(own rows, then past keys) has the score and value of position `turnPos P τ r`, then the turn's
attention at its own row τ is FlashProve 2's attention at position P + τ. -/
theorem turn_attend (A : Soft) (scale : ℤ) (S V : ℕ → ℤ) {Sc Vc : ℕ → ℤ} (P τ : ℕ)
    (hS : ∀ r ≤ τ + P, Sc r = S (turnPos P τ r)) (hV : ∀ r ≤ τ + P, Vc r = V (turnPos P τ r)) :
    A.attend scale Sc Vc (τ + P) = A.attend scale S V (P + τ) := by
  rw [attend_congr A scale (S' := S ∘ turnPos P τ) (V' := V ∘ turnPos P τ) hS hV, Nat.add_comm P τ]
  exact attend_comp A scale S V (fun r h => turnPos_le h) (fun r h => turnIdx_le h) (fun r h => turnPos_idx h)
    (fun r h => turnIdx_pos h)

/-- With no past (turn 0, P = 0) the circuit's order is the plain one. -/
theorem turnPos_zero (τ r : ℕ) (h : r ≤ τ) : turnPos 0 τ r = r := by unfold turnPos; split_ifs <;> omega

end KVSound.TurnAttend

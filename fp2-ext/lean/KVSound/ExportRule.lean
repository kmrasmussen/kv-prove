/- KVSound/ExportRule.lean: KV-Prove's export rule, in FlashProve 2's rule language, and what it forces.

   KV-Prove's planner (functions/ints/rules.py, the projection of each attention layer) adds, for a turn
   that exports its keys and values into a new committed stack, the rule

       F.rule(exported[f"{stack}/{layer}/{key}"] - export_mask * writes[key])      for key in "kv"

   where `export_mask` is the public tensor of functions/ints/session.py `export_mask`: by
   (card, slot, row) it is 1 at rows 1 .. real-1 of the session's (card, slot)s and 0 everywhere else.
   Row 0 is the session's position 0, whose k and v are the weights' own (R3), so no stack holds it.

   * `maskOf`, `maskData`: that public tensor and its entry in a batch's public data.
   * `exportRule`, `exportRules`: the rule, as `Spec.Rules` over the cells `"k"` / `"v"` of layer i
     (laid `[card, slot, row, head, pair, column]`, as FlashProve 2's `project` lays them) and a
     stack whose tensor names are a parameter `stk` (how the n-stack kernel names a KV stack is M1's
     choice, not fixed here).
   * `exported_eq`: at every good point, the stack's cell is the mask times the written cell, exactly
     (not just mod the prime), because entries are least residues (`Based`).
   * `export_forced`: so at every in-range index the stack holds the written k / v at the session's
     text rows and 0 at every other row (row 0, rows ≥ real, other slots): `export_row0`, `export_other`.

   The step from these cells to PR #50's `TurnExportEq` is in KVSound/ExportTurn.lean. -/
import KL.TenDeviceRules
import KL.IntsNorm

namespace KVSound.Export
open Finset Function KL KL.Spec
open KL.Nemotron (tok row vals_tok update_other)
open KL.Ints (Here)
open KL.Ten (Dims hA)
open KL.Llama (pA cA)

/-- session.py `export_mask`: 1 at rows 1 .. real-1 of the session's (card, slot)s, else 0. -/
def maskOf (rows : List (ℕ × ℕ)) (real : ℕ) : List ℕ → ℤ
  | [a, s, r] => if (a, s) ∈ rows ∧ 1 ≤ r ∧ r < real then 1 else 0
  | _ => 0

/-- The name of the public mask tensor. -/
def maskNm : Nm := ⟨.data, 0, "export_mask"⟩

/-- Its entry in a batch's public data: shape (cards, slots, positions), by largest index. -/
def maskData (B : Batch) (rows : List (ℕ × ℕ)) (real : ℕ) : Nm × List ℕ × (List ℕ → ℤ) :=
  (maskNm, [B.cards - 1, B.slots - 1, 32 * B.spans - 1], maskOf rows real)

variable [Dims]

/-- Where a stored k or v cell lives: `[card, slot, row, head, pair, column]`. -/
def kvIx (B : Batch) : List Ix := tok B [hA, pA, cA]

/-- **The export rule** (rules.py): the stack's cell minus the mask times the written cell. -/
def exportRule (B : Batch) (stk : String → Nm) (i : ℕ) (key : String) : Ex :=
  .leaf (stk key) (kvIx B) - .leaf maskNm B.token * .leaf ⟨.cell, i, key⟩ (kvIx B)

/-- The export rules of layer i, for k and v. -/
def exportRules (B : Batch) (stk : String → Nm) (i : ℕ) : Rules :=
  { zero := ["k", "v"].map (exportRule B stk i) }

theorem maskOf_mem {rows : List (ℕ × ℕ)} {real : ℕ} (l : List ℕ) : maskOf rows real l = 0 ∨ maskOf rows real l = 1 := by
  unfold maskOf; split
  · split_ifs <;> simp
  · simp

/-- Two least residues equal mod the prime are equal. -/
theorem eq_of_prime_dvd {x y : ℤ} (hx : 2 * |x| < prime) (hy : 2 * |y| < prime) (h : prime ∣ x - y) : x = y := by
  have : |x - y| < prime := by
    have := abs_sub x y; linarith [abs_nonneg x, abs_nonneg y]
  exact sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd h this)

variable {B : Batch} {D : Data} {W : World} {e : Env} {stk : String → Nm} {i : ℕ} {rows : List (ℕ × ℕ)} {real : ℕ}

/-- **At one good point**, the stack's cell is exactly the mask times the written cell. -/
theorem exported_eq (hsp : 0 < B.spans) (hB : Based D W) (hD : maskData B rows real ∈ D) (h : (exportRules B stk i).At W e)
    {a s t : ℕ} (H : Here B a s t e) {key : String} (hk : key ∈ ["k", "v"]) :
    W (stk key) (vals e (kvIx B)) = maskOf rows real [a, s, t] * W ⟨.cell, i, key⟩ (vals e (kvIx B)) := by
  have z := h.zero _ (List.mem_map.2 ⟨key, hk, rfl⟩)
  have hm : W maskNm (vals e B.token) = maskOf rows real [a, s, t] := by
    have c : e B.card ≤ B.cards - 1 := H.ok B.card
    have sl : e B.slot ≤ B.slots - 1 := H.ok B.slot
    have sp : e B.span ≤ B.spans - 1 := H.ok B.span
    have po : e KL.Spec.pos ≤ 31 := H.ok KL.Spec.pos
    have r : 32 * e B.span + e KL.Spec.pos = t := H.row
    rw [H.card] at c; rw [H.slot] at sl
    have q := hB.data _ hD (vals e B.token) (by
      rw [H.token]; refine .cons c (.cons sl (.cons ?_ .nil)); omega)
    simp only [maskData] at q; rw [q, H.token]
  simp only [exportRule, Ex.val_sub, Ex.val_mul, Ex.val, hm] at z
  rcases maskOf_mem (rows := rows) (real := real) [a, s, t] with m | m <;> rw [m] at z ⊢
  · simpa using eq_of_prime_dvd (hB.small _ _) (by rw [abs_zero, mul_zero]; unfold prime; norm_num) (by simpa using z)
  · simpa using eq_of_prime_dvd (hB.small _ _) (hB.small _ _) (by simpa using z)

/-- A good point at card a, slot s, row r, head h, pair p, column c. -/
theorem here_at (hsp : 0 < B.spans) {a s r h p c : ℕ} (ha : a < B.cards) (hs : s < B.slots) (hr : r < 32 * B.spans)
    (hh : h < Dims.heads) (hp : p < 2) (hc : c < 64) :
    ∃ e, Here B a s r e ∧ vals e (kvIx B) = [a, s, r, h, p, c] := by
  let e₀ : Env := update (update (fun _ => 0) B.card a) B.slot s
  have o₀ : Ok e₀ := (ok_zero.update (by simp [Batch.card]; omega)).update (by simp [Batch.slot]; omega)
  have H₀ : Here B a s 0 e₀ := ⟨o₀, by simp [e₀, Batch.card, Batch.slot], by simp [e₀],
    by simp [e₀, KL.Nemotron.row, Batch.card, Batch.slot, Batch.span, KL.Spec.pos]⟩
  obtain ⟨e₁, H₁⟩ := H₀.move hr
  have H₂ := ((H₁.update hA (i := h) (by simp; omega)).update pA (i := p) (by simp; omega)).update cA (i := c) (by simp; omega)
  refine ⟨_, H₂, ?_⟩
  rw [kvIx, H₂.tok]; simp

/-- **The export rule forces the stack**: at every in-range index, the stack holds the written k / v
    at the session's text rows (its (card, slot)s, rows 1 .. real-1) and 0 at every other row. -/
theorem export_forced (hsp : 0 < B.spans) (hB : Based D W) (hD : maskData B rows real ∈ D) (hR : (exportRules B stk i).Hold W)
    {a s r h p c : ℕ} (ha : a < B.cards) (hs : s < B.slots) (hr : r < 32 * B.spans) (hh : h < Dims.heads) (hp : p < 2) (hc : c < 64)
    {key : String} (hk : key ∈ ["k", "v"]) :
    W (stk key) [a, s, r, h, p, c] = if (a, s) ∈ rows ∧ 1 ≤ r ∧ r < real then W ⟨.cell, i, key⟩ [a, s, r, h, p, c] else 0 := by
  obtain ⟨e, H, he⟩ := here_at hsp ha hs hr hh hp hc
  have := exported_eq hsp hB hD (hR e H.ok) H hk
  rw [he] at this; rw [this]; simp only [maskOf]; split_ifs <;> simp

/-- At the session's text rows the stack is the written cell. -/
theorem export_text (hsp : 0 < B.spans) (hB : Based D W) (hD : maskData B rows real ∈ D) (hR : (exportRules B stk i).Hold W)
    {a s r h p c : ℕ} (ha : a < B.cards) (hs : s < B.slots) (hr : r < 32 * B.spans) (hh : h < Dims.heads) (hp : p < 2) (hc : c < 64)
    {key : String} (hk : key ∈ ["k", "v"]) (has : (a, s) ∈ rows) (h1 : 1 ≤ r) (hreal : r < real) :
    W (stk key) [a, s, r, h, p, c] = W ⟨.cell, i, key⟩ [a, s, r, h, p, c] := by
  rw [export_forced hsp hB hD hR ha hs hr hh hp hc hk, if_pos ⟨has, h1, hreal⟩]

/-- Row 0 (R3) is never exported. -/
theorem export_row0 (hsp : 0 < B.spans) (hB : Based D W) (hD : maskData B rows real ∈ D) (hR : (exportRules B stk i).Hold W)
    {a s h p c : ℕ} (ha : a < B.cards) (hs : s < B.slots) (hh : h < Dims.heads) (hp : p < 2) (hc : c < 64)
    {key : String} (hk : key ∈ ["k", "v"]) : W (stk key) [a, s, 0, h, p, c] = 0 := by
  rw [export_forced hsp hB hD hR ha hs (by omega) hh hp hc hk, if_neg fun ⟨_, h1, _⟩ => by omega]

/-- Nor any row that is not the session's text: another (card, slot), or a row ≥ real. -/
theorem export_other (hsp : 0 < B.spans) (hB : Based D W) (hD : maskData B rows real ∈ D) (hR : (exportRules B stk i).Hold W)
    {a s r h p c : ℕ} (ha : a < B.cards) (hs : s < B.slots) (hr : r < 32 * B.spans) (hh : h < Dims.heads) (hp : p < 2) (hc : c < 64)
    {key : String} (hk : key ∈ ["k", "v"]) (hn : (a, s) ∉ rows ∨ real ≤ r) : W (stk key) [a, s, r, h, p, c] = 0 := by
  rw [export_forced hsp hB hD hR ha hs hr hh hp hc hk, if_neg fun ⟨m, _, l⟩ => hn.elim (fun n => n m) fun q => by omega]

end KVSound.Export

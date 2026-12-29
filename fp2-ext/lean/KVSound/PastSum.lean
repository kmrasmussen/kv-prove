/- KVSound/PastSum.lean: a query row's sums over the past's tiles, which lie on an axis of their own
   (T5's layout a', `past_tile`), beside FlashProve 2's tile axis and its causal triangle.

   FlashProve 2's `sum_seen` / `sum_in_row` (KL/IntsAttend.lean) sum a row's own keys over the triangle
   of tiles: a row sees its keys up to itself. A past stack's keys come before every row of the turn, so
   on `past_tile` there is no triangle: every key of every past stack is summed. Keys that are not text
   (the rows past a turn's end, and key 0) are hidden by the summand (T5's `past_later`), not here.

   * `place` / `decode`: T5's order of past tiles (session.past_tiles): by stack j, then query span s,
     then key span r of the stack; `decode` is its inverse, and past the last tile it names no stack.
   * `pastTriangle j`: the public map from a past tile to (query span, key span of stack j), 1 on the
     tiles of stack j alone (rules.py's `past_triangle`); `pastInRow`: a past tile's query span
     (rules.py's `past_tile_row`).
   * `past_sum_seen`: over [past_tile, past_j, key], `pastTriangle j * x` sums x over all 32·n_j keys of
     stack j: the analogue of `sum_seen`, with no triangle.
   * `past_sum_in_row`: over [past_tile, key], `pastInRow * x` sums x over every key of every stack:
     the analogue of `sum_in_row`.
   * `past_sum_seen_here` / `past_sum_in_row_here`: the same at FlashProve 2's `Here`, as `sum_seen`
     takes it. -/
import KL.IntsAttend

namespace KVSound.PastSum
open Finset Function KL KL.Spec KL.Nemotron
set_option linter.unusedSectionVars false

/-! ## The order of the past's tiles -/

/-- The past tile of stack j, query span s and key span r, for S query spans and stacks of `ns` key
spans: by j, then s, then r (session.past_tiles). -/
def place (S : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ
  | [], _, _, _ => 0
  | n :: _, 0, s, r => s * n + r
  | n :: ns, j + 1, s, r => S * n + place S ns j s r

/-- A past tile's (stack, query span, key span). Past the last tile: the number of stacks, and S. -/
def decode (S : ℕ) : List ℕ → ℕ → ℕ × ℕ × ℕ
  | [], _ => (0, S, 0)
  | n :: ns, p => if p < S * n then (0, p / n, p % n) else
      let q := decode S ns (p - S * n); (q.1 + 1, q.2.1, q.2.2)

variable {S : ℕ}

theorem place_lt : ∀ {ns : List ℕ} {j s r}, j < ns.length → s < S → r < ns.getD j 0 → place S ns j s r < S * ns.sum
  | [], _, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n :: ns, 0, s, r, _, hs, hr => by
    simp only [List.getD_cons_zero] at hr
    simp only [place, List.sum_cons, Nat.mul_add]
    have : (s + 1) * n ≤ S * n := Nat.mul_le_mul_right _ hs
    rw [add_mul, one_mul] at this
    generalize s * n = a at *; generalize S * n = b at *; generalize S * ns.sum = c at *
    omega
  | n :: ns, j + 1, s, r, hj, hs, hr => by
    simp only [List.getD_cons_succ] at hr
    simp only [place, List.sum_cons, Nat.mul_add]
    have := place_lt (ns := ns) (Nat.lt_of_succ_lt_succ hj) hs hr
    omega

theorem decode_place : ∀ {ns : List ℕ} {j s r}, j < ns.length → s < S → r < ns.getD j 0 → decode S ns (place S ns j s r) = (j, s, r)
  | [], _, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n :: ns, 0, s, r, _, hs, hr => by
    simp only [List.getD_cons_zero] at hr
    have : (s + 1) * n ≤ S * n := Nat.mul_le_mul_right _ hs
    have hn : 0 < n := by omega
    simp only [place, decode]
    rw [if_pos (by rw [add_mul, one_mul] at this; generalize s * n = a at *; generalize S * n = b at *; omega)]
    simp only [Prod.mk.injEq, true_and]
    refine ⟨?_, ?_⟩
    · rw [mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hr, add_zero]
    · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  | n :: ns, j + 1, s, r, hj, hs, hr => by
    simp only [List.getD_cons_succ] at hr
    simp only [place, decode]
    rw [if_neg (by omega), Nat.add_sub_cancel_left, decode_place (Nat.lt_of_succ_lt_succ hj) hs hr]

theorem place_decode : ∀ {ns : List ℕ} {p}, p < S * ns.sum →
    (decode S ns p).1 < ns.length ∧ (decode S ns p).2.1 < S ∧ (decode S ns p).2.2 < ns.getD (decode S ns p).1 0 ∧
      place S ns (decode S ns p).1 (decode S ns p).2.1 (decode S ns p).2.2 = p
  | [], p, h => by simp at h
  | n :: ns, p, h => by
    by_cases c : p < S * n
    · have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at c)
      simp only [decode, if_pos c, List.length_cons, List.getD_cons_zero, place]
      refine ⟨Nat.succ_pos _, ?_, Nat.mod_lt _ hn, Nat.div_add_mod' p n⟩
      exact (Nat.div_lt_iff_lt_mul hn).2 c
    · simp only [List.sum_cons, Nat.mul_add] at h
      have := place_decode (ns := ns) (p := p - S * n) (by omega)
      simp only [decode, if_neg c, List.length_cons, List.getD_cons_succ, place]
      omega

theorem decode_beyond : ∀ {ns : List ℕ} {p}, S * ns.sum ≤ p → decode S ns p = (ns.length, S, 0)
  | [], _, _ => rfl
  | n :: ns, p, h => by
    simp only [List.sum_cons, Nat.mul_add] at h
    simp only [decode, if_neg (show ¬ p < S * n by omega), decode_beyond (ns := ns) (p := p - S * n) (by omega), List.length_cons]

/-- Of the tiles under M, the one of stack j, query span s and key span r, if there is one. -/
theorem pick {ns : List ℕ} {M} (hM : S * ns.sum ≤ M) {s} (hs : s < S) (y : ℕ → ℤ) (j r : ℕ) :
    ∑ p ∈ range M, (if decode S ns p = (j, s, r) then y p else 0) = if j < ns.length ∧ r < ns.getD j 0 then y (place S ns j s r) else 0 := by
  split_ifs with c
  · rw [sum_eq_single (place S ns j s r)]
    · rw [if_pos (decode_place c.1 hs c.2)]
    · intro p hp ne
      rw [if_neg]
      intro q
      by_cases v : p < S * ns.sum
      · exact ne (by have := (place_decode (ns := ns) v).2.2.2; rw [q] at this; exact this.symm)
      · rw [decode_beyond (not_lt.1 v)] at q
        simp only [Prod.mk.injEq] at q
        omega
    · intro m; exact absurd (mem_range.2 ((place_lt c.1 hs c.2).trans_le hM)) m
  · refine sum_eq_zero fun p _ => if_neg fun q => c ?_
    by_cases v : p < S * ns.sum
    · have := place_decode (ns := ns) v
      rw [q] at this
      exact ⟨this.1, this.2.2.1⟩
    · rw [decode_beyond (not_lt.1 v)] at q
      simp only [Prod.mk.injEq] at q
      omega

/-- A tile's query span is s just when it is the tile of some stack j and key span r for s. -/
theorem row_split {ns : List ℕ} {s} (hs : s < S) (p : ℕ) :
    (if (decode S ns p).2.1 = s then (1 : ℤ) else 0) = ∑ j ∈ range ns.length, ∑ r ∈ range (ns.getD j 0), if decode S ns p = (j, s, r) then 1 else 0 := by
  by_cases v : p < S * ns.sum
  · have d := place_decode (ns := ns) v
    generalize hq : decode S ns p = q at d
    obtain ⟨j₀, s₀, r₀⟩ := q
    simp only at d
    rw [sum_eq_single j₀, sum_eq_single r₀]
    · simp [eq_comm]
    · intro r _ ne; rw [if_neg]; simp only [Prod.mk.injEq]; omega
    · intro m; exact absurd (mem_range.2 d.2.2.1) m
    · intro j _ ne; refine sum_eq_zero fun r _ => if_neg ?_; simp only [Prod.mk.injEq]; omega
    · intro m; exact absurd (mem_range.2 d.1) m
  · rw [decode_beyond (not_lt.1 v)]
    simp only [Prod.mk.injEq]
    rw [if_neg (by omega)]
    refine (sum_eq_zero fun j m => sum_eq_zero fun r _ => if_neg ?_).symm
    have := mem_range.1 m; omega

/-! ## The past's public maps, and the sums over them -/

/-- The name of stack j's map (rules.py's `past_triangle` of stack j). -/
def triName (j : ℕ) : String := "past_triangle/" ++ toString j
/-- Stack j's map: 1 at (past tile, query span, key span of stack j) when the tile is that of stack j,
the span and the key span; 0 on the other stacks' tiles. -/
def triData (B : Batch) (ns : List ℕ) (pt u : Var) (j : ℕ) : Nm × List ℕ × (List ℕ → ℤ) :=
  (⟨.data, 0, triName j⟩, tops [pt, B.span, u], fun l => if decode B.spans ns (l.getD 0 0) = (j, l.getD 1 0, l.getD 2 0) then 1 else 0)
/-- A past tile's query span (rules.py's `past_tile_row`). -/
def rowData (B : Batch) (ns : List ℕ) (pt : Var) : Nm × List ℕ × (List ℕ → ℤ) :=
  (⟨.data, 0, "past_tile_row"⟩, tops [pt, B.span], fun l => if (decode B.spans ns (l.getD 0 0)).2.1 = l.getD 1 0 then 1 else 0)
/-- The past's public tensors, for stacks of `ns` key spans on the axes `us j`. -/
def pastData (B : Batch) (ns : List ℕ) (pt : Var) (us : ℕ → Var) : Data :=
  rowData B ns pt :: (List.range ns.length).map fun j => triData B ns pt (us j) j
def pastTriangle (B : Batch) (pt u : Var) (j : ℕ) : Ex := datum (triName j) [pt, B.span, u]
def pastInRow (B : Batch) (pt : Var) : Ex := datum "past_tile_row" [pt, B.span]

/-- The axes: past_tile holds every past tile, past_j every key span of stack j, and they are on
names of their own, apart from the token's (card, slot, span, pos) and the key's. -/
structure Axes (B : Batch) (ns : List ℕ) (pt : Var) (us : ℕ → Var) : Prop where
  tiles : B.spans * ns.sum ≤ pt.top + 1
  keys : ∀ j < ns.length, ns.getD j 0 ≤ (us j).top + 1
  pt_name : 4 ≤ pt.name ∧ pt.name ≠ 5
  u_name : ∀ j, 4 ≤ (us j).name ∧ (us j).name ≠ 5 ∧ (us j).name ≠ pt.name

/-- The place of the key k of key span r of stack j, on its past tile for the same query. -/
def atPast (B : Batch) (ns : List ℕ) (pt u : Var) (e : Env) (j r k : ℕ) : Env :=
  update (update (update e pt (place B.spans ns j (e B.span) r)) u r) Axis.key k
/-- The same, without the stack's own key span axis (as `past_tile_row` reads it). -/
def atPastRow (B : Batch) (ns : List ℕ) (pt : Var) (e : Env) (j r k : ℕ) : Env :=
  update (update e pt (place B.spans ns j (e B.span) r)) Axis.key k

variable {B : Batch} {ns : List ℕ} {pt : Var} {us : ℕ → Var} {W : World} {e : Env}

theorem mem_tri {j} (hj : j < ns.length) : triData B ns pt (us j) j ∈ pastData B ns pt us :=
  List.mem_cons_of_mem _ (List.mem_map.2 ⟨j, mem_range.2 hj, rfl⟩)

/-- **The past's keys of stack j**, all of them: no triangle. The analogue of FlashProve 2's `sum_seen`. -/
theorem past_sum_seen (A : Axes B ns pt us) (hW : Based (pastData B ns pt us) W) (he : Ok e) (hs : e B.span < B.spans) {j} (hj : j < ns.length)
    {x : Ex} {f : ℕ → ℤ} (hx : ∀ r < ns.getD j 0, ∀ k < 32, x.val W (atPast B ns pt (us j) e j r k) = f (32 * r + k)) :
    ((pastTriangle B pt (us j) j * x).sums [pt, us j, Axis.key]).val W e = ∑ ρ ∈ range (32 * ns.getD j 0), f ρ := by
  obtain ⟨p4, p5⟩ := A.pt_name
  obtain ⟨u4, u5, up⟩ := A.u_name j
  have tri : ∀ p ∈ range (pt.top + 1), ∀ r ∈ range ((us j).top + 1), ∀ k ∈ range (Axis.key.top + 1),
      (pastTriangle B pt (us j) j).val W (update (update (update e pt p) (us j) r) Axis.key k) = if decode B.spans ns p = (j, e B.span, r) then 1 else 0 := by
    intro p hp r hr k hk
    have ok := ((he.update (Nat.lt_succ_iff.1 (mem_range.1 hp))).update (Nat.lt_succ_iff.1 (mem_range.1 hr))).update (Nat.lt_succ_iff.1 (mem_range.1 hk))
    have v1 : update (update (update e pt p) (us j) r) Axis.key k pt = p := by
      rw [update_other (by simpa using p5), update_other (Ne.symm up), update_self]
    have v2 : update (update (update e pt p) (us j) r) Axis.key k B.span = e B.span := by
      rw [update_other (by simp), update_other (by simp; omega), update_other (by simp; omega)]
    have v3 : update (update (update e pt p) (us j) r) Axis.key k (us j) = r := by
      rw [update_other (by simpa using u5), update_self]
    rw [pastTriangle, hW.datum ok (mem_tri hj)]
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, v1, v2, v3]
  simp only [Ex.sums_cons, Ex.sums_nil, Ex.val_sum, Ex.val_mul]
  have step : ∀ r ∈ range ((us j).top + 1), ∑ p ∈ range (pt.top + 1), ∑ k ∈ range (Axis.key.top + 1),
      (pastTriangle B pt (us j) j).val W (update (update (update e pt p) (us j) r) Axis.key k) * x.val W (update (update (update e pt p) (us j) r) Axis.key k) =
      if r < ns.getD j 0 then ∑ k ∈ range 32, f (32 * r + k) else 0 := by
    intro r hr
    refine sum_comm.trans ?_
    have pk : ∀ k ∈ range (Axis.key.top + 1), ∑ p ∈ range (pt.top + 1),
        (pastTriangle B pt (us j) j).val W (update (update (update e pt p) (us j) r) Axis.key k) * x.val W (update (update (update e pt p) (us j) r) Axis.key k) =
        if j < ns.length ∧ r < ns.getD j 0 then x.val W (update (update (update e pt (place B.spans ns j (e B.span) r)) (us j) r) Axis.key k) else 0 := by
      intro k hk
      have := pick A.tiles hs (fun p => x.val W (update (update (update e pt p) (us j) r) Axis.key k)) j r
      refine (sum_congr rfl fun p hp => ?_).trans this
      rw [tri p hp r hr k hk, boole_mul]
    rw [sum_congr rfl pk]
    by_cases c : r < ns.getD j 0
    · rw [if_pos c]
      refine sum_congr (by simp) fun k hk => ?_
      rw [if_pos ⟨hj, c⟩]
      exact hx r c k (by simpa using hk)
    · rw [if_neg c]
      exact sum_eq_zero fun k _ => if_neg fun q => c q.2
  refine sum_comm.trans ?_
  rw [sum_congr rfl step, ← sum_filter]
  have fl : (range ((us j).top + 1)).filter (fun r => r < ns.getD j 0) = range (ns.getD j 0) := by
    ext r; simp only [mem_filter, mem_range]; have := A.keys j hj; omega
  rw [fl, show 32 * ns.getD j 0 = ns.getD j 0 * 32 from mul_comm _ _, sum_range_mul]

/-- **The past's keys of every stack**, for a row: the analogue of FlashProve 2's `sum_in_row`. -/
theorem past_sum_in_row (A : Axes B ns pt us) (hW : Based (pastData B ns pt us) W) (he : Ok e) (hs : e B.span < B.spans)
    {x : Ex} {f : ℕ → ℕ → ℤ} (hx : ∀ j < ns.length, ∀ r < ns.getD j 0, ∀ k < 32, x.val W (atPastRow B ns pt e j r k) = f j (32 * r + k)) :
    ((pastInRow B pt * x).sums [pt, Axis.key]).val W e = ∑ j ∈ range ns.length, ∑ ρ ∈ range (32 * ns.getD j 0), f j ρ := by
  obtain ⟨p4, p5⟩ := A.pt_name
  have row : ∀ p ∈ range (pt.top + 1), ∀ k ∈ range (Axis.key.top + 1),
      (pastInRow B pt).val W (update (update e pt p) Axis.key k) = if (decode B.spans ns p).2.1 = e B.span then 1 else 0 := by
    intro p hp k hk
    have ok := (he.update (Nat.lt_succ_iff.1 (mem_range.1 hp))).update (Nat.lt_succ_iff.1 (mem_range.1 hk))
    have v1 : update (update e pt p) Axis.key k pt = p := by rw [update_other (by simpa using p5), update_self]
    have v2 : update (update e pt p) Axis.key k B.span = e B.span := by rw [update_other (by simp), update_other (by simp; omega)]
    rw [pastInRow, hW.datum ok (List.mem_cons_self ..)]
    simp only [rowData, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, v1, v2]
  simp only [Ex.sums_cons, Ex.sums_nil, Ex.val_sum, Ex.val_mul]
  refine sum_comm.trans ?_
  have pk : ∀ k ∈ range (Axis.key.top + 1), ∑ p ∈ range (pt.top + 1),
      (pastInRow B pt).val W (update (update e pt p) Axis.key k) * x.val W (update (update e pt p) Axis.key k) =
      ∑ j ∈ range ns.length, ∑ r ∈ range (ns.getD j 0), x.val W (update (update e pt (place B.spans ns j (e B.span) r)) Axis.key k) := by
    intro k hk
    calc _ = ∑ p ∈ range (pt.top + 1), ∑ j ∈ range ns.length, ∑ r ∈ range (ns.getD j 0),
          (if decode B.spans ns p = (j, e B.span, r) then x.val W (update (update e pt p) Axis.key k) else 0) :=
          sum_congr rfl fun p hp => by
            rw [row p hp k hk, row_split hs, sum_mul]
            exact sum_congr rfl fun j _ => by rw [sum_mul]; exact sum_congr rfl fun r _ => boole_mul _ _
      _ = ∑ j ∈ range ns.length, ∑ r ∈ range (ns.getD j 0), ∑ p ∈ range (pt.top + 1),
          (if decode B.spans ns p = (j, e B.span, r) then x.val W (update (update e pt p) Axis.key k) else 0) :=
          sum_comm.trans (sum_congr rfl fun j _ => sum_comm)
      _ = _ := sum_congr rfl fun j hj => sum_congr rfl fun r hr => by
          have := pick A.tiles hs (fun p => x.val W (update (update e pt p) Axis.key k)) j r
          rw [this, if_pos ⟨mem_range.1 hj, mem_range.1 hr⟩]
  rw [sum_congr rfl pk]
  refine sum_comm.trans (sum_congr rfl fun j hj => sum_comm.trans ?_)
  rw [show 32 * ns.getD j 0 = ns.getD j 0 * 32 from mul_comm _ _, sum_range_mul]
  exact sum_congr rfl fun r hr => sum_congr (by simp) fun k hk => hx j (mem_range.1 hj) r (mem_range.1 hr) k (by simpa using hk)

section
variable [Reach] {a s t : ℕ}
/-- `past_sum_seen` at FlashProve 2's `Here`, as `sum_seen` takes it. -/
theorem past_sum_seen_here (hB : B.tiled) (A : Axes B ns pt us) (hW : Based (pastData B ns pt us) W) (h : Ints.Here B a s t e) {j} (hj : j < ns.length)
    {x : Ex} {f : ℕ → ℤ} (hx : ∀ r < ns.getD j 0, ∀ k < 32, x.val W (atPast B ns pt (us j) e j r k) = f (32 * r + k)) :
    ((pastTriangle B pt (us j) j * x).sums [pt, us j, Axis.key]).val W e = ∑ ρ ∈ range (32 * ns.getD j 0), f ρ :=
  past_sum_seen A hW h.ok (h.span hB).1 hj hx
/-- `past_sum_in_row` at FlashProve 2's `Here`, as `sum_in_row` takes it. -/
theorem past_sum_in_row_here (hB : B.tiled) (A : Axes B ns pt us) (hW : Based (pastData B ns pt us) W) (h : Ints.Here B a s t e)
    {x : Ex} {f : ℕ → ℕ → ℤ} (hx : ∀ j < ns.length, ∀ r < ns.getD j 0, ∀ k < 32, x.val W (atPastRow B ns pt e j r k) = f j (32 * r + k)) :
    ((pastInRow B pt * x).sums [pt, Axis.key]).val W e = ∑ j ∈ range ns.length, ∑ ρ ∈ range (32 * ns.getD j 0), f j ρ :=
  past_sum_in_row A hW h.ok (h.span hB).1 hx
end

end KVSound.PastSum

#print axioms KVSound.PastSum.pick
#print axioms KVSound.PastSum.row_split
#print axioms KVSound.PastSum.past_sum_seen
#print axioms KVSound.PastSum.past_sum_in_row
#print axioms KVSound.PastSum.past_sum_seen_here
#print axioms KVSound.PastSum.past_sum_in_row_here

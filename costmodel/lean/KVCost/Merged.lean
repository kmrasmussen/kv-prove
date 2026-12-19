import KVCost.Session

/-!
# The merged design: Bentley–Saxe KV blocks (lane CM, design §10)

**Statements about the cost MODEL only**, like `Session.lean`.

The committed design (DESIGN-KV-LAYER-FP2.md §10) merges KV blocks like a binary counter
(Bentley–Saxe): after `t` turns the client holds one block per 1-bit of `t`, so
**incremental** turn `t` (0-indexed) opens `pop t ≤ ⌊log₂ t⌋ + 1` blocks instead of `t`.
A merge proves `C_m = C_a ‖ C_b` over the merged rows at `h` per row. Every aligned window
of `2^j` turns (`j ≥ 1`) that is complete by the end of the session is merged exactly once
(at the turn that completes it), so the session's merged rows are
`mergeRows c N = Σ_{j=1}^{⌊log₂ N⌋} Σ_{w < N / 2^j} (P_{(w+1)2^j} − P_{w 2^j})`.
(The per-turn attribution of these merges is in `model.py`, checked equal numerically.)

Proved: `pop_le_lg` / `stackReads_le` (stack reads are `O(N log N)` per session),
`mergeRows_le` (merged rows `≤ P_N · ⌊log₂ N⌋ ≤ P_N · (⌊log₂ N⌋ + 1)`),
`incM_eq_postHoc_add_tax` (exact tax of **incremental** over **post-hoc single-shot**),
`incM_tax_bound` (that tax bounded by `N·F + e·P_N + f·ΣP_t + g·N(⌊log₂ N⌋+1) + h·P_N(⌊log₂ N⌋+1)`).
-/

namespace KVCost

/-- `⌊log₂ n⌋` (0 for `n < 2`). -/
def lg (n : Nat) : Nat := if n < 2 then 0 else lg (n / 2) + 1
termination_by n
decreasing_by omega

/-- Number of 1-bits: blocks held after `n` turns under Bentley–Saxe merging. -/
def pop (n : Nat) : Nat := if n = 0 then 0 else n % 2 + pop (n / 2)
termination_by n
decreasing_by omega

theorem lg_mono : ∀ n m : Nat, m ≤ n → lg m ≤ lg n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro m hm
    rw [lg.eq_def (n := m), lg.eq_def (n := n)]
    by_cases h1 : m < 2
    · simp [h1]
    · have h2 : ¬ n < 2 := by omega
      simp only [h1, h2, if_false]
      have := ih (n / 2) (by omega) (m / 2) (by omega)
      omega

theorem pop_le_lg : ∀ n : Nat, 1 ≤ n → pop n ≤ lg n + 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    rw [pop.eq_def, lg.eq_def]
    by_cases h1 : n < 2
    · have : n = 1 := by omega
      subst this; simp [pop.eq_def]
    · have hn0 : n ≠ 0 := by omega
      simp only [hn0, h1, if_false]
      have := ih (n / 2) (by omega) (by omega)
      have : n % 2 ≤ 1 := by omega
      omega

theorem sumTo_le_mul (h : Nat → Nat) (B : Nat) :
    ∀ N, (∀ t, t < N → h t ≤ B) → sumTo h N ≤ N * B := by
  intro N
  induction N with
  | zero => intro _; simp [sumTo]
  | succ n ih =>
    intro hb
    simp only [sumTo]
    have := ih (fun t ht => hb t (by omega))
    have := hb n (by omega)
    rw [Nat.succ_mul]; omega

/-- Blocks opened over a session by **incremental** turns under merging. -/
def stackReads (N : Nat) : Nat := sumTo pop N

/-- `O(N log N)`: at most `N·(⌊log₂ N⌋ + 1)` block openings per session
    (vs `N(N-1)/2` without merging, `kv_session_const`). -/
theorem stackReads_le (N : Nat) : stackReads N ≤ N * (lg N + 1) := by
  apply sumTo_le_mul
  intro t ht
  by_cases h0 : t = 0
  · subst h0; simp [pop.eq_def]
  · have := pop_le_lg t (by omega)
    have := lg_mono N t (by omega)
    omega

theorem pre_mono (c : Nat → Nat) : ∀ n m, m ≤ n → pre c m ≤ pre c n := by
  intro n
  induction n with
  | zero => intro m hm; have : m = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ k ih =>
    intro m hm
    by_cases h : m = k + 1
    · subst h; exact Nat.le_refl _
    · have := ih m (by omega); rw [pre_succ]; omega

/-- Rows of window `w` at level `j`: the turns `w·2^j … (w+1)·2^j − 1`. -/
def windowRows (c : Nat → Nat) (j w : Nat) : Nat := pre c ((w + 1) * 2 ^ j) - pre c (w * 2 ^ j)

/-- Rows merged at level `j` over a session of `N` turns (complete windows only). -/
def levelRows (c : Nat → Nat) (N j : Nat) : Nat := sumTo (windowRows c j) (N / 2 ^ j)

/-- Rows re-committed by merges over the session, levels `1 … ⌊log₂ N⌋`. -/
def mergeRows (c : Nat → Nat) (N : Nat) : Nat := sumTo (fun j => levelRows c N (j + 1)) (lg N)

theorem windows_telescope (c : Nat → Nat) (j : Nat) :
    ∀ M, sumTo (windowRows c j) M = pre c (M * 2 ^ j) := by
  intro M
  induction M with
  | zero => simp [sumTo, pre]
  | succ k ih =>
    simp only [sumTo, windowRows]
    have := pre_mono c ((k + 1) * 2 ^ j) (k * 2 ^ j) (Nat.mul_le_mul_right _ (by omega))
    omega

theorem levelRows_le (c : Nat → Nat) (N j : Nat) : levelRows c N j ≤ pre c N := by
  unfold levelRows
  rw [windows_telescope]
  exact pre_mono c N _ (Nat.div_mul_le_self N (2 ^ j))

/-- Each level re-commits at most the whole session once: merged rows `≤ P_N·⌊log₂ N⌋`. -/
theorem mergeRows_le_lg (c : Nat → Nat) (N : Nat) : mergeRows c N ≤ lg N * pre c N := by
  unfold mergeRows
  exact sumTo_le_mul _ _ _ (fun j _ => levelRows_le c N (j + 1))

/-- The bound the design states: merged rows `≤ P_N · (⌊log₂ N⌋ + 1)`. -/
theorem mergeRows_le (c : Nat → Nat) (N : Nat) : mergeRows c N ≤ pre c N * (lg N + 1) := by
  have := mergeRows_le_lg c N
  rw [Nat.mul_comm (pre c N), Nat.add_mul, Nat.one_mul]; omega

/-! ## Incremental under merging vs post-hoc single-shot -/

/-- KV work of merged **incremental** turn `t`: export, read, and `pop t` blocks opened. -/
def kvMTurn (u : Units) (c : Nat → Nat) (t : Nat) : Nat :=
  u.e * c t + u.f * pre c t + u.g * pop t

/-- Cumulative cost of a merged **incremental** session (merges charged at `h` per row). -/
def incMSession (u : Units) (c : Nat → Nat) (N : Nat) : Nat :=
  sumTo (fun t => u.F + u.a * c t + u.b * attnTurn c t + kvMTurn u c t) N + u.h * mergeRows c N

/-- Exact tax (model): merged incremental = post-hoc single-shot + `(N−1)·F` + KV + merges. -/
theorem incM_eq_postHoc_add_tax (u : Units) (c : Nat → Nat) (N : Nat) :
    incMSession u c N + u.F =
      postHoc u c N + N * u.F + sumTo (kvMTurn u c) N + u.h * mergeRows c N := by
  suffices hs : sumTo (fun t => u.F + u.a * c t + u.b * attnTurn c t + kvMTurn u c t) N + u.F =
      postHoc u c N + N * u.F + sumTo (kvMTurn u c) N by
    unfold incMSession; omega
  induction N with
  | zero => simp [postHoc, sumTo, pre, tri]
  | succ n ih =>
    simp only [sumTo] at ih ⊢
    have ht : tri (pre c (n + 1)) = tri (pre c n) + c n * pre c n + tri (c n) := by
      rw [pre_succ, tri_add]
    simp only [postHoc, attnTurn] at ih ⊢
    rw [ht, pre_succ]
    grind

theorem kvM_sum (u : Units) (c : Nat → Nat) (N : Nat) :
    sumTo (kvMTurn u c) N = u.e * pre c N + u.f * sumTo (pre c) N + u.g * stackReads N := by
  induction N with
  | zero => simp [sumTo, pre, stackReads]
  | succ n ih =>
    simp only [sumTo, kvMTurn, stackReads] at ih ⊢
    rw [pre_succ]; grind

/-- The tax of merged incremental over post-hoc single-shot, bounded term by term:
    `N·F + e·P_N + f·ΣP_t + g·N(⌊log₂ N⌋+1) + h·P_N(⌊log₂ N⌋+1)`. -/
theorem incM_tax_bound (u : Units) (c : Nat → Nat) (N : Nat) :
    incMSession u c N + u.F ≤
      postHoc u c N + N * u.F + u.e * pre c N + u.f * sumTo (pre c) N
        + u.g * (N * (lg N + 1)) + u.h * (pre c N * (lg N + 1)) := by
  have h1 := incM_eq_postHoc_add_tax u c N
  rw [kvM_sum] at h1
  have h2 := Nat.mul_le_mul_left u.g (stackReads_le N)
  have h3 := Nat.mul_le_mul_left u.h (mergeRows_le c N)
  omega

end KVCost

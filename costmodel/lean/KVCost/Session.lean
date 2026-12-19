/-!
# A cost model for one session of KV-Prove on FlashProve 2 (lane CM)

**Every theorem in this file is a statement about the analytical cost MODEL defined
below.** None of them is a statement about the prover, the verifier, a GPU, or a
measurement. The model counts abstract work units; whether the real system's time or
memory follows the model is an empirical question, answered (or not) by
`costmodel/calibrate.py` (toy measurements) and `costmodel/project.py` (labelled
projections). Nothing here instantiates the unit costs with calibrated numbers, and no
theorem is proved by `decide` on calibrated constants (see `CLAIMS.md` S17/A17 on
`origin/main` for why). The one `decide` below refutes a closed-form *formula*.

## The model

A session has `N` turns, 0-indexed `t = 0 … N-1`. Turn `t` appends `c t ≥ 0` tokens
(user message or tool output, plus the reply). The prefix before turn `t` is
`pre c t = c 0 + … + c (t-1)`, the paper's `P_t`.

Unit costs (`Units`):
* `F` fixed per FlashProve 2 batch (start, commit openings, PoW, the wipe …),
* `a` per token of token-local trace (projections, MLP/MoE, norms, head),
* `b` per causal query–key pair of attention (all layers and heads),
* `e` per exported token (its `2·L·d_kv` KV entries encoded, committed and tied),
* `f` per prefix token read, per turn (its `2·L·d_kv` entries folded/opened),
* `g` per KV stack opened, per turn (batch head, one Merkle opening per stack).

Three regimes, by name (`incTurn`, `reproveTurn`, `postHoc` in code):
* **incremental** (KV-Prove; this file is its no-merge ablation, `Merged.lean` the committed
  merged design): turn `t` proves its `c t` tokens, attention from them over
  `pre c t + c t` keys, exports them, and reads the `t` earlier stacks;
* **naive re-proving**: turn `t` proves the whole history `pre c (t+1)` from scratch with plain FP2;
* **post-hoc single-shot**: one FP2 proof of the whole session after it ends.

The verifier is modelled separately (`verTurn`): a base check `V0` per proof plus `v`
per KV stack named in the turn's head.

## What is proved (all about the model)
* `attn_telescope`: per-turn incremental attention sums to the post-hoc triangle, for
  arbitrary turn lengths.
* `inc_eq_postHoc_add_tax`: incremental = post-hoc + `(N-1)·F` + the KV terms, exactly.
* `postHoc_le_inc`, `postHoc_lt_inc`: post-hoc never does more proved work.
* `reprove_turn_decomp`, `reprove_session_decomp`: re-prove = incremental − KV terms +
  the re-proved prefix `a·P_t + b·tri P_t`, exactly; hence the crossover criteria
  `inc_turn_lt_reprove`, `inc_session_lt_reprove`, and for constant turns the explicit
  crossover turn `const_turn_crossover` / session length `const_session_crossover`.
* `trace_ratio_const`: re-prove trace = `(N+1)/2` × incremental trace (exact).
* `attn_ratio_const_exact`: the exact attention identity; `attn_ratio_lower`,
  `attn_ratio_upper` bracket the ratio between `(N+1)(2N+1)/(6N)` and `(1 + 1/(2c))`
  times that. `paper_attn_ratio_formula_wrong`: the draft's `(N+1)(2N+1)/(3N)` is off by 2.
* `kv_session_const`: the KV terms are `Θ(N c)` export + `Θ(N² c)` read + `Θ(N²)` stacks.
* `read_le_prefix_attn`: the read term is at most the prefix-attention term when
  `f ≤ b · min c`.
* `ver_session_const`: incremental verifier work is `N·V0 + v·N(N-1)/2`.
-/

namespace KVCost

/-! ## Counting functions -/

/-- Causal query–key pairs among `n` tokens (diagonal included): `Σ_{i<n} (i+1) = n(n+1)/2`. -/
def tri : Nat → Nat
  | 0 => 0
  | n + 1 => tri n + (n + 1)

/-- `sumTo h N = h 0 + … + h (N-1)`. -/
def sumTo (h : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo h n + h n

/-- Prefix length before turn `t`: `P_t = c 0 + … + c (t-1)`. -/
def pre (c : Nat → Nat) (t : Nat) : Nat := sumTo c t

/-- Constant turn length. -/
def cst (k : Nat) : Nat → Nat := fun _ => k

theorem two_tri (n : Nat) : 2 * tri n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [tri]; grind

/-- Splitting a causal triangle: `tri (m + n) = tri m + n·m + tri n`. -/
theorem tri_add (m n : Nat) : tri (m + n) = tri m + n * m + tri n := by
  induction n with
  | zero => simp [tri]
  | succ k ih => rw [← Nat.add_assoc]; simp only [tri]; grind

theorem pre_succ (c : Nat → Nat) (t : Nat) : pre c (t + 1) = pre c t + c t := rfl

theorem pre_cst (k t : Nat) : pre (cst k) t = t * k := by
  induction t with
  | zero => simp [pre, sumTo]
  | succ n ih => rw [pre_succ, ih]; simp [cst]; grind

theorem two_sumTo_id (N : Nat) : 2 * sumTo (fun t => t) N + N = N * N := by
  induction N with
  | zero => rfl
  | succ n ih => simp only [sumTo]; grind

/-! ## Unit costs and the three regimes -/

/-- Abstract unit costs of the model (see the module doc). -/
structure Units where
  F : Nat
  a : Nat
  b : Nat
  e : Nat
  f : Nat
  g : Nat
  /-- per KV row re-committed by a Bentley–Saxe merge (merged design, `Merged.lean`) -/
  h : Nat := 0

/-- Attention pairs proved by incremental turn `t`: `c_t·P_t + tri c_t`. -/
def attnTurn (c : Nat → Nat) (t : Nat) : Nat := c t * pre c t + tri (c t)

/-- KV-specific work of incremental turn `t`: export `e·c_t`, read `f·P_t`, `t` stacks `g·t`. -/
def kvTurn (u : Units) (c : Nat → Nat) (t : Nat) : Nat :=
  u.e * c t + u.f * pre c t + u.g * t

/-- Incremental (KV-Prove) turn `t`. -/
def incTurn (u : Units) (c : Nat → Nat) (t : Nat) : Nat :=
  u.F + u.a * c t + u.b * attnTurn c t + kvTurn u c t

/-- Re-proving turn `t`: the whole history `P_{t+1}` by plain FP2. -/
def reproveTurn (u : Units) (c : Nat → Nat) (t : Nat) : Nat :=
  u.F + u.a * pre c (t + 1) + u.b * tri (pre c (t + 1))

def incSession (u : Units) (c : Nat → Nat) (N : Nat) : Nat := sumTo (incTurn u c) N
def reproveSession (u : Units) (c : Nat → Nat) (N : Nat) : Nat := sumTo (reproveTurn u c) N

/-- One post-hoc FP2 proof of the whole session. -/
def postHoc (u : Units) (c : Nat → Nat) (N : Nat) : Nat :=
  u.F + u.a * pre c N + u.b * tri (pre c N)

/-! ## Incremental vs post-hoc -/

/-- Incremental attention telescopes to the post-hoc triangle, for any turn lengths. -/
theorem attn_telescope (c : Nat → Nat) (N : Nat) :
    sumTo (attnTurn c) N = tri (pre c N) := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [sumTo]
    rw [ih, pre_succ, tri_add, attnTurn]
    grind

/-- Exact live-gating tax (model): incremental = post-hoc + `(N-1)·F` + KV terms.
    Stated as `inc + F = postHoc + N·F + KV` to avoid truncated subtraction. -/
theorem inc_eq_postHoc_add_tax (u : Units) (c : Nat → Nat) (N : Nat) :
    incSession u c N + u.F = postHoc u c N + N * u.F + sumTo (kvTurn u c) N := by
  induction N with
  | zero => simp [incSession, postHoc, sumTo, pre, tri]
  | succ n ih =>
    simp only [incSession, sumTo] at ih ⊢
    have ht : tri (pre c (n + 1)) = tri (pre c n) + c n * pre c n + tri (c n) := by
      rw [pre_succ, tri_add]
    simp only [postHoc, incTurn, attnTurn] at ih ⊢
    rw [ht, pre_succ]
    grind

theorem postHoc_le_inc (u : Units) (c : Nat → Nat) (N : Nat) (hN : 1 ≤ N) :
    postHoc u c N ≤ incSession u c N := by
  have h := inc_eq_postHoc_add_tax u c N
  have : u.F ≤ N * u.F := Nat.le_mul_of_pos_left _ hN
  omega

/-- Post-hoc is strictly cheaper in proved work once there are two batches and `F ≥ 1`. -/
theorem postHoc_lt_inc (u : Units) (c : Nat → Nat) (N : Nat) (hN : 2 ≤ N) (hF : 1 ≤ u.F) :
    postHoc u c N < incSession u c N := by
  have h := inc_eq_postHoc_add_tax u c N
  have : 2 * u.F ≤ N * u.F := Nat.mul_le_mul_right _ hN
  omega

/-! ## Incremental vs re-proving -/

/-- Per turn: incremental + re-proved prefix = re-prove + KV terms. -/
theorem reprove_turn_decomp (u : Units) (c : Nat → Nat) (t : Nat) :
    incTurn u c t + (u.a * pre c t + u.b * tri (pre c t)) =
      reproveTurn u c t + kvTurn u c t := by
  simp only [incTurn, reproveTurn, attnTurn]
  rw [pre_succ, tri_add]
  grind

/-- Summed over the session. -/
theorem reprove_session_decomp (u : Units) (c : Nat → Nat) (N : Nat) :
    incSession u c N + sumTo (fun t => u.a * pre c t + u.b * tri (pre c t)) N =
      reproveSession u c N + sumTo (kvTurn u c) N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [incSession, reproveSession, sumTo] at ih ⊢
    have h := reprove_turn_decomp u c n
    omega

/-- Per-turn crossover criterion: incremental turn `t` is strictly cheaper than re-proving
    it iff its KV work is below the re-proved prefix work. -/
theorem inc_turn_lt_reprove (u : Units) (c : Nat → Nat) (t : Nat)
    (h : kvTurn u c t < u.a * pre c t + u.b * tri (pre c t)) :
    incTurn u c t < reproveTurn u c t := by
  have := reprove_turn_decomp u c t
  omega

theorem inc_turn_lt_reprove_iff (u : Units) (c : Nat → Nat) (t : Nat) :
    incTurn u c t < reproveTurn u c t ↔
      kvTurn u c t < u.a * pre c t + u.b * tri (pre c t) := by
  have := reprove_turn_decomp u c t
  omega

/-- On turn 0 re-proving is never more expensive: the turns differ by the export alone. -/
theorem first_turn (u : Units) (c : Nat → Nat) :
    incTurn u c 0 = reproveTurn u c 0 + u.e * c 0 := by
  have := reprove_turn_decomp u c 0
  simp [kvTurn, pre, sumTo, tri] at this
  omega

theorem inc_session_lt_reprove (u : Units) (c : Nat → Nat) (N : Nat)
    (h : sumTo (kvTurn u c) N < sumTo (fun t => u.a * pre c t + u.b * tri (pre c t)) N) :
    incSession u c N < reproveSession u c N := by
  have := reprove_session_decomp u c N
  omega

/-! ### Constant turn length: explicit crossovers -/

/-- Crossover turn (constant `c`). Write `a·c = f·c + g + D` (so `D` is the per-turn
    margin of re-proved trace over read and stack cost per unit of `t`). Every turn
    `t` with `e·c < t·D` is strictly cheaper incremental; i.e. from `t* = ⌊e·c/D⌋ + 1` on. -/
theorem const_turn_crossover (u : Units) (c t D : Nat)
    (hD : u.f * c + u.g + D = u.a * c) (hx : u.e * c < t * D) :
    incTurn u (cst c) t < reproveTurn u (cst c) t := by
  apply inc_turn_lt_reprove
  simp only [kvTurn, pre_cst, cst]
  have h1 : u.a * (t * c) = t * (u.a * c) := by grind
  have h2 : u.f * (t * c) = t * (u.f * c) := by grind
  rw [h1, h2, ← hD, Nat.mul_add, Nat.mul_add]
  grind

/-- Session crossover (constant `c`, `N+1` turns): if `2·e·c < N·D` (same `D`),
    the incremental session does strictly less proved work than re-proving. -/
theorem const_session_crossover (u : Units) (c N D : Nat)
    (hD : u.f * c + u.g + D = u.a * c) (hx : 2 * (u.e * c) < N * D) :
    incSession u (cst c) (N + 1) < reproveSession u (cst c) (N + 1) := by
  apply inc_session_lt_reprove
  -- closed forms of both sides, ×2
  have hkv : ∀ M, 2 * sumTo (kvTurn u (cst c)) M + (u.f * c + u.g) * M =
      2 * M * (u.e * c) + (u.f * c + u.g) * (M * M) := by
    intro M
    induction M with
    | zero => simp [sumTo]
    | succ n ih => simp only [sumTo, kvTurn, pre_cst, cst] at ih ⊢; grind
  have hsv : ∀ M, 2 * sumTo (fun t => u.a * pre (cst c) t + u.b * tri (pre (cst c) t)) M
      + u.a * c * M ≥ u.a * c * (M * M) := by
    intro M
    induction M with
    | zero => simp [sumTo]
    | succ n ih => simp only [sumTo, pre_cst] at ih ⊢; grind
  have k1 := hkv (N + 1)
  have k2 := hsv (N + 1)
  have hm : (N + 1) * (2 * (u.e * c)) < (N + 1) * (N * D) :=
    Nat.mul_lt_mul_of_pos_left hx (Nat.succ_pos N)
  rw [← hD] at k2
  have e1 : (u.f * c + u.g + D) * ((N + 1) * (N + 1)) =
      (u.f * c + u.g) * ((N + 1) * (N + 1)) + (N + 1) * (N * D) + D * (N + 1) := by grind
  have e2 : (u.f * c + u.g + D) * (N + 1) = (u.f * c + u.g) * (N + 1) + D * (N + 1) := by grind
  have e3 : 2 * (N + 1) * (u.e * c) = (N + 1) * (2 * (u.e * c)) := by grind
  omega

/-! ### Ratios for constant turns (the paper's §5) -/

/-- Re-proved trace tokens vs incremental: exactly `(N+1)/2`. -/
theorem trace_ratio_const (c N : Nat) :
    2 * sumTo (fun t => pre (cst c) (t + 1)) N = (N + 1) * pre (cst c) N := by
  induction N with
  | zero => simp [sumTo, pre]
  | succ n ih => simp only [sumTo, pre_cst] at ih ⊢; grind

/-- Re-proved attention pairs over a session of `N` turns of `c` tokens. -/
def reproveAttn (c N : Nat) : Nat := sumTo (fun t => tri (pre (cst c) (t + 1))) N

theorem reproveAttn_closed (c N : Nat) :
    12 * reproveAttn c N = c * c * N * (N + 1) * (2 * N + 1) + 3 * c * N * (N + 1) := by
  induction N with
  | zero => simp [reproveAttn, sumTo]
  | succ n ih =>
    simp only [reproveAttn, sumTo] at ih ⊢
    have := two_tri (pre (cst c) (n + 1))
    rw [pre_cst] at this ⊢
    grind

/-- Exact attention identity (constant `c`, `N+1` turns; `I = tri ((N+1)c)` is the
    incremental = post-hoc count):
    `6(N+1)·R = (N+2)(2N+3)·I + (N+1)(N+2)·N·c/2`, written ×2. -/
theorem attn_ratio_const_exact (c N : Nat) :
    12 * (N + 1) * reproveAttn c (N + 1) =
      2 * (N + 2) * (2 * N + 3) * tri (pre (cst c) (N + 1)) + (N + 1) * c * (N + 2) * N := by
  have h1 := reproveAttn_closed c (N + 1)
  have h2 := two_tri (pre (cst c) (N + 1))
  rw [pre_cst] at h2 ⊢
  grind

/-- Lower bound: re-proved attention ≥ `(N+1)(2N+1)/(6N)` × incremental. -/
theorem attn_ratio_lower (c N : Nat) :
    (N + 2) * (2 * N + 3) * tri (pre (cst c) (N + 1)) ≤ 6 * (N + 1) * reproveAttn c (N + 1) := by
  have hx := attn_ratio_const_exact c N
  have e1 : 12 * (N + 1) * reproveAttn c (N + 1) = 2 * (6 * (N + 1) * reproveAttn c (N + 1)) := by
    grind
  have e2 : 2 * (N + 2) * (2 * N + 3) * tri (pre (cst c) (N + 1)) =
      2 * ((N + 2) * (2 * N + 3) * tri (pre (cst c) (N + 1))) := by grind
  omega

/-- Upper bound: re-proved attention ≤ `(1 + 1/(2c))·(N+1)(2N+1)/(6N)` × incremental. -/
theorem attn_ratio_upper (c N : Nat) :
    2 * c * (6 * (N + 1) * reproveAttn c (N + 1)) ≤
      (2 * c + 1) * ((N + 2) * (2 * N + 3) * tri (pre (cst c) (N + 1))) := by
  have hx := attn_ratio_const_exact c N
  have h2 := two_tri (pre (cst c) (N + 1))
  rw [pre_cst] at h2 hx ⊢
  -- the extra term `E = (N+1)c(N+2)N` satisfies `c·E ≤ X`, since `cN ≤ (2N+3)((N+1)c+1)`
  have key : c * ((N + 1) * c * (N + 2) * N) ≤ (N + 2) * (2 * N + 3) * tri ((N + 1) * c) := by
    have hle : 2 * (c * N) ≤ (2 * N + 3) * ((N + 1) * c + 1) := by
      have : 2 * (c * N) ≤ 2 * ((N + 1) * c) := by grind
      have : 2 * ((N + 1) * c) ≤ (2 * N + 3) * ((N + 1) * c + 1) := by
        have := Nat.mul_le_mul (show 2 ≤ 2 * N + 3 by omega)
          (show (N + 1) * c ≤ (N + 1) * c + 1 by omega)
        omega
      omega
    have hm := Nat.mul_le_mul_left ((N + 1) * c * (N + 2)) hle
    have l : 2 * (c * ((N + 1) * c * (N + 2) * N)) = (N + 1) * c * (N + 2) * (2 * (c * N)) := by
      grind
    have r : 2 * ((N + 2) * (2 * N + 3) * tri ((N + 1) * c)) =
        (N + 1) * c * (N + 2) * ((2 * N + 3) * ((N + 1) * c + 1)) := by
      rw [show 2 * ((N + 2) * (2 * N + 3) * tri ((N + 1) * c)) =
          (N + 2) * (2 * N + 3) * (2 * tri ((N + 1) * c)) by grind, h2]
      grind
    omega
  generalize hR : reproveAttn c (N + 1) = R at *
  generalize hX : (N + 2) * (2 * N + 3) * tri ((N + 1) * c) = X at *
  generalize hE : (N + 1) * c * (N + 2) * N = E at *
  have hx' : 2 * (6 * (N + 1) * R) = 2 * X + E := by
    rw [← hX]; rw [← hX] at key; grind
  have g1 : 2 * c * (6 * (N + 1) * R) = c * (2 * (6 * (N + 1) * R)) := by grind
  rw [g1, hx', Nat.mul_add, Nat.add_mul, Nat.one_mul]
  have g2 : c * (2 * X) = 2 * c * X := by grind
  omega

/-- The draft's §5 formula `Σ t² / Σ (t-½) = (N+1)(2N+1)/(3N)` overstates the attention
    ratio by 2: at `N = 1`, `c = 1` re-proving and incremental prove the same pairs. -/
theorem paper_attn_ratio_formula_wrong :
    ¬ ∀ c N : Nat, (N + 2) * (2 * N + 3) * tri (pre (cst c) (N + 1)) ≤
        3 * (N + 1) * reproveAttn c (N + 1) := by
  intro h
  have := h 1 0
  revert this
  decide

/-! ### KV terms and the verifier -/

/-- KV work over a session of `N` turns of `c` tokens (×2, no subtraction):
    export `N·e·c`, read `f·c·N(N-1)/2`, stacks `g·N(N-1)/2`. -/
theorem kv_session_const (u : Units) (c N : Nat) :
    2 * sumTo (kvTurn u (cst c)) N + (u.f * c + u.g) * N =
      2 * N * (u.e * c) + (u.f * c + u.g) * (N * N) := by
  induction N with
  | zero => simp [sumTo]
  | succ n ih => simp only [sumTo, kvTurn, pre_cst, cst] at ih ⊢; grind

/-- The read term is at most the prefix-attention term when `f ≤ b·k` and every turn has
    at least `k` tokens (the paper's "at most a 1/c fraction, up to f/b"). -/
theorem read_le_prefix_attn (u : Units) (c : Nat → Nat) (k t : Nat)
    (hk : k ≤ c t) (hf : u.f ≤ u.b * k) :
    u.f * pre c t ≤ u.b * (c t * pre c t) := by
  have h1 : u.f * pre c t ≤ u.b * k * pre c t := Nat.mul_le_mul_right _ hf
  have h2 : u.b * k * pre c t ≤ u.b * c t * pre c t :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk)
  rw [← Nat.mul_assoc]; omega

/-- Verifier work for turn `t`: base `V0` plus `v` per earlier KV stack it opens. -/
def verTurn (V0 v t : Nat) : Nat := V0 + v * t

theorem ver_session_const (V0 v N : Nat) :
    2 * sumTo (verTurn V0 v) N + v * N = 2 * N * V0 + v * (N * N) := by
  induction N with
  | zero => simp [sumTo]
  | succ n ih => simp only [sumTo, verTurn] at ih ⊢; grind

end KVCost

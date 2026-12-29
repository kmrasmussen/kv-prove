/- KVSound/ReadTurnRun.lean: the turn body's readouts are `evalTurn`'s, hence FlashProve 2's
   full-conversation `N.run` (composition of KVSound/ReadTurn.lean with PR #43's
   KL/TurnEquiv.lean `run_eq_turn`).

   FlashProve 2 proves, for one request, that the Ten program's readouts on a text are the network's
   `run` on that text: `KL.Eval.Same` (KL/SeatKit.lean: logits, probes, flag on every text of
   1 .. rows tokens), obtained in KL/ReadTenOpens.lean `same_read` / `opens_ten` and KL/SaysTen.lean
   `means` (the meaning's logits are the Ten body's `out` at the text's last row). We take that
   single-request statement as the hypothesis `Bridge`, in Ten terms: a readout `F` of the Ten
   column at a text's last row equals a readout `G` of `N.run` on that text. We do not re-derive
   it here from `Same` (see the notes, s-S1-readten.md).

   Main theorem `turn_reads`: if the cache holds the prefix's own Ten cells, the turn's readout
   at row τ > 0 equals `G (N.run greatest) (pre ++ turn.take τ)`; with `run_eq_turn` the three
   readouts of `Network.run` become `turnTap N greatest pre.length (kvOf N pre _) turn _ (τ - 1)`,
   the terms `TurnStepClaim` constrains. -/
import KVSound.ReadTurn

namespace KVSound.ReadTurn
open KL.Ints KL.Ten
open KL.Eval.Transformer (kvOf turnTap run_eq_turn scheme)

/-- A text's Ten embedding, one row per token (`e` is the embedding by token). -/
def embText (e : ℕ → ℕ → ℤ) (l : List ℕ) (t : ℕ) : ℕ → ℤ := e (l.getD t 0)

/-- A turn's Ten embedding: row τ > 0 is the turn's token τ - 1; row 0 (the first row, absolute
    position 0) is given the conversation's first token. -/
def embTurn (e : ℕ → ℕ → ℤ) (pre turn : List ℕ) (τ : ℕ) : ℕ → ℤ :=
  if τ = 0 then e (pre.getD 0 0) else e (turn.getD (τ - 1) 0)

/-- The Ten column at row t, read at layers 0 .. n. -/
def column (S : Settings) (w : KL.Spec.Tensors) (u : ℕ → ℕ → ℤ) (n t : ℕ) : ℕ → Row :=
  fun i => stream S w u (min i n) t

def columnTurn (S : Settings) (w : KL.Spec.Tensors) (C : Past) (P : ℕ) (u : ℕ → ℕ → ℤ) (n τ : ℕ) :
    ℕ → Row :=
  fun i => streamTurn S w C P u (min i n) τ

/-- **FlashProve 2's single-request statement, as a hypothesis**: on every text of 1 .. rows
    tokens, the readout `F` of the Ten column (layers 0 .. n) at the last row is the readout `G` of
    the network's run on that text. -/
def Bridge {α : Type} (S : Settings) (w : KL.Spec.Tensors) (e : ℕ → ℕ → ℤ) (n rows : ℕ)
    (F : (ℕ → Row) → α) (G : List ℕ → α) : Prop :=
  ∀ l : List ℕ, 0 < l.length → l.length ≤ rows → F (column S w (embText e l) n (l.length - 1)) = G l

theorem embText_take (e : ℕ → ℕ → ℤ) (l : List ℕ) (m : ℕ) :
    ∀ t ≤ m, embText e (l.take (m + 1)) t = embText e l t := fun t ht => by
  unfold embText
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, show t < m + 1 by omega, if_true]

/-- The canonical turn embedding meets the hypothesis of `turn_bridge`. -/
theorem embTurn_hu (e : ℕ → ℕ → ℤ) {pre : List ℕ} (turn : List ℕ) (hpre : 0 < pre.length) :
    ∀ τ, 0 < τ → embTurn e pre turn τ = embText e (pre ++ turn) (pre.length - 1 + τ) := fun τ h => by
  simp only [embTurn, embText, if_neg (Nat.pos_iff_ne_zero.mp h)]
  rw [List.getD_append_right pre turn 0 (pre.length - 1 + τ) (by omega),
    show pre.length - 1 + τ - pre.length = τ - 1 by omega]

/-- **A turn's readout is the single-request readout of the joined text** cut after the turn's
    row τ > 0. The cache holds the prefix's own cells (blocks 1 .. n, positions 1 .. |pre| - 1). -/
theorem turn_bridge {α : Type} (S : Settings) (w : KL.Spec.Tensors) (e : ℕ → ℕ → ℤ) (n rows : ℕ)
    {F : (ℕ → Row) → α} {G : List ℕ → α} (B : Bridge S w e n rows F G) (C : Past)
    (pre turn : List ℕ) (hpre : 0 < pre.length) {uT : ℕ → ℕ → ℤ}
    (hu : ∀ τ, 0 < τ → uT τ = embText e (pre ++ turn) (pre.length - 1 + τ))
    (hC : Holds S w (embText e pre) (pre.length - 1) n C)
    {τ : ℕ} (hτ : 0 < τ) (hτn : τ ≤ turn.length) (fits : pre.length + τ ≤ rows) :
    F (columnTurn S w C (pre.length - 1) uT n τ) = G (pre ++ turn.take τ) := by
  have hpre' : ∀ t ≤ pre.length - 1, embText e pre t = embText e (pre ++ turn) t := fun t ht => by
    simp only [embText]; rw [List.getD_append pre turn 0 t (by omega)]
  have eq := streamTurn_prefix S w C (pre.length - 1) n hu hpre' hC
  set P := pre.length - 1 with hP
  have len : (pre ++ turn.take τ).length - 1 = P + τ := by
    simp only [List.length_append, List.length_take]; omega
  have take : (pre ++ turn).take (P + τ + 1) = pre ++ turn.take τ := by
    rw [List.take_append_eq_append_take, List.take_of_length_le (show pre.length ≤ P + τ + 1 by omega),
      show P + τ + 1 - pre.length = τ by omega]
  have col : columnTurn S w C P uT n τ =
      column S w (embText e (pre ++ turn.take τ)) n ((pre ++ turn.take τ).length - 1) := by
    funext i
    simp only [columnTurn, column, len]
    rw [eq (min i n) (Nat.min_le_right _ _) τ hτ, ← take]
    exact (stream_causal S w (embText_take e (pre ++ turn) (P + τ)) (min i n) (P + τ) le_rfl).symm
  rw [col]
  exact B _ (by simp only [List.length_append]; omega) (by simp only [List.length_append, List.length_take]; omega)

variable (N : KL.Eval.Network scheme) (greatest : ℕ)

/-- **M3(d), logits.** Given FlashProve 2's single-request bridge for the logits of `N.run`, the
    turn body's logit readout at its row τ > 0 is `evalTurn`'s, on the prefix's own `kvOf` cache:
    `scheme.logits N.ends (turnTap N greatest |pre| (kvOf N pre L) turn L (τ - 1)).1`. -/
theorem turn_logits (S : Settings) (w : KL.Spec.Tensors) (e : ℕ → ℕ → ℤ) (n rows : ℕ)
    {α : Type} {F : (ℕ → Row) → α} (B : Bridge S w e n rows F (N.run greatest).logits) (C : Past)
    (pre turn : List ℕ) (hpre : 0 < pre.length) {uT : ℕ → ℕ → ℤ}
    (hu : ∀ τ, 0 < τ → uT τ = embText e (pre ++ turn) (pre.length - 1 + τ))
    (hC : Holds S w (embText e pre) (pre.length - 1) n C)
    {τ : ℕ} (hτ : 0 < τ) (hτn : τ ≤ turn.length) (fits : pre.length + τ ≤ rows) :
    F (columnTurn S w C (pre.length - 1) uT n τ) =
      scheme.logits N.ends
        (turnTap N greatest pre.length (kvOf N pre N.layers.length) turn N.layers.length (τ - 1)).1 := by
  rw [turn_bridge S w e n rows B C pre turn hpre hu hC hτ hτn fits]
  have := (run_eq_turn N greatest pre turn (τ - 1) (by omega)).1
  rwa [show τ - 1 + 1 = τ by omega] at this

/-- **M3(d), the saturation bit.** -/
theorem turn_saturated (S : Settings) (w : KL.Spec.Tensors) (e : ℕ → ℕ → ℤ) (n rows : ℕ)
    {F : (ℕ → Row) → Bool} (B : Bridge S w e n rows F (N.run greatest).saturated) (C : Past)
    (pre turn : List ℕ) (hpre : 0 < pre.length) {uT : ℕ → ℕ → ℤ}
    (hu : ∀ τ, 0 < τ → uT τ = embText e (pre ++ turn) (pre.length - 1 + τ))
    (hC : Holds S w (embText e pre) (pre.length - 1) n C)
    {τ : ℕ} (hτ : 0 < τ) (hτn : τ ≤ turn.length) (fits : pre.length + τ ≤ rows) :
    F (columnTurn S w C (pre.length - 1) uT n τ) =
      (turnTap N greatest pre.length (kvOf N pre N.layers.length) turn N.layers.length (τ - 1)).2 := by
  rw [turn_bridge S w e n rows B C pre turn hpre hu hC hτ hτn fits]
  have := (run_eq_turn N greatest pre turn (τ - 1) (by omega)).2.1
  rwa [show τ - 1 + 1 = τ by omega] at this

/-- **M3(d), activations at every tap.** -/
theorem turn_activation (S : Settings) (w : KL.Spec.Tensors) (e : ℕ → ℕ → ℤ) (n rows : ℕ) (i : ℕ)
    {α : Type} {F : (ℕ → Row) → α}
    (B : Bridge S w e n rows F fun l => (N.run greatest).activation l i) (C : Past)
    (pre turn : List ℕ) (hpre : 0 < pre.length) {uT : ℕ → ℕ → ℤ}
    (hu : ∀ τ, 0 < τ → uT τ = embText e (pre ++ turn) (pre.length - 1 + τ))
    (hC : Holds S w (embText e pre) (pre.length - 1) n C)
    {τ : ℕ} (hτ : 0 < τ) (hτn : τ ≤ turn.length) (fits : pre.length + τ ≤ rows) :
    F (columnTurn S w C (pre.length - 1) uT n τ) =
      scheme.activation (turnTap N greatest pre.length (kvOf N pre i) turn i (τ - 1)).1 := by
  rw [turn_bridge S w e n rows B C pre turn hpre hu hC hτ hτn fits]
  have := (run_eq_turn N greatest pre turn (τ - 1) (by omega)).2.2 i
  rwa [show τ - 1 + 1 = τ by omega] at this

end KVSound.ReadTurn

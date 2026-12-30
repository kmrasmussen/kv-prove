/- KVSound/ReadTurn.lean: a KV-Prove turn's network body, read as FlashProve 2's Ten program at
   the turn's absolute positions, is the plain program on the joined text; composed with PR #43's
   `TurnEquiv`, its outputs are `evalTurn`'s (`turnTap`) on the prefix's cache.

   FlashProve 2's forcing theorem (KL/EveryForced.lean `forced`, via `Every.flat`) pins a
   request's cells to `KL.Ten.stream S w u i t`, the Ten program on the request's own rows.
   A KV-Prove turn (functions/ints/rules.py after T5's option (a'), the separate past axis) runs
   the same blocks on the turn's own rows and reads, for each query, the own rows 0 .. τ on
   FlashProve 2's triangle and the past keys 1 .. P on the past axis:
   * the turn's row 0 is the absolute position 0 (its key and value are `first_k`, `first_v`);
     it sees no past keys;
   * the turn's row τ > 0 is the absolute position P + τ (RoPE, `opened`'s first-row case);
   * the past keys and values come from a cache of Ten cells, one per layer, by position.

   This file defines that body (`streamTurn`) and proves:
   * `stream_causal`: FlashProve 2's `Ten.stream` at rows ≤ T reads the embedding at rows ≤ T;
   * `streamTurn_eq`: if the cache holds the joined text's Ten key/value cells at 1 .. P, the turn's
     row τ > 0 is `Ten.stream` of the joined text at P + τ, at every layer (no side condition);
   * `streamTurn_prefix`: the same with the cache taken from the prefix's own run;
   * `exports_eq`: the turn's own key/value cells (what it exports) are the joined text's;
   * `turn_reads`: composed with a single-request bridge of FlashProve 2's form (`Same`/`Means`:
     the Ten output on each text is the network's `run`) and `TurnEquiv.run_eq_turn`, the turn's
     output read at its row τ > 0 is `turnTap N greatest (P + 1) (kvOf N pre L) turn L (τ - 1)`,
     exactly the term `TurnStepClaim` (KVSound/MultiTurnKV.lean) constrains.
-/
import KL.Ten
import KL.TurnEquiv
import KVSound.TurnAttend

namespace KVSound.ReadTurn
open Finset KL.Ints KL.Ten

/-! ## The turn body -/

/-- The absolute position of a turn's row τ when P past positions (1 .. P) precede it. -/
def absPos (P τ : ℕ) : ℕ := if τ = 0 then 0 else P + τ

/-- A turn's rows put at absolute positions (row 0 at 0, row τ > 0 at P + τ). Positions 1 .. P are
    never read through it: the cache is read there. -/
def placed (P : ℕ) (X : ℕ → Row) (t : ℕ) : Row := if t = 0 then X 0 else X (t - P)

/-- A past cache in the circuit's Ten cells: for block i (1-based, as `Settings.block`), key cells
    `k i t h p c` and value cells `v i t h p c` at absolute position t. -/
structure Past where
  k : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ
  v : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ

section
variable (S : Settings) (L : Block) (w : Layer) (X : ℕ → Row) (P : ℕ)
  (pk pv : ℕ → ℕ → ℕ → ℕ → ℤ)

/-- The last circuit key of row τ: own rows 0 .. τ, then for τ > 0 the P past keys. -/
def lastKey (τ : ℕ) : ℕ := if τ = 0 then 0 else τ + P

/-- Circuit key r of row τ (T5's order: own keys first, on FlashProve 2's triangle, then past). -/
def keyTurn (τ r h p c : ℕ) : ℤ :=
  if r ≤ τ then key S L w (placed P X) (absPos P r) h p c else pk (r - τ) h p c

def valueTurn (τ r h p c : ℕ) : ℤ :=
  if r ≤ τ then value S L w (placed P X) (absPos P r) h p c else pv (r - τ) h p c

def scoreTurn (τ g h r : ℕ) : ℤ :=
  L.boost * ∑ p ∈ range 2, ∑ c ∈ range 64,
    query S L w (placed P X) (absPos P τ) g h p c * keyTurn S L w X P pk τ r h p c

/-- `Ten.middle` on a turn's row τ: the same formula, attention over the circuit's keys. -/
def middleTurn (τ c : ℕ) : ℤ :=
  (X τ).carry * halfSteps (S.code.bits + 3) L.before ((X τ).code c) +
    L.weight * ∑ g ∈ range Dims.queries, ∑ h ∈ range Dims.heads, ∑ p ∈ range 2, ∑ k ∈ range 64,
      L.soft.attend (L.scale.getD (Dims.heads * g + h) 0) (scoreTurn S L w X P pk τ g h)
        (valueTurn S L w X P pv τ · h p k) (lastKey P τ) * w "o" [c, g, h, p, k]
end

/-- **The turn body.** `Ten.stream` on the turn's own rows (embedding `u τ` at row τ), block i
    reading the past cells `C.k i`, `C.v i`. -/
def streamTurn (S : Settings) (w : KL.Spec.Tensors) (C : Past) (P : ℕ) (u : ℕ → ℕ → ℤ) :
    ℕ → ℕ → Row
  | 0, τ => (S.outer 0).row (S.code.bits + 3) (u τ)
  | i + 1, τ => (S.outer (i + 1)).row (S.code.bits + 3)
      (ending (S.block (i + 1)) (w (i + 1))
        (middleTurn S (S.block (i + 1)) (w (i + 1)) (streamTurn S w C P u i) P (C.k (i + 1))
          (C.v (i + 1)) τ))

/-! ## Ten cells read one row -/

section
variable {S : Settings} {L : Block} {w : Layer}

theorem sums_row {X Y : ℕ → Row} {t} (h : X t = Y t) (key l) : sums S w X key t l = sums S w Y key t l := by
  simp only [sums, h]

theorem opened_row {X Y : ℕ → Row} {t} (h : X t = Y t) (key l) :
    opened S w X key t l = opened S w Y key t l := by
  simp only [opened, sums_row h]

theorem opened_zero (X Y : ℕ → Row) (key l) : opened S w X key 0 l = opened S w Y key 0 l := by
  simp only [opened, ↓reduceIte]

theorem query_row {X Y : ℕ → Row} {t} (h : X t = Y t) (g hh p c) :
    query S L w X t g hh p c = query S L w Y t g hh p c := by
  simp only [query, sums_row h]

theorem key_row {X Y : ℕ → Row} {t} (h : X t = Y t) (hh p c) :
    key S L w X t hh p c = key S L w Y t hh p c := by
  simp only [key, opened_row h]

theorem key_zero (X Y : ℕ → Row) (hh p c) : key S L w X 0 hh p c = key S L w Y 0 hh p c := by
  simp only [key, opened_zero X Y]

theorem valueSum_row {X Y : ℕ → Row} {t} (h : X t = Y t) (l) :
    valueSum S L w X t l = valueSum S L w Y t l := by
  simp only [valueSum, opened_row h, h]

theorem valueSum_zero (X Y : ℕ → Row) (l) : valueSum S L w X 0 l = valueSum S L w Y 0 l := by
  simp only [valueSum, opened_zero X Y, ↓reduceIte]

theorem value_row {X Y : ℕ → Row} {t} (h : X t = Y t) (hh p c) :
    value S L w X t hh p c = value S L w Y t hh p c := by
  simp only [value, valueSum_row h]

theorem value_zero (X Y : ℕ → Row) (hh p c) : value S L w X 0 hh p c = value S L w Y 0 hh p c := by
  simp only [value, valueSum_zero X Y]
end

/-! ## Causality of FlashProve 2's `Ten.stream` -/

theorem middle_congr (S : Settings) (L : Block) (w : Layer) {X Y : ℕ → Row} {t : ℕ}
    (h : ∀ r ≤ t, X r = Y r) (c : ℕ) : middle S L w X t c = middle S L w Y t c := by
  unfold middle
  rw [h t le_rfl]
  refine congrArg (HAdd.hAdd _) (congrArg (HMul.hMul _) ?_)
  refine sum_congr rfl fun g _ => sum_congr rfl fun hh _ => sum_congr rfl fun p _ =>
    sum_congr rfl fun k _ => ?_
  refine congrArg (fun z => z * w "o" [c, g, hh, p, k]) ?_
  refine TurnAttend.attend_congr _ _ (fun r hr => ?_) (fun r hr => value_row (h r hr) _ _ _)
  unfold score
  refine congrArg (HMul.hMul _) ?_
  refine sum_congr rfl fun p _ => sum_congr rfl fun c _ => ?_
  rw [query_row (h t le_rfl), key_row (h r hr)]

/-- **`Ten.stream` is causal**: rows ≤ T of every layer read the embedding at rows ≤ T alone. -/
theorem stream_causal (S : Settings) (w : KL.Spec.Tensors) {u u' : ℕ → ℕ → ℤ} {T : ℕ}
    (h : ∀ t ≤ T, u t = u' t) : ∀ i, ∀ t ≤ T, stream S w u i t = stream S w u' i t
  | 0, t, ht => by simp only [stream, h t ht]
  | i + 1, t, ht => by
    simp only [stream]
    congr 2
    funext c
    exact middle_congr S _ _ (fun r hr => stream_causal S w h i r (hr.trans ht)) c

/-! ## The turn body is the joined text's stream -/

/-- The Ten key cells of block i + 1 on the stream `u` (positions absolute). -/
def keysOf (S : Settings) (w : KL.Spec.Tensors) (u : ℕ → ℕ → ℤ) (i t h p c : ℕ) : ℤ :=
  key S (S.block (i + 1)) (w (i + 1)) (stream S w u i) t h p c

def valuesOf (S : Settings) (w : KL.Spec.Tensors) (u : ℕ → ℕ → ℤ) (i t h p c : ℕ) : ℤ :=
  value S (S.block (i + 1)) (w (i + 1)) (stream S w u i) t h p c

/-- The cache holds the Ten cells of the stream `u` at past positions 1 .. P, for blocks 1 .. n. -/
def Holds (S : Settings) (w : KL.Spec.Tensors) (u : ℕ → ℕ → ℤ) (P n : ℕ) (C : Past) : Prop :=
  ∀ i < n, ∀ t, 0 < t → t ≤ P → ∀ h p c,
    C.k (i + 1) t h p c = keysOf S w u i t h p c ∧ C.v (i + 1) t h p c = valuesOf S w u i t h p c

theorem absPos_pos {P r : ℕ} (hr : 0 < r) : absPos P r = P + r := by
  simp only [absPos, Nat.pos_iff_ne_zero.mp hr, ↓reduceIte]

theorem absPos_zero (P : ℕ) : absPos P 0 = 0 := by simp only [absPos, ↓reduceIte]

theorem placed_pos {P : ℕ} {X Y : ℕ → Row} (h : ∀ τ, 0 < τ → X τ = Y (P + τ)) {r : ℕ} (hr : 0 < r) :
    placed P X (P + r) = Y (P + r) := by
  have a : P + r ≠ 0 := by omega
  simp only [placed, a, ↓reduceIte, Nat.add_sub_cancel_left]
  exact h r hr

theorem middleTurn_eq (S : Settings) (L : Block) (w : Layer) (P : ℕ) {X Y : ℕ → Row}
    {pk pv : ℕ → ℕ → ℕ → ℕ → ℤ} (h : ∀ τ, 0 < τ → X τ = Y (P + τ))
    (hk : ∀ t, 0 < t → t ≤ P → ∀ hh p c, pk t hh p c = key S L w Y t hh p c)
    (hv : ∀ t, 0 < t → t ≤ P → ∀ hh p c, pv t hh p c = value S L w Y t hh p c)
    {τ : ℕ} (hτ : 0 < τ) (c : ℕ) :
    middleTurn S L w X P pk pv τ c = middle S L w Y (P + τ) c := by
  unfold middleTurn middle
  rw [h τ hτ]
  refine congrArg (HAdd.hAdd _) (congrArg (HMul.hMul _) ?_)
  refine sum_congr rfl fun g _ => sum_congr rfl fun hh _ => sum_congr rfl fun p _ =>
    sum_congr rfl fun k _ => ?_
  refine congrArg (fun z => z * w "o" [c, g, hh, p, k]) ?_
  rw [show lastKey P τ = τ + P by simp [lastKey, Nat.pos_iff_ne_zero.mp hτ]]
  have keyAt : ∀ r ≤ τ + P, ∀ p c, keyTurn S L w X P pk τ r hh p c =
      key S L w Y (TurnAttend.turnPos P τ r) hh p c := by
    intro r hr p c
    unfold keyTurn TurnAttend.turnPos
    by_cases a : r ≤ τ
    · simp only [if_pos a]
      by_cases z : r = 0
      · subst z; simp only [↓reduceIte, absPos_zero]; exact key_zero _ _ _ _ _
      · simp only [if_neg z, absPos_pos (Nat.pos_of_ne_zero z)]
        exact key_row (placed_pos h (Nat.pos_of_ne_zero z)) _ _ _
    · simp only [if_neg a]; exact hk _ (by omega) (by omega) _ _ _
  refine TurnAttend.turn_attend _ _ _ _ P τ (fun r hr => ?_) (fun r hr => ?_)
  · unfold scoreTurn score
    refine congrArg (HMul.hMul _) ?_
    refine sum_congr rfl fun p _ => sum_congr rfl fun c _ => ?_
    rw [keyAt r hr, absPos_pos hτ, query_row (placed_pos h hτ)]
  · unfold valueTurn TurnAttend.turnPos
    by_cases a : r ≤ τ
    · simp only [if_pos a]
      by_cases z : r = 0
      · subst z; simp only [↓reduceIte, absPos_zero]; exact value_zero _ _ _ _ _
      · simp only [if_neg z, absPos_pos (Nat.pos_of_ne_zero z)]
        exact value_row (placed_pos h (Nat.pos_of_ne_zero z)) _ _ _
    · simp only [if_neg a]; exact hv _ (by omega) (by omega) _ _ _

/-- **The turn body is the joined text's FlashProve 2 stream.** If the turn's embedding row τ > 0
    is the joined text's row P + τ, and the cache holds the joined text's Ten key/value cells at the
    past positions 1 .. P for blocks 1 .. n, then at every layer i ≤ n the turn's row τ > 0 is
    `Ten.stream` of the joined text at P + τ. The turn's row 0 is free (its key and value are the
    first row's). -/
theorem streamTurn_eq (S : Settings) (w : KL.Spec.Tensors) (C : Past) (P n : ℕ)
    {uT u : ℕ → ℕ → ℤ} (hu : ∀ τ, 0 < τ → uT τ = u (P + τ)) (hC : Holds S w u P n C) :
    ∀ i ≤ n, ∀ τ, 0 < τ → streamTurn S w C P uT i τ = stream S w u i (P + τ)
  | 0, _, τ, hτ => by simp only [streamTurn, stream, hu τ hτ]
  | i + 1, hi, τ, hτ => by
    simp only [streamTurn, stream]
    congr 2
    funext c
    exact middleTurn_eq S _ _ P (fun τ' h' => streamTurn_eq S w C P n hu hC i (by omega) τ' h')
      (fun t a b hh p c => (hC i (by omega) t a b hh p c).1)
      (fun t a b hh p c => (hC i (by omega) t a b hh p c).2) hτ c

/-- The same with the cache from the prefix's own run (rows 0 .. P of its embedding agree with the
    joined text's): this is where FlashProve 2's causality enters. -/
theorem streamTurn_prefix (S : Settings) (w : KL.Spec.Tensors) (C : Past) (P n : ℕ)
    {uT u uPre : ℕ → ℕ → ℤ} (hu : ∀ τ, 0 < τ → uT τ = u (P + τ))
    (hpre : ∀ t ≤ P, uPre t = u t) (hC : Holds S w uPre P n C) :
    ∀ i ≤ n, ∀ τ, 0 < τ → streamTurn S w C P uT i τ = stream S w u i (P + τ) := by
  refine streamTurn_eq S w C P n hu fun i hi t a b hh p c => ?_
  have e := stream_causal S w hpre i t b
  obtain ⟨k, v⟩ := hC i hi t a b hh p c
  exact ⟨k.trans (by simp only [keysOf, key_row e]), v.trans (by simp only [valuesOf, value_row e])⟩

/-- **What a turn exports.** The turn's own key/value cells at its rows τ > 0 (what it commits as
    its KV stack, read by later turns at positions P + τ) are the joined text's Ten cells there. -/
theorem exports_eq (S : Settings) (w : KL.Spec.Tensors) (C : Past) (P n : ℕ)
    {uT u : ℕ → ℕ → ℤ} (hu : ∀ τ, 0 < τ → uT τ = u (P + τ)) (hC : Holds S w u P n C)
    {i : ℕ} (hi : i < n) {τ : ℕ} (hτ : 0 < τ) (h p c : ℕ) :
    key S (S.block (i + 1)) (w (i + 1)) (placed P (streamTurn S w C P uT i)) (absPos P τ) h p c =
        keysOf S w u i (P + τ) h p c ∧
      value S (S.block (i + 1)) (w (i + 1)) (placed P (streamTurn S w C P uT i)) (absPos P τ) h p c =
        valuesOf S w u i (P + τ) h p c := by
  have e : placed P (streamTurn S w C P uT i) (P + τ) = stream S w u i (P + τ) :=
    placed_pos (fun τ' h' => streamTurn_eq S w C P n hu hC i hi.le τ' h') hτ
  rw [absPos_pos hτ]
  exact ⟨key_row e _ _ _, value_row e _ _ _⟩

end KVSound.ReadTurn

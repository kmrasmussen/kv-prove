-- SPDX-License-Identifier: Apache-2.0
/- KL/TurnEquiv.lean (KV-Prove lane L4): a turn evaluated against a prefix's key/value cache
   equals the plain eval of int_transformer on the joined text.

   Not part of FlashProve 2 upstream; a new file on top of `KL.EvalRunTransformer` (0.20.0, c0b9013).

   Reading of `KL/EvalTransformer.lean`: every position rule of int_transformer is in *absolute*
   positions t of the text —
   * RoPE: `rotate angles t` (`RoPE.angles`, period taken mod t),
   * the chunked mask: `t₀ = t - t % N` (`Attention.mix`),
   * the blockwise softmax: `B.chunk ≤ t` (`Softmax.weights`),
   * the temperature: `LogPosition.at t`,
   * the first row: k, v from `firstK`, `firstV` iff `t = 0` (`Attention.key`, `Attention.value`),
   * clamps count iff `0 < t` (`clampsCount`).
   No rule depends on the length of the text other than through `X.size` in `RoPE.angles`, which
   `rotate` never reads (`RoPE.rotate_size`). So a turn evaluated at absolute positions P, P+1, …
   with the prefix's k, v rows supplied for [0, P) is the joined eval, with no side condition
   (no 32-alignment, no bound on P): those come from circuits/keys, not from `eval`.
   Evaluating the turn *request-relatively* (positions from 0) is false in general:
   see `relative_key_zero` below. -/
import KL.EvalRunTransformer

namespace KL.Eval.Transformer
open KL.Eval.Int

/-! ## Definitions -/

/-- The key and value rows of one residual block, by absolute position. -/
structure KV where
  k : ℕ → Vec ℤ
  v : ℕ → Vec ℤ

instance : Inhabited KV := ⟨⟨fun _ => 0, fun _ => 0⟩⟩

/-- Two caches agree below `P`. -/
def Agree (P : ℕ) (C D : KV) : Prop := ∀ t < P, C.k t = D.k t ∧ C.v t = D.v t

/-- A turn's rows placed at absolute positions: position `t ≥ P` holds the turn's row `t - P`.
    (Positions below `P` are never read: the cache is read there.) -/
def placed (P : ℕ) (X : Vec Row) : Vec Row := ⟨P + X.size, fun t => X (t - P)⟩

/-- The k, v rows that a block computes on its inputs `X` (absolute positions).
    A feed-forward block has none. -/
def blockKV (E : WeightedEnds) : Block → Vec Row → KV
  | .attention A W, X =>
    ⟨A.key W (A.pos.map (·.angles E.nearestAngles X.size)) X, fun t => (A.value W X t).1⟩
  | .feedForward .., _ => default

/-- The embedding of a text, with all saturation bits 0 (as in `Network.streams`). -/
def start (N : Network scheme) (text : List ℕ) : Vec (Marked Row) :=
  let first := scheme.embed N.ends (vec text.length (text.getD · 0))
  vec text.length fun t => (first t, false)

/-- The k, v rows of each block in turn, while the blocks run (`Network.step`). -/
def kvsFrom (N : Network scheme) : List Block → Vec (Marked Row) → List KV
  | [], _ => []
  | b :: bs, s => blockKV N.ends b (vec s.size fun t => (s t).1) :: kvsFrom N bs (N.step s b)

/-- **The KV cache of a text** after `i` layers: the k, v rows of each block of those layers,
    one entry per block of `(N.layers.take i).flatten`. -/
def kvOf (N : Network scheme) (text : List ℕ) (i : ℕ) : List KV :=
  kvsFrom N (N.layers.take i).flatten (start N text)

/-- Turn keys: the cache below `P`, the turn's own keys at absolute positions from `P`. -/
def turnKeys (A : Attention) (W : AttentionWeights) (E : WeightedEnds) (P : ℕ) (C : KV)
    (X : Vec Row) (t : ℕ) : Vec ℤ :=
  if t < P then C.k t
  else A.key W (A.pos.map (·.angles E.nearestAngles (placed P X).size)) (placed P X) t

def turnValues (A : Attention) (W : AttentionWeights) (P : ℕ) (C : KV) (X : Vec Row)
    (t : ℕ) : Vec ℤ :=
  if t < P then C.v t else (A.value W (placed P X) t).1

/-- **Attention on a turn.** `X` holds the turn's rows (local index `i`, absolute position
    `P + i`); the cache `C` gives the k, v rows below `P`. Same formulas as `Attention.apply`,
    and the cache extended by the turn's own rows. -/
def attnTurn (A : Attention) (W : AttentionWeights) (E : WeightedEnds) (P : ℕ)
    (C : KV) (X : Vec Row) : Vec (Row × Bool) × KV :=
  let Y := placed P X
  let angles := A.pos.map (·.angles E.nearestAngles Y.size)
  (rows X.size fun i =>
    let heads := vec A.heads
      (A.mix (P + i) (A.query W angles Y (P + i)) (turnKeys A W E P C X) (turnValues A W P C X))
    let o := vec (128 * A.heads) fun n => heads (n / 128) (n % 128)
    let (_, clamped) := A.value W Y (P + i)
    (A.norm.apply E.dModel (vec E.dModel fun c =>
        (X i).carry * (X i).x c + A.outScale * dot o.size o (W.out c)),
      clamped),
   ⟨turnKeys A W E P C X, turnValues A W P C X⟩)

/-- One block on a turn (cf. `scheme.apply` and `Network.step`), with saturation by absolute
    position. Returns the new streams and the block's extended cache. -/
def turnBlock (E : WeightedEnds) (P : ℕ) (C : KV) (s : Vec (Marked Row)) :
    Block → Vec (Marked Row) × KV
  | .attention A W =>
    let X := vec s.size fun i => (s i).1
    let r := attnTurn A W E P C X
    (vec s.size fun i => ((r.1 i).1,
        (s i).2 || ((X i).capped || clampsCount (P + i) && ((X i).clamped || (r.1 i).2))),
      r.2)
  | .feedForward B mlp router experts =>
    (vec s.size fun i => (B.apply mlp router experts E.dModel (s i).1,
        (s i).2 || ((s i).1.capped || clampsCount (P + i) && (s i).1.clamped)),
      default)

def turnBlocks (E : WeightedEnds) (P : ℕ) :
    List Block → List KV → Vec (Marked Row) → Vec (Marked Row) × List KV
  | [], _, s => (s, [])
  | b :: bs, cs, s =>
    let r := turnBlock E P (cs.headD default) s b
    let rest := turnBlocks E P bs cs.tail r.1
    (rest.1, r.2 :: rest.2)

/-- **`evalTurn`**: the first `i` layers on the tokens of a turn that starts at absolute
    position `P`, reading the cache `cache` (one entry per block) below `P`. Returns the turn's
    streams (local index `j` = absolute position `P + j`) and the extended cache. -/
def evalTurn (N : Network scheme) (P : ℕ) (cache : List KV) (turn : List ℕ) (i : ℕ) :
    Vec (Marked Row) × List KV :=
  turnBlocks N.ends P (N.layers.take i).flatten cache (start N turn)

/-- The input of layer `i` on a turn at local index `j` (cf. `Network.tapped`): the stream, or
    after the last layer its final normalization, saturation by absolute position `P + j`. -/
def turnTap (N : Network scheme) (greatest : ℕ) (P : ℕ) (cache : List KV) (turn : List ℕ)
    (i j : ℕ) : Marked Row :=
  let s := (evalTurn N P cache turn i).1
  match N.layers[i]?.bind (·.head?) with
  | some _ => ((s j).1, (s j).2)
  | none => ((s j).1, (s j).2 ||
      (!(greatest ≤ N.layers.length) && (s j).1.capped || clampsCount (P + j) && (s j).1.clamped))

/-! ## Lemmas on rows -/

theorem placed_ge {P : ℕ} {X Z : Vec Row} (h : ∀ i, X i = Z (P + i)) {t : ℕ} (l : P ≤ t) :
    placed P X t = Z t := by
  show X (t - P) = Z t; rw [h]; congr 1; omega

theorem key_size (A : Attention) (W) (T : Mat (ℤ × ℤ)) (n m) (X : Vec Row) :
    A.key W (A.pos.map (·.angles T n)) X = A.key W (A.pos.map (·.angles T m)) X := by
  funext t; simp only [Attention.key, RoPE.rotate_size A.pos T n m]

theorem query_size (A : Attention) (W) (T : Mat (ℤ × ℤ)) (n m) (X : Vec Row) :
    A.query W (A.pos.map (·.angles T n)) X = A.query W (A.pos.map (·.angles T m)) X := by
  funext t; simp only [Attention.query, RoPE.rotate_size A.pos T n m]

theorem key_row (A : Attention) (W) (a) {X Y : Vec Row} {t} (h : X t = Y t) :
    A.key W a X t = A.key W a Y t := by simp only [Attention.key, h]

theorem query_row (A : Attention) (W) (a) {X Y : Vec Row} {t} (h : X t = Y t) :
    A.query W a X t = A.query W a Y t := by simp only [Attention.query, h]

theorem value_row (A : Attention) (W) {X Y : Vec Row} {t} (h : X t = Y t) :
    A.value W X t = A.value W Y t := by simp only [Attention.value, h]

/-! ## One attention block -/

theorem turnKeys_eq (A : Attention) (W E P C) (X Z : Vec Row) (h : ∀ i, X i = Z (P + i))
    (hC : Agree P C (blockKV E (.attention A W) Z)) :
    turnKeys A W E P C X = A.key W (A.pos.map (·.angles E.nearestAngles Z.size)) Z := by
  funext t; unfold turnKeys; split
  · exact (hC t ‹_›).1
  · rw [key_size A W _ _ Z.size]; exact key_row A W _ (placed_ge h (by omega))

theorem turnValues_eq (A : Attention) (W E P C) (X Z : Vec Row) (h : ∀ i, X i = Z (P + i))
    (hC : Agree P C (blockKV E (.attention A W) Z)) :
    turnValues A W P C X = fun t => (A.value W Z t).1 := by
  funext t; unfold turnValues; split
  · exact (hC t ‹_›).2
  · rw [value_row A W (placed_ge h (by omega))]

theorem applyTurn_eq (A : Attention) (W E P C) (X Z : Vec Row) (h : ∀ i, X i = Z (P + i))
    (hC : Agree P C (blockKV E (.attention A W) Z)) :
    (∀ i, (attnTurn A W E P C X).1 i = A.apply W E Z (P + i)) ∧
      (attnTurn A W E P C X).2 = blockKV E (.attention A W) Z := by
  refine ⟨fun i => ?_, ?_⟩
  · have hY : placed P X (P + i) = Z (P + i) := placed_ge h (by omega)
    simp only [attnTurn, Attention.apply, rows_get, turnKeys_eq A W E P C X Z h hC,
      turnValues_eq A W E P C X Z h hC,
      query_size A W E.nearestAngles (placed P X).size Z.size, query_row A W _ hY,
      value_row A W hY, h i]
  · simp only [attnTurn, blockKV, turnKeys_eq A W E P C X Z h hC,
      turnValues_eq A W E P C X Z h hC]

/-! ## Blocks and layers -/

variable (N : Network scheme)

theorem turnBlock_eq (P C b) (s' s : Vec (Marked Row)) (h : ∀ i, s' i = s (P + i))
    (hC : Agree P C (blockKV N.ends b (vec s.size fun t => (s t).1))) :
    (∀ i, (turnBlock N.ends P C s' b).1 i = N.step s b (P + i)) ∧
      (turnBlock N.ends P C s' b).2 = blockKV N.ends b (vec s.size fun t => (s t).1) := by
  cases b with
  | attention A W =>
    have hX : ∀ i, (vec s'.size fun i => (s' i).1) i = (vec s.size fun t => (s t).1) (P + i) :=
      fun i => by simp only [vec_get, h i]
    obtain ⟨e1, e2⟩ := applyTurn_eq A W N.ends P C _ _ hX hC
    refine ⟨fun i => ?_, e2⟩
    simp only [turnBlock, Network.step, scheme, vec_get, e1 i, h i]
  | feedForward B mlp router experts =>
    exact ⟨fun i => by simp only [turnBlock, Network.step, scheme, vec_get, rows_get, h i], rfl⟩

theorem turnBlocks_eq (P) : ∀ (bs : List Block) (cs : List KV) (s' s : Vec (Marked Row)),
    (∀ i, s' i = s (P + i)) →
    (∀ ℓ < bs.length, Agree P (cs.getD ℓ default) ((kvsFrom N bs s).getD ℓ default)) →
    (∀ i, (turnBlocks N.ends P bs cs s').1 i = bs.foldl N.step s (P + i)) ∧
      (turnBlocks N.ends P bs cs s').2 = kvsFrom N bs s
  | [], _, _, _, h, _ => ⟨h, rfl⟩
  | b :: bs, cs, s', s, h, hC => by
    have g0 : cs.getD 0 default = cs.headD default := by cases cs <;> rfl
    have gs (ℓ) : cs.getD (ℓ + 1) default = cs.tail.getD ℓ default := by cases cs <;> simp
    have h0 := hC 0 (by simp); rw [g0] at h0
    obtain ⟨e1, e2⟩ := turnBlock_eq N P _ b s' s h h0
    obtain ⟨f1, f2⟩ := turnBlocks_eq P bs cs.tail _ (N.step s b) e1 fun ℓ l => by
      have := hC (ℓ + 1) (by simp; omega); rwa [gs] at this
    exact ⟨f1, by simp only [turnBlocks, kvsFrom, e2, f2]⟩

/-! ## The prefix's cache is the joined text's cache below `P` (causality) -/

theorem step_below {P} (b : Block) {s s' : Vec (Marked Row)} (h : ∀ t < P, s t = s' t) :
    ∀ t < P, N.step s b t = N.step s' b t := fun t l =>
  Network.step_causal Transformer.causal b s s' t fun j m => h j (by omega)

theorem blockKV_below {P} (E : WeightedEnds) (b : Block) {X Y : Vec Row}
    (h : ∀ t < P, X t = Y t) : Agree P (blockKV E b X) (blockKV E b Y) := fun t l => by
  cases b with
  | attention A W =>
    exact ⟨by simp only [blockKV]; rw [key_size A W _ _ Y.size]; exact key_row A W _ (h t l),
      by simp only [blockKV, value_row A W (h t l)]⟩
  | feedForward _ _ _ _ => exact ⟨rfl, rfl⟩

theorem kvsFrom_below {P} : ∀ (bs : List Block) {s s' : Vec (Marked Row)},
    (∀ t < P, s t = s' t) →
    ∀ ℓ, Agree P ((kvsFrom N bs s).getD ℓ default) ((kvsFrom N bs s').getD ℓ default)
  | [], _, _, _, _ => fun _ _ => ⟨rfl, rfl⟩
  | b :: bs, s, s', h, ℓ => by
    cases ℓ with
    | zero => exact blockKV_below N.ends b fun t l => by simp only [vec_get, h t l]
    | succ ℓ => exact kvsFrom_below bs (step_below N b h) ℓ

theorem start_left (pre turn : List ℕ) : ∀ t < pre.length, start N pre t = start N (pre ++ turn) t :=
  fun t l => by simp only [start, scheme, vec_get, rows_get, List.getD_append _ _ _ _ l]

theorem start_right (pre turn : List ℕ) (j : ℕ) : start N turn j = start N (pre ++ turn) (pre.length + j) := by
  simp only [start, scheme, vec_get, rows_get, List.getD_append_right _ _ _ _ (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]

/-- The prefix's own cache agrees with the joined text's below `P = |pre|`. -/
theorem kvOf_prefix (pre turn : List ℕ) (i ℓ : ℕ) :
    Agree pre.length ((kvOf N pre i).getD ℓ default) ((kvOf N (pre ++ turn) i).getD ℓ default) :=
  kvsFrom_below N _ (start_left N pre turn) ℓ

/-! ## Main theorems -/

/-- **L4, streams and cache.** Evaluating a turn at absolute positions from `P = |pre|`, with the
    prefix's own KV cache (`kvOf N pre i`, from the same eval on the prefix alone), gives at local
    index `j` exactly the joined text's streams (`Network.streams`) at `P + j` after `i` layers, and
    returns exactly the joined text's KV cache: the prefix's rows below `P` and the new rows from
    `P` on. No side conditions. -/
theorem evalTurn_eq (pre turn : List ℕ) (i : ℕ) :
    (∀ j, (evalTurn N pre.length (kvOf N pre i) turn i).1 j =
        N.streams (pre ++ turn) i (pre.length + j)) ∧
      (evalTurn N pre.length (kvOf N pre i) turn i).2 = kvOf N (pre ++ turn) i :=
  turnBlocks_eq N pre.length _ _ _ _ (start_right N pre turn)
    fun ℓ _ => kvOf_prefix N pre turn i ℓ

/-- **L4, outputs.** For each position `j` of the turn and each layer `i`, the plain eval's input
    of layer `i` on the text `pre ++ turn[0..j]` (`Network.tap`, which gives `Network.run`'s logits,
    activations and saturation bit) is the turn's tap at `j`. -/
theorem tap_eq_turnTap (greatest : ℕ) (pre turn : List ℕ) (i j : ℕ) (hj : j < turn.length) :
    N.tap greatest (pre ++ turn.take (j + 1)) i =
      turnTap N greatest pre.length (kvOf N pre i) turn i j := by
  have ne : pre ++ turn.take (j + 1) ≠ [] := fun e => by
    have := congrArg List.length e
    simp only [List.length_append, List.length_take, List.length_nil] at this; omega
  have pf : pre ++ turn.take (j + 1) <+: pre ++ turn :=
    (List.prefix_append_right_inj pre).2 (List.take_prefix _ _)
  rw [← Network.pass_tap Transformer.causal ne pf i, Network.pass_taps]
  have len : (pre ++ turn.take (j + 1)).length - 1 = pre.length + j := by simp; omega
  rw [len]
  have e := (evalTurn_eq N pre turn i).1 j
  unfold Network.tapped turnTap
  simp only [e]
  generalize N.layers[i]?.bind (·.head?) = o
  cases o <;> simp [scheme]

/-- **L4, the run.** `Network.run`'s logits, saturation bit and activations on every text that ends
    inside the turn are read off the turn eval. -/
theorem run_eq_turn (greatest : ℕ) (pre turn : List ℕ) (j : ℕ) (hj : j < turn.length) :
    let L := N.layers.length
    (N.run greatest).logits (pre ++ turn.take (j + 1)) =
        scheme.logits N.ends (turnTap N greatest pre.length (kvOf N pre L) turn L j).1 ∧
      (N.run greatest).saturated (pre ++ turn.take (j + 1)) =
        (turnTap N greatest pre.length (kvOf N pre L) turn L j).2 ∧
      ∀ i, (N.run greatest).activation (pre ++ turn.take (j + 1)) i =
        scheme.activation (turnTap N greatest pre.length (kvOf N pre i) turn i j).1 := by
  refine ⟨?_, ?_, fun i => ?_⟩ <;> simp only [Network.run, tap_eq_turnTap N greatest pre turn _ j hj]

/-! ## Position 0, and why request-relative positions are wrong -/

/-- The k, v rows at position 0 do not depend on the text (they are `firstK`, `firstV`): so the
    cache row 0 can be read from the weights and never exported (design R3). -/
theorem blockKV_zero (E : WeightedEnds) (b : Block) (X Y : Vec Row) :
    (blockKV E b X).k 0 = (blockKV E b Y).k 0 ∧ (blockKV E b X).v 0 = (blockKV E b Y).v 0 := by
  cases b with
  | attention A W => exact ⟨by simp only [blockKV, Attention.key, ↓reduceIte,
      RoPE.rotate_size A.pos E.nearestAngles X.size Y.size], by simp [blockKV, Attention.value]⟩
  | feedForward _ _ _ _ => exact ⟨rfl, rfl⟩

/-- **Counterexample to request-relative turns.** Evaluating a turn on its own (`Network.streams`
    of `turn`, positions from 0) gives at its first position the key of `firstK`, whatever the
    token; in the joined text that position is `P > 0`, where the key is `W^k F_P` rotated by
    `R_P`. Likewise RoPE, the chunk start, the blockwise rule, the temperature and `clampsCount`
    would see `j` instead of `P + j`. -/
theorem relative_key_zero (A : Attention) (W) (a) (X Y : Vec Row) :
    A.key W a X 0 = A.key W a Y 0 := by simp only [Attention.key, ↓reduceIte]

end KL.Eval.Transformer

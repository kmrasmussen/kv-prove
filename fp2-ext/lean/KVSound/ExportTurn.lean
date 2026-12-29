/- KVSound/ExportTurn.lean: from the export rule's cells to PR #50's `TurnExportEq`.

   `TurnExportEq` (KVSound/MultiTurnKV.lean) asks that turn t's exported cache `K_exp : List KV` (one
   entry per block) equal, on the turn's own positions [P, P + turnLen t), the cache that `evalTurn`
   computes from the model and the spliced past. This file reads `K_exp` off the committed stack
   (`stackKV`) and proves `TurnExportEq` from the export rule (`turnExportEq_of_rules`), with one
   named premise `hproj`: that the written cells `"k"` / `"v"` of the turn, read by `rd`, are the k and
   v that `evalTurn` computes at the turn's text rows. That premise is the projection forcing
   (FlashProve 2's `project_forced`, KL/EveryFront.lean) composed with a semantics bridge from the
   rule-level key to `KL.Eval`'s (M3 (c)/(d)); it is not proved here.

   How `stackKV` reads the stack (session.py's layout):
   * position pos > 0 of the turn sits at row `ρ pos` of the session's (card, slot) (`rowT5`: rows
     1 .. c-1 at positions P'+1 .. P'+c-1, with P' = P - 1, so row r is position P' + r);
   * position 0 is in no stack (R3): its k and v are the weights' own (`key0`, `value0`), which is
     what `KL.Eval` computes there (`Attention.key` / `.value` read `firstK` / `firstV` at t = 0);
   * a feed-forward block has no k and v (`default`), as in `blockKV` / `turnBlock`. -/
import KVSound.ExportRule
import KVSound.MultiTurnKV

namespace KVSound.Export
open KL KL.Spec
open KL.Eval KL.Eval.Int KL.Eval.Transformer
open KL.Ten (Dims)

/-- The key at position 0 of an attention block: from the weights alone (`Attention.key` at t = 0). -/
def key0 (E : WeightedEnds) (A : Attention) (W : AttentionWeights) : Vec ℤ :=
  let angles := A.pos.map (·.angles E.nearestAngles 0)
  let y := vec (128 * A.kvHeads) fun n => W.firstK n
  vec (128 * A.kvHeads) fun n =>
    let σ := (A.kScale.getD (n / 128) []).getD (n % 64) 0
    round (σ * rotate angles 0 y n) A.kShift

/-- The value vector at position 0 (`Attention.value` at t = 0). -/
def value0 (A : Attention) (W : AttentionWeights) : Vec ℤ :=
  let u := vec (128 * A.kvHeads) fun n => round (W.firstV n) A.vShift + 2 ^ (A.v.bits - 1)
  vec (128 * A.kvHeads) fun n => A.v.clamp (u n) - 2 ^ (A.v.bits - 1)

theorem key_zero (E : WeightedEnds) (A : Attention) (W : AttentionWeights) (n : ℕ) (X : Vec Row) :
    A.key W (A.pos.map (·.angles E.nearestAngles n)) X 0 = key0 E A W := by
  rw [key_size A W _ n 0]; simp [Attention.key, key0]

theorem value_zero (A : Attention) (W : AttentionWeights) (X : Vec Row) : (A.value W X 0).1 = value0 A W := by
  simp [Attention.value, value0]

/-- The k and v a block's stack entry holds, given how its cells are read at positions > 0. -/
def readKV (E : WeightedEnds) (b : Block) (cellK cellV : ℕ → Vec ℤ) : KV :=
  match b with
  | .attention A W => ⟨fun pos => if pos = 0 then key0 E A W else cellK pos, fun pos => if pos = 0 then value0 A W else cellV pos⟩
  | .feedForward .. => default

/-- **The turn's cache read off its committed stack.** Block ℓ (circuit layer `lay ℓ`) reads the
    stack tensors `stk (lay ℓ) "k"` / `"v"` at the session's (card a, slot s), row `ρ pos`, through
    `rd` (heads, pairs, columns to a vector). -/
def stackKV (E : WeightedEnds) (bs : List Block) (lay : ℕ → ℕ) (stk : ℕ → String → Nm) (W : World)
    (a s : ℕ) (ρ : ℕ → ℕ) (rd : (ℕ → ℕ → ℕ → ℤ) → Vec ℤ) : List KV :=
  List.ofFn fun ℓ : Fin bs.length => readKV E bs[ℓ]
    (fun pos => rd fun h p c => W (stk (lay ℓ) "k") [a, s, ρ pos, h, p, c])
    (fun pos => rd fun h p c => W (stk (lay ℓ) "v") [a, s, ρ pos, h, p, c])

/-- Entry ℓ of `turnBlocks`' cache is one block's, on some cache and streams. -/
theorem turnBlocks_getD (E : WeightedEnds) (P : ℕ) : ∀ (bs : List Block) (cs : List KV) (s : Vec (Marked Row)) (ℓ : ℕ)
    (h : ℓ < bs.length), ∃ C s', (turnBlocks E P bs cs s).2.getD ℓ default = (turnBlock E P C s' (bs[ℓ]'h)).2
  | [], _, _, _, h => absurd h (by simp)
  | b :: bs, cs, s, 0, _ => ⟨_, _, rfl⟩
  | b :: bs, cs, s, ℓ + 1, h => by
    obtain ⟨C, s', e⟩ := turnBlocks_getD E P bs cs.tail _ ℓ (by simpa using h)
    exact ⟨C, s', by simpa [turnBlocks] using e⟩

/-- At position 0 of the first turn the computed cache is the weights' own k and v. -/
theorem computed_zero (E : WeightedEnds) (bs : List Block) (cs : List KV) (s : Vec (Marked Row)) {ℓ : ℕ} (h : ℓ < bs.length)
    {A : Attention} {W : AttentionWeights} (hb : bs[ℓ] = .attention A W) :
    ((turnBlocks E 0 bs cs s).2.getD ℓ default).k 0 = key0 E A W ∧ ((turnBlocks E 0 bs cs s).2.getD ℓ default).v 0 = value0 A W := by
  obtain ⟨C, s', e⟩ := turnBlocks_getD E 0 bs cs s ℓ h
  rw [e, hb]
  simp only [turnBlock, attnTurn, turnKeys, turnValues, Nat.lt_irrefl, if_false]
  exact ⟨key_zero E A W _ _, value_zero A W _⟩

/-- A feed-forward block's computed entry has no k and v. -/
theorem computed_ff (E : WeightedEnds) (P : ℕ) (bs : List Block) (cs : List KV) (s : Vec (Marked Row)) {ℓ : ℕ} (h : ℓ < bs.length)
    {F : FeedForward} {mlp : MLPWeights} {router : Mat ℤ} {experts : Vec MLPWeights} (hb : bs[ℓ] = .feedForward F mlp router experts) :
    (turnBlocks E P bs cs s).2.getD ℓ default = default := by
  obtain ⟨C, s', e⟩ := turnBlocks_getD E P bs cs s ℓ h
  rw [e, hb]; rfl

theorem stackKV_getD (E : WeightedEnds) (bs : List Block) (lay : ℕ → ℕ) (stk : ℕ → String → Nm) (W : World)
    (a s : ℕ) (ρ : ℕ → ℕ) (rd : (ℕ → ℕ → ℕ → ℤ) → Vec ℤ) {ℓ : ℕ} (h : ℓ < bs.length) :
    (stackKV E bs lay stk W a s ρ rd).getD ℓ default = readKV E (bs[ℓ]'h)
      (fun pos => rd fun h p c => W (stk (lay ℓ) "k") [a, s, ρ pos, h, p, c])
      (fun pos => rd fun h p c => W (stk (lay ℓ) "v") [a, s, ρ pos, h, p, c]) := by
  rw [List.getD_eq_getElem?_getD, stackKV, List.getElem?_ofFn]; simp [h]

variable [Dims]

/-- The export step for any block list, cache and streams: the stack read off the export rule's
    cells is the computed cache at every position of the turn. -/
theorem stack_eq_computed (E : WeightedEnds) (bs : List Block) (P len : ℕ) (cs : List KV) (s0 : Vec (Marked Row))
    {B : Batch} {D : Data} {W : World} {rows : List (ℕ × ℕ)} {real a s : ℕ} {lay : ℕ → ℕ} {stk : ℕ → String → Nm}
    {ρ : ℕ → ℕ} {rd : (ℕ → ℕ → ℕ → ℤ) → Vec ℤ}
    (hsp : 0 < B.spans) (hB : Based D W) (hD : maskData B rows real ∈ D)
    (hR : ∀ ℓ < bs.length, (exportRules B (stk (lay ℓ)) (lay ℓ)).Hold W)
    (has : (a, s) ∈ rows) (ha : a < B.cards) (hs : s < B.slots)
    (hρ : ∀ pos, P ≤ pos → pos < P + len → 0 < pos → 1 ≤ ρ pos ∧ ρ pos < real ∧ ρ pos < 32 * B.spans)
    (hrd : ∀ f g : ℕ → ℕ → ℕ → ℤ, (∀ h < Dims.heads, ∀ p < 2, ∀ c < 64, f h p c = g h p c) → rd f = rd g)
    (hproj : ∀ ℓ (hℓ : ℓ < bs.length) A Wt, bs[ℓ] = .attention A Wt → ∀ pos, P ≤ pos → pos < P + len → 0 < pos →
        rd (fun h p c => W ⟨.cell, lay ℓ, "k"⟩ [a, s, ρ pos, h, p, c]) = ((turnBlocks E P bs cs s0).2.getD ℓ default).k pos ∧
        rd (fun h p c => W ⟨.cell, lay ℓ, "v"⟩ [a, s, ρ pos, h, p, c]) = ((turnBlocks E P bs cs s0).2.getD ℓ default).v pos) :
    ∀ ℓ < bs.length, ∀ pos, P ≤ pos → pos < P + len →
      ((stackKV E bs lay stk W a s ρ rd).getD ℓ default).k pos = ((turnBlocks E P bs cs s0).2.getD ℓ default).k pos ∧
      ((stackKV E bs lay stk W a s ρ rd).getD ℓ default).v pos = ((turnBlocks E P bs cs s0).2.getD ℓ default).v pos := by
  intro ℓ hℓ pos hP hlt
  rw [stackKV_getD E bs lay stk W a s ρ rd hℓ]
  -- the stack's cells are the written cells at the turn's text rows
  have cells (pos) (h0 : 0 < pos) (hP : P ≤ pos) (hlt : pos < P + len) (key : String) (hk : key ∈ ["k", "v"]) :
      rd (fun h p c => W (stk (lay ℓ) key) [a, s, ρ pos, h, p, c]) = rd (fun h p c => W ⟨.cell, lay ℓ, key⟩ [a, s, ρ pos, h, p, c]) := by
    obtain ⟨r1, rr, rs⟩ := hρ pos hP hlt h0
    exact hrd _ _ fun h hh p hp c hc => export_text hsp hB hD (hR ℓ hℓ) ha hs rs hh hp hc hk has r1 rr
  generalize hb : bs[ℓ]'hℓ = b
  cases b with
  | attention A Wt =>
    simp only [readKV]
    by_cases h0 : pos = 0
    · subst h0
      have P0 : P = 0 := by omega
      subst P0
      have := computed_zero E bs cs s0 hℓ hb
      rw [if_pos rfl, if_pos rfl]
      exact ⟨this.1.symm, this.2.symm⟩
    · rw [if_neg h0, if_neg h0, cells pos (by omega) hP hlt "k" (by simp), cells pos (by omega) hP hlt "v" (by simp)]
      exact hproj ℓ hℓ A Wt hb pos hP hlt (by omega)
  | feedForward F mlp router experts =>
    rw [computed_ff E P bs cs s0 hℓ hb]
    exact ⟨rfl, rfl⟩

/-- **The export rule gives PR #50's `TurnExportEq`.** If every attention layer's export rule holds
    (with the public mask for the session's (card, slot)s and its `real` rows), the turn's positions
    sit at text rows (`hρ`), `rd` reads only in-range cells (`hrd`), and the written cells are the
    computed k and v at the turn's positions > 0 (`hproj`, the projection forcing; not proved here),
    then the cache read off the committed stack satisfies `TurnExportEq`. -/
theorem turnExportEq_of_rules {T : ℕ} (turnLen : Fin T → ℕ) (N : KL.Eval.Network scheme) (t : Fin T)
    (K_past : Fin T → List KV) (turnText : List ℕ)
    {B : Batch} {D : Data} {W : World} {rows : List (ℕ × ℕ)} {real a s : ℕ} {lay : ℕ → ℕ} {stk : ℕ → String → Nm}
    {ρ : ℕ → ℕ} {rd : (ℕ → ℕ → ℕ → ℤ) → Vec ℤ}
    (hsp : 0 < B.spans) (hB : Based D W) (hD : maskData B rows real ∈ D)
    (hR : ∀ ℓ < ((N.layers.take N.layers.length).flatten).length, (exportRules B (stk (lay ℓ)) (lay ℓ)).Hold W)
    (has : (a, s) ∈ rows) (ha : a < B.cards) (hs : s < B.slots)
    (hρ : ∀ pos, offsetOf turnLen t.val ≤ pos → pos < offsetOf turnLen t.val + turnLen t → 0 < pos →
      1 ≤ ρ pos ∧ ρ pos < real ∧ ρ pos < 32 * B.spans)
    (hrd : ∀ f g : ℕ → ℕ → ℕ → ℤ, (∀ h < Dims.heads, ∀ p < 2, ∀ c < 64, f h p c = g h p c) → rd f = rd g)
    (hproj : let bs := (N.layers.take N.layers.length).flatten
      let P := offsetOf turnLen t.val
      let computed := (evalTurn N P (spliceCache bs.length turnLen K_past t.val) turnText N.layers.length).2
      ∀ ℓ (hℓ : ℓ < bs.length) A Wt, bs[ℓ] = .attention A Wt → ∀ pos, P ≤ pos → pos < P + turnLen t → 0 < pos →
        rd (fun h p c => W ⟨.cell, lay ℓ, "k"⟩ [a, s, ρ pos, h, p, c]) = (computed.getD ℓ default).k pos ∧
        rd (fun h p c => W ⟨.cell, lay ℓ, "v"⟩ [a, s, ρ pos, h, p, c]) = (computed.getD ℓ default).v pos) :
    TurnExportEq turnLen N t K_past
      (stackKV N.ends ((N.layers.take N.layers.length).flatten) lay stk W a s ρ rd) turnText :=
  stack_eq_computed N.ends _ _ _ _ _ hsp hB hD hR has ha hs hρ hrd hproj

/-! ## session.py's row layout -/

/-- Row of position pos for a turn whose text starts at position P (session.py: row r is position
    P' + r with P' = P - 1; at the first turn P = 0 and row r is position r, row 0 the start token). -/
def rowT5 (P : ℕ) (pos : ℕ) : ℕ := pos - (P - 1)

/-- Under that layout every position > 0 of the turn is at a text row, given the turn's `real` rows
    cover it and fit the batch. -/
theorem rowT5_ok {P len real spans : ℕ} (hreal : P + len - (P - 1) ≤ real) (hfit : real ≤ 32 * spans) :
    ∀ pos, P ≤ pos → pos < P + len → 0 < pos → 1 ≤ rowT5 P pos ∧ rowT5 P pos < real ∧ rowT5 P pos < 32 * spans := by
  intro pos h1 h2 h3; simp only [rowT5]; omega

end KVSound.Export

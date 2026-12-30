/- KVSound/ReadTurnSession.lean: a whole KV-Prove session at the Ten level. Turn 0 is a plain
   FlashProve 2 request on the conversation's first turn; each turn t ≥ 1 runs the turn body
   (KVSound/ReadTurn.lean) reading the cache spliced from earlier turns' exported Ten cells.
   By induction over turns, every turn's body is FlashProve 2's `Ten.stream` of the whole
   conversation at the turn's absolute rows, and every exported cell is the conversation's.

   This is the Ten-cell analogue of the cache induction of KVSound/MultiTurnKV.lean (there done on
   `KL.Eval.Transformer.KV` with `evalTurn`), for honest cells: it assumes each turn's cells ARE
   its body (what FlashProve 2-style forcing would give, M3(c)), and that turn t's cache at
   position q is the cell exported by the turn owning q (`Splices`, the circuit's splice). -/
import KVSound.ReadTurnRun

namespace KVSound.ReadTurn
open KL.Ints KL.Ten

variable (S : Settings) (w : KL.Spec.Tensors) (e : ℕ → ℕ → ℤ) (J : List ℕ) (n : ℕ)

/-- Turn t ≥ 1's embedding: row τ is the conversation's token at `absPos (o t - 1) τ`. -/
def uTurn (o : ℕ → ℕ) (t : ℕ) (τ : ℕ) : ℕ → ℤ := embText e J (absPos (o t - 1) τ)

/-- The key / value cell that turn s computes at absolute position q, block i + 1: turn 0 is a
    plain request on `J.take (o 1)`; turn s ≥ 1 reads its own cache `C s`. -/
def cellK (o : ℕ → ℕ) (C : ℕ → Past) (s i q h p c : ℕ) : ℤ :=
  if s = 0 then keysOf S w (embText e (J.take (o 1))) i q h p c
  else key S (S.block (i + 1)) (w (i + 1)) (placed (o s - 1) (streamTurn S w (C s) (o s - 1) (uTurn e J o s) i))
    (absPos (o s - 1) (q - (o s - 1))) h p c

def cellV (o : ℕ → ℕ) (C : ℕ → Past) (s i q h p c : ℕ) : ℤ :=
  if s = 0 then valuesOf S w (embText e (J.take (o 1))) i q h p c
  else value S (S.block (i + 1)) (w (i + 1)) (placed (o s - 1) (streamTurn S w (C s) (o s - 1) (uTurn e J o s) i))
    (absPos (o s - 1) (q - (o s - 1))) h p c

/-- **The splice**: turn t's cache at each past position q ∈ 1 .. o t - 1 is the cell exported by
    an earlier turn s owning q (o s ≤ q < o (s + 1)). -/
def Splices (o : ℕ → ℕ) (C : ℕ → Past) : Prop :=
  ∀ t i, i < n → ∀ q, 0 < q → q < o t → ∃ s < t, o s ≤ q ∧ q < o (s + 1) ∧ ∀ h p c,
    (C t).k (i + 1) q h p c = cellK S w e J o C s i q h p c ∧
    (C t).v (i + 1) q h p c = cellV S w e J o C s i q h p c

/-- Offsets: 0 = o 0 < o 1 < o 2 < … -/
def Offsets (o : ℕ → ℕ) : Prop := o 0 = 0 ∧ ∀ s, o s < o (s + 1)

theorem offsets_pos {o : ℕ → ℕ} (ho : Offsets o) : ∀ {t}, 0 < t → 0 < o t
  | t + 1, _ => (Nat.zero_le _).trans_lt (ho.2 t)

/-- A turn's exported cell is the conversation's, once its own cache holds the conversation's. -/
theorem cell_eq {o : ℕ → ℕ} {C : ℕ → Past} (ho : Offsets o) {s : ℕ}
    (hC : 0 < s → Holds S w (embText e J) (o s - 1) n (C s)) {i : ℕ} (hi : i < n) {q : ℕ}
    (hsq : o s ≤ q) (hqs : q < o (s + 1)) (h p c : ℕ) :
    cellK S w e J o C s i q h p c = keysOf S w (embText e J) i q h p c ∧
      cellV S w e J o C s i q h p c = valuesOf S w (embText e J) i q h p c := by
  unfold cellK cellV
  by_cases s0 : s = 0
  · subst s0
    simp only [↓reduceIte]
    have h01 : 0 < o 1 := by have a := ho.2 0; have b := ho.1; simp only [Nat.zero_add] at a; omega
    simp only [Nat.zero_add] at hqs
    have e1 := stream_causal S w (u := embText e (J.take (o 1))) (u' := embText e J) (T := o 1 - 1)
      (fun t' ht' => by
        have := embText_take e J (o 1 - 1) t' ht'
        rwa [show o 1 - 1 + 1 = o 1 by omega] at this) i q (by omega)
    exact ⟨by simp only [keysOf, key_row e1], by simp only [valuesOf, value_row e1]⟩
  · simp only [if_neg s0]
    have hpos := offsets_pos ho (Nat.pos_of_ne_zero s0)
    have hτ : 0 < q - (o s - 1) := by omega
    have ex := exports_eq S w (C s) (o s - 1) n (uT := uTurn e J o s) (u := embText e J)
      (fun τ hτ => by simp only [uTurn, absPos, if_neg (Nat.pos_iff_ne_zero.mp hτ)])
      (hC (Nat.pos_of_ne_zero s0)) hi hτ h p c
    rw [show o s - 1 + (q - (o s - 1)) = q by omega] at ex
    exact ex

/-- **Every turn's cache holds the conversation's cells**, by induction over turns. -/
theorem session_holds {o : ℕ → ℕ} {C : ℕ → Past} (ho : Offsets o) (hs : Splices S w e J n o C) :
    ∀ t, 0 < t → Holds S w (embText e J) (o t - 1) n (C t) := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht i hi q hq0 hqP hh p c
    obtain ⟨s, hst, hsq, hqs, hcell⟩ := hs t i hi q hq0 (by have := offsets_pos ho ht; omega)
    rw [(hcell hh p c).1, (hcell hh p c).2]
    exact cell_eq S w e J n ho (fun h0 => ih s hst h0) hi hsq hqs hh p c

/-- **Every turn's body is the conversation's stream** (Ten level, honest cells): for t ≥ 1,
    layers i ≤ n, rows τ > 0, turn t's body at τ is `Ten.stream` of the conversation at
    `o t - 1 + τ`. -/
theorem session_streams {o : ℕ → ℕ} {C : ℕ → Past} (ho : Offsets o) (hs : Splices S w e J n o C)
    {t : ℕ} (ht : 0 < t) :
    ∀ i ≤ n, ∀ τ, 0 < τ →
      streamTurn S w (C t) (o t - 1) (uTurn e J o t) i τ = stream S w (embText e J) i (o t - 1 + τ) :=
  streamTurn_eq S w (C t) (o t - 1) n (fun τ hτ => by
    simp only [uTurn, absPos, if_neg (Nat.pos_iff_ne_zero.mp hτ)]) (session_holds S w e J n ho hs t ht)

/-- The conversation's cells at positions ≤ P are the prefix's own (causality), so the turn
    bridge applies with the spliced cache. -/
theorem holds_prefix {u uPre : ℕ → ℕ → ℤ} {P : ℕ} {C : Past} (hpre : ∀ t ≤ P, uPre t = u t)
    (hC : Holds S w u P n C) : Holds S w uPre P n C := fun i hi t a b hh p c => by
  have e1 := stream_causal S w hpre i t b
  obtain ⟨k, v⟩ := hC i hi t a b hh p c
  exact ⟨k.trans (by simp only [keysOf, key_row e1]), v.trans (by simp only [valuesOf, value_row e1])⟩

variable (N : KL.Eval.Network KL.Eval.Transformer.scheme) (greatest : ℕ)

/-- **M3(d) for a whole session, logits.** With honest Ten cells and the circuit's splice, turn
    t ≥ 1's logit readout at its row τ > 0 is `evalTurn`'s on the prefix's `kvOf` cache, i.e.
    FlashProve 2's `N.run` on the conversation up to that token. -/
theorem session_logits {o : ℕ → ℕ} {C : ℕ → Past} (ho : Offsets o) (hs : Splices S w e J n o C)
    (rows : ℕ) {F : (ℕ → Row) → KL.Eval.Vec ℤ} (B : Bridge S w e n rows F (N.run greatest).logits)
    {t : ℕ} (ht : 0 < t) (hlen : o t ≤ J.length) {τ : ℕ} (hτ : 0 < τ) (hτn : τ ≤ (J.drop (o t)).length)
    (fits : o t + τ ≤ rows) :
    F (columnTurn S w (C t) (o t - 1) (uTurn e J o t) n τ) =
      KL.Eval.Transformer.scheme.logits N.ends
        (KL.Eval.Transformer.turnTap N greatest (o t) (KL.Eval.Transformer.kvOf N (J.take (o t)) N.layers.length)
          (J.drop (o t)) N.layers.length (τ - 1)).1 := by
  have hp := offsets_pos ho ht
  have lpre : (J.take (o t)).length = o t := by simp only [List.length_take]; omega
  have := turn_logits N greatest S w e n rows B (C t) (J.take (o t)) (J.drop (o t)) (by omega)
    (uT := uTurn e J o t)
    (fun τ' h' => by simp only [uTurn, absPos_pos h', List.take_append_drop, lpre])
    (holds_prefix S w n (u := embText e J) (fun t' ht' => by
      simp only [embText, List.getD_eq_getElem?_getD, List.getElem?_take, show t' < o t by omega, if_true])
      (by rw [lpre]; exact session_holds S w e J n ho hs t ht)) hτ hτn (by omega)
  rwa [lpre] at this
end KVSound.ReadTurn

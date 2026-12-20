-- SPDX-License-Identifier: Apache-2.0
/-
KVSound/MultiTurnZK.lean:
An idealised salted-leaf zero-knowledge step for multi-turn sessions, conditional on per-turn
HVZK, built on FlashProve 2's generic ROM ZK engine (`HashCoreProof/ZK/{Lazy,Game,DeferS}.lean`,
`Hide/Twin2/{Sealed,Top,Tags,SealedKeys}.lean`).

What is proved (no `sorry`, no `admit`, no custom axioms):
1. `sd_lrealK_idealF`: FlashProve 2's `deferS` and `idealF_le_lrealK` combined into a two-sided
   statistical-distance bound `(n + q + |ι|) * (|ι| / |S|)` between real salted hashing (`lrealK`)
   and deferred-salt programming (`idealF`).
2. `leafSaltKey_input`: the salt is recovered from FlashProve 2's tag-1 `LeafRule.salted` leaf input.
3. `refToIdx_inj_across_turns`: in this model's own copy assignment (turn `t` opens copy `t` of
   `C_W` and copy `t - j` of `C_kv[j]`), references from different turns never coincide.
4. `simSessionExp_consistent`: the simulator's query log is consistent with probability 1.
5. `multiTurn_rom_zk`: the real eager-ROM experiment of this model is within
   `(∑ t, ε t) + (q + |ι|) * (|ι| / 2^256)` of the simulated one, *given* `hTurnHVZK`;
   `multiTurn_rom_indistinguishable`: two executions with the same leak whose per-turn views are
   ε-close to one common simulator are `2 * (…)`-close.
The content that is genuinely new is the salted-leaf deferral step (real → `lrealK` → `idealF`
via `deferS`), with error `(q + |ι|) * |ι| / 2^256`, and the hybrid over turns.

What it assumes, and how it differs from KV-Prove:
- Per-turn zero-knowledge is ASSUMED: every `ε t` comes from the hypothesis `hTurnHVZK`.
  FlashProve 2's `compilerHides` (`Face/Final/FurtherCompilerHides.lean`) is not used.
- The model is idealised and separate from the #50/#51 protocol (`KVSession`, `verifySession`,
  `MultiStackProtocol` are never referenced). Every leaf digest is published; there is no Merkle
  tree, no seal and no Fiat-Shamir. The verifier is passive: it queries the oracle and samples,
  but sends the prover nothing. Payloads are fixed functions of the secret, so masking randomness
  cannot be expressed, and `hTurnHVZK` cannot hold for a masking-based scheme in this form.
- `Sim` is unrestricted in `multiTurn_rom_zk`: it may be built from `R` (e.g. `simTurn := R.turnView`
  up to tapes), giving `ε = 0`. So "the simulator never sees `N` or `K`" is a property of the
  field types, not enforced by the theorem. Only `multiTurn_rom_indistinguishable`, where one
  `Sim` serves two executions, has content. The bound holds trivially at `ε = 1`.
- The read budget `R4` (`SessionStackLayout.budgetModel`, `budgetKV`, one copy per turn, each leaf
  opened at most once) is a hypothesis of the model. KV-Prove's prover does not implement it:
  on FlashProve 2 a KV stack is opened again in every later turn that reads it, under FlashProve 2's
  per-copy batch budget, and `C_W` is committed once per provider and shared across sessions,
  whereas this model commits `C_W` fresh per session.
- The leak is `R.leak` (in `realKVSessionOfHonest`: prompt, output, turn length) plus the layout.
  The real system also shows KV stack names, frames, roots and the chain (linking a session's
  turns), the shared `C_W` (linking sessions), and batch-mates under cross-session batching.
- No `SessionStackLayout`, `RealKVSession` or `KVSessionSim` instance is constructed, and
  `hTurnHVZK` is never discharged.
-/
import HashCoreProof.ZK.DeferS
import Hide.Twin2.Sealed
import Hide.Twin2.Top
import Hide.Twin2.Tags
import Hide.Twin2.SealedKeys
import KVSound.MultiTurnComplete

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace KVSound
open VerifiableInference FlashProve.Compiler HashCore.ZK Prob
open FlashProve.Compiler.Twin2 (Env lrealK idealF OpensOnce expect_lrealK expect_idealF
  idealF_le_lrealK distance_triangle)
open MeasureTheory

/-! ## 1. Generic Two-Sided ROM Deferred-Salt Bound & PMF Statistical Distance Tools -/

section DistTools

theorem eventProbability_eq_expect {α : Type} (p : PMF α) (E : Set α) :
    eventProbability p E = expect p (fun a => if a ∈ E then 1 else 0) := by
  rw [eventProbability, PMF.toOuterMeasure_apply, expect]
  exact tsum_congr fun a => by by_cases h : a ∈ E <;> simp [h]

theorem eventProbability_map {α β : Type} (p : PMF α) (f : α → β) (E : Set β) :
    eventProbability (p.map f) E = eventProbability p (f ⁻¹' E) := by
  rw [eventProbability_eq_expect, eventProbability_eq_expect, expect_map]
  rfl

theorem eventProbability_bind {α β : Type} (p : PMF α) (f : α → PMF β) (E : Set β) :
    eventProbability (p.bind f) E = expect p (fun a => eventProbability (f a) E) := by
  rw [eventProbability_eq_expect, expect_bind]
  exact expect_congr p fun a => (eventProbability_eq_expect (f a) E).symm

theorem prob_eq_eventProbability_lrun {α : Type} (a : ROA α) (E : Set α) :
    VerifiableInference.Prob a E = eventProbability (lrun a fun _ => none) E := by
  rw [HashCore.ZK.prob_eq_lrun, pr_eq_expect, eventProbability_eq_expect]

/-- Data-processing inequality for `statisticalDistance` under deterministic maps. -/
theorem sd_map_le {α β : Type} (p q : PMF α) (f : α → β) :
    statisticalDistance (eventProbability (p.map f)) (eventProbability (q.map f)) ≤
      statisticalDistance (eventProbability p) (eventProbability q) := by
  refine iSup_le fun E => ?_
  rw [eventProbability_map, eventProbability_map]
  exact le_iSup (fun S => max (eventProbability p S - eventProbability q S)
    (eventProbability q S - eventProbability p S)) (f ⁻¹' E)

/-- One-sided event bound from `statisticalDistance`. -/
theorem eventProbability_le_of_sd {α : Type} {p q : PMF α} {ε : ℝ≥0∞}
    (h : statisticalDistance (eventProbability p) (eventProbability q) ≤ ε) (E : Set α) :
    eventProbability p E ≤ eventProbability q E + ε := by
  have h1 : eventProbability p E - eventProbability q E ≤ ε :=
    (le_max_left _ _).trans ((le_iSup (fun S => max (eventProbability p S - eventProbability q S)
      (eventProbability q S - eventProbability p S)) E).trans h)
  exact tsub_le_iff_left.1 h1

/-- Right-side composition: if `SD(f a, g a) ≤ ε` pointwise, then `SD(p.bind f, p.bind g) ≤ ε`. -/
theorem sd_bind_right_le {α β : Type} (p : PMF α) (f g : α → PMF β) (ε : ℝ≥0∞)
    (h : ∀ a, statisticalDistance (eventProbability (f a)) (eventProbability (g a)) ≤ ε) :
    statisticalDistance (eventProbability (p.bind f)) (eventProbability (p.bind g)) ≤ ε := by
  refine iSup_le fun E => max_le ?_ ?_
  · refine tsub_le_iff_left.2 ?_
    rw [eventProbability_bind, eventProbability_bind, add_comm, ← expect_const p ε, ← expect_add]
    exact expect_mono p fun a => (eventProbability_le_of_sd (h a) E).trans_eq (add_comm _ _)
  · refine tsub_le_iff_left.2 ?_
    rw [eventProbability_bind, eventProbability_bind, add_comm, ← expect_const p ε, ← expect_add]
    refine expect_mono p fun a => ?_
    have hsym : statisticalDistance (eventProbability (g a)) (eventProbability (f a)) ≤ ε := by
      refine iSup_le fun S => ?_
      rw [max_comm]
      exact (le_iSup (fun S' => max (eventProbability (f a) S' - eventProbability (g a) S')
        (eventProbability (g a) S' - eventProbability (f a) S')) S).trans (h a)
    exact (eventProbability_le_of_sd hsym E).trans_eq (add_comm _ _)

/-- Left-side composition (data-processing for `PMF.bind`): `SD(p.bind f, q.bind f) ≤ SD(p, q)`. -/
theorem sd_bind_left_le {α β : Type} (p q : PMF α) (f : α → PMF β) :
    statisticalDistance (eventProbability (p.bind f)) (eventProbability (q.bind f)) ≤
      statisticalDistance (eventProbability p) (eventProbability q) := by
  have oneDir : ∀ (u v : PMF α) (E : Set β),
      eventProbability (u.bind f) E - eventProbability (v.bind f) E ≤
        statisticalDistance (eventProbability u) (eventProbability v) := fun u v E => by
    let g : α → ℝ≥0∞ := fun a => eventProbability (f a) E
    have hg1 : ∀ a, g a ≤ 1 := fun a => by
      calc g a ≤ eventProbability (f a) Set.univ := PMF.toOuterMeasure_mono _ (Set.subset_univ _)
        _ = 1 := by simp [eventProbability, PMF.toOuterMeasure_apply]
    let A : Set α := {a | v a < u a}
    have hdiff : expect u g ≤ expect v g + (eventProbability u A - eventProbability v A) := by
      have hterm : ∀ a, u a * g a ≤ v a * g a + (u a - v a) := fun a => by
        by_cases hle : u a ≤ v a
        · exact le_trans (by gcongr) le_self_add
        · have hlt : v a < u a := lt_of_not_ge hle
          calc u a * g a = (v a + (u a - v a)) * g a := by rw [add_tsub_cancel_of_le (le_of_lt hlt)]
            _ = v a * g a + (u a - v a) * g a := add_mul _ _ _
            _ ≤ v a * g a + (u a - v a) * 1 := by gcongr; exact hg1 a
            _ = v a * g a + (u a - v a) := by rw [mul_one]
      have hsum : expect u g ≤ expect v g + ∑' a, (u a - v a) := by
        rw [expect, expect, ← ENNReal.tsum_add]
        exact ENNReal.tsum_le_tsum hterm
      have htsub : ∑' a, (u a - v a) = eventProbability u A - eventProbability v A := by
        have hfin : eventProbability v A ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.one_ne_top
            (le_trans (PMF.toOuterMeasure_mono _ (Set.subset_univ _))
              (by simp [PMF.toOuterMeasure_apply]))
        refine ENNReal.eq_sub_of_add_eq hfin ?_
        rw [eventProbability, PMF.toOuterMeasure_apply, eventProbability, PMF.toOuterMeasure_apply,
          ← ENNReal.tsum_add]
        refine tsum_congr fun a => ?_
        by_cases ha : a ∈ A
        · have hlt : v a < u a := ha
          simp only [Set.indicator_of_mem ha]
          exact tsub_add_cancel_of_le (le_of_lt hlt)
        · have hle : u a ≤ v a := le_of_not_gt ha
          simp [Set.indicator_of_notMem ha, tsub_eq_zero_of_le hle]
      rwa [htsub] at hsum
    rw [eventProbability_bind, eventProbability_bind]
    refine tsub_le_iff_left.2 ?_
    calc expect u g ≤ expect v g + (eventProbability u A - eventProbability v A) := hdiff
      _ ≤ expect v g + statisticalDistance (eventProbability u) (eventProbability v) := by
        gcongr
        exact (le_max_left _ _).trans
          (le_iSup (fun S => max (eventProbability u S - eventProbability v S)
            (eventProbability v S - eventProbability u S)) A)
  refine iSup_le fun E => max_le (oneDir p q E) ?_
  refine (oneDir q p E).trans ?_
  refine iSup_le fun S => ?_
  rw [max_comm]
  exact le_iSup (fun S' => max (eventProbability p S' - eventProbability q S')
    (eventProbability q S' - eventProbability p S')) S

/-- Combined `PMF.bind` statistical distance bound (hybrid step!). -/
theorem sd_bind_le {α β : Type} (p q : PMF α) (f g : α → PMF β) {ε₁ ε₂ : ℝ≥0∞}
    (h1 : statisticalDistance (eventProbability p) (eventProbability q) ≤ ε₁)
    (h2 : ∀ a, statisticalDistance (eventProbability (f a)) (eventProbability (g a)) ≤ ε₂) :
    statisticalDistance (eventProbability (p.bind f)) (eventProbability (q.bind g)) ≤ ε₁ + ε₂ :=
  (distance_triangle _ (eventProbability (q.bind f)) _).trans
    (add_le_add ((sd_bind_left_le p q f).trans h1) (sd_bind_right_le q f g ε₂ h2))

/-- `sd_lrealK_idealF`, a two-sided deferred-salt bound. Combines FlashProve 2's `HashCore.ZK.deferS` (`DeferS.lean:346`) and
`FlashProve.Compiler.Twin2.idealF_le_lrealK` (`Sealed.lean:167`) to prove the exact two-sided
`statisticalDistance` between real salted hashing (`lrealK`) and deferred-salt lazy programming
(`idealF`), without an extra factor of 2. -/
theorem sd_lrealK_idealF {ι S α : Type} [Fintype ι] [Fintype S] [Nonempty S]
    {key : BitString → Option S} {g : G ι S α} {q n : ℕ} {T : Ans}
    (wf : WFS key g (fun _ => none) q) (once : OpensOnce g ∅) (small : Small key T n) :
    statisticalDistance
      (eventProbability ((lrealK g (fun _ => none) T).map Prod.fst))
      (eventProbability ((idealF g T).map Prod.fst))
      ≤ (n + q + Fintype.card ι) * ((Fintype.card ι : ℝ≥0∞) / Fintype.card S) := by
  refine iSup_le fun E => max_le ?_ ?_
  · -- Direction 1: `lrealK ≤ idealF + bound` via `HashCore.ZK.deferS`
    let f : α → ℝ≥0∞ := fun a => if a ∈ E then 1 else 0
    have hf : ∀ a, f a ≤ 1 := fun a => by by_cases h : a ∈ E <;> simp [f, h]
    have hD := deferS wf small f hf
    have e0 : ∀ τ : ι → S, ov (fun _ => none) τ = τ := fun _ => rfl
    have hReal := expect_lrealK f g (fun _ => none) T
    simp only [e0] at hReal
    rw [hReal, expect_idealF f g ∅ T once] at hD
    rw [eventProbability_map, eventProbability_map, eventProbability_eq_expect, eventProbability_eq_expect]
    refine tsub_le_iff_left.2 ?_
    simpa only [Set.mem_preimage, add_comm] using hD
  · -- Direction 2: `idealF ≤ lrealK + bound` via `FlashProve.Compiler.Twin2.idealF_le_lrealK`
    let f : α → ℝ≥0∞ := fun a => if a ∈ E then 1 else 0
    have hf : ∀ a, f a ≤ 1 := fun a => by by_cases h : a ∈ E <;> simp [f, h]
    have hI := idealF_le_lrealK wf once small f hf
    rw [eventProbability_map, eventProbability_map, eventProbability_eq_expect, eventProbability_eq_expect]
    refine tsub_le_iff_left.2 ?_
    simpa only [Set.mem_preimage, add_comm] using hI

end DistTools

/-! ## 2. Concrete FlashProve 2 Salted Merkle Leaf Encoding (`LeafRule.salted`, Tag 1) -/

section ConcreteSaltedLeaf

/-- Exact 32-byte salt space (`2^256` uniform values), matching FlashProve 2's `LeafRule.salted`. -/
abbrev Salt32 : Type := Fin (2 ^ 256)

theorem card_salt32 : Fintype.card Salt32 = 2 ^ 256 := Fintype.card_fin (2 ^ 256)

/-- Exact hash input of FlashProve 2's `LeafRule.salted tree padded` (`Face/CompilerTrees.lean:95-97`):
`tagged 1 (content ++ padding ++ littleEndian 32 s ++ littleEndian 4 place ++ littleEndian 2 (leafMark tree place))`. -/
def leafSaltInput (tree place : ℕ) (padded : Bool) (content : Bytes) (s : Salt32) : BitString :=
  let padding := if padded then List.replicate ((64 - content.length % 64) % 64) 0 else []
  HashCore.bitsOfBytes (tagged 1 (content ++ padding ++ littleEndian 32 s.val ++
    littleEndian 4 place ++ littleEndian 2 (leafMark tree place)))

/-- Concrete key extractor reading the 32-byte salt positioned 6 bytes before the tag byte
of any tag-1 salted Merkle leaf input. Returns `none` on all other tags and all even-length
internal Merkle node hashes. -/
def leafSaltKey (input : BitString) : Option Salt32 :=
  if h : ∃ (s : Salt32) (pre suf : Bytes), suf.length = 6 ∧
      input = HashCore.bitsOfBytes (tagged 1 (pre ++ littleEndian 32 s.val ++ suf))
  then some h.choose else none

theorem littleEndian_inj_32 {a b : ℕ} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256)
    (heq : littleEndian 32 a = littleEndian 32 b) : a = b := by
  have ha' : a < 256 ^ 32 := by
    have : (256 : ℕ) ^ 32 = 2 ^ 256 := by norm_num
    omega
  have hb' : b < 256 ^ 32 := by
    have : (256 : ℕ) ^ 32 = 2 ^ 256 := by norm_num
    omega
  exact HashCore.le_inj ha' hb' (by simpa [littleEndian_eq] using heq)

/-- `leafSaltKey` recovers the 32-byte salt `s` from every FlashProve 2 `LeafRule.salted`
(tag 1) hash input. -/
theorem leafSaltKey_input (tree place : ℕ) (padded : Bool) (content : Bytes) (s : Salt32) :
    leafSaltKey (leafSaltInput tree place padded content s) = some s := by
  let padding : Bytes := if padded then List.replicate ((64 - content.length % 64) % 64) 0 else []
  let pre : Bytes := content ++ padding
  let suf := littleEndian 4 place ++ littleEndian 2 (leafMark tree place)
  have hsuf : suf.length = 6 := by simp [suf, length_of_littleEndian]
  have hInput : leafSaltInput tree place padded content s =
      HashCore.bitsOfBytes (tagged 1 (pre ++ littleEndian 32 s.val ++ suf)) := by
    simp [leafSaltInput, pre, suf, padding, List.append_assoc]
  have hex : ∃ (s' : Salt32) (pre' suf' : Bytes), suf'.length = 6 ∧
      leafSaltInput tree place padded content s =
        HashCore.bitsOfBytes (tagged 1 (pre' ++ littleEndian 32 s'.val ++ suf')) :=
    ⟨s, pre, suf, hsuf, hInput⟩
  unfold leafSaltKey
  rw [dif_pos hex]
  obtain ⟨pre', suf', hsuf', heq⟩ := hex.choose_spec
  have h1 : tagged 1 (pre ++ littleEndian 32 s.val ++ suf) =
      tagged 1 (pre' ++ littleEndian 32 hex.choose.val ++ suf') :=
    HashCore.bitsOfBytes_injective (hInput.symm.trans heq)
  have h2 := (HashCore.Hide.Twin2.tagged_use (by omega) (by omega) h1).2
  have h3 : pre ++ littleEndian 32 s.val = pre' ++ littleEndian 32 hex.choose.val :=
    List.append_inj_left' h2 (hsuf.trans hsuf'.symm)
  have h4 : littleEndian 32 s.val = littleEndian 32 hex.choose.val :=
    List.append_inj_right' h3 (by simp [length_of_littleEndian])
  exact congrArg some (Fin.ext (littleEndian_inj_32 s.isLt hex.choose.isLt h4)).symm

/-- `leafSaltKey` returns `none` on any tagged query whose tag `u < 128` differs from `1`. -/
theorem leafSaltKey_other_tag {u : ℕ} (hu : u < 128) (hne : u ≠ 1) (x : Bytes) :
    leafSaltKey (HashCore.bitsOfBytes (tagged u x)) = none := by
  unfold leafSaltKey
  refine dif_neg fun ⟨_, _, _, _, heq⟩ => hne ?_
  exact (HashCore.Hide.Twin2.tagged_use hu (by omega) (HashCore.bitsOfBytes_injective heq)).1

/-- `leafSaltKey` returns `none` on any even-length hash input (e.g. internal Merkle tree nodes). -/
theorem leafSaltKey_even {b : Bytes} (heven : Even b.length) :
    leafSaltKey (HashCore.bitsOfBytes b) = none := by
  unfold leafSaltKey
  refine dif_neg fun ⟨_, _, _, _, heq⟩ => ?_
  exact HashCore.Hide.Twin2.tagged_even heven (HashCore.bitsOfBytes_injective heq).symm

end ConcreteSaltedLeaf

/-! ## 3. Idealised session layout, the model's read budget `R4`, and the passive verifier -/

section SessionModel

/-- Public stack dimensions and the model's read budget (`R4`) for an idealised `T`-turn session
with `1 + T` salted commitment stacks:
- Stack `0`: model weights `C_W`, with `modelCopies` copies and `modelLeaves` salted leaves per copy;
- Stacks `1 .. T`: per-turn KV-cache stacks `C_kv[0 .. T-1]`, where `C_kv[j]` has `kvCopies j`
  copies and `kvLeaves j` salted leaves per copy.
**Read Budget (`R4`)**: `T ≤ modelCopies` (one distinct copy of `C_W` per turn) and
`∀ j, T - j ≤ kvCopies j` (one distinct copy of `C_kv[j]` for every turn `t ∈ {j .. T-1}`).
`R4` is a hypothesis of this model; KV-Prove's prover does not use one copy per turn (it re-opens a
KV stack in every later turn under FlashProve 2's per-copy batch budget). -/
structure SessionStackLayout (T : ℕ) where
  modelCopies : ℕ
  modelLeaves : ℕ
  modelTree : ℕ
  modelPadded : Bool
  kvCopies : Fin T → ℕ
  kvLeaves : Fin T → ℕ
  kvTree : Fin T → ℕ
  kvPadded : Fin T → Bool
  /-- `R4` read budget for model stack `C_W`: at least `T` copies (one per turn `0 .. T-1`). -/
  budgetModel : T ≤ modelCopies
  /-- `R4` read budget for KV stack `C_kv[j]`: at least `T - j` copies (turns `j .. T-1`). -/
  budgetKV : ∀ j : Fin T, T - j.val ≤ kvCopies j

/-- Finite index set of ALL salted leaves across ALL `1 + T` stacks (`C_W` and `C_kv[0 .. T-1]`)
and ALL working copies. -/
abbrev SessionLeafIdx {T : ℕ} (L : SessionStackLayout T) : Type :=
  Sum (Fin L.modelCopies × Fin L.modelLeaves)
      (Σ j : Fin T, Fin (L.kvCopies j) × Fin (L.kvLeaves j))

instance instLawfulBEqSessionLeafIdx {T : ℕ} {L : SessionStackLayout T} :
    LawfulBEq (SessionLeafIdx L) where
  eq_of_beq {a b} h := by
    rcases a with ⟨c₁, p₁⟩ | ⟨j₁, c₁, p₁⟩ <;> rcases b with ⟨c₂, p₂⟩ | ⟨j₂, c₂, p₂⟩
    · simpa [BEq.beq, Sum.instBEq.beq] using h
    · simp [BEq.beq, Sum.instBEq.beq] at h
    · simp [BEq.beq, Sum.instBEq.beq] at h
    · simpa [BEq.beq, Sum.instBEq.beq, instBEqOfDecidableEq] using h
  rfl {a} := by
    rcases a with ⟨c, p⟩ | ⟨j, c, p⟩
    · simp [BEq.beq, Sum.instBEq.beq]
    · simp [BEq.beq, Sum.instBEq.beq]

/-- Exact total number of salted leaves across `C_W` and all `T` KV stacks `C_kv[0 .. T-1]`. -/
def SessionStackLayout.totalLeaves {T : ℕ} (L : SessionStackLayout T) : ℕ :=
  L.modelCopies * L.modelLeaves + ∑ j : Fin T, L.kvCopies j * L.kvLeaves j

theorem card_sessionLeafIdx {T : ℕ} (L : SessionStackLayout T) :
    Fintype.card (SessionLeafIdx L) = L.totalLeaves := by
  simp [SessionLeafIdx, SessionStackLayout.totalLeaves, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_sigma, Fintype.card_fin]

/-- A leaf reference opened during turn `t : Fin T`:
- `.model place`: leaf `place` in copy `t` of the model stack `C_W`, OR
- `.kv j hj place`: leaf `place` in copy `t - j` of KV stack `C_kv[j]` (`j.val ≤ t.val`).
The copy index is assigned from `(t, j)` by the model, which is how `R4` enters. -/
inductive ActiveRef {T : ℕ} (L : SessionStackLayout T) (t : Fin T) : Type where
  | model (place : Fin L.modelLeaves) : ActiveRef L t
  | kv (j : Fin T) (hj : j.val ≤ t.val) (place : Fin (L.kvLeaves j)) : ActiveRef L t
  deriving DecidableEq

/-- Maps a turn-`t` active leaf reference to its global salted-leaf index in `SessionLeafIdx L`. -/
def refToIdx {T : ℕ} (L : SessionStackLayout T) (t : Fin T) : ActiveRef L t → SessionLeafIdx L
  | .model place =>
      Sum.inl (⟨t.val, lt_of_lt_of_le t.isLt L.budgetModel⟩, place)
  | .kv j hj place =>
      Sum.inr ⟨j, (⟨t.val - j.val, by have := L.budgetKV j; omega⟩, place)⟩

/-- Cross-turn disjointness under the model's copy assignment (`refToIdx_inj_across_turns`):
because turn `t` uses copy `t` of `C_W` and copy `t - j` of `C_kv[j]`, two leaf references from
different turns (or different references in the same turn) do not coincide in `SessionLeafIdx L`. -/
theorem refToIdx_inj_across_turns {T : ℕ} (L : SessionStackLayout T)
    {t₁ t₂ : Fin T} {r₁ : ActiveRef L t₁} {r₂ : ActiveRef L t₂}
    (h : refToIdx L t₁ r₁ = refToIdx L t₂ r₂) :
    t₁ = t₂ ∧ HEq r₁ r₂ := by
  cases r₁ with
  | model p₁ =>
    cases r₂ with
    | model p₂ =>
      simp only [refToIdx, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff] at h
      obtain ⟨ht, hp⟩ := h
      have ht' : t₁ = t₂ := Fin.ext ht
      subst ht'
      exact ⟨rfl, by rw [Fin.ext hp]⟩
    | kv _ _ _ => simp [refToIdx] at h
  | kv j₁ hj₁ p₁ =>
    cases r₂ with
    | model _ => simp [refToIdx] at h
    | kv j₂ hj₂ p₂ =>
      simp only [refToIdx, Sum.inr.injEq, Sigma.mk.inj_iff] at h
      obtain ⟨hj, hrest⟩ := h
      subst hj
      simp only [heq_eq_eq, Prod.mk.injEq, Fin.ext_iff] at hrest
      obtain ⟨hsub, hp⟩ := hrest
      have ht : t₁ = t₂ := Fin.ext (by omega)
      subst ht
      exact ⟨rfl, by rw [Fin.ext hp]⟩

theorem refToIdx_inj_same_turn {T : ℕ} (L : SessionStackLayout T) (t : Fin T) :
    Function.Injective (refToIdx L t) := fun _ _ h =>
  eq_of_heq (refToIdx_inj_across_turns L h).2

/-- Tree metadata `(tree, place, padded)` for any global leaf index in `SessionLeafIdx L`. -/
def leafMeta {T : ℕ} (L : SessionStackLayout T) : SessionLeafIdx L → ℕ × ℕ × Bool
  | Sum.inl (_, place) => (L.modelTree, place.val, L.modelPadded)
  | Sum.inr ⟨j, (_, place)⟩ => (L.kvTree j, place.val, L.kvPadded j)

/-- FlashProve 2 salted leaf hash input for global index `idx` with content `payload` and salt `s`. -/
def idxSaltInput {T : ℕ} (L : SessionStackLayout T) (idx : SessionLeafIdx L)
    (payload : Bytes) (s : Salt32) : BitString :=
  let (tree, place, padded) := leafMeta L idx
  leafSaltInput tree place padded payload s

theorem leafSaltKey_idxSaltInput {T : ℕ} (L : SessionStackLayout T)
    (idx : SessionLeafIdx L) (payload : Bytes) (s : Salt32) :
    leafSaltKey (idxSaltInput L idx payload s) = some s := by
  unfold idxSaltInput
  exact leafSaltKey_input _ _ _ _ s

/-- Ordered list of ALL leaf indices belonging to the model stack `C_W`. -/
def modelIndices {T : ℕ} (L : SessionStackLayout T) : List (SessionLeafIdx L) :=
  (List.finRange L.modelCopies).flatMap fun c =>
    (List.finRange L.modelLeaves).map fun p => Sum.inl (c, p)

/-- Ordered list of ALL leaf indices belonging to KV stack `C_kv[j]`. -/
def kvIndices {T : ℕ} (L : SessionStackLayout T) (j : Fin T) : List (SessionLeafIdx L) :=
  (List.finRange (L.kvCopies j)).flatMap fun c =>
    (List.finRange (L.kvLeaves j)).map fun p => Sum.inr ⟨j, (c, p)⟩

theorem nodup_modelIndices {T : ℕ} (L : SessionStackLayout T) : (modelIndices L).Nodup := by
  unfold modelIndices
  rw [List.nodup_flatMap]
  refine ⟨fun c _ => (List.nodup_finRange _).map (fun _ _ h => by simpa using h), ?_⟩
  refine (List.nodup_finRange L.modelCopies).imp fun {a b} hne x hxa hxb => ?_
  obtain ⟨p₁, _, rfl⟩ := List.mem_map.1 hxa
  obtain ⟨p₂, _, heq⟩ := List.mem_map.1 hxb
  simp only [Sum.inl.injEq, Prod.mk.injEq] at heq
  exact hne heq.1.symm

theorem nodup_kvIndices {T : ℕ} (L : SessionStackLayout T) (j : Fin T) : (kvIndices L j).Nodup := by
  unfold kvIndices
  rw [List.nodup_flatMap]
  refine ⟨fun c _ => (List.nodup_finRange _).map (fun _ _ h => by simpa using h), ?_⟩
  refine (List.nodup_finRange (L.kvCopies j)).imp fun {a b} hne x hxa hxb => ?_
  obtain ⟨p₁, _, rfl⟩ := List.mem_map.1 hxa
  obtain ⟨p₂, _, heq⟩ := List.mem_map.1 hxb
  simp only [Sum.inr.injEq, Sigma.mk.inj_iff, true_and, heq_eq_eq, Prod.mk.injEq] at heq
  exact hne heq.1.symm

theorem mem_modelIndices {T : ℕ} (L : SessionStackLayout T) (idx : SessionLeafIdx L) :
    idx ∈ modelIndices L ↔ ∃ c p, idx = Sum.inl (c, p) := by
  unfold modelIndices
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
  constructor
  · rintro ⟨c, p, rfl⟩; exact ⟨c, p, rfl⟩
  · rintro ⟨c, p, rfl⟩; exact ⟨c, p, rfl⟩

theorem mem_kvIndices {T : ℕ} (L : SessionStackLayout T) (j : Fin T) (idx : SessionLeafIdx L) :
    idx ∈ kvIndices L j ↔ ∃ c p, idx = Sum.inr ⟨j, (c, p)⟩ := by
  unfold kvIndices
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
  constructor
  · rintro ⟨c, p, rfl⟩; exact ⟨c, p, rfl⟩
  · rintro ⟨c, p, rfl⟩; exact ⟨c, p, rfl⟩

/-- Turn `t`'s publicly observed transcript delivered to the verifier:
- `kvDigests`: the newly committed salted leaf digests of `C_kv[t]`,
- `leak`: turn `t`'s public metadata (prompt, output, turn length),
- `opened`: the opened leaf references, their payloads, and their 32-byte salts,
- `proofMsg`: turn `t`'s IOP proof message. -/
structure TurnTranscript {T : ℕ} (L : SessionStackLayout T) (PublicLeak ProofMsg : Type) (t : Fin T) where
  kvDigests : List (SessionLeafIdx L × Digest)
  leak : PublicLeak
  opened : List (ActiveRef L t × Bytes × Salt32)
  proofMsg : ProofMsg

/-- Complete adversarial view at the end of a `T`-turn session. -/
structure SessionView {T : ℕ} (L : SessionStackLayout T) (PublicLeak ProofMsg : Type) where
  modelDigests : List (SessionLeafIdx L × Digest)
  turns : List (Σ t : Fin T, TurnTranscript L PublicLeak ProofMsg t)
  queryLog : QueryLog
  randomSamples : List ℕ

/-- Multi-turn ROM verifier: interleaves adaptive ROM queries `.query`, private coin flips
`.sample`, and turn requests `.nextTurn` (which receives turn `t`'s `TurnTranscript`), stopping
whenever it chooses. It is passive: it sends the prover nothing, and prompts and leaks are fixed in
advance. `V.QueryBound q` bounds its ROM queries over the whole session. -/
inductive AdaptiveSessionVerifier {T : ℕ} (L : SessionStackLayout T) (PublicLeak ProofMsg : Type) : Type where
  | stop : AdaptiveSessionVerifier L PublicLeak ProofMsg
  | query (input : BitString) (next : Digest → AdaptiveSessionVerifier L PublicLeak ProofMsg) :
      AdaptiveSessionVerifier L PublicLeak ProofMsg
  | sample (bound : ℕ) (next : Fin (bound + 1) → AdaptiveSessionVerifier L PublicLeak ProofMsg) :
      AdaptiveSessionVerifier L PublicLeak ProofMsg
  | nextTurn (next : (t : Fin T) → TurnTranscript L PublicLeak ProofMsg t →
      AdaptiveSessionVerifier L PublicLeak ProofMsg) :
      AdaptiveSessionVerifier L PublicLeak ProofMsg

/-- Upper bound `q` on the number of adaptive ROM queries made by `V` across all turns. -/
def AdaptiveSessionVerifier.QueryBound {T : ℕ} {L : SessionStackLayout T} {PublicLeak ProofMsg : Type} :
    AdaptiveSessionVerifier L PublicLeak ProofMsg → ℕ → Prop
  | .stop, _ => True
  | .query _ _, 0 => False
  | .query _ next, q + 1 => ∀ d, (next d).QueryBound q
  | .sample _ next, q => ∀ i, (next i).QueryBound q
  | .nextTurn next, q => ∀ t tr, (next t tr).QueryBound q

theorem AdaptiveSessionVerifier.QueryBound.mono {T : ℕ} {L : SessionStackLayout T}
    {PublicLeak ProofMsg : Type} :
    ∀ (V : AdaptiveSessionVerifier L PublicLeak ProofMsg) {m n : ℕ},
      m ≤ n → V.QueryBound m → V.QueryBound n
  | .stop, _, _, _, _ => trivial
  | .query _ _, 0, _, _, h => h.elim
  | .query _ next, _ + 1, n, hle, h => by
    cases n with
    | zero => omega
    | succ n' => exact fun d => AdaptiveSessionVerifier.QueryBound.mono (next d) (Nat.le_of_succ_le_succ hle) (h d)
  | .sample _ next, _, _, hle, h => fun i => AdaptiveSessionVerifier.QueryBound.mono (next i) hle (h i)
  | .nextTurn next, _, _, hle, h => fun t tr => AdaptiveSessionVerifier.QueryBound.mono (next t tr) hle (h t tr)

end SessionModel

/-! ## 4. Helper Commit/Open Combinators in `ROA` and `G` -/

section Combinators
variable {T : ℕ} (L : SessionStackLayout T)

/-- Draw uniform `Salt32` inside `G`. -/
def G.draw {ι S τ α : Type} [Fintype τ] [Nonempty τ] (k : τ → G ι S α) : G ι S α :=
  .sample (Fintype.card τ - 1) fun i =>
    k ((Fintype.equivFinOfCardEq (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm).symm i)

theorem lrealK_draw {ι S τ α : Type} [Fintype S] [Nonempty S] [Fintype τ] [Nonempty τ]
    (k : τ → G ι S α) (K : Env ι S) (tbl : Ans) :
    lrealK (G.draw k) K tbl = (unif τ).bind fun t => lrealK (k t) K tbl :=
  unif_bind_equiv _ fun t => lrealK (k t) K tbl

theorem idealF_draw {ι S τ α : Type} [Fintype S] [Nonempty S] [Fintype τ] [Nonempty τ]
    (k : τ → G ι S α) (tbl : Ans) :
    idealF (G.draw k) tbl = (unif τ).bind fun t => idealF (k t) tbl :=
  unif_bind_equiv _ fun t => idealF (k t) tbl

theorem wfs_draw {ι S τ α : Type} [Fintype τ] [Nonempty τ] {key : BitString → Option S}
    {k : τ → G ι S α} {C : Coms ι S} {q : ℕ} (h : ∀ t, WFS key (k t) C q) :
    WFS key (G.draw k) C q :=
  fun _ => h _

theorem opensOnce_draw {ι S τ α : Type} [Fintype τ] [Nonempty τ]
    {k : τ → G ι S α} {U : Set ι} (h : ∀ t, OpensOnce (k t) U) :
    OpensOnce (G.draw k) U :=
  fun _ => h _

/-- Commits a list of salted leaves in `ROA`: draws uniform `Salt32` for each leaf and queries
the random oracle on FlashProve 2's `idxSaltInput` (tag `1`), storing both digests and salts. -/
def commitListROA {α : Type} (payload : SessionLeafIdx L → Bytes) :
    List (SessionLeafIdx L) →
    (List (SessionLeafIdx L × Digest) → (SessionLeafIdx L → Option Salt32) → ROA α) →
    ROA α
  | [], k => k [] (fun _ => none)
  | idx :: rest, k =>
      HashCore.ZK.draw Salt32 fun s =>
        .query (idxSaltInput L idx (payload idx) s) fun d =>
          commitListROA payload rest fun ds salts =>
            k ((idx, d) :: ds) (Function.update salts idx (some s))

/-- Same commitment phase as a `G` program using `G.com`! -/
def commitListG {α : Type} (payload : SessionLeafIdx L → Bytes) :
    List (SessionLeafIdx L) →
    (List (SessionLeafIdx L × Digest) → G (SessionLeafIdx L) Salt32 α) →
    G (SessionLeafIdx L) Salt32 α
  | [], k => k []
  | idx :: rest, k =>
      .com idx (idxSaltInput L idx (payload idx)) fun d =>
        commitListG payload rest fun ds => k ((idx, d) :: ds)

/-- Opens a list of `(ref, payload)` pairs in `ROA` by revealing the stored real salts. -/
def openListROA {t : Fin T} (salts : SessionLeafIdx L → Option Salt32)
    (payload : SessionLeafIdx L → Bytes) :
    List (ActiveRef L t) → List (ActiveRef L t × Bytes × Salt32)
  | [] => []
  | r :: rest =>
      let idx := refToIdx L t r
      (r, payload idx, (salts idx).getD 0) :: openListROA salts payload rest

/-- Opens a list of `(ref, payload)` pairs in `G` via `G.opn`, given the published digest map. -/
def openListG {α : Type} {t : Fin T} (digestOf : SessionLeafIdx L → Digest) :
    List (ActiveRef L t × Bytes) →
    (List (ActiveRef L t × Bytes × Salt32) → G (SessionLeafIdx L) Salt32 α) →
    G (SessionLeafIdx L) Salt32 α
  | [], k => k []
  | (r, content) :: rest, k =>
      let idx := refToIdx L t r
      .opn idx (idxSaltInput L idx content) (digestOf idx) fun s =>
        openListG digestOf rest fun os => k ((r, content, s) :: os)

/-- Overlay of two partial salt maps. -/
def mergeSalts {ι S : Type} (base ext : ι → Option S) : ι → Option S :=
  fun i => (ext i).orElse fun _ => base i

theorem mergeSalts_update {ι S : Type} (base ext : ι → Option S) (i : ι) (s : S) :
    mergeSalts base (Function.update ext i (some s)) = Function.update (mergeSalts base ext) i (some s) := by
  funext j
  by_cases h : j = i
  · subst h; simp [mergeSalts]
  · simp [mergeSalts, Function.update_of_ne h]

theorem mergeSalts_none_right {ι S : Type} (base : ι → Option S) :
    mergeSalts base (fun _ => none) = base := by
  funext j; simp [mergeSalts]

theorem mergeSalts_none_left {ι S : Type} (ext : ι → Option S) :
    mergeSalts (fun _ => none) ext = ext := by
  funext j; cases h : ext j <;> simp [mergeSalts, h]

/-- Exact PMF equality between `lrun (commitListROA ...)` and `(lrealK (commitListG ...)).map Prod.fst`
when committing fresh distinct indices (`Nodup` and disjoint from existing `K`). -/
theorem lrun_commitListROA_eq_lrealK {α : Type} (payload : SessionLeafIdx L → Bytes) :
    ∀ (idxs : List (SessionLeafIdx L))
      (kR : List (SessionLeafIdx L × Digest) → (SessionLeafIdx L → Option Salt32) → ROA α)
      (kG : List (SessionLeafIdx L × Digest) → G (SessionLeafIdx L) Salt32 α)
      (K : Env (SessionLeafIdx L) Salt32) (tbl : Ans),
      idxs.Nodup →
      (∀ i ∈ idxs, K i = none) →
      (∀ ds (ext : SessionLeafIdx L → Option Salt32) tbl',
        (∀ i ∈ idxs, (ext i).isSome) →
        (∀ i ∉ idxs, ext i = none) →
        lrun (kR ds ext) tbl' = (lrealK (kG ds) (mergeSalts K ext) tbl').map Prod.fst) →
      lrun (commitListROA L payload idxs kR) tbl =
        (lrealK (commitListG L payload idxs kG) K tbl).map Prod.fst
  | [], kR, kG, K, tbl, _, _, hcont => by
    simp only [commitListROA, commitListG]
    have h := hcont [] (fun _ => none) tbl (fun _ hm => nomatch hm) (fun _ _ => rfl)
    rwa [mergeSalts_none_right] at h
  | idx :: rest, kR, kG, K, tbl, hnd, hfresh, hcont => by
    obtain ⟨hnotin, hndRest⟩ := List.nodup_cons.1 hnd
    have hKidx : K idx = none := hfresh idx List.mem_cons_self
    simp only [commitListROA, commitListG, lrun_draw, lrealK, FlashProve.Compiler.Twin2.pick, hKidx,
      PMF.map_bind]
    refine congrArg (PMF.bind (unif Salt32)) (funext fun s => ?_)
    simp only [lrun]
    refine congrArg (PMF.bind (askL tbl (idxSaltInput L idx (payload idx) s))) (funext fun z => ?_)
    have hUpdEq : ∀ (d₁ d₂ : DecidableEq (SessionLeafIdx L)),
        @Function.update _ _ d₁ K idx (some s) = @Function.update _ _ d₂ K idx (some s) := fun d₁ d₂ => by
      rw [Subsingleton.elim d₁ d₂]
    rw [hUpdEq _ inferInstance]
    refine lrun_commitListROA_eq_lrealK payload rest
      (fun ds ext => kR ((idx, z.1) :: ds) (Function.update ext idx (some s)))
      (fun ds => kG ((idx, z.1) :: ds))
      (Function.update K idx (some s)) z.2 hndRest
      (fun i hi => by
        rw [Function.update_of_ne (fun (e : i = idx) => hnotin (e ▸ hi))]
        exact hfresh i (List.mem_cons_of_mem _ hi))
      (fun ds ext tbl' hsome hnone => ?_)
    have hMerge : mergeSalts (Function.update K idx (some s)) ext =
        mergeSalts K (Function.update ext idx (some s)) := by
      funext j
      by_cases hj : j = idx
      · subst hj
        simp [mergeSalts, hnone j hnotin]
      · simp [mergeSalts, Function.update_of_ne hj]
    rw [hMerge]
    refine hcont ((idx, z.1) :: ds) (Function.update ext idx (some s)) tbl' ?_ ?_
    · intro i hi
      rcases List.mem_cons.1 hi with rfl | hrest
      · simp
      · rw [Function.update_of_ne (fun (e : i = idx) => hnotin (e ▸ hrest))]
        exact hsome i hrest
    · intro i hi
      have hne : i ≠ idx := fun e => hi (e ▸ List.mem_cons_self)
      have hnr : i ∉ rest := fun hr => hi (List.mem_cons_of_mem _ hr)
      rw [Function.update_of_ne hne]
      exact hnone i hnr

/-- Exact PMF equality for `openListG` under `lrealK` when every opened leaf's salt is already
recorded in `K`! -/
theorem lrealK_openListG_eq {α : Type} {t : Fin T} (payload : SessionLeafIdx L → Bytes)
    (digestOf : SessionLeafIdx L → Digest) :
    ∀ (refs : List (ActiveRef L t))
      (kG : List (ActiveRef L t × Bytes × Salt32) → G (SessionLeafIdx L) Salt32 α)
      (K : Env (SessionLeafIdx L) Salt32) (tbl : Ans),
      (∀ r ∈ refs, (K (refToIdx L t r)).isSome) →
      lrealK (openListG L digestOf (refs.map fun r => (r, payload (refToIdx L t r))) kG) K tbl =
        lrealK (kG (openListROA L K payload refs)) K tbl
  | [], _, _, _, _ => rfl
  | r :: rest, kG, K, tbl, hsome => by
    have hr := hsome r List.mem_cons_self
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hr
    simp only [List.map_cons, openListG, openListROA, lrealK, FlashProve.Compiler.Twin2.pick, hs,
      PMF.pure_bind, Option.getD_some]
    rw [FlashProve.Compiler.Twin2.update_known hs]
    exact lrealK_openListG_eq payload digestOf rest
      (fun os => kG ((r, payload (refToIdx L t r), s) :: os)) K tbl
      (fun r' hr' => hsome r' (List.mem_cons_of_mem _ hr'))

/-- `WFS` preservation for `commitListG`. -/
theorem wfs_commitListG {α : Type} (payload : SessionLeafIdx L → Bytes) :
    ∀ (idxs : List (SessionLeafIdx L))
      (k : List (SessionLeafIdx L × Digest) → G (SessionLeafIdx L) Salt32 α)
      (C : Coms (SessionLeafIdx L) Salt32) (q : ℕ),
      idxs.Nodup →
      (∀ i ∈ idxs, C i = none) →
      (∀ ds, ds.map Prod.fst = idxs →
        WFS leafSaltKey (k ds)
          (fun i => match ds.lookup i with
            | some d => some (idxSaltInput L i (payload i), d)
            | none => C i) q) →
      WFS leafSaltKey (commitListG L payload idxs k) C q
  | [], k, C, q, _, _, hcont => by
    simpa [commitListG] using hcont [] rfl
  | idx :: rest, k, C, q, hnd, hfresh, hcont => by
    obtain ⟨hnotin, hndRest⟩ := List.nodup_cons.1 hnd
    refine ⟨hfresh idx List.mem_cons_self, fun s => leafSaltKey_idxSaltInput L idx (payload idx) s, fun d => ?_⟩
    have hUpdEq : ∀ (d₁ d₂ : DecidableEq (SessionLeafIdx L)),
        @Function.update _ _ d₁ C idx (some (idxSaltInput L idx (payload idx), d)) =
        @Function.update _ _ d₂ C idx (some (idxSaltInput L idx (payload idx), d)) := fun d₁ d₂ => by
      rw [Subsingleton.elim d₁ d₂]
    rw [hUpdEq _ inferInstance]
    refine wfs_commitListG payload rest (fun ds => k ((idx, d) :: ds))
      (Function.update C idx (some (idxSaltInput L idx (payload idx), d))) q hndRest
      (fun i hi => by
        rw [Function.update_of_ne (fun (e : i = idx) => hnotin (e ▸ hi))]
        exact hfresh i (List.mem_cons_of_mem _ hi))
      (fun ds hmap => ?_)
    have hEqC :
        (fun i => match ds.lookup i with
          | some d' => some (idxSaltInput L i (payload i), d')
          | none => Function.update C idx (some (idxSaltInput L idx (payload idx), d)) i) =
        (fun i => match ((idx, d) :: ds).lookup i with
          | some d' => some (idxSaltInput L i (payload i), d')
          | none => C i) := by
      funext i
      by_cases hi : i = idx
      · subst hi
        have hnone : ds.lookup i = none := by
          rw [List.lookup_eq_none_iff]
          intro p hmem
          simp only [bne_iff_ne, ne_eq]
          intro heq
          exact hnotin (hmap ▸ List.mem_map.2 ⟨p, hmem, heq.symm⟩)
        simp [hnone]
      · simp [List.lookup_cons, beq_false_of_ne hi, Function.update_of_ne hi]
    rw [hEqC]
    exact hcont ((idx, d) :: ds) (by simp [hmap])

/-- `WFS` preservation for `openListG` when every opened leaf is committed in `C` with matching digest. -/
theorem wfs_openListG {α : Type} {t : Fin T} (payload : SessionLeafIdx L → Bytes)
    (digestOf : SessionLeafIdx L → Digest) :
    ∀ (refs : List (ActiveRef L t))
      (k : List (ActiveRef L t × Bytes × Salt32) → G (SessionLeafIdx L) Salt32 α)
      (C : Coms (SessionLeafIdx L) Salt32) (q : ℕ),
      (∀ r ∈ refs, C (refToIdx L t r) = some (idxSaltInput L (refToIdx L t r) (payload (refToIdx L t r)),
        digestOf (refToIdx L t r))) →
      (∀ os, WFS leafSaltKey (k os) C q) →
      WFS leafSaltKey (openListG L digestOf (refs.map fun r => (r, payload (refToIdx L t r))) k) C q
  | [], _, _, _, _, hcont => hcont []
  | r :: rest, k, C, q, hcom, hcont =>
      ⟨hcom r List.mem_cons_self, fun s =>
        wfs_openListG payload digestOf rest (fun os => k ((r, payload (refToIdx L t r), s) :: os)) C q
          (fun r' hr' => hcom r' (List.mem_cons_of_mem _ hr')) (fun _ => hcont _)⟩

/-- `OpensOnce` preservation for `commitListG`. -/
theorem opensOnce_commitListG {α : Type} (payload : SessionLeafIdx L → Bytes) :
    ∀ (idxs : List (SessionLeafIdx L))
      (k : List (SessionLeafIdx L × Digest) → G (SessionLeafIdx L) Salt32 α)
      (U : Set (SessionLeafIdx L)),
      (∀ ds, OpensOnce (k ds) U) →
      OpensOnce (commitListG L payload idxs k) U
  | [], _, _, hcont => hcont []
  | _ :: rest, k, U, hcont => fun d =>
      opensOnce_commitListG payload rest (fun ds => k ((_, d) :: ds)) U (fun _ => hcont _)

/-- `OpensOnce` preservation for `openListG` when references are `Nodup` and disjoint from `U`. -/
theorem opensOnce_openListG {α : Type} {t : Fin T} (digestOf : SessionLeafIdx L → Digest) :
    ∀ (opens : List (ActiveRef L t × Bytes))
      (k : List (ActiveRef L t × Bytes × Salt32) → G (SessionLeafIdx L) Salt32 α)
      (U : Set (SessionLeafIdx L)),
      (opens.map Prod.fst).Nodup →
      (∀ p ∈ opens, refToIdx L t p.1 ∉ U) →
      (∀ os, OpensOnce (k os) (U ∪ {idx | ∃ p ∈ opens, refToIdx L t p.1 = idx})) →
      OpensOnce (openListG L digestOf opens k) U
  | [], k, U, _, _, hcont => by
    simpa [openListG] using hcont []
  | (r, content) :: rest, k, U, hnd, hdisj, hcont => by
    obtain ⟨hnotin, hndRest⟩ := List.nodup_cons.1 hnd
    refine ⟨hdisj (r, content) List.mem_cons_self, fun s => ?_⟩
    refine opensOnce_openListG digestOf rest (fun os => k ((r, content, s) :: os))
      (insert (refToIdx L t r) U) hndRest ?_ ?_
    · intro p hp hmem
      rcases Set.mem_insert_iff.1 hmem with heq | hU
      · exact hnotin (List.mem_map.2 ⟨p, hp, refToIdx_inj_same_turn L t heq⟩)
      · exact hdisj p (List.mem_cons_of_mem _ hp) hU
    · intro os
      have hSetEq : insert (refToIdx L t r) U ∪ {idx | ∃ p ∈ rest, refToIdx L t p.1 = idx} =
          U ∪ {idx | ∃ p ∈ (r, content) :: rest, refToIdx L t p.1 = idx} := by
        ext idx
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_ofPred_eq, List.mem_cons]
        constructor
        · rintro ((rfl | hU) | ⟨p, hp, rfl⟩)
          · exact Or.inr ⟨(r, content), Or.inl rfl, rfl⟩
          · exact Or.inl hU
          · exact Or.inr ⟨p, Or.inr hp, rfl⟩
        · rintro (hU | ⟨p, rfl | hp, rfl⟩)
          · exact Or.inl (Or.inr hU)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨p, hp, rfl⟩
      rw [hSetEq]
      exact hcont _

end Combinators

/-! ## 5. Idealised real experiment, simulator, and consistency -/

section RealAndSim
variable {T : ℕ} {L : SessionStackLayout T} {PublicLeak ProofMsg : Type}

/-- An execution of the idealised `T`-turn model, holding the secret model payloads (`modelPayload`),
the secret per-turn KV-cache payloads (`kvPayload`), public leakage `leak`, and the honest
per-turn opening generator `realTurn` (which selects distinct leaf positions in copy `t` of `C_W`
and copy `t - j` of `C_kv[j]`, and outputs turn `t`'s proof message). Positions and the proof
message depend on the tape only, not on the secrets or the oracle; payloads are fixed functions of
the secret, so masking randomness is not expressible. -/
structure RealKVSession (L : SessionStackLayout T) (PublicLeak ProofMsg : Type) where
  modelPayload : Fin L.modelCopies → Fin L.modelLeaves → Bytes
  kvPayload : (j : Fin T) → Fin (L.kvCopies j) → Fin (L.kvLeaves j) → Bytes
  leak : Fin T → PublicLeak
  RealTape : Fin T → Type
  [fintypeTape : ∀ t, Fintype (RealTape t)]
  [nonemptyTape : ∀ t, Nonempty (RealTape t)]
  realTurn : (t : Fin T) → RealTape t → List (ActiveRef L t) × ProofMsg
  realTurnNodup : ∀ t tape, (realTurn t tape).1.Nodup

attribute [instance] RealKVSession.fintypeTape RealKVSession.nonemptyTape

/-- Unified secret leaf payload lookup across all `1 + T` stacks (`C_W` and `C_kv[0 .. T-1]`). -/
def RealKVSession.payload (R : RealKVSession L PublicLeak ProofMsg) : SessionLeafIdx L → Bytes
  | Sum.inl (c, p) => R.modelPayload c p
  | Sum.inr ⟨j, (c, p)⟩ => R.kvPayload j c p

/-- Turn `t`'s opened view in the model (positions, secret payloads from `R.payload`, proof message). -/
def RealKVSession.turnView (R : RealKVSession L PublicLeak ProofMsg) (t : Fin T) (tape : R.RealTape t) :
    List (ActiveRef L t × Bytes) × ProofMsg :=
  let (refs, msg) := R.realTurn t tape
  (refs.map fun r => (r, R.payload (refToIdx L t r)), msg)

/-- The model's interaction loop in the eager ROM: runs against `h ← uniformRandomOracle`,
publishes every salted leaf digest of each new KV stack `C_kv[t]` (from `R.kvPayload t`), and
reveals the secret payloads and salts of every opened leaf. -/
def realStepsROA (R : RealKVSession L PublicLeak ProofMsg) :
    AdaptiveSessionVerifier L PublicLeak ProofMsg →
    (turn : ℕ) →
    (SessionLeafIdx L → Option Salt32) →
    SessionView L PublicLeak ProofMsg →
    ROA (SessionView L PublicLeak ProofMsg)
  | .stop, _, _, view => .done view
  | .query x next, turn, salts, view =>
      .query x fun d =>
        realStepsROA R (next d) turn salts { view with queryLog := view.queryLog ++ [(x, d)] }
  | .sample b next, turn, salts, view =>
      .sample b fun i =>
        realStepsROA R (next i) turn salts { view with randomSamples := view.randomSamples ++ [i.val] }
  | .nextTurn next, turn, salts, view =>
      if ht : turn < T then
        let t : Fin T := ⟨turn, ht⟩
        commitListROA L R.payload (kvIndices L t) fun kvDs kvSalts =>
          let salts' := mergeSalts salts kvSalts
          HashCore.ZK.draw (R.RealTape t) fun tape =>
            let (refs, msg) := R.realTurn t tape
            let opened := openListROA L salts' R.payload refs
            let tr : TurnTranscript L PublicLeak ProofMsg t := ⟨kvDs, R.leak t, opened, msg⟩
            realStepsROA R (next t tr) (turn + 1) salts'
              { view with turns := view.turns ++ [⟨t, tr⟩] }
      else .done view

/-- The model's full experiment (`realSessionROA`):
1. Publishes the digests of all salted leaves of the model stack `C_W` (`modelIndices L`); `C_W`
   is committed fresh in each session here.
2. Runs the adaptive malicious verifier `V` across up to `T` turns. -/
def realSessionROA (R : RealKVSession L PublicLeak ProofMsg)
    (V : AdaptiveSessionVerifier L PublicLeak ProofMsg) :
    ROA (SessionView L PublicLeak ProofMsg) :=
  commitListROA L R.payload (modelIndices L) fun modelDs modelSalts =>
    realStepsROA R V 0 modelSalts ⟨modelDs, [], [], []⟩

/-- The same experiment as a `G` program (`realSessionG`), for applying `deferS`. -/
def realStepsG (R : RealKVSession L PublicLeak ProofMsg) :
    AdaptiveSessionVerifier L PublicLeak ProofMsg →
    (turn : ℕ) →
    (SessionLeafIdx L → Digest) →
    SessionView L PublicLeak ProofMsg →
    G (SessionLeafIdx L) Salt32 (SessionView L PublicLeak ProofMsg)
  | .stop, _, _, view => .done view
  | .query x next, turn, digOf, view =>
      .ask x fun d =>
        realStepsG R (next d) turn digOf { view with queryLog := view.queryLog ++ [(x, d)] }
  | .sample b next, turn, digOf, view =>
      .sample b fun i =>
        realStepsG R (next i) turn digOf { view with randomSamples := view.randomSamples ++ [i.val] }
  | .nextTurn next, turn, digOf, view =>
      if ht : turn < T then
        let t : Fin T := ⟨turn, ht⟩
        commitListG L R.payload (kvIndices L t) fun kvDs =>
          let digOf' : SessionLeafIdx L → Digest := fun i => (kvDs.lookup i).getD (digOf i)
          G.draw fun tape : R.RealTape t =>
            let (refs, msg) := R.realTurn t tape
            openListG L digOf' (refs.map fun r => (r, R.payload (refToIdx L t r))) fun opened =>
              let tr : TurnTranscript L PublicLeak ProofMsg t := ⟨kvDs, R.leak t, opened, msg⟩
              realStepsG R (next t tr) (turn + 1) digOf'
                { view with turns := view.turns ++ [⟨t, tr⟩] }
      else .done view

def realSessionG (R : RealKVSession L PublicLeak ProofMsg)
    (V : AdaptiveSessionVerifier L PublicLeak ProofMsg) :
    G (SessionLeafIdx L) Salt32 (SessionView L PublicLeak ProofMsg) :=
  commitListG L R.payload (modelIndices L) fun modelDs =>
    let digOf : SessionLeafIdx L → Digest := fun i => (modelDs.lookup i).getD (fun _ => false)
    realStepsG R V 0 digOf ⟨modelDs, [], [], []⟩

/-- Stateful ROM simulator (`KVSessionSim`). Its fields take the layout `L`, per-turn leakage
`PublicLeak` and a tape. Note that a `KVSessionSim` value may itself be defined from the secrets
(e.g. from a `RealKVSession`); `multiTurn_rom_zk` does not exclude that. -/
structure KVSessionSim (L : SessionStackLayout T) (PublicLeak ProofMsg : Type) where
  SimTape : Fin T → Type
  [fintypeTape : ∀ t, Fintype (SimTape t)]
  [nonemptyTape : ∀ t, Nonempty (SimTape t)]
  /-- Per-turn honest-verifier simulator: its arguments are `leak : PublicLeak` and a fresh tape;
  outputs simulated `(openedPositions, simulatedPayloads)` and simulated `proofMsg`. -/
  simTurn : (t : Fin T) → PublicLeak → SimTape t → List (ActiveRef L t × Bytes) × ProofMsg

attribute [instance] KVSessionSim.fintypeTape KVSessionSim.nonemptyTape

/-- Simulator's lazy ROM commitment step: samples uniform random digests for all leaves in `idxs`,
without reading payloads. -/
def simCommitList {α : Type} :
    List (SessionLeafIdx L) →
    (List (SessionLeafIdx L × Digest) → PMF α) →
    PMF α
  | [], k => k []
  | idx :: rest, k =>
      (unif Digest).bind fun d =>
        simCommitList rest fun ds => k ((idx, d) :: ds)

/-- Simulator's lazy ROM opening step: draws a fresh uniform `Salt32` for each opened leaf and
lazily programs the ROM table `tbl` via `G.prog` (`if tbl x = none then update else tbl`) so that
hashing `(freshSalt, simPayload)` matches the previously published digest! -/
def simOpenList {α : Type} {t : Fin T} (L : SessionStackLayout T)
    (digOf : SessionLeafIdx L → Digest) :
    List (ActiveRef L t × Bytes) → Ans →
    (List (ActiveRef L t × Bytes × Salt32) → Ans → PMF α) →
    PMF α
  | [], tbl, k => k [] tbl
  | (r, content) :: rest, tbl, k =>
      let idx := refToIdx L t r
      (unif Salt32).bind fun s =>
        let tbl' := G.prog tbl (idxSaltInput L idx content s) (digOf idx)
        simOpenList L digOf rest tbl' fun os tbl'' => k ((r, content, s) :: os) tbl''

/-- The simulator loop (`simStepsExp`):
Maintains a consistent lazy ROM table `tbl : Ans` across all `T` turns and all verifier queries. -/
def simStepsExp (Sim : KVSessionSim L PublicLeak ProofMsg) (leak : Fin T → PublicLeak) :
    AdaptiveSessionVerifier L PublicLeak ProofMsg →
    (turn : ℕ) →
    (SessionLeafIdx L → Digest) →
    Ans →
    SessionView L PublicLeak ProofMsg →
    PMF (SessionView L PublicLeak ProofMsg)
  | .stop, _, _, _, view => PMF.pure view
  | .query x next, turn, digOf, tbl, view =>
      (askL tbl x).bind fun z =>
        simStepsExp Sim leak (next z.1) turn digOf z.2
          { view with queryLog := view.queryLog ++ [(x, z.1)] }
  | .sample b next, turn, digOf, tbl, view =>
      (unif (Fin (b + 1))).bind fun i =>
        simStepsExp Sim leak (next i) turn digOf tbl
          { view with randomSamples := view.randomSamples ++ [i.val] }
  | .nextTurn next, turn, digOf, tbl, view =>
      if ht : turn < T then
        let t : Fin T := ⟨turn, ht⟩
        simCommitList (kvIndices L t) fun kvDs =>
          let digOf' : SessionLeafIdx L → Digest := fun i => (kvDs.lookup i).getD (digOf i)
          (unif (Sim.SimTape t)).bind fun tape =>
            let (opens, msg) := Sim.simTurn t (leak t) tape
            simOpenList L digOf' opens tbl fun opened tbl' =>
              let tr : TurnTranscript L PublicLeak ProofMsg t := ⟨kvDs, leak t, opened, msg⟩
              simStepsExp Sim leak (next t tr) (turn + 1) digOf' tbl'
                { view with turns := view.turns ++ [⟨t, tr⟩] }
      else PMF.pure view

/-- The simulated experiment (`simSessionExp`). Its definition reads only `Sim`, `leak` and `V`;
whether `Sim` itself was built without the secrets is not constrained. -/
def simSessionExp (Sim : KVSessionSim L PublicLeak ProofMsg) (leak : Fin T → PublicLeak)
    (V : AdaptiveSessionVerifier L PublicLeak ProofMsg) :
    PMF (SessionView L PublicLeak ProofMsg) :=
  simCommitList (modelIndices L) fun modelDs =>
    let digOf : SessionLeafIdx L → Digest := fun i => (modelDs.lookup i).getD (fun _ => false)
    simStepsExp Sim leak V 0 digOf (fun _ => none) ⟨modelDs, [], [], []⟩

/-! ### Simulator Oracle Consistency (Probability 1!) -/

/-- A query log is agreed upon by a lazy table `tbl` if every logged `(x, d)` has `tbl x = some d`. -/
def LogInTable (log : QueryLog) (tbl : Ans) : Prop :=
  ∀ x d, (x, d) ∈ log → tbl x = some d

theorem logInTable_consistent {log : QueryLog} {tbl : Ans} (h : LogInTable log tbl) :
    log.Consistent := fun x d₁ d₂ h1 h2 =>
  Option.some.inj ((h x d₁ h1).symm.trans (h x d₂ h2))

theorem logInTable_prog {log : QueryLog} {tbl : Ans} (h : LogInTable log tbl)
    (y : BitString) (l : Digest) : LogInTable log (G.prog tbl y l) := by
  intro x d hmem
  have hx := h x d hmem
  unfold G.prog
  split
  · next heq =>
    rw [Function.update_of_ne (fun e => by subst e; simp [hx] at heq)]
    exact hx
  · exact hx

theorem logInTable_simOpenList {α : Type} {t : Fin T} (digOf : SessionLeafIdx L → Digest)
    (P : α → Prop) :
    ∀ (opens : List (ActiveRef L t × Bytes)) (tbl : Ans)
      (k : List (ActiveRef L t × Bytes × Salt32) → Ans → PMF α) (log : QueryLog),
      LogInTable log tbl →
      (∀ os tbl', LogInTable log tbl' → ∀ a ∈ (k os tbl').support, P a) →
      ∀ a ∈ (simOpenList L digOf opens tbl k).support, P a
  | [], tbl, k, log, hlog, hk, a, ha => hk [] tbl hlog a ha
  | (r, content) :: rest, tbl, k, log, hlog, hk, a, ha => by
    obtain ⟨s, -, ha'⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha
    exact logInTable_simOpenList digOf P rest _ _ log (logInTable_prog hlog _ _)
      (fun os tbl' hlog' => hk _ tbl' hlog') a ha'

theorem simCommitList_support {α : Type} (P : α → Prop) :
    ∀ (idxs : List (SessionLeafIdx L)) (k : List (SessionLeafIdx L × Digest) → PMF α),
      (∀ ds, ∀ a ∈ (k ds).support, P a) →
      ∀ a ∈ (simCommitList idxs k).support, P a
  | [], k, hk, a, ha => hk [] a ha
  | _ :: rest, k, hk, a, ha => by
    obtain ⟨d, -, ha'⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha
    exact simCommitList_support P rest (fun ds => k ((_, d) :: ds)) (fun ds => hk _) a ha'

theorem simStepsExp_consistent (Sim : KVSessionSim L PublicLeak ProofMsg)
    (leak : Fin T → PublicLeak) :
    ∀ (V : AdaptiveSessionVerifier L PublicLeak ProofMsg) (turn : ℕ)
      (digOf : SessionLeafIdx L → Digest) (tbl : Ans) (view : SessionView L PublicLeak ProofMsg),
      LogInTable view.queryLog tbl →
      ∀ final ∈ (simStepsExp Sim leak V turn digOf tbl view).support,
        final.queryLog.Consistent
  | .stop, _, _, _, _, hlog, final, hmem => by
    rw [simStepsExp, PMF.mem_support_pure_iff] at hmem
    exact hmem ▸ logInTable_consistent hlog
  | .query x next, turn, digOf, tbl, view, hlog, final, hmem => by
    obtain ⟨⟨d, tbl'⟩, hstep, hmem'⟩ := (PMF.mem_support_bind_iff _ _ _).1 hmem
    have hlog' : LogInTable (view.queryLog ++ [(x, d)]) tbl' := by
      unfold askL at hstep
      cases htx : tbl x with
      | some d₀ =>
        rw [htx, PMF.mem_support_pure_iff] at hstep
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hstep
        intro y dy hy
        rcases List.mem_append.1 hy with hy | hy
        · exact hlog y dy hy
        · obtain ⟨rfl, rfl⟩ := List.mem_singleton.1 hy; exact htx
      | none =>
        rw [htx, PMF.mem_support_map_iff] at hstep
        obtain ⟨d₀, -, heq⟩ := hstep
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        intro y dy hy
        rcases List.mem_append.1 hy with hy | hy
        · have hy' := hlog y dy hy
          rw [Function.update_of_ne (fun e => by subst e; simp [htx] at hy')]
          exact hy'
        · obtain ⟨rfl, rfl⟩ := List.mem_singleton.1 hy; simp
    exact simStepsExp_consistent Sim leak (next d) turn digOf tbl' _ hlog' final hmem'
  | .sample b next, turn, digOf, tbl, view, hlog, final, hmem => by
    obtain ⟨i, -, hmem'⟩ := (PMF.mem_support_bind_iff _ _ _).1 hmem
    exact simStepsExp_consistent Sim leak (next i) turn digOf tbl
      { view with randomSamples := view.randomSamples ++ [i.val] } hlog final hmem'
  | .nextTurn next, turn, digOf, tbl, view, hlog, final, hmem => by
    unfold simStepsExp at hmem
    split at hmem
    · next ht =>
      let t : Fin T := ⟨turn, ht⟩
      refine simCommitList_support (fun v => v.queryLog.Consistent) _ _ (fun kvDs final' hmem1 => ?_) final hmem
      obtain ⟨tape, -, hmem2⟩ := (PMF.mem_support_bind_iff _ _ _).1 hmem1
      exact logInTable_simOpenList (L := L) _ (fun v => v.queryLog.Consistent) _ tbl _ view.queryLog hlog
        (fun os tbl' hlog' => simStepsExp_consistent Sim leak (next t ⟨kvDs, leak t, os, (Sim.simTurn t (leak t) tape).2⟩)
          (turn + 1) _ tbl'
          { view with turns := view.turns ++ [⟨t, ⟨kvDs, leak t, os, (Sim.simTurn t (leak t) tape).2⟩⟩] } hlog')
        final' hmem2
    · rw [PMF.mem_support_pure_iff] at hmem
      exact hmem ▸ logInTable_consistent hlog

/-- Simulator consistency: against every verifier `V`, `simSessionExp` produces a consistent ROM
query log with probability 1. -/
theorem simSessionExp_consistent (Sim : KVSessionSim L PublicLeak ProofMsg)
    (leak : Fin T → PublicLeak) (V : AdaptiveSessionVerifier L PublicLeak ProofMsg) :
    eventProbability (simSessionExp Sim leak V) {v | ¬ v.queryLog.Consistent} = 0 := by
  refine (PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun final hmem hbad => hbad ?_)
  exact simCommitList_support (fun v => v.queryLog.Consistent) (modelIndices L) _
    (fun modelDs => simStepsExp_consistent Sim leak V 0 _ (fun _ => none) ⟨modelDs, [], [], []⟩
      (fun _ _ h => (List.not_mem_nil h).elim)) final hmem

end RealAndSim

/-! ## 6. Exact Bridges (`Prob` = `lrealK`, `idealF` → `simSessionExp`) and Headline ZK Theorems -/

section MainZKProof
variable {T : ℕ} {L : SessionStackLayout T} {PublicLeak ProofMsg : Type}

/-- Invariant describing which stacks have been committed up to turn `turn`:
`C_W` and all `C_kv[j]` with `j < turn` are committed; `C_kv[j]` with `j ≥ turn` are uncommitted. -/
def EnvBeforeTurn (L : SessionStackLayout T) (turn : ℕ) (K : Env (SessionLeafIdx L) Salt32) : Prop :=
  (∀ c p, (K (Sum.inl (c, p))).isSome) ∧
  (∀ (j : Fin T) c p, j.val < turn → (K (Sum.inr ⟨j, (c, p)⟩)).isSome) ∧
  (∀ (j : Fin T) c p, turn ≤ j.val → K (Sum.inr ⟨j, (c, p)⟩) = none)

def ComsBeforeTurn (R : RealKVSession L PublicLeak ProofMsg) (turn : ℕ)
    (digOf : SessionLeafIdx L → Digest) (C : Coms (SessionLeafIdx L) Salt32) : Prop :=
  (∀ c p, C (Sum.inl (c, p)) = some (idxSaltInput L (Sum.inl (c, p)) (R.payload (Sum.inl (c, p))),
    digOf (Sum.inl (c, p)))) ∧
  (∀ (j : Fin T) c p, j.val < turn →
    C (Sum.inr ⟨j, (c, p)⟩) = some (idxSaltInput L (Sum.inr ⟨j, (c, p)⟩) (R.payload (Sum.inr ⟨j, (c, p)⟩)),
      digOf (Sum.inr ⟨j, (c, p)⟩))) ∧
  (∀ (j : Fin T) c p, turn ≤ j.val → C (Sum.inr ⟨j, (c, p)⟩) = none)

/-- Invariant describing which salted leaves have been opened before turn `turn`:
ONLY leaves whose copy index corresponds to some turn `t' < turn`! -/
def OpenedBeforeTurn (L : SessionStackLayout T) (turn : ℕ) (U : Set (SessionLeafIdx L)) : Prop :=
  ∀ idx ∈ U,
    match idx with
    | Sum.inl (c, _) => c.val < turn
    | Sum.inr ⟨j, (c, _)⟩ => j.val + c.val < turn

/-- Eager-to-lazy-salted equality (statistical distance 0):
`lrun (realStepsROA R V turn K view) tbl = (lrealK (realStepsG R V turn digOf view) K tbl).map Prod.fst`. -/
theorem lrun_realStepsROA_eq_lrealK (R : RealKVSession L PublicLeak ProofMsg) :
    ∀ (V : AdaptiveSessionVerifier L PublicLeak ProofMsg) (turn : ℕ)
      (K : Env (SessionLeafIdx L) Salt32) (digOf : SessionLeafIdx L → Digest)
      (tbl : Ans) (view : SessionView L PublicLeak ProofMsg),
      EnvBeforeTurn L turn K →
      lrun (realStepsROA R V turn K view) tbl =
        (lrealK (realStepsG R V turn digOf view) K tbl).map Prod.fst
  | .stop, _, _, _, _, _, _ => by simp [realStepsROA, realStepsG, lrun, lrealK, PMF.map]
  | .query x next, turn, K, digOf, tbl, view, hEnv => by
    simp only [realStepsROA, realStepsG, lrun, lrealK, PMF.map_bind]
    exact congrArg (PMF.bind (askL tbl x)) (funext fun z =>
      lrun_realStepsROA_eq_lrealK R (next z.1) turn K digOf z.2 _ hEnv)
  | .sample b next, turn, K, digOf, tbl, view, hEnv => by
    simp only [realStepsROA, realStepsG, lrun, lrealK, PMF.map_bind]
    exact congrArg (PMF.bind (unif (Fin (b + 1)))) (funext fun i =>
      lrun_realStepsROA_eq_lrealK R (next i) turn K digOf tbl _ hEnv)
  | .nextTurn next, turn, K, digOf, tbl, view, hEnv => by
    unfold realStepsROA realStepsG
    split
    · next ht =>
      let t : Fin T := ⟨turn, ht⟩
      refine lrun_commitListROA_eq_lrealK L R.payload (kvIndices L t) _ _ K tbl (nodup_kvIndices L t)
        (fun i hi => by
          obtain ⟨c, p, rfl⟩ := (mem_kvIndices L t i).1 hi
          exact hEnv.2.2 t c p le_rfl)
        (fun kvDs ext tbl' hsome hnone => ?_)
      have hEnv' : EnvBeforeTurn L (turn + 1) (mergeSalts K ext) := by
        refine ⟨fun c p => ?_, fun j c p hj => ?_, fun j c p hj => ?_⟩
        · have hn : (Sum.inl (c, p) : SessionLeafIdx L) ∉ kvIndices L t := by
            rw [mem_kvIndices]; rintro ⟨_, _, h⟩; cases h
          simp [mergeSalts, hnone _ hn, hEnv.1 c p]
        · by_cases hjt : j = t
          · subst hjt
            have hm : Sum.inr ⟨t, (c, p)⟩ ∈ kvIndices L t := (mem_kvIndices L t _).2 ⟨c, p, rfl⟩
            obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (hsome _ hm)
            simp [mergeSalts, hs]
          · have hlt : j.val < turn := by have := Fin.val_ne_of_ne hjt; dsimp [t] at this; omega
            have hn : (Sum.inr ⟨j, (c, p)⟩ : SessionLeafIdx L) ∉ kvIndices L t := by
              rw [mem_kvIndices]; rintro ⟨_, _, h⟩
              simp only [Sum.inr.injEq, Sigma.mk.inj_iff] at h
              exact hjt h.1
            simp [mergeSalts, hnone _ hn, hEnv.2.1 j c p hlt]
        · have hne : j ≠ t := fun e => by subst e; dsimp [t] at hj; omega
          have hn : (Sum.inr ⟨j, (c, p)⟩ : SessionLeafIdx L) ∉ kvIndices L t := by
            rw [mem_kvIndices]; rintro ⟨_, _, h⟩
            simp only [Sum.inr.injEq, Sigma.mk.inj_iff] at h
            exact hne h.1
          simp [mergeSalts, hnone _ hn, hEnv.2.2 j c p (by omega)]
      simp only [lrun_draw, lrealK_draw, PMF.map_bind]
      refine congrArg (PMF.bind (unif (R.RealTape t))) (funext fun tape => ?_)
      have hOpenSome : ∀ r ∈ (R.realTurn t tape).1, (mergeSalts K ext (refToIdx L t r)).isSome := by
        intro r _
        cases r with
        | model p => exact hEnv'.1 _ p
        | kv j hj p => exact hEnv'.2.1 j _ p (by dsimp [t] at hj ⊢; omega)
      rw [lrealK_openListG_eq L R.payload _ (R.realTurn t tape).1 _ (mergeSalts K ext) tbl' hOpenSome]
      exact lrun_realStepsROA_eq_lrealK R (next t _) (turn + 1) (mergeSalts K ext) _ tbl' _ hEnv'
    · simp [lrun, lrealK, PMF.map]

theorem prob_realSessionROA_eq_lrealK (R : RealKVSession L PublicLeak ProofMsg)
    (V : AdaptiveSessionVerifier L PublicLeak ProofMsg) (E : Set (SessionView L PublicLeak ProofMsg)) :
    VerifiableInference.Prob (realSessionROA R V) E =
      eventProbability ((lrealK (realSessionG R V) (fun _ => none) (fun _ => none)).map Prod.fst) E := by
  rw [prob_eq_eventProbability_lrun]
  have hPMF : lrun (realSessionROA R V) (fun _ => none) =
      (lrealK (realSessionG R V) (fun _ => none) (fun _ => none)).map Prod.fst := by
    refine lrun_commitListROA_eq_lrealK L R.payload (modelIndices L) _ _ (fun _ => none) (fun _ => none)
      (nodup_modelIndices L) (fun _ _ => rfl) (fun modelDs ext tbl' hsome hnone => ?_)
    rw [mergeSalts_none_left]
    have hEnv0 : EnvBeforeTurn L 0 ext := by
      refine ⟨fun c p => ?_, ?_, fun j c p _ => ?_⟩
      · have hm : Sum.inl (c, p) ∈ modelIndices L := (mem_modelIndices L _).2 ⟨c, p, rfl⟩
        exact hsome _ hm
      · intro _ _ _ h; exact nomatch h
      · have hn : (Sum.inr ⟨j, (c, p)⟩ : SessionLeafIdx L) ∉ modelIndices L := by
          rw [mem_modelIndices]; rintro ⟨_, _, h⟩; cases h
        exact hnone _ hn
    exact lrun_realStepsROA_eq_lrealK R V 0 ext _ tbl' _ hEnv0
  rw [hPMF]

/-- `WFS` for `realSessionG`: every commitment has an extractable 32-byte salt (`leafSaltKey`),
every opening matches its prior commitment, and only the verifier's `q` queries are charged. -/
theorem wfs_realStepsG (R : RealKVSession L PublicLeak ProofMsg) :
    ∀ (V : AdaptiveSessionVerifier L PublicLeak ProofMsg) (q turn : ℕ)
      (digOf : SessionLeafIdx L → Digest) (C : Coms (SessionLeafIdx L) Salt32)
      (view : SessionView L PublicLeak ProofMsg),
      V.QueryBound q →
      ComsBeforeTurn R turn digOf C →
      WFS leafSaltKey (realStepsG R V turn digOf view) C q
  | .stop, _, _, _, _, _, _, _ => trivial
  | .query _ _, 0, _, _, _, _, hq, _ => hq.elim
  | .query _ next, q + 1, turn, digOf, C, view, hq, hC =>
      Or.inr ⟨q, rfl, fun d => wfs_realStepsG R (next d) q turn digOf C _ (hq d) hC⟩
  | .sample _ next, q, turn, digOf, C, view, hq, hC =>
      fun i => wfs_realStepsG R (next i) q turn digOf C _ (hq i) hC
  | .nextTurn next, q, turn, digOf, C, view, hq, hC => by
    unfold realStepsG
    split
    · next ht =>
      let t : Fin T := ⟨turn, ht⟩
      refine wfs_commitListG L R.payload (kvIndices L t) _ C q (nodup_kvIndices L t)
        (fun i hi => by obtain ⟨c, p, rfl⟩ := (mem_kvIndices L t i).1 hi; exact hC.2.2 t c p le_rfl)
        (fun kvDs hmap => ?_)
      let digOf' : SessionLeafIdx L → Digest := fun i => (kvDs.lookup i).getD (digOf i)
      let C' : Coms (SessionLeafIdx L) Salt32 := fun i =>
        match kvDs.lookup i with
        | some d => some (idxSaltInput L i (R.payload i), d)
        | none => C i
      have hLookupSome : ∀ c p, (kvDs.lookup (Sum.inr ⟨t, (c, p)⟩)).isSome := fun c p => by
        have hmem : Sum.inr ⟨t, (c, p)⟩ ∈ kvDs.map Prod.fst := hmap ▸ (mem_kvIndices L t _).2 ⟨c, p, rfl⟩
        obtain ⟨⟨k, d⟩, hkd, hk⟩ := List.mem_map.1 hmem
        dsimp at hk
        rw [hk] at hkd
        by_contra hnone
        have h0 : kvDs.lookup (Sum.inr ⟨t, (c, p)⟩) = none := by
          cases h : kvDs.lookup (Sum.inr ⟨t, (c, p)⟩) with
          | none => rfl
          | some _ => simp [h] at hnone
        have hne := List.lookup_eq_none_iff.1 h0 (Sum.inr ⟨t, (c, p)⟩, d) hkd
        simp at hne
      have hLookupNone : ∀ i, i ∉ kvIndices L t → kvDs.lookup i = none := fun i hni => by
        rw [List.lookup_eq_none_iff]
        intro p hmem
        simp only [bne_iff_ne, ne_eq]
        intro heq
        exact hni (hmap ▸ List.mem_map.2 ⟨p, hmem, heq.symm⟩)
      have hC' : ComsBeforeTurn R (turn + 1) digOf' C' := by
        refine ⟨fun c p => ?_, fun j c p hj => ?_, fun j c p hj => ?_⟩
        · have hn : (Sum.inl (c, p) : SessionLeafIdx L) ∉ kvIndices L t := by
            rw [mem_kvIndices]; rintro ⟨_, _, h⟩; cases h
          simp [C', digOf', hLookupNone _ hn, hC.1 c p]
        · by_cases hjt : j = t
          · subst hjt
            obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (hLookupSome c p)
            simp [C', digOf', hd]
          · have hlt : j.val < turn := by have := Fin.val_ne_of_ne hjt; dsimp [t] at this; omega
            have hn : (Sum.inr ⟨j, (c, p)⟩ : SessionLeafIdx L) ∉ kvIndices L t := by
              rw [mem_kvIndices]; rintro ⟨_, _, h⟩
              simp only [Sum.inr.injEq, Sigma.mk.inj_iff] at h
              exact hjt h.1
            simp [C', digOf', hLookupNone _ hn, hC.2.1 j c p hlt]
        · have hne : j ≠ t := fun e => by subst e; dsimp [t] at hj; omega
          have hn : (Sum.inr ⟨j, (c, p)⟩ : SessionLeafIdx L) ∉ kvIndices L t := by
            rw [mem_kvIndices]; rintro ⟨_, _, h⟩
            simp only [Sum.inr.injEq, Sigma.mk.inj_iff] at h
            exact hne h.1
          simp [C', hLookupNone _ hn, hC.2.2 j c p (by omega)]
      refine wfs_draw fun tape => ?_
      refine wfs_openListG L R.payload digOf' (R.realTurn t tape).1 _ C' q ?_ (fun os => ?_)
      · intro r _
        cases r with
        | model p => exact hC'.1 _ p
        | kv j hj p => exact hC'.2.1 j _ p (by dsimp [t] at hj ⊢; omega)
      · exact wfs_realStepsG R (next t _) q (turn + 1) digOf' C' _ (hq t _) hC'
    · trivial

theorem wfs_realSessionG (R : RealKVSession L PublicLeak ProofMsg)
    (V : AdaptiveSessionVerifier L PublicLeak ProofMsg) {q : ℕ} (hq : V.QueryBound q) :
    WFS leafSaltKey (realSessionG R V) (fun _ => none) q := by
  refine wfs_commitListG L R.payload (modelIndices L) _ (fun _ => none) q (nodup_modelIndices L)
    (fun _ _ => rfl) (fun modelDs hmap => ?_)
  let digOf : SessionLeafIdx L → Digest := fun i => (modelDs.lookup i).getD (fun _ => false)
  let C0 : Coms (SessionLeafIdx L) Salt32 := fun i =>
    match modelDs.lookup i with
    | some d => some (idxSaltInput L i (R.payload i), d)
    | none => none
  have hLookupSome : ∀ c p, (modelDs.lookup (Sum.inl (c, p))).isSome := fun c p => by
    have hmem : Sum.inl (c, p) ∈ modelDs.map Prod.fst := hmap ▸ (mem_modelIndices L _).2 ⟨c, p, rfl⟩
    obtain ⟨⟨k, d⟩, hkd, hk⟩ := List.mem_map.1 hmem
    dsimp at hk
    rw [hk] at hkd
    by_contra hnone
    have h0 : modelDs.lookup (Sum.inl (c, p)) = none := by
      cases h : modelDs.lookup (Sum.inl (c, p)) with
      | none => rfl
      | some _ => simp [h] at hnone
    have hne := List.lookup_eq_none_iff.1 h0 (Sum.inl (c, p), d) hkd
    simp at hne
  have hLookupNone : ∀ i, i ∉ modelIndices L → modelDs.lookup i = none := fun i hni => by
    rw [List.lookup_eq_none_iff]
    intro p hmem
    simp only [bne_iff_ne, ne_eq]
    intro heq
    exact hni (hmap ▸ List.mem_map.2 ⟨p, hmem, heq.symm⟩)
  have hC0 : ComsBeforeTurn R 0 digOf C0 := by
    refine ⟨fun c p => ?_, ?_, fun j c p _ => ?_⟩
    · obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (hLookupSome c p)
      simp [C0, digOf, hd]
    · intro _ _ _ h; exact nomatch h
    · have hn : (Sum.inr ⟨j, (c, p)⟩ : SessionLeafIdx L) ∉ modelIndices L := by
        rw [mem_modelIndices]; rintro ⟨_, _, h⟩; cases h
      simp [C0, hLookupNone _ hn]
  exact wfs_realStepsG R V q 0 digOf C0 _ hq hC0

/-- `OpensOnce` for `realSessionG`, from the model's read budget `R4`: because each turn `t`
opens leaves only in copy `t` of `C_W` and copy `t - j` of `C_kv[j]`, and within each turn
`opens.Nodup`, no leaf in `SessionLeafIdx L` is opened twice. (KV-Prove does not satisfy `R4`.) -/
theorem opensOnce_realStepsG (R : RealKVSession L PublicLeak ProofMsg) :
    ∀ (V : AdaptiveSessionVerifier L PublicLeak ProofMsg) (turn : ℕ)
      (digOf : SessionLeafIdx L → Digest) (U : Set (SessionLeafIdx L))
      (view : SessionView L PublicLeak ProofMsg),
      OpenedBeforeTurn L turn U →
      OpensOnce (realStepsG R V turn digOf view) U
  | .stop, _, _, _, _, _ => trivial
  | .query _ next, turn, digOf, U, view, hU =>
      fun d => opensOnce_realStepsG R (next d) turn digOf U _ hU
  | .sample _ next, turn, digOf, U, view, hU =>
      fun i => opensOnce_realStepsG R (next i) turn digOf U _ hU
  | .nextTurn next, turn, digOf, U, view, hU => by
    unfold realStepsG
    split
    · next ht =>
      let t : Fin T := ⟨turn, ht⟩
      refine opensOnce_commitListG L R.payload (kvIndices L t) _ U fun kvDs => ?_
      refine opensOnce_draw fun tape => ?_
      refine opensOnce_openListG L _ ((R.realTurn t tape).1.map fun r => (r, R.payload (refToIdx L t r))) _ U
        (by simpa [List.map_map, Function.comp_def] using R.realTurnNodup t tape)
        (fun p hp hmem => ?_)
        (fun os => opensOnce_realStepsG R (next t _) (turn + 1) _ _ _ ?_)
      · have hlt := hU _ hmem
        cases hr : p.1 with
        | model pl =>
          rw [hr] at hlt; simp [refToIdx, t] at hlt
        | kv j hj pl =>
          rw [hr] at hlt; dsimp only [t] at hj; simp only [refToIdx, t] at hlt; omega
      · intro idx hidx
        rcases hidx with hOld | ⟨p, _, rfl⟩
        · have hlt := hU idx hOld
          cases idx with
          | inl cp => exact Nat.lt_succ_of_lt hlt
          | inr jcp => exact Nat.lt_succ_of_lt hlt
        · cases p.1 with
          | model pl => simp [refToIdx, t]
          | kv j hj pl => dsimp only [t] at hj; simp only [refToIdx, t]; omega
    · trivial

theorem opensOnce_realSessionG (R : RealKVSession L PublicLeak ProofMsg)
    (V : AdaptiveSessionVerifier L PublicLeak ProofMsg) :
    OpensOnce (realSessionG R V) ∅ :=
  opensOnce_commitListG L R.payload (modelIndices L) _ ∅ fun _ =>
    opensOnce_realStepsG R V 0 _ ∅ _ (fun _ h => h.elim)

/-! ### Multi-Turn Hybrid Composition: `idealF (realSessionG)` → `simSessionExp` -/

theorem idealF_commitListG_eq_simCommitList {α : Type} (payload : SessionLeafIdx L → Bytes) :
    ∀ (idxs : List (SessionLeafIdx L))
      (k : List (SessionLeafIdx L × Digest) → G (SessionLeafIdx L) Salt32 α)
      (tbl : Ans),
      (idealF (commitListG L payload idxs k) tbl).map Prod.fst =
        simCommitList idxs fun ds => (idealF (k ds) tbl).map Prod.fst
  | [], _, _ => rfl
  | _ :: rest, k, tbl => by
    simp only [commitListG, simCommitList, idealF, PMF.map_bind]
    exact congrArg (PMF.bind (unif Digest)) (funext fun d =>
      idealF_commitListG_eq_simCommitList payload rest (fun ds => k ((_, d) :: ds)) tbl)

theorem idealF_openListG_eq_simOpenList {α : Type} {t : Fin T}
    (digOf : SessionLeafIdx L → Digest) :
    ∀ (opens : List (ActiveRef L t × Bytes))
      (k : List (ActiveRef L t × Bytes × Salt32) → G (SessionLeafIdx L) Salt32 α)
      (tbl : Ans),
      (idealF (openListG L digOf opens k) tbl).map Prod.fst =
        simOpenList L digOf opens tbl fun os tbl' => (idealF (k os) tbl').map Prod.fst
  | [], _, _ => rfl
  | (r, content) :: rest, k, tbl => by
    simp only [openListG, simOpenList, idealF, PMF.map_bind]
    exact congrArg (PMF.bind (unif Salt32)) (funext fun s =>
      idealF_openListG_eq_simOpenList digOf rest (fun os => k ((r, content, s) :: os)) _)

/-- Sum of per-turn HVZK errors from turn `turn` through `T - 1`. -/
def tailError {T : ℕ} (ε : Fin T → ℝ≥0∞) (turn : ℕ) : ℝ≥0∞ :=
  ∑ t : Fin T, if turn ≤ t.val then ε t else 0

theorem tailError_zero {T : ℕ} (ε : Fin T → ℝ≥0∞) : tailError ε 0 = ∑ t : Fin T, ε t := by
  simp [tailError]

theorem tailError_split {T : ℕ} (ε : Fin T → ℝ≥0∞) {turn : ℕ} (ht : turn < T) :
    tailError ε turn = ε ⟨turn, ht⟩ + tailError ε (turn + 1) := by
  unfold tailError
  have hterm : ∀ t : Fin T,
      (if turn ≤ t.val then ε t else 0) =
      (if t = ⟨turn, ht⟩ then ε t else 0) + (if turn + 1 ≤ t.val then ε t else 0) := fun t => by
    by_cases h1 : t = ⟨turn, ht⟩
    · subst h1; simp
    · have hne : t.val ≠ turn := fun e => h1 (Fin.ext e)
      by_cases h2 : turn ≤ t.val
      · have h3 : turn + 1 ≤ t.val := by omega
        simp [h1, h2, h3]
      · have h3 : ¬ turn + 1 ≤ t.val := by omega
        simp [h1, h2, h3]
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  simp

/-- Hybrid over turns (`sd_idealF_simStepsExp`):
inside `idealF` (where unopened salted leaves are already decoupled from the secrets),
replacing each turn's real opened view `R.turnView t` with `Sim.simTurn t (R.leak t)` increases
statistical distance by at most `tailError ε turn` (`∑ t ≥ turn, ε t`), using `hTurnHVZK`. -/
theorem sd_idealF_simStepsExp (R : RealKVSession L PublicLeak ProofMsg)
    (Sim : KVSessionSim L PublicLeak ProofMsg) (ε : Fin T → ℝ≥0∞)
    (hTurnHVZK : ∀ t : Fin T,
      statisticalDistance
        (eventProbability ((unif (R.RealTape t)).map (R.turnView t)))
        (eventProbability ((unif (Sim.SimTape t)).map (Sim.simTurn t (R.leak t))))
        ≤ ε t) :
    ∀ (V : AdaptiveSessionVerifier L PublicLeak ProofMsg) (turn : ℕ)
      (digOf : SessionLeafIdx L → Digest) (tbl : Ans) (view : SessionView L PublicLeak ProofMsg),
      statisticalDistance
        (eventProbability ((idealF (realStepsG R V turn digOf view) tbl).map Prod.fst))
        (eventProbability (simStepsExp Sim R.leak V turn digOf tbl view))
        ≤ tailError ε turn
  | .stop, _, _, _, _ => by
    simp only [realStepsG, simStepsExp, idealF, PMF.map, PMF.pure_bind]
    refine iSup_le fun _ => by simp
  | .query x next, turn, digOf, tbl, view => by
    simp only [realStepsG, simStepsExp, idealF, PMF.map_bind]
    exact sd_bind_right_le (askL tbl x) _ _ (tailError ε turn) fun z =>
      sd_idealF_simStepsExp R Sim ε hTurnHVZK (next z.1) turn digOf z.2 _
  | .sample b next, turn, digOf, tbl, view => by
    simp only [realStepsG, simStepsExp, idealF, PMF.map_bind]
    exact sd_bind_right_le (unif (Fin (b + 1))) _ _ (tailError ε turn) fun i =>
      sd_idealF_simStepsExp R Sim ε hTurnHVZK (next i) turn digOf tbl _
  | .nextTurn next, turn, digOf, tbl, view => by
    unfold realStepsG simStepsExp
    split
    · next ht =>
      let t : Fin T := ⟨turn, ht⟩
      rw [idealF_commitListG_eq_simCommitList]
      -- Push `simCommitList` inside `sd_bind_right_le` via induction on `idxs`
      have hCommitSD : ∀ (idxs : List (SessionLeafIdx L))
          (f g : List (SessionLeafIdx L × Digest) → PMF (SessionView L PublicLeak ProofMsg)) (B : ℝ≥0∞),
          (∀ ds, statisticalDistance (eventProbability (f ds)) (eventProbability (g ds)) ≤ B) →
          statisticalDistance (eventProbability (simCommitList idxs f)) (eventProbability (simCommitList idxs g)) ≤ B := by
        intro idxs
        induction idxs with
        | nil => exact fun _ _ _ h => h []
        | cons _ rest ih =>
          intro f g B h
          exact sd_bind_right_le (unif Digest) _ _ B fun d => ih _ _ B (fun ds => h _)
      refine hCommitSD (kvIndices L t) _ _ (tailError ε turn) fun kvDs => ?_
      let digOf' : SessionLeafIdx L → Digest := fun i => (kvDs.lookup i).getD (digOf i)
      -- Rewrite real branch as `((unif (R.RealTape t)).map (R.turnView t)).bind ...`
      -- and sim branch as `((unif (Sim.SimTape t)).map (Sim.simTurn t (R.leak t))).bind ...`!
      rw [idealF_draw, PMF.map_bind]
      have hRealEq :
          ((unif (R.RealTape t)).bind fun tape =>
            (idealF (openListG L digOf' ((R.realTurn t tape).1.map fun r => (r, R.payload (refToIdx L t r)))
              fun opened => realStepsG R (next t ⟨kvDs, R.leak t, opened, (R.realTurn t tape).2⟩) (turn + 1) digOf'
                { view with turns := view.turns ++ [⟨t, ⟨kvDs, R.leak t, opened, (R.realTurn t tape).2⟩⟩] }) tbl).map Prod.fst) =
          ((unif (R.RealTape t)).map (R.turnView t)).bind fun pair =>
            simOpenList L digOf' pair.1 tbl fun opened tbl' =>
              (idealF (realStepsG R (next t ⟨kvDs, R.leak t, opened, pair.2⟩) (turn + 1) digOf'
                { view with turns := view.turns ++ [⟨t, ⟨kvDs, R.leak t, opened, pair.2⟩⟩] }) tbl').map Prod.fst := by
        rw [PMF.bind_map]
        refine congrArg (PMF.bind (unif (R.RealTape t))) (funext fun tape => ?_)
        rw [idealF_openListG_eq_simOpenList]
        rfl
      have hSimEq :
          ((unif (Sim.SimTape t)).bind fun tape =>
            simOpenList L digOf' (Sim.simTurn t (R.leak t) tape).1 tbl fun opened tbl' =>
              simStepsExp Sim R.leak (next t ⟨kvDs, R.leak t, opened, (Sim.simTurn t (R.leak t) tape).2⟩)
                (turn + 1) digOf' tbl'
                { view with turns := view.turns ++ [⟨t, ⟨kvDs, R.leak t, opened, (Sim.simTurn t (R.leak t) tape).2⟩⟩] }) =
          ((unif (Sim.SimTape t)).map (Sim.simTurn t (R.leak t))).bind fun pair =>
            simOpenList L digOf' pair.1 tbl fun opened tbl' =>
              simStepsExp Sim R.leak (next t ⟨kvDs, R.leak t, opened, pair.2⟩)
                (turn + 1) digOf' tbl'
                { view with turns := view.turns ++ [⟨t, ⟨kvDs, R.leak t, opened, pair.2⟩⟩] } := by
        rw [PMF.bind_map]; rfl
      rw [hRealEq, hSimEq, tailError_split ε ht]
      refine sd_bind_le _ _ _ _ (hTurnHVZK t) fun pair => ?_
      -- Push `simOpenList` through `sd_bind_right_le`
      have hOpenSD : ∀ (opens : List (ActiveRef L t × Bytes)) (tbl₀ : Ans)
          (f g : List (ActiveRef L t × Bytes × Salt32) → Ans → PMF (SessionView L PublicLeak ProofMsg)) (B : ℝ≥0∞),
          (∀ os tbl', statisticalDistance (eventProbability (f os tbl')) (eventProbability (g os tbl')) ≤ B) →
          statisticalDistance
            (eventProbability (simOpenList L digOf' opens tbl₀ f))
            (eventProbability (simOpenList L digOf' opens tbl₀ g)) ≤ B := by
        intro opens
        induction opens with
        | nil => exact fun _ _ _ _ h => h [] _
        | cons p rest ih =>
          intro tbl₀ f g B h
          exact sd_bind_right_le (unif Salt32) _ _ B fun s =>
            ih _ (fun os tbl' => f ((p.1, p.2, s) :: os) tbl')
                 (fun os tbl' => g ((p.1, p.2, s) :: os) tbl') B (fun os tbl' => h _ tbl')
      exact hOpenSD pair.1 tbl _ _ (tailError ε (turn + 1)) fun opened tbl' =>
        sd_idealF_simStepsExp R Sim ε hTurnHVZK (next t _) (turn + 1) digOf' tbl' _
    · simp only [idealF, PMF.map, PMF.pure_bind]
      refine iSup_le fun _ => by simp

/-- `multiTurn_rom_zk` (idealised model, conditional on per-turn HVZK).
For a layout `L` of the idealised model (which includes the `R4` hypothesis), an execution `R`,
a simulator `Sim`, per-turn errors `ε` with `hTurnHVZK` ASSUMED, and a passive `q`-query verifier `V`:
1. the statistical distance between the eager `uniformRandomOracle` experiment of the model and the
   simulated experiment is at most
     `(∑ t : Fin T, ε t) + (q + L.totalLeaves) * (L.totalLeaves / 2^256)`
   where `L.totalLeaves = m_W * L_W + ∑ j, m_j * L_j` is the total number of salted leaves across
   all `1 + T` stacks, and
2. the simulator's ROM query log is `Consistent` with probability 1.
`Sim` is not restricted: it may be defined from `R`, in which case `hTurnHVZK` holds with `ε = 0`.
So this theorem alone does not show that a simulator without the secrets exists; see
`multiTurn_rom_indistinguishable`. -/
theorem multiTurn_rom_zk (R : RealKVSession L PublicLeak ProofMsg)
    (Sim : KVSessionSim L PublicLeak ProofMsg) (ε : Fin T → ℝ≥0∞)
    (hTurnHVZK : ∀ t : Fin T,
      statisticalDistance
        (eventProbability ((unif (R.RealTape t)).map (R.turnView t)))
        (eventProbability ((unif (Sim.SimTape t)).map (Sim.simTurn t (R.leak t))))
        ≤ ε t)
    (V : AdaptiveSessionVerifier L PublicLeak ProofMsg) {q : ℕ} (hq : V.QueryBound q) :
    statisticalDistance
      (VerifiableInference.Prob (realSessionROA R V))
      (eventProbability (simSessionExp Sim R.leak V))
      ≤ (∑ t : Fin T, ε t) +
        ((q + L.totalLeaves : ℕ) : ℝ≥0∞) * ((L.totalLeaves : ℝ≥0∞) / 2 ^ 256) ∧
    eventProbability (simSessionExp Sim R.leak V) {v | ¬ v.queryLog.Consistent} = 0 := by
  refine ⟨?_, simSessionExp_consistent Sim R.leak V⟩
  have hProbEq : VerifiableInference.Prob (realSessionROA R V) =
      eventProbability ((lrealK (realSessionG R V) (fun _ => none) (fun _ => none)).map Prod.fst) :=
    funext fun E => prob_realSessionROA_eq_lrealK R V E
  rw [hProbEq]
  -- Step 1: Real salted hashing (`lrealK`) → Ideal deferred-salt programming (`idealF`) via `deferS`!
  have hSmall0 : Small leafSaltKey (fun _ => none) 0 := ⟨∅, by simp, fun _ _ h => nomatch h⟩
  have hDefer := sd_lrealK_idealF (wfs_realSessionG R V hq) (opensOnce_realSessionG R V) hSmall0
  rw [card_sessionLeafIdx, card_salt32] at hDefer
  have hDefer' :
      statisticalDistance
        (eventProbability ((lrealK (realSessionG R V) (fun _ => none) (fun _ => none)).map Prod.fst))
        (eventProbability ((idealF (realSessionG R V) (fun _ => none)).map Prod.fst))
        ≤ ((q + L.totalLeaves : ℕ) : ℝ≥0∞) * ((L.totalLeaves : ℝ≥0∞) / 2 ^ 256) := by
    simpa only [Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using hDefer
  -- Step 2: Ideal deferred-salt real turns → Simulated turns via multi-turn hybrid composition!
  have hSim :
      statisticalDistance
        (eventProbability ((idealF (realSessionG R V) (fun _ => none)).map Prod.fst))
        (eventProbability (simSessionExp Sim R.leak V))
        ≤ ∑ t : Fin T, ε t := by
    unfold realSessionG simSessionExp
    rw [idealF_commitListG_eq_simCommitList]
    have hCommitSD : ∀ (idxs : List (SessionLeafIdx L))
        (f g : List (SessionLeafIdx L × Digest) → PMF (SessionView L PublicLeak ProofMsg)) (B : ℝ≥0∞),
        (∀ ds, statisticalDistance (eventProbability (f ds)) (eventProbability (g ds)) ≤ B) →
        statisticalDistance (eventProbability (simCommitList idxs f)) (eventProbability (simCommitList idxs g)) ≤ B := by
      intro idxs
      induction idxs with
      | nil => exact fun _ _ _ h => h []
      | cons _ rest ih =>
        intro f g B h
        exact sd_bind_right_le (unif Digest) _ _ B fun d => ih _ _ B (fun ds => h _)
    rw [← tailError_zero ε]
    exact hCommitSD (modelIndices L) _ _ (tailError ε 0) fun modelDs =>
      sd_idealF_simStepsExp R Sim ε hTurnHVZK V 0 _ (fun _ => none) ⟨modelDs, [], [], []⟩
  -- Combine via triangle inequality!
  exact (distance_triangle _ _ _).trans ((add_le_add hDefer' hSim).trans_eq (add_comm _ _))

/-- `multiTurn_rom_indistinguishable` (idealised model, conditional on per-turn HVZK).
For two executions `R₁` and `R₂` of the model with the same layout `L` and the same leak
(`R₁.leak = R₂.leak`), if one simulator `Sim` is `ε t`-close to both per-turn views (`hHVZK₁`,
`hHVZK₂`, ASSUMED), then a passive `q`-query verifier `V` distinguishes them with advantage at most
  `2 * ((∑ t : Fin T, ε t) + (q + L.totalLeaves) * (L.totalLeaves / 2^256))`. -/
theorem multiTurn_rom_indistinguishable
    (R₁ R₂ : RealKVSession L PublicLeak ProofMsg)
    (hSameLeak : R₁.leak = R₂.leak)
    (Sim : KVSessionSim L PublicLeak ProofMsg) (ε : Fin T → ℝ≥0∞)
    (hHVZK₁ : ∀ t : Fin T,
      statisticalDistance
        (eventProbability ((unif (R₁.RealTape t)).map (R₁.turnView t)))
        (eventProbability ((unif (Sim.SimTape t)).map (Sim.simTurn t (R₁.leak t))))
        ≤ ε t)
    (hHVZK₂ : ∀ t : Fin T,
      statisticalDistance
        (eventProbability ((unif (R₂.RealTape t)).map (R₂.turnView t)))
        (eventProbability ((unif (Sim.SimTape t)).map (Sim.simTurn t (R₂.leak t))))
        ≤ ε t)
    (V : AdaptiveSessionVerifier L PublicLeak ProofMsg) {q : ℕ} (hq : V.QueryBound q) :
    statisticalDistance
      (VerifiableInference.Prob (realSessionROA R₁ V))
      (VerifiableInference.Prob (realSessionROA R₂ V))
      ≤ 2 * ((∑ t : Fin T, ε t) +
          ((q + L.totalLeaves : ℕ) : ℝ≥0∞) * ((L.totalLeaves : ℝ≥0∞) / 2 ^ 256)) := by
  have h1 := (multiTurn_rom_zk R₁ Sim ε hHVZK₁ V hq).1
  have h2 := (multiTurn_rom_zk R₂ Sim ε hHVZK₂ V hq).1
  rw [← hSameLeak] at h2
  have h2sym :
      statisticalDistance
        (eventProbability (simSessionExp Sim R₁.leak V))
        (VerifiableInference.Prob (realSessionROA R₂ V))
        ≤ (∑ t : Fin T, ε t) +
          ((q + L.totalLeaves : ℕ) : ℝ≥0∞) * ((L.totalLeaves : ℝ≥0∞) / 2 ^ 256) := by
    refine iSup_le fun E => ?_
    rw [max_comm]
    exact (le_iSup (fun S => max (VerifiableInference.Prob (realSessionROA R₂ V) S -
      eventProbability (simSessionExp Sim R₁.leak V) S)
      (eventProbability (simSessionExp Sim R₁.leak V) S -
      VerifiableInference.Prob (realSessionROA R₂ V) S)) E).trans h2
  calc statisticalDistance (VerifiableInference.Prob (realSessionROA R₁ V))
        (VerifiableInference.Prob (realSessionROA R₂ V))
      ≤ statisticalDistance (VerifiableInference.Prob (realSessionROA R₁ V))
          (eventProbability (simSessionExp Sim R₁.leak V)) +
        statisticalDistance (eventProbability (simSessionExp Sim R₁.leak V))
          (VerifiableInference.Prob (realSessionROA R₂ V)) := distance_triangle _ _ _
    _ ≤ ((∑ t : Fin T, ε t) + ((q + L.totalLeaves : ℕ) : ℝ≥0∞) * ((L.totalLeaves : ℝ≥0∞) / 2 ^ 256)) +
        ((∑ t : Fin T, ε t) + ((q + L.totalLeaves : ℕ) : ℝ≥0∞) * ((L.totalLeaves : ℝ≥0∞) / 2 ^ 256)) :=
        add_le_add h1 h2sym
    _ = 2 * ((∑ t : Fin T, ε t) + ((q + L.totalLeaves : ℕ) : ℝ≥0∞) * ((L.totalLeaves : ℝ≥0∞) / 2 ^ 256)) := by
        rw [two_mul]

/-- Constructor `realKVSessionOfHonest`: builds a `RealKVSession` from a model
`N : KL.Eval.Network scheme` and its incremental KV blocks `honestKVBlocks turnLen N texts`, given
leaf encodings `encodeModel`, `encodeKV`, a tape type and `realTurn` as parameters. It is not an
instance: no layout, encoding or `realTurn` is supplied, and `hTurnHVZK` is not discharged. -/
def realKVSessionOfHonest (L : SessionStackLayout T)
    (turnLen : Fin T → ℕ)
    (N : KL.Eval.Network KL.Eval.Transformer.scheme)
    (prompts outputs : Fin T → List Token)
    (encodeModel : KL.Eval.Network KL.Eval.Transformer.scheme → Fin L.modelCopies → Fin L.modelLeaves → Bytes)
    (encodeKV : (j : Fin T) → List KL.Eval.Transformer.KV → Fin (L.kvCopies j) → Fin (L.kvLeaves j) → Bytes)
    (RealTape : Fin T → Type) [∀ t, Fintype (RealTape t)] [∀ t, Nonempty (RealTape t)]
    (realTurn : (t : Fin T) → RealTape t → List (ActiveRef L t) × ProofMsg)
    (realTurnNodup : ∀ t tape, (realTurn t tape).1.Nodup) :
    RealKVSession L (List Token × List Token × ℕ) ProofMsg where
  modelPayload := encodeModel N
  kvPayload := fun j =>
    encodeKV j (honestKVBlocks turnLen N (fun k => prompts k ++ outputs k) j)
  leak := fun t => (prompts t, outputs t, turnLen t)
  RealTape := RealTape
  realTurn := realTurn
  realTurnNodup := realTurnNodup

end MainZKProof

end KVSound

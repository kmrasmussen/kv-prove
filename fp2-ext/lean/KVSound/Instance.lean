-- SPDX-License-Identifier: Apache-2.0
/-
KVSound/Instance.lean: the hypothesis bundle `KVSession` of `multiTurn_sound` is satisfiable.

For `T = 1`, any network `N₀` and any one fixed turn text `prompt₀ ++ output₀`, we build a
`KVSession 1` with every field proved and every error set to `0`. It is a deliberately degenerate
"public statement" instance, and the point of this file is to say exactly how degenerate:

* The model and KV "commitments" are FlashProve 2 `Committed` records whose one-time proof is
  `Rounds.accept []`; their extractors ignore the oracle and return the public `N₀` and the honest
  export `K₀`. `FixesW` / `FixesKV` pin the secrets to exactly those values. So nothing is hidden and
  nothing is bound by the commitment: binding is replaced by the statement being public.
* The batch IOP of turn 0 is `Rounds.accept ()`, and its client test `holds` accepts exactly the one
  pair `(prompt₀, output₀)` (plus FlashProve 2's 32-bit word bounds). `batchSound` then holds because
  the verifier itself knows the whole statement.
* `spec` is arbitrary, but must hold of `N₀` on `prompt₀ ++ output₀` (hypothesis `hspec`).
  `trueSession` takes `spec := True` and needs no hypothesis at all.

What this does show: the fields of `KVSession` are jointly consistent, including `batchSound` at
zero error with a batch IOP that accepts on every path (not the always-rejecting verifier that
FlashProve 2's own `Protocol.RoundByRound` docstring notes is always sound), and including the
label hygiene `allSessionLabelsNodup` (true here because there is exactly one KV stack per label).

What this does NOT show: that any instance exists whose commitments are FlashProve 2's real
Merkle/code-based ones, whose batch is KV-Prove's circuit, or whose verifier accepts more than one
statement. Those need M1-M3 (see the effort estimate). Neither does it prove that the compiled
verifier `verifySession` accepts an honest proof (completeness).
-/
import KVSound.MultiTurnKV

set_option autoImplicit false
noncomputable section

namespace KVSound
open VerifiableInference FlashProve.Compiler
open HashCore hiding Bytes
open KL.Eval.Transformer
open scoped ENNReal

namespace PublicInstance

/-- One salted leaf of length zero: `TreeShape.Regular` holds for every salted rule. -/
def shape : TreeShape := { leaves := 1, leafLength := 0, rule := .salted 0 false }

theorem shape_regular : shape.Regular := by simp [shape, TreeShape.Regular]

/-- A `Committed` record that reveals nothing and proves nothing: its one-time proof accepts at once
with the empty index. Names `base, base+1, base+2` are its anchor, copy and seal. -/
def publicPart (Secret : Type) (base : ℕ) (label sampleLabel : String) : Committed ℕ Secret where
  frame := []
  configuration := []
  publicFiles := []
  label := label
  anchor := (base, shape)
  copy := (base + 1, shape)
  copies := 1
  indexLength := 0
  valuesLength := 0
  Randomness := Unit
  leaf := fun _ _ _ _ => ([], [])
  sampleLabel := sampleLabel
  sampleFrame := []
  sealName := base + 2
  sealTree := 0
  answerLength := 0
  answer := fun _ _ _ _ => ([], [])
  rounds := fun _ _ => .accept []
  linked := fun _ _ _ => true

/-- The chance of an impossible event is `0`. -/
theorem chance_false {Label : Type} (names : List Label) :
    chance names (fun _ => ¬ True) = 0 := by
  simp [chance, eventProbability]

theorem publicPart_samples (Secret : Type) (base : ℕ) (label sampleLabel : String) :
    (publicPart Secret base label sampleLabel).Samples (fun _ _ => True) 0 := by
  intro _ _
  rw [chance_false]

theorem publicPart_regular (Secret : Type) (base : ℕ) (label sampleLabel : String)
    (hl : ShortLabel label) (hs : ShortLabel sampleLabel) :
    (publicPart Secret base label sampleLabel).Regular 0 (fun _ => []) := by
  refine ⟨shape_regular, shape_regular, fun _ _ => trivial, ?_⟩
  intro l hmem
  simp only [publicPart, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact hl
  · exact hs

/-- Any relation that holds of the constant extraction is tied by the public part's one-time proof. -/
theorem publicPart_ties (Secret : Type) (base : ℕ) (label sampleLabel : String)
    (string : List Bytes) (tied : Oracle → Bytes × Bytes → Oracle → Prop)
    (htied : ∀ a d c, tied a d c) (anchor : Oracle) (point : Bytes) :
    (publicPart Secret base label sampleLabel).TiesAt string (fun _ => []) tied anchor point := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _
  exact htied _ _ _

theorem shortLabel_of_ascii (s : String) (h : s.length < 2 ^ 32)
    (h' : ∀ c ∈ s.toList, c.toNat < 256) : ShortLabel s := ⟨h, h'⟩

theorem short_model : ShortLabel "kv-model" := ⟨by decide +kernel, by simp⟩
theorem short_model_sample : ShortLabel "kv-model-sample" := ⟨by decide +kernel, by simp⟩
theorem short_cache : ShortLabel "kv-cache-0" := ⟨by decide +kernel, by simp⟩
theorem short_cache_sample : ShortLabel "kv-cache-0-sample" := ⟨by decide +kernel, by simp⟩
theorem short_batch : ShortLabel "kv-batch-0" := ⟨by decide +kernel, by simp⟩

theorem labels_nodup :
    ["kv-model", "kv-model-sample", "kv-cache-0", "kv-cache-0-sample", "kv-batch-0"].Nodup := by
  decide +kernel

/-! ## The honest export and the claim at turn 0 -/

variable (N₀ : KL.Eval.Network scheme) (prompt₀ output₀ : List Token)

/-- The single turn's length. -/
def turnLen : Fin 1 → ℕ := fun _ => (prompt₀ ++ output₀).length

/-- The honest KV export of turn 0: `evalTurn` at offset 0 over the (empty) spliced past cache. -/
def K₀ : List KV :=
  let L := N₀.layers.length
  let B := (N₀.layers.take L).flatten.length
  (evalTurn N₀ 0 (spliceCache B (turnLen prompt₀ output₀) (fun _ => []) 0) (prompt₀ ++ output₀) L).2

/-- The client's test: exactly the one pair, within FlashProve 2's 32-bit word fields. -/
def holds₀ : Bool → Unit → ℕ → Bytes → Option Bytes → List Token → List Token → Bool :=
  fun _ _ _ _ _ prompt output =>
    decide (prompt = prompt₀ ∧ output = output₀ ∧
      ∀ w ∈ prompt.length :: output.length :: (prompt ++ output), w < 2 ^ 32)

/-- Turn 0's batch: the IOP accepts on its only path; the prompt form is the identity. -/
def batch₀ (t : Fin 1) : TurnBatch ℕ 1 t where
  Outcome := Unit
  configuration := []
  label := "kv-batch-0"
  slots := 1
  prompts := { sealed := id, head := fun _ => [], text := id }
  rounds := fun _ _ _ => .accept ()
  maskLength := fun _ => 0
  holds := holds₀ prompt₀ output₀

/-- The turn claim of `multiTurn_sound`, at turn 0, for the public `N₀` and export `K₀`, on the one text,
reduces to `spec` (length and export equality hold by construction). -/
theorem turnStepClaim₀ (greatest : ℕ) (spec : Fin 1 → TurnOutputSpec)
    (hspec : spec 0 prompt₀ output₀
      (fun j => scheme.logits N₀.ends
        (turnTap N₀ greatest 0 (spliceCache (N₀.layers.take N₀.layers.length).flatten.length
          (turnLen prompt₀ output₀) (fun _ => []) 0) (prompt₀ ++ output₀) N₀.layers.length j.val).1)
      (fun j => (turnTap N₀ greatest 0 (spliceCache (N₀.layers.take N₀.layers.length).flatten.length
          (turnLen prompt₀ output₀) (fun _ => []) 0) (prompt₀ ++ output₀) N₀.layers.length j.val).2)
      (fun j i => scheme.activation (turnTap N₀ greatest 0 (spliceCache (N₀.layers.take N₀.layers.length).flatten.length
          (turnLen prompt₀ output₀) (fun _ => []) 0) (prompt₀ ++ output₀) i j.val).1))
    (secrets : ∀ i : Fin 2, TurnSecret 0 i)
    (hW : turnModel secrets = N₀) (hK : secrets 1 = K₀ N₀ prompt₀ output₀) :
    TurnStepClaim (turnLen prompt₀ output₀) greatest spec 0 secrets prompt₀ output₀ := by
  have hsplice : ∀ B, spliceCache B (turnLen prompt₀ output₀) (turnKVs (t := (0 : Fin 1)) secrets) 0 =
      spliceCache B (turnLen prompt₀ output₀) (fun _ => []) 0 :=
    fun B => spliceCache_congr (fun j hj => absurd hj (Nat.not_lt_zero _))
  unfold TurnStepClaim
  simp only [hsplice]
  have hW' : (secrets 0 : KL.Eval.Network scheme) = N₀ := hW
  simp only [turnModel, hW']
  refine ⟨rfl, ?_, hspec⟩
  unfold TurnExportEq
  simp only [hsplice]
  intro ℓ _ pos _ _
  have hK' : turnKV secrets (0 : Fin 1) le_rfl = K₀ N₀ prompt₀ output₀ := hK
  rw [hK']
  exact ⟨rfl, rfl⟩

end PublicInstance

open PublicInstance in
/-- **A `KVSession 1` with every field proved and all errors `0`** (degenerate: public model, one
accepted statement; see the file header for exactly what this does and does not show). -/
def publicSession (N₀ : KL.Eval.Network scheme) (prompt₀ output₀ : List Token) (greatest : ℕ)
    (spec : Fin 1 → TurnOutputSpec)
    (hspec : spec 0 prompt₀ output₀
      (fun j => scheme.logits N₀.ends
        (turnTap N₀ greatest 0 (spliceCache (N₀.layers.take N₀.layers.length).flatten.length
          (turnLen prompt₀ output₀) (fun _ => []) 0) (prompt₀ ++ output₀) N₀.layers.length j.val).1)
      (fun j => (turnTap N₀ greatest 0 (spliceCache (N₀.layers.take N₀.layers.length).flatten.length
          (turnLen prompt₀ output₀) (fun _ => []) 0) (prompt₀ ++ output₀) N₀.layers.length j.val).2)
      (fun j i => scheme.activation (turnTap N₀ greatest 0 (spliceCache (N₀.layers.take N₀.layers.length).flatten.length
          (turnLen prompt₀ output₀) (fun _ => []) 0) (prompt₀ ++ output₀) i j.val).1)) :
    KVSession 1 where
  Name := ℕ
  greatest := greatest
  turnLen := turnLen prompt₀ output₀
  spec := spec
  randomString := []
  pieces := by simp
  modelPart := publicPart (KL.Eval.Network scheme) 0 "kv-model" "kv-model-sample"
  kvPart := fun _ => publicPart (List KV) 3 "kv-cache-0" "kv-cache-0-sample"
  extractW := fun _ => some N₀
  extractKV := fun _ _ => some (K₀ N₀ prompt₀ output₀)
  batch := batch₀ prompt₀ output₀
  maxRound := 0
  stringError := 0
  GoodString := fun _ => True
  stringChance := by rw [chance_false]
  FixesW := fun _ _ _ N => N = N₀
  SeparatesW := fun _ _ => True
  modelSampleError := 0
  modelErrors := fun _ => []
  modelSample := publicPart_samples _ _ _ _
  modelReg := publicPart_regular _ _ _ _ short_model short_model_sample
  modelSampleLe := le_rfl
  modelTies := fun string _ anchor point _ _ _ =>
    publicPart_ties _ _ _ _ string _ (fun _ _ _ => ⟨N₀, rfl, rfl⟩) anchor point
  FixesKV := fun _ _ _ _ K => K = K₀ N₀ prompt₀ output₀
  SeparatesKV := fun _ _ _ => True
  kvSampleError := fun _ => 0
  kvErrors := fun _ _ => []
  kvSample := fun _ => publicPart_samples _ _ _ _
  kvReg := fun _ => publicPart_regular _ _ _ _ short_cache short_cache_sample
  kvSampleLe := fun _ => le_rfl
  kvTies := fun _ string _ anchor point _ _ _ =>
    publicPart_ties _ _ _ _ string _ (fun _ _ _ => ⟨K₀ N₀ prompt₀ output₀, rfl, rfl⟩) anchor point
  batchErrors := fun _ _ => []
  turnTotal := fun _ => 0
  turnTotalBound := fun _ _ _ => by simp
  batchReg := fun t _ _ _ => by
    obtain rfl : t = 0 := Subsingleton.elim _ _
    trivial
  batchMasks := fun t => by
    obtain rfl : t = 0 := Subsingleton.elim _ _
    exact ⟨0, 0, fun _ => ⟨0, by simp, fun _ _ _ => rfl⟩⟩
  batchWords := fun t => by
    obtain rfl : t = 0 := Subsingleton.elim _ _
    refine ⟨fun _ => True, ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ h => h⟩, ?_⟩
    intro _ _ _ _ _ prompt output h
    have h' := of_decide_eq_true h
    exact ⟨trivial, h'.2.2⟩
  batchSound := fun t string _ options datas copies slots _ _ => by
    obtain rfl : t = 0 := Subsingleton.elim _ _
    intro secrets hW hK slot _ prompt _ hholds
    have h' := of_decide_eq_true hholds
    obtain ⟨hp, hout, -⟩ := h'
    rw [hp, hout]
    exact turnStepClaim₀ N₀ prompt₀ output₀ greatest spec hspec secrets hW (hK 0)
  batchLabelShort := fun t => by
    obtain rfl : t = 0 := Subsingleton.elim _ _
    exact short_batch
  allSessionLabelsNodup := labels_nodup

/-- The same session with the trivial spec: no hypothesis at all. -/
def trueSession (N₀ : KL.Eval.Network scheme) (prompt₀ output₀ : List Token) (greatest : ℕ) : KVSession 1 :=
  publicSession N₀ prompt₀ output₀ greatest (fun _ _ _ _ _ _ => True) trivial

/-- Non-vacuity of the hypothesis bundle at `T = 1`, relative to any network. -/
theorem kvSession_nonempty_of (N₀ : KL.Eval.Network scheme) : Nonempty (KVSession 1) :=
  ⟨trueSession N₀ [] [] 0⟩

/-- A spec other than `True`: KV-Prove's own `greedyTurnSpec`, on a one-token prompt `[p]` and empty
reply. It holds for every network, because its only content beyond `prompt ≠ []` is a quantifier
over reply positions, and there are none. So this is "spec is not `True`" in form only. -/
def greedySession (N₀ : KL.Eval.Network scheme) (p : Token) (greatest : ℕ) : KVSession 1 :=
  publicSession N₀ [p] [] greatest (fun _ => greedyTurnSpec)
    ⟨List.cons_ne_nil _ _, fun _ hk => absurd hk (by simp)⟩

theorem greedySession_spec (N₀ : KL.Eval.Network scheme) (p : Token) (greatest : ℕ) :
    (greedySession N₀ p greatest).spec = fun _ => greedyTurnSpec := rfl

end KVSound

#print axioms KVSound.publicSession
#print axioms KVSound.trueSession
#print axioms KVSound.kvSession_nonempty_of
#print axioms KVSound.greedySession
#print axioms KVSound.PublicInstance.turnStepClaim₀

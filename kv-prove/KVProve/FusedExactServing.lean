import KVProve.Equivalence
import KVProve.Policy
import KVProve.Prover
import KVProve.M32CostProofs

/-!
# Project 2 (P2-M1): Zero-Copy Fused Exact-Integer Serving Specification (`KVProve/FusedExactServing.lean`)

Formalizes **Option A (Exact-Integer-Only Fused Serving)** from the Project 2 v2 Master Blueprint:
a single fused exact-integer decode engine (`FusedIntDecoder`) executes autoregressive decoding
directly from the exact integer Transformer weights `W` (`IntegerModel.Model`) and writes clamped
12-bit `(K, V)` entries in-place into the prover's shared GPU KV-slab buffer (`SharedKVSlab`),
eliminating both:
1. **BF16-to-Integer Serving Divergence** (`6.81%` token mismatch / `0/96` `.exact` pass rate
   under decoupled BF16 vLLM serving), and
2. **Host-to-Device (H2D) KV-Cache Serialization & Redundant Forward Passes** (`hostToDeviceCopyBytes = 0`).

### Machine-Checked Theorems (0 `sorry`, 0 warnings, standard axioms only)
1. `fused_exact_int_zero_false_refusals`:
   Every honest turn decoded by `FusedIntDecoder` satisfies strict `cap = 0` exact-match
   acceptance (`turnMatchesExact = true` and `turnMatchesPolicy ... (PolicySpan.allExact _) = true`),
   guaranteeing a **0% false refusal rate** (vs. `0/96` `.exact` pass rate under BF16 vLLM).
2. `fused_shared_kv_bit_identical_to_standalone`:
   Token-by-token zero-copy `SharedKVSlab` updates produce **bit-for-bit identical** KV caches,
   logits, greedy choices, and `proveTurnM32` proofs to standalone incremental `KV-Prove`
   (`Equivalence.lean`), with `hostToDeviceCopyBytes = 0`.
3. `fused_exact_serving_strictly_preserves_cap0_zk`:
   Combining zero false refusals with strict `cap = 0` acceptance preserves exact-match
   zero-knowledge: zero clipped-gap spans (zero Front-End Rule 5 fragility), exact `logitGap = 0`
   on every generated token, `0` bytes of clear activations in any accepted `SuccinctTurnProof`,
   and full ZK-RS column hiding (`hidesQueries`).
-/

namespace KVProve

open IntegerTransformer
open OnBytes

/-! ## Section 1: Shared GPU KV-Slab & Fused Exact-Integer Decode Engine -/

/-- Shared GPU VRAM KV-slab buffer co-owned by the live exact-integer decoder and the ZK prover.
    Clamped 12-bit `(K, V)` entries produced during decode are written directly into `layers`
    in-place, avoiding any host-to-device (`H2D`) KV copy (`hostToDeviceCopyBytes = 0`). -/
structure SharedKVSlab where
  len : Nat
  layers : Array LayerKV
  pastOk : Bool
  hostToDeviceCopyBytes : Nat := 0
  deriving Inhabited

/-- Zero-copy view of a `SharedKVSlab` as a `KVProve.KVCache`. -/
def SharedKVSlab.toKVCache (slab : SharedKVSlab) : KVCache :=
  { len := slab.len
    layers := slab.layers
    pastOk := slab.pastOk }

/-- Wrap an existing `KVCache` as a zero-copy `SharedKVSlab` (`hostToDeviceCopyBytes = 0`). -/
def SharedKVSlab.ofKVCache (kv : KVCache) : SharedKVSlab :=
  { len := kv.len
    layers := kv.layers
    pastOk := kv.pastOk
    hostToDeviceCopyBytes := 0 }

/-- Empty GPU KV-slab for a model with `numLayers` transformer layers. -/
def SharedKVSlab.empty (numLayers : Nat) : SharedKVSlab :=
  SharedKVSlab.ofKVCache (KVCache.empty numLayers)

/-- In-place GPU VRAM append of newly computed clamped 12-bit `(K, V)` rows into `SharedKVSlab`.
    Preserves `hostToDeviceCopyBytes` (0 bytes copied over PCIe). -/
def SharedKVSlab.appendInPlace (slab : SharedKVSlab) (newBlock : KVCache)
    (chunkOk : Bool) : SharedKVSlab :=
  let next := KVCache.append slab.toKVCache newBlock chunkOk
  { len := next.len
    layers := next.layers
    pastOk := next.pastOk
    hostToDeviceCopyBytes := slab.hostToDeviceCopyBytes }

theorem SharedKVSlab.appendInPlace_toKVCache (slab : SharedKVSlab) (newBlock : KVCache)
    (chunkOk : Bool) :
    (slab.appendInPlace newBlock chunkOk).toKVCache =
      KVCache.append slab.toKVCache newBlock chunkOk := rfl

theorem SharedKVSlab.appendInPlace_copyBytes (slab : SharedKVSlab) (newBlock : KVCache)
    (chunkOk : Bool) :
    (slab.appendInPlace newBlock chunkOk).hostToDeviceCopyBytes =
      slab.hostToDeviceCopyBytes := rfl

/-- Fused exact-integer decode engine executing `IntegerModel.Model` directly on the exact
    integer weights `W` and writing clamped 12-bit `(K, V)` into `SharedKVSlab`. -/
structure FusedIntDecoder where
  settings : Settings
  tables : Tables
  weights : Weights

/-- Output of decoding one turn (`extInput` prefill + `numGen` autoregressive decode steps)
    via `FusedIntDecoder`. -/
structure FusedDecodeResult where
  turn : Turn
  nextSlab : SharedKVSlab
  allChoices : Array Nat
  allLogits : Matrix
  deriving Inhabited

/-- Autoregressive token-by-token decode loop writing each step's 1-token clamped 12-bit `(K, V)`
    directly into `curSlab` in-place. Returns `none` if any step fails `IntegerModel.Model`
    validity (`wellFormed`, context length, vocabulary, or range conditions). -/
def FusedIntDecoder.decodeLoop (d : FusedIntDecoder) :
    Nat → Option Nat → SharedKVSlab → Array Nat → Array Nat → Matrix →
    Option (Array Nat × SharedKVSlab × Array Nat × Matrix)
  | 0, none, _, _, _, _ => none
  | 0, some _, curSlab, outAcc, choicesAcc, logitsAcc =>
    some (outAcc, curSlab, choicesAcc, logitsAcc)
  | _ + 1, none, _, _, _, _ => none
  | k + 1, some tok, curSlab, outAcc, choicesAcc, logitsAcc =>
    let step := runChunk d.settings d.tables d.weights curSlab.toKVCache #[tok]
    let nextSlab := curSlab.appendInPlace step.newKVBlock step.newKVBlock.pastOk
    d.decodeLoop k step.nextToken? nextSlab
      (outAcc.push tok)
      (choicesAcc ++ step.allChoices)
      (logitsAcc ++ step.allLogits)

/-- Decode one full turn (`extInput` prefill followed by `numGen` autoregressive greedy steps)
    using `FusedIntDecoder`, updating `slab` in-place with zero H2D KV copies. -/
def FusedIntDecoder.decodeTurn (d : FusedIntDecoder) (slab : SharedKVSlab)
    (extInput : Array Nat) (numGen : Nat) : Option FusedDecodeResult :=
  let prefill := runChunk d.settings d.tables d.weights slab.toKVCache extInput
  let slab0 := slab.appendInPlace prefill.newKVBlock prefill.newKVBlock.pastOk
  match d.decodeLoop numGen prefill.nextToken? slab0 #[] prefill.allChoices prefill.allLogits with
  | none => none
  | some (outTokens, finalSlab, allChoices, allLogits) =>
    some
      { turn := { externalInput := extInput, modelOutput := outTokens }
        nextSlab := finalSlab
        allChoices := allChoices
        allLogits := allLogits }

/-- Zero-copy fused M3.2 prover wrapper that reads past `(K, V)` directly from `slab`
    without re-materializing or copying the KV cache. -/
def proveTurnM32FromSharedSlab (s : Settings) (t : Tables) (w : Weights) (pw : ProverZKRSWeights)
    (ps : ProverStateM32) (slab : SharedKVSlab) (turn : Turn) (spans : Array PolicySpan)
    (receipt? : Option InputReceipt) (macKey : ByteArray)
    (numQueries : Nat := 8) : TurnVerdict × ProverStateM32 :=
  proveTurnM32 s t w pw { ps with kv := slab.toKVCache } turn spans receipt? macKey numQueries

/-! ## Section 2: Helper Lemmas (Logit/KV Uniqueness & Zero `logitGap` at `firstArgmax`) -/

/-- `KVCache.matchesTrace` uniquely determines the entire `KVCache` bit-for-bit. -/
theorem KVCache.eq_of_matchesTrace {s : Settings} {tr : Trace} {kv₁ kv₂ : KVCache}
    (h₁ : KVCache.matchesTrace s tr kv₁) (h₂ : KVCache.matchesTrace s tr kv₂) :
    kv₁ = kv₂ := by
  rcases h₁ with ⟨hLen₁, hSz₁, hLyr₁, hOk₁⟩
  rcases h₂ with ⟨hLen₂, hSz₂, hLyr₂, hOk₂⟩
  cases kv₁ with
  | mk len₁ layers₁ pastOk₁ =>
    cases kv₂ with
    | mk len₂ layers₂ pastOk₂ =>
      simp only at hLen₁ hSz₁ hLyr₁ hOk₁ hLen₂ hSz₂ hLyr₂ hOk₂
      have hLenEq : len₁ = len₂ := hLen₁.trans hLen₂.symm
      have hOkEq : pastOk₁ = pastOk₂ := hOk₁.trans hOk₂.symm
      have hLayersEq : layers₁ = layers₂ := by
        apply Array.ext
        · exact hSz₁.trans hSz₂.symm
        · intro l hl₁ hl₂
          have hl : l < s.layers := by omega
          have he₁ := hLyr₁ l hl
          have he₂ := hLyr₂ l hl
          rw [Array.entry_eq_getElem layers₁ l hl₁] at he₁
          rw [Array.entry_eq_getElem layers₂ l hl₂] at he₂
          cases h1 : layers₁[l] with
          | mk k₁ v₁ =>
            cases h2 : layers₂[l] with
            | mk k₂ v₂ =>
              rw [h1] at he₁
              rw [h2] at he₂
              simp only at he₁ he₂
              congr 1
              · exact he₁.1.trans he₂.1.symm
              · exact he₁.2.trans he₂.2.symm
      subst hLenEq; subst hOkEq; subst hLayersEq; rfl

/-- `runChunk`'s `allLogits` is the exact suffix of `(trace ... (past ++ newTokens)).logits`. -/
theorem runChunk_allLogits_eq (s : Settings) (tables : Tables) (weights : Weights)
    (past newTokens : Array Nat) (kv : KVCache)
    (hMatch : KVCache.matchesTrace s (trace s tables weights past) kv) :
    (trace s tables weights (past ++ newTokens)).logits =
      (trace s tables weights past).logits ++ (runChunk s tables weights kv newTokens).allLogits := by
  have hLayers := firstLayersChunk_eq s tables weights past kv
    (newTokens.map fun token => weights.embedding.entry token) s.layers (Nat.le_refl _) hMatch
  rcases hLayers with ⟨_, _, hStream, _⟩
  simp only [trace, runChunk]
  rw [Array.map_append, hStream, Array.map_append, Array.map_append]

/-- Left-cancellation for `Array.append`. -/
theorem Array.append_left_cancel {α : Type} {a b c : Array α} (h : a ++ b = a ++ c) : b = c := by
  have hSz : b.size = c.size := by
    have := congrArg Array.size h
    simp only [Array.size_append] at this
    omega
  apply Array.ext hSz
  intro i hi1 hi2
  have h1 : (a ++ b)[a.size + i]'(by simp; omega) = (a ++ c)[a.size + i]'(by simp; omega) := by
    simp [h]
  rw [Array.getElem_append_right (Nat.le_add_right a.size i),
      Array.getElem_append_right (Nat.le_add_right a.size i)] at h1
  simpa using h1

/-- `firstArgmax f n` is strictly less than `n` whenever `0 < n`. -/
theorem firstArgmax_lt (f : Nat → Int) : ∀ n, 0 < n → firstArgmax f n < n
  | 0, h => by omega
  | 1, _ => by simp [firstArgmax]
  | n + 2, _ => by
    have ih := firstArgmax_lt f (n + 1) (Nat.succ_pos n)
    change (if f (firstArgmax f (n + 1)) < f (n + 1) then n + 1 else firstArgmax f (n + 1)) < n + 2
    by_cases hCmp : f (firstArgmax f (n + 1)) < f (n + 1)
    · rw [if_pos hCmp]; omega
    · rw [if_neg hCmp]; omega

/-- Maximality & strict tie-breaking of `firstArgmax`: for all `j < n`,
    `f j ≤ f (firstArgmax f n)`, and for `j < firstArgmax f n`, `f j < f (firstArgmax f n)`. -/
theorem firstArgmax_spec (f : Nat → Int) :
    ∀ n, 0 < n →
      ∀ j, j < n →
        f j ≤ f (firstArgmax f n) ∧
        (j < firstArgmax f n → f j < f (firstArgmax f n))
  | 0, h, _, _ => by omega
  | 1, _, j, hj => by
    have hj0 : j = 0 := by omega
    subst hj0
    simp [firstArgmax]
  | n + 2, _, j, hj => by
    have ih := firstArgmax_spec f (n + 1) (Nat.succ_pos n)
    change f j ≤ f (if f (firstArgmax f (n + 1)) < f (n + 1) then n + 1 else firstArgmax f (n + 1)) ∧
      (j < (if f (firstArgmax f (n + 1)) < f (n + 1) then n + 1 else firstArgmax f (n + 1)) →
        f j < f (if f (firstArgmax f (n + 1)) < f (n + 1) then n + 1 else firstArgmax f (n + 1)))
    by_cases hCmp : f (firstArgmax f (n + 1)) < f (n + 1)
    · rw [if_pos hCmp]
      by_cases hEq : j = n + 1
      · subst hEq
        exact ⟨Int.le_refl _, fun h => by omega⟩
      · have hjLt : j < n + 1 := by omega
        have hPrev := (ih j hjLt).1
        exact ⟨Int.le_trans hPrev (Int.le_of_lt hCmp), fun _ => Int.lt_of_le_of_lt hPrev hCmp⟩
    · rw [if_neg hCmp]
      by_cases hEq : j = n + 1
      · subst hEq
        have hLe : f (n + 1) ≤ f (firstArgmax f (n + 1)) := by omega
        have hBestLt := firstArgmax_lt f (n + 1) (Nat.succ_pos n)
        exact ⟨hLe, fun h => by omega⟩
      · exact ih j (by omega)

/-- `maxUpTo g m ≤ 0` if `g j ≤ 0` for all `j ≤ m`. -/
private theorem maxUpTo_le_zero (g : Nat → Int) :
    ∀ m, (∀ j, j ≤ m → g j ≤ 0) → maxUpTo g m ≤ 0
  | 0, h => h 0 (Nat.le_refl 0)
  | m + 1, h => by
    have h1 := maxUpTo_le_zero g m (fun j hj => h j (Nat.le_succ_of_le hj))
    have h2 := h (m + 1) (Nat.le_refl (m + 1))
    simp only [maxUpTo, max]
    split <;> omega

/-- `g k ≤ maxUpTo g m` whenever `k ≤ m`. -/
private theorem le_maxUpTo (g : Nat → Int) :
    ∀ m k, k ≤ m → g k ≤ maxUpTo g m
  | 0, k, hk => by
    have hk0 : k = 0 := by omega
    subst hk0; exact Int.le_refl _
  | m + 1, k, hk => by
    simp only [maxUpTo, max]
    by_cases hEq : k = m + 1
    · subst hEq
      split <;> omega
    · have hPrev := le_maxUpTo g m k (by omega)
      split <;> omega

/-- **Exact-Argmax Zero Logit-Gap Lemma:** For any non-empty vocabulary `0 < vocabulary`,
    the greedy `firstArgmax` token has `logitGap = 0` (zero clipped-gap residual). -/
theorem logitGap_firstArgmax_eq_zero (vocabulary : Nat) (logits : IntegerVector)
    (hVoc : 0 < vocabulary) :
    logitGap vocabulary logits (firstArgmax (fun v => logits.entry v) vocabulary) = 0 := by
  let tok := firstArgmax (fun v => logits.entry v) vocabulary
  have hTokLt : tok < vocabulary := firstArgmax_lt (fun v => logits.entry v) vocabulary hVoc
  have hSpec := firstArgmax_spec (fun v => logits.entry v) vocabulary hVoc
  let g : Nat → Int := fun other =>
    logits.entry other - logits.entry tok + if other < tok then 1 else 0
  have hLeZero : maxUpTo g (vocabulary - 1) ≤ 0 := by
    apply maxUpTo_le_zero
    intro j hj
    have hjLt : j < vocabulary := by omega
    have ⟨hLe, hLt⟩ := hSpec j hjLt
    dsimp only [g, tok] at hLe hLt ⊢
    by_cases hJTok : j < tok
    · rw [if_pos hJTok]
      have := hLt hJTok
      omega
    · rw [if_neg hJTok]
      omega
  have hGeZero : 0 ≤ maxUpTo g (vocabulary - 1) := by
    have hAtTok : g tok = 0 := by
      dsimp only [g]
      have hNotLt : ¬ tok < tok := Nat.lt_irrefl tok
      rw [if_neg hNotLt]
      omega
    have hLe := le_maxUpTo g (vocabulary - 1) tok (by omega)
    omega
  exact Int.le_antisymm hLeZero hGeZero

/-! ## Section 3: Core Inductive Invariant for `FusedIntDecoder.decodeLoop` -/

/-- Extracting validity facts from `runChunk ... nextToken? = some tok`. -/
private theorem runChunk_nextToken_some_facts (s : Settings) (tables : Tables) (weights : Weights)
    (kv : KVCache) (newTokens : Array Nat) (tok : Nat)
    (hSome : (runChunk s tables weights kv newTokens).nextToken? = some tok) :
    wellFormed s tables weights = true ∧
    0 < newTokens.size ∧
    (runChunk s tables weights kv newTokens).nextKV.len ≤ s.positions ∧
    (newTokens.all fun t => t < s.vocabulary) = true ∧
    (runChunk s tables weights kv newTokens).nextKV.pastOk = true ∧
    tok = (runChunk s tables weights kv newTokens).allChoices.entry (newTokens.size - 1) := by
  unfold runChunk at hSome
  dsimp only at hSome
  split at hSome
  · rename_i hValid
    injection hSome with hTok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hValid
    rcases hValid with ⟨⟨⟨⟨hWf, hPos⟩, hLen⟩, hVoc⟩, hOk⟩
    refine ⟨hWf, hPos, hLen, hVoc, hOk, hTok.symm⟩
  · cases hSome

/-- For any well-formed model, `0 < s.vocabulary`. -/
private theorem wellFormed_vocab_pos (s : Settings) (tables : Tables) (weights : Weights)
    (hWf : wellFormed s tables weights = true) : 0 < s.vocabulary := by
  unfold wellFormed at hWf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hWf
  exact hWf.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2

/-- Every valid entry of `(runChunk ...).allChoices` is strictly less than `s.vocabulary`. -/
private theorem runChunk_allChoices_entry_lt (s : Settings) (tables : Tables) (weights : Weights)
    (kv : KVCache) (newTokens : Array Nat) (i : Nat)
    (hVoc : 0 < s.vocabulary)
    (hi : i < (runChunk s tables weights kv newTokens).allChoices.size) :
    (runChunk s tables weights kv newTokens).allChoices.entry i < s.vocabulary := by
  unfold runChunk at hi ⊢
  dsimp only at hi ⊢
  rw [Array.entry_map _ _ i (by simpa [Array.size_map] using hi)]
  exact firstArgmax_lt _ s.vocabulary hVoc

/-- Inductive invariant for `FusedIntDecoder.decodeLoop`:
    every autoregressive token-by-token step preserves `KVCache.matchesTrace`, accumulates the
    exact suffix of `trace.choices` and `trace.logits`, incurs `0` additional H2D copy bytes,
    and ensures every generated token equals the full trace's greedy `firstArgmax` choice. -/
private theorem decodeLoop_spec (d : FusedIntDecoder) :
    ∀ (rem : Nat) (nextTok? : Option Nat) (past extInput outAcc : Array Nat)
      (curSlab : SharedKVSlab) (choicesAcc : Array Nat) (logitsAcc : Matrix)
      (outTokens : Array Nat) (finalSlab : SharedKVSlab)
      (allChoices : Array Nat) (allLogits : Matrix),
      0 < extInput.size →
      KVCache.matchesTrace d.settings
        (trace d.settings d.tables d.weights (past ++ (extInput ++ outAcc))) curSlab.toKVCache →
      past.all (fun t => t < d.settings.vocabulary) = true →
      (extInput ++ outAcc).all (fun t => t < d.settings.vocabulary) = true →
      (trace d.settings d.tables d.weights (past ++ (extInput ++ outAcc))).choices =
        (trace d.settings d.tables d.weights past).choices ++ choicesAcc →
      (trace d.settings d.tables d.weights (past ++ (extInput ++ outAcc))).logits =
        (trace d.settings d.tables d.weights past).logits ++ logitsAcc →
      (∀ k, k < outAcc.size →
        (trace d.settings d.tables d.weights (past ++ (extInput ++ outAcc))).choices.entry
          (past.size + extInput.size - 1 + k) = outAcc.entry k) →
      (∀ tok, nextTok? = some tok →
        wellFormed d.settings d.tables d.weights = true ∧
        curSlab.toKVCache.len ≤ d.settings.positions ∧
        curSlab.toKVCache.pastOk = true ∧
        tok = (trace d.settings d.tables d.weights (past ++ (extInput ++ outAcc))).choices.entry
          (past.size + extInput.size + outAcc.size - 1) ∧
        tok < d.settings.vocabulary) →
      d.decodeLoop rem nextTok? curSlab outAcc choicesAcc logitsAcc =
        some (outTokens, finalSlab, allChoices, allLogits) →
      wellFormed d.settings d.tables d.weights = true ∧
      finalSlab.hostToDeviceCopyBytes = curSlab.hostToDeviceCopyBytes ∧
      finalSlab.toKVCache.len ≤ d.settings.positions ∧
      finalSlab.toKVCache.pastOk = true ∧
      (extInput ++ outTokens).all (fun t => t < d.settings.vocabulary) = true ∧
      KVCache.matchesTrace d.settings
        (trace d.settings d.tables d.weights (past ++ (extInput ++ outTokens))) finalSlab.toKVCache ∧
      (trace d.settings d.tables d.weights (past ++ (extInput ++ outTokens))).choices =
        (trace d.settings d.tables d.weights past).choices ++ allChoices ∧
      (trace d.settings d.tables d.weights (past ++ (extInput ++ outTokens))).logits =
        (trace d.settings d.tables d.weights past).logits ++ allLogits ∧
      (∀ k, k < outTokens.size →
        (trace d.settings d.tables d.weights (past ++ (extInput ++ outTokens))).choices.entry
          (past.size + extInput.size - 1 + k) = outTokens.entry k)
  | 0, nextTok?, past, extInput, outAcc, curSlab, choicesAcc, logitsAcc,
    outTokens, finalSlab, allChoices, allLogits,
    _, hMatch, _, hExtOutVoc, hChAcc, hLgAcc, hOutMatch, hNextSpec, hLoop => by
    cases nextTok? with
    | none => simp [FusedIntDecoder.decodeLoop] at hLoop
    | some tok =>
      simp only [FusedIntDecoder.decodeLoop, Option.some.injEq, Prod.mk.injEq] at hLoop
      rcases hLoop with ⟨rfl, rfl, rfl, rfl⟩
      rcases hNextSpec tok rfl with ⟨hWf, hLen, hOk, _, _⟩
      exact ⟨hWf, rfl, hLen, hOk, hExtOutVoc, hMatch, hChAcc, hLgAcc, hOutMatch⟩
  | rem + 1, nextTok?, past, extInput, outAcc, curSlab, choicesAcc, logitsAcc,
    outTokens, finalSlab, allChoices, allLogits,
    hExtPos, hMatch, hPastVoc, hExtOutVoc, hChAcc, hLgAcc, hOutMatch, hNextSpec, hLoop => by
    cases nextTok? with
    | none => simp [FusedIntDecoder.decodeLoop] at hLoop
    | some tok =>
      simp only [FusedIntDecoder.decodeLoop] at hLoop
      rcases hNextSpec tok rfl with ⟨hWf, _, _, hTokEq, hTokVoc⟩
      let curFull := past ++ (extInput ++ outAcc)
      let step := runChunk d.settings d.tables d.weights curSlab.toKVCache #[tok]
      let nextSlab := curSlab.appendInPlace step.newKVBlock step.newKVBlock.pastOk
      have hCurVoc : curFull.all (fun t => t < d.settings.vocabulary) = true := by
        simp only [curFull, Array.all_append_eq, hPastVoc, hExtOutVoc]; rfl
      have hStepEq := runChunk_eq_model d.settings d.tables d.weights curFull #[tok]
        curSlab.toKVCache hMatch (by simp) hCurVoc
      have hStepLogits := runChunk_allLogits_eq d.settings d.tables d.weights curFull #[tok]
        curSlab.toKVCache hMatch
      have hNextTokensEq : past ++ (extInput ++ outAcc.push tok) = curFull ++ #[tok] := by
        simp only [curFull, Array.push_eq_append, Array.append_assoc]
      have hNextSlabMatch :
          KVCache.matchesTrace d.settings
            (trace d.settings d.tables d.weights (past ++ (extInput ++ outAcc.push tok)))
            nextSlab.toKVCache := by
        rw [hNextTokensEq]
        exact hStepEq.2.1
      have hExtOutPushVoc :
          (extInput ++ outAcc.push tok).all (fun t => t < d.settings.vocabulary) = true := by
        rw [Array.push_eq_append, ← Array.append_assoc, Array.all_append_eq, hExtOutVoc]
        simp [hTokVoc]
      have hNextChAcc :
          (trace d.settings d.tables d.weights (past ++ (extInput ++ outAcc.push tok))).choices =
            (trace d.settings d.tables d.weights past).choices ++ (choicesAcc ++ step.allChoices) := by
        rw [hNextTokensEq, hStepEq.2.2, hChAcc, Array.append_assoc]
      have hNextLgAcc :
          (trace d.settings d.tables d.weights (past ++ (extInput ++ outAcc.push tok))).logits =
            (trace d.settings d.tables d.weights past).logits ++ (logitsAcc ++ step.allLogits) := by
        rw [hNextTokensEq, hStepLogits, hLgAcc, Array.append_assoc]
      have hCurChoicesSz :
          (trace d.settings d.tables d.weights curFull).choices.size =
            past.size + extInput.size + outAcc.size := by
        simp [trace, streamAbove_firstLayers_size, curFull]
        omega
      have hStepChoicesSz : (runChunk d.settings d.tables d.weights curSlab.toKVCache #[tok]).allChoices.size = 1 := by
        have hSzEq := congrArg Array.size hStepEq.2.2
        simp only [trace, Array.size_map, streamAbove_firstLayers_size, Array.size_append] at hSzEq
        have hOne : (#[tok] : Array Nat).size = 1 := rfl
        omega
      have hNextOutMatch :
          ∀ k, k < (outAcc.push tok).size →
            (trace d.settings d.tables d.weights (past ++ (extInput ++ outAcc.push tok))).choices.entry
              (past.size + extInput.size - 1 + k) = (outAcc.push tok).entry k := by
        intro k hk
        rw [hNextTokensEq, hStepEq.2.2]
        by_cases hkLt : k < outAcc.size
        · have hIdxLt : past.size + extInput.size - 1 + k <
              (trace d.settings d.tables d.weights curFull).choices.size := by
            rw [hCurChoicesSz]; omega
          rw [Array.entry_append_left _ _ _ hIdxLt, Array.entry_push_lt _ _ _ hkLt]
          exact hOutMatch k hkLt
        · have hkEq : k = outAcc.size := by simp at hk; omega
          subst hkEq
          have hIdxLt : past.size + extInput.size - 1 + outAcc.size <
              (trace d.settings d.tables d.weights curFull).choices.size := by
            rw [hCurChoicesSz]; omega
          rw [Array.entry_append_left _ _ _ hIdxLt, Array.entry_push_eq]
          have hIdxEq : past.size + extInput.size - 1 + outAcc.size =
              past.size + extInput.size + outAcc.size - 1 := by omega
          rw [hIdxEq]
          exact hTokEq.symm
      have hNextSpecStep :
          ∀ tok', step.nextToken? = some tok' →
            wellFormed d.settings d.tables d.weights = true ∧
            nextSlab.toKVCache.len ≤ d.settings.positions ∧
            nextSlab.toKVCache.pastOk = true ∧
            tok' = (trace d.settings d.tables d.weights
              (past ++ (extInput ++ outAcc.push tok))).choices.entry
              (past.size + extInput.size + (outAcc.push tok).size - 1) ∧
            tok' < d.settings.vocabulary := by
        intro tok' hSome'
        rcases runChunk_nextToken_some_facts d.settings d.tables d.weights curSlab.toKVCache
          #[tok] tok' hSome' with ⟨hWf', _, hLen', _, hOk', hTok'Eq⟩
        have hVocPos := wellFormed_vocab_pos d.settings d.tables d.weights hWf'
        have hChoiceVoc : tok' < d.settings.vocabulary := by
          rw [hTok'Eq]
          exact runChunk_allChoices_entry_lt d.settings d.tables d.weights curSlab.toKVCache
            #[tok] 0 hVocPos (by omega)
        have hTok'Trace :
            tok' = (trace d.settings d.tables d.weights
              (past ++ (extInput ++ outAcc.push tok))).choices.entry
              (past.size + extInput.size + (outAcc.push tok).size - 1) := by
          rw [hNextTokensEq, hStepEq.2.2]
          have hIdx : past.size + extInput.size + (outAcc.push tok).size - 1 =
              (trace d.settings d.tables d.weights curFull).choices.size + 0 := by
            rw [hCurChoicesSz]; simp
          rw [hIdx, Array.entry_append_add]
          simpa using hTok'Eq
        exact ⟨hWf', hLen', hOk', hTok'Trace, hChoiceVoc⟩
      have hRec := decodeLoop_spec d rem step.nextToken? past extInput (outAcc.push tok)
        nextSlab (choicesAcc ++ step.allChoices) (logitsAcc ++ step.allLogits)
        outTokens finalSlab allChoices allLogits
        hExtPos hNextSlabMatch hPastVoc hExtOutPushVoc hNextChAcc hNextLgAcc
        hNextOutMatch hNextSpecStep hLoop
      rcases hRec with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩
      exact ⟨r1, r2.trans (SharedKVSlab.appendInPlace_copyBytes curSlab _ _), r3, r4, r5, r6, r7, r8, r9⟩

/-- Master characterization of `FusedIntDecoder.decodeTurn` tying autoregressive decoding
    directly to `IntegerModel.Model` full-prefix `trace`. -/
private theorem decodeTurn_master (d : FusedIntDecoder) (past extInput : Array Nat)
    (slab : SharedKVSlab) (numGen : Nat) (out : FusedDecodeResult)
    (hMatch : KVCache.matchesTrace d.settings (trace d.settings d.tables d.weights past) slab.toKVCache)
    (hPastVoc : past.all (fun t => t < d.settings.vocabulary) = true)
    (hDecode : d.decodeTurn slab extInput numGen = some out) :
    out.turn.externalInput = extInput ∧
    wellFormed d.settings d.tables d.weights = true ∧
    0 < extInput.size ∧
    out.nextSlab.hostToDeviceCopyBytes = slab.hostToDeviceCopyBytes ∧
    out.nextSlab.toKVCache.len ≤ d.settings.positions ∧
    out.nextSlab.toKVCache.pastOk = true ∧
    out.turn.tokens.all (fun t => t < d.settings.vocabulary) = true ∧
    KVCache.matchesTrace d.settings
      (trace d.settings d.tables d.weights (past ++ out.turn.tokens)) out.nextSlab.toKVCache ∧
    (trace d.settings d.tables d.weights (past ++ out.turn.tokens)).choices =
      (trace d.settings d.tables d.weights past).choices ++ out.allChoices ∧
    (trace d.settings d.tables d.weights (past ++ out.turn.tokens)).logits =
      (trace d.settings d.tables d.weights past).logits ++ out.allLogits ∧
    (∀ k, k < out.turn.modelOutput.size →
      (trace d.settings d.tables d.weights (past ++ out.turn.tokens)).choices.entry
        (past.size + extInput.size - 1 + k) = out.turn.modelOutput.entry k) := by
  unfold FusedIntDecoder.decodeTurn at hDecode
  dsimp only at hDecode
  let prefill := runChunk d.settings d.tables d.weights slab.toKVCache extInput
  let slab0 := slab.appendInPlace prefill.newKVBlock prefill.newKVBlock.pastOk
  cases hLoop : d.decodeLoop numGen prefill.nextToken? slab0 #[] prefill.allChoices prefill.allLogits with
  | none => simp [prefill, slab0, hLoop] at hDecode
  | some tup =>
    rcases tup with ⟨outTokens, finalSlab, allChoices, allLogits⟩
    simp only [prefill, slab0, hLoop, Option.some.injEq] at hDecode
    subst hDecode
    have hPrefSome : ∃ tok0, prefill.nextToken? = some tok0 := by
      cases hP : prefill.nextToken? with
      | none =>
        cases numGen <;> simp [FusedIntDecoder.decodeLoop, hP] at hLoop
      | some tok0 => exact ⟨tok0, rfl⟩
    rcases hPrefSome with ⟨tok0, hTok0⟩
    rcases runChunk_nextToken_some_facts d.settings d.tables d.weights slab.toKVCache extInput tok0 hTok0
      with ⟨hWf0, hExtPos, hLen0, hExtVoc, hOk0, hTok0Eq⟩
    have hPrefStep := runChunk_eq_model d.settings d.tables d.weights past extInput
      slab.toKVCache hMatch hExtPos hPastVoc
    have hPrefLogits := runChunk_allLogits_eq d.settings d.tables d.weights past extInput
      slab.toKVCache hMatch
    have hPastChoicesSz : (trace d.settings d.tables d.weights past).choices.size = past.size := by
      simp [trace, streamAbove_firstLayers_size]
    have hPrefChoicesSz :
        (runChunk d.settings d.tables d.weights slab.toKVCache extInput).allChoices.size =
          extInput.size := by
      have hSzEq := congrArg Array.size hPrefStep.2.2
      simp only [trace, Array.size_map, streamAbove_firstLayers_size, Array.size_append] at hSzEq
      omega
    have hPrefSpec :
        ∀ tok, prefill.nextToken? = some tok →
          wellFormed d.settings d.tables d.weights = true ∧
          slab0.toKVCache.len ≤ d.settings.positions ∧
          slab0.toKVCache.pastOk = true ∧
          tok = (trace d.settings d.tables d.weights (past ++ (extInput ++ #[]))).choices.entry
            (past.size + extInput.size + (#[] : Array Nat).size - 1) ∧
          tok < d.settings.vocabulary := by
      intro tok hEq
      have hEq0 : tok = tok0 := by rw [hTok0] at hEq; injection hEq with hEq'; exact hEq'.symm
      subst hEq0
      have hVocPos := wellFormed_vocab_pos d.settings d.tables d.weights hWf0
      have hChoiceVoc : tok < d.settings.vocabulary := by
        rw [hTok0Eq]
        exact runChunk_allChoices_entry_lt d.settings d.tables d.weights slab.toKVCache
          extInput (extInput.size - 1) hVocPos (by omega)
      have hTokTrace :
          tok = (trace d.settings d.tables d.weights (past ++ (extInput ++ #[]))).choices.entry
            (past.size + extInput.size + (#[] : Array Nat).size - 1) := by
        simp only [Array.append_empty, Array.size_empty, Nat.add_zero]
        rw [hPrefStep.2.2]
        have hIdx : past.size + extInput.size - 1 =
            (trace d.settings d.tables d.weights past).choices.size + (extInput.size - 1) := by
          rw [hPastChoicesSz]; omega
        rw [hIdx, Array.entry_append_add]
        exact hTok0Eq
      exact ⟨hWf0, hLen0, hOk0, hTokTrace, hChoiceVoc⟩
    have hRes := decodeLoop_spec d numGen prefill.nextToken? past extInput #[]
      slab0 prefill.allChoices prefill.allLogits
      outTokens finalSlab allChoices allLogits
      hExtPos (by simpa using hPrefStep.2.1) hPastVoc (by simpa using hExtVoc)
      (by simpa using hPrefStep.2.2) (by simpa using hPrefLogits)
      (fun k hk => by simp at hk) hPrefSpec hLoop
    rcases hRes with ⟨rWf, rCopy, rLen, rOk, rVoc, rMatch, rCh, rLg, rOut⟩
    refine ⟨rfl, rWf, hExtPos, rCopy.trans (SharedKVSlab.appendInPlace_copyBytes slab _ _),
      rLen, rOk, rVoc, rMatch, rCh, rLg, rOut⟩

/-! ## Section 4: Theorem 1 — Zero False Refusals Under Strict `cap = 0` Exact-Match -/

/-- **Theorem 1 (`fused_exact_int_zero_false_refusals`):**
    Whenever the fused exact-integer serving engine `FusedIntDecoder` decodes an honest turn
    from a valid `SharedKVSlab` matching `past`, **100% of honest turns satisfy strict `cap = 0`
    exact-match acceptance** (`turnMatchesExact = true` AND
    `turnMatchesPolicy ... (PolicySpan.allExact _) = true`), eliminating the `6.81%` token
    divergence and `0/96` `.exact` pass rate of decoupled BF16 vLLM serving. -/
theorem fused_exact_int_zero_false_refusals (d : FusedIntDecoder)
    (past extInput : Array Nat) (slab : SharedKVSlab) (numGen : Nat) (out : FusedDecodeResult)
    (hMatch : KVCache.matchesTrace d.settings (trace d.settings d.tables d.weights past) slab.toKVCache)
    (hPastVoc : past.all (fun t => t < d.settings.vocabulary) = true)
    (hDecode : d.decodeTurn slab extInput numGen = some out) :
    turnMatchesExact d.settings d.tables d.weights slab.toKVCache out.turn = true ∧
    turnMatchesPolicy d.settings d.tables d.weights slab.toKVCache out.turn
      (PolicySpan.allExact out.turn.modelOutput.size) = true := by
  rcases decodeTurn_master d past extInput slab numGen out hMatch hPastVoc hDecode with
    ⟨hExtEq, hWf, hExtPos, _, hLen, hOk, hTokVoc, hNextMatch, _, _, hOutMatch⟩
  have hFullExact :
      fullTurnMatchesExact d.settings d.tables d.weights past out.turn = true := by
    unfold fullTurnMatchesExact isPrompt
    dsimp only
    have hFullLen : (past ++ out.turn.tokens).size ≤ d.settings.positions := by
      have hSz : out.nextSlab.toKVCache.len = (past ++ out.turn.tokens).size := by
        simpa [trace] using hNextMatch.1
      omega
    have hFullPos : 0 < (past ++ out.turn.tokens).size := by
      simp only [Array.size_append, Turn.tokens, hExtEq]; omega
    have hFullVoc : (past ++ out.turn.tokens).all (fun t => t < d.settings.vocabulary) = true := by
      rw [Array.all_append_eq, hPastVoc, hTokVoc]; rfl
    have hFullCond : allConditionsHold d.settings
        (trace d.settings d.tables d.weights (past ++ out.turn.tokens)) = true := by
      rw [← hNextMatch.2.2.2]; exact hOk
    have hAllOut :
        ((List.range out.turn.modelOutput.size).all fun k =>
          (trace d.settings d.tables d.weights (past ++ out.turn.tokens)).choices.entry
            (past.size + out.turn.externalInput.size - 1 + k) == out.turn.modelOutput.entry k) = true := by
      rw [List.all_eq_true]
      intro k hk
      have hkLt : k < out.turn.modelOutput.size := List.mem_range.mp hk
      rw [beq_iff_eq, hExtEq]
      exact hOutMatch k hkLt
    simp only [hWf, hFullPos, hFullLen, hFullVoc, hFullCond, hAllOut,
      decide_true, Bool.and_true]
    rw [hExtEq]
    simp [hExtPos]
  have hIncExact :
      turnMatchesExact d.settings d.tables d.weights slab.toKVCache out.turn = true := by
    rw [turnMatchesExact_eq_full d.settings d.tables d.weights past slab.toKVCache out.turn
      hMatch hPastVoc]
    exact hFullExact
  have hPolExact :
      turnMatchesPolicy d.settings d.tables d.weights slab.toKVCache out.turn
        (PolicySpan.allExact out.turn.modelOutput.size) = true := by
    rw [turnMatchesPolicy_allExact]
    exact hIncExact
  exact ⟨hIncExact, hPolExact⟩

/-! ## Section 5: Theorem 2 — Zero-Copy Shared KV-Slab Bit-Identical to Standalone `KV-Prove` -/

/-- **Theorem 2 (`fused_shared_kv_bit_identical_to_standalone`):**
    Zero-copy fused exact-integer decoding into `SharedKVSlab` (`hostToDeviceCopyBytes = 0`)
    produces **bit-for-bit identical**:
    1. KV caches (`out.nextSlab.toKVCache = standalone.nextKV`),
    2. logits (`out.allLogits = standalone.allLogits`),
    3. greedy token choices (`out.allChoices = standalone.allChoices`), and
    4. `proveTurnM32` proofs & updated prover states (`proveTurnM32FromSharedSlab = proveTurnM32`)
    compared to standalone incremental `KV-Prove` (`Equivalence.lean`). -/
theorem fused_shared_kv_bit_identical_to_standalone (d : FusedIntDecoder)
    (past extInput : Array Nat) (slab : SharedKVSlab) (numGen : Nat) (out : FusedDecodeResult)
    (hZeroCopy : slab.hostToDeviceCopyBytes = 0)
    (hMatch : KVCache.matchesTrace d.settings (trace d.settings d.tables d.weights past) slab.toKVCache)
    (hPastVoc : past.all (fun t => t < d.settings.vocabulary) = true)
    (hDecode : d.decodeTurn slab extInput numGen = some out)
    (pw : ProverZKRSWeights) (psStandalone : ProverStateM32)
    (hStandaloneMatch :
      KVCache.matchesTrace d.settings (trace d.settings d.tables d.weights past) psStandalone.kv)
    (spans : Array PolicySpan) (receipt? : Option InputReceipt) (macKey : ByteArray)
    (numQueries : Nat) :
    let standalone := runChunk d.settings d.tables d.weights slab.toKVCache out.turn.tokens
    out.nextSlab.hostToDeviceCopyBytes = 0 ∧
    out.nextSlab.toKVCache = standalone.nextKV ∧
    out.allLogits = standalone.allLogits ∧
    out.allChoices = standalone.allChoices ∧
    proveTurnM32FromSharedSlab d.settings d.tables d.weights pw psStandalone slab
      out.turn spans receipt? macKey numQueries =
      proveTurnM32 d.settings d.tables d.weights pw psStandalone
        out.turn spans receipt? macKey numQueries := by
  dsimp only
  rcases decodeTurn_master d past extInput slab numGen out hMatch hPastVoc hDecode with
    ⟨hExtEq, _, hExtPos, hCopyEq, _, _, _, hNextMatch, hChEq, hLgEq, _⟩
  have hTokNonEmpty : 0 < out.turn.tokens.size := by
    simp only [Turn.tokens, Array.size_append, hExtEq]; omega
  have hStandalone := runChunk_eq_model d.settings d.tables d.weights past out.turn.tokens
    slab.toKVCache hMatch hTokNonEmpty hPastVoc
  have hStandaloneLg := runChunk_allLogits_eq d.settings d.tables d.weights past out.turn.tokens
    slab.toKVCache hMatch
  have hKVEq : out.nextSlab.toKVCache =
      (runChunk d.settings d.tables d.weights slab.toKVCache out.turn.tokens).nextKV :=
    KVCache.eq_of_matchesTrace hNextMatch hStandalone.2.1
  have hLogitsEq : out.allLogits =
      (runChunk d.settings d.tables d.weights slab.toKVCache out.turn.tokens).allLogits :=
    Array.append_left_cancel (hLgEq.symm.trans hStandaloneLg)
  have hChoicesEq : out.allChoices =
      (runChunk d.settings d.tables d.weights slab.toKVCache out.turn.tokens).allChoices :=
    Array.append_left_cancel (hChEq.symm.trans hStandalone.2.2)
  have hProofEq :
      proveTurnM32FromSharedSlab d.settings d.tables d.weights pw psStandalone slab
        out.turn spans receipt? macKey numQueries =
      proveTurnM32 d.settings d.tables d.weights pw psStandalone
        out.turn spans receipt? macKey numQueries := by
    unfold proveTurnM32FromSharedSlab
    have hPsKvEq : slab.toKVCache = psStandalone.kv :=
      KVCache.eq_of_matchesTrace hMatch hStandaloneMatch
    rw [hPsKvEq]
  exact ⟨hCopyEq.trans hZeroCopy, hKVEq, hLogitsEq, hChoicesEq, hProofEq⟩

/-! ## Section 6: Theorem 3 — Strict `cap = 0` Exact-Match Zero-Knowledge Preservation -/

/-- Predicate asserting that every span in a policy partition enforces strict `cap = 0`
    exact-match (zero `.clippedGap` spans, zero Front-End Rule 5 fragility). -/
def isStrictCap0Policy (spans : List PolicySpan) : Prop :=
  ∀ sp, sp ∈ spans → sp.policy = .exact

/-- Number of `.clippedGap` spans in a policy partition (`0` under fused exact-integer serving). -/
def clippedGapSpanCount (spans : List PolicySpan) : Nat :=
  (spans.filter fun sp =>
    match sp.policy with
    | .exact => false
    | .clippedGap _ _ _ => true).length

/-- **Theorem 3 (`fused_exact_serving_strictly_preserves_cap0_zk`):**
    Under `FusedIntDecoder` with canonical all-exact `spans := PolicySpan.allExact out.turn.modelOutput.size`:
    1. **Zero false refusals at `cap = 0`:** `turnMatchesPolicy ... spans = true`.
    2. **Zero clipped-gap leakage & zero Front-End Rule 5 fragility:**
       `isStrictCap0Policy spans ∧ clippedGapSpanCount spans = 0`.
    3. **Exact zero `logitGap` on every output token:**
       every generated token `k < out.turn.modelOutput.size` has `logitGap = 0` (no logit-gap
       threshold oracle is ever queried).
    4. **Full ZK-RS proof privacy:** any accepted `SuccinctTurnProof` emitted by
       `proveTurnM32FromSharedSlab` carries `0` bytes of clear intermediate activations across
       turn, final RMSNorm, and all transformer layers, and every trace table committed with
       `commitTrace` satisfies `hidesQueries numQueries`. -/
theorem fused_exact_serving_strictly_preserves_cap0_zk (d : FusedIntDecoder)
    (past extInput : Array Nat) (slab : SharedKVSlab) (numGen : Nat) (out : FusedDecodeResult)
    (hMatch : KVCache.matchesTrace d.settings (trace d.settings d.tables d.weights past) slab.toKVCache)
    (hPastVoc : past.all (fun t => t < d.settings.vocabulary) = true)
    (hDecode : d.decodeTurn slab extInput numGen = some out)
    (pw : ProverZKRSWeights) (ps : ProverStateM32)
    (receipt? : Option InputReceipt) (macKey : ByteArray) (numQueries : Nat) :
    let spans := PolicySpan.allExact out.turn.modelOutput.size
    turnMatchesPolicy d.settings d.tables d.weights slab.toKVCache out.turn spans = true ∧
    isStrictCap0Policy spans ∧
    clippedGapSpanCount spans = 0 ∧
    (∀ k, k < out.turn.modelOutput.size →
      logitGap d.settings.vocabulary
        (out.allLogits.entry (out.turn.externalInput.size - 1 + k))
        (out.turn.modelOutput.entry k) = 0) ∧
    (∀ p : SuccinctTurnProof,
      (proveTurnM32FromSharedSlab d.settings d.tables d.weights pw ps slab
        out.turn spans.toArray receipt? macKey numQueries).1 = .accepted p →
      succinctTurnExplicitActivationBytes p = 0 ∧
      succinctRMSNormExplicitActivationBytes p.finalNorm = 0 ∧
      (∀ lp ∈ p.layerProofs.toList, succinctLayerExplicitActivationBytes lp = 0)) ∧
    (∀ (turnIndex : Nat) (tb : TraceTableBuilder) (traceSeed : ByteArray),
      (commitTrace turnIndex out.turn.tokens.size numQueries tb traceSeed).1.zkrsCommit.encoding.hidesQueries
        numQueries) := by
  dsimp only
  have hZeroRef := fused_exact_int_zero_false_refusals d past extInput slab numGen out
    hMatch hPastVoc hDecode
  rcases decodeTurn_master d past extInput slab numGen out hMatch hPastVoc hDecode with
    ⟨hExtEq, hWf, hExtPos, _, _, _, _, _, _, hLgEq, hOutMatch⟩
  have hStrict : isStrictCap0Policy (PolicySpan.allExact out.turn.modelOutput.size) := by
    intro sp hMem
    simp [PolicySpan.allExact] at hMem
    rw [hMem]
  have hZeroGapSpans : clippedGapSpanCount (PolicySpan.allExact out.turn.modelOutput.size) = 0 := by
    rfl
  have hZeroLogitGap :
      ∀ k, k < out.turn.modelOutput.size →
        logitGap d.settings.vocabulary
          (out.allLogits.entry (out.turn.externalInput.size - 1 + k))
          (out.turn.modelOutput.entry k) = 0 := by
    intro k hk
    have hVocPos := wellFormed_vocab_pos d.settings d.tables d.weights hWf
    have hPastLogitsSz : (trace d.settings d.tables d.weights past).logits.size = past.size := by
      simp [trace, streamAbove_firstLayers_size]
    have hTokEq :
        out.turn.modelOutput.entry k =
          firstArgmax
            (fun v => (out.allLogits.entry (out.turn.externalInput.size - 1 + k)).entry v)
            d.settings.vocabulary := by
      have hOutK := hOutMatch k hk
      rw [← hExtEq] at hOutK
      have hIdx : past.size + out.turn.externalInput.size - 1 + k =
          past.size + (out.turn.externalInput.size - 1 + k) := by rw [hExtEq]; omega
      rw [hIdx] at hOutK
      have hFullIdxLt :
          past.size + (out.turn.externalInput.size - 1 + k) <
            (trace d.settings d.tables d.weights (past ++ out.turn.tokens)).logits.size := by
        simp only [trace, Array.size_map, streamAbove_firstLayers_size, Array.size_append,
          Turn.tokens, hExtEq]
        omega
      have hChAt :
          (trace d.settings d.tables d.weights (past ++ out.turn.tokens)).choices.entry
            (past.size + (out.turn.externalInput.size - 1 + k)) =
          firstArgmax
            (fun v =>
              ((trace d.settings d.tables d.weights (past ++ out.turn.tokens)).logits.entry
                (past.size + (out.turn.externalInput.size - 1 + k))).entry v)
            d.settings.vocabulary := by
        show ((trace d.settings d.tables d.weights (past ++ out.turn.tokens)).logits.map
          fun lam => firstArgmax (fun v => lam.entry v) d.settings.vocabulary).entry _ = _
        exact Array.entry_map _ _ _ hFullIdxLt
      have hLgAt :
          (trace d.settings d.tables d.weights (past ++ out.turn.tokens)).logits.entry
            (past.size + (out.turn.externalInput.size - 1 + k)) =
          out.allLogits.entry (out.turn.externalInput.size - 1 + k) := by
        rw [hLgEq, Array.entry_append_add' _ _ past.size _ hPastLogitsSz]
      rw [← hOutK, hChAt, hLgAt]
    rw [hTokEq]
    exact logitGap_firstArgmax_eq_zero d.settings.vocabulary _ hVocPos
  have hProofZeroAct :
      ∀ p : SuccinctTurnProof,
        (proveTurnM32FromSharedSlab d.settings d.tables d.weights pw ps slab
          out.turn (PolicySpan.allExact out.turn.modelOutput.size).toArray
          receipt? macKey numQueries).1 = .accepted p →
        succinctTurnExplicitActivationBytes p = 0 ∧
        succinctRMSNormExplicitActivationBytes p.finalNorm = 0 ∧
        (∀ lp ∈ p.layerProofs.toList, succinctLayerExplicitActivationBytes lp = 0) :=
    fun p hAcc =>
      proveTurnM32_zero_clear_activations d.settings d.tables d.weights pw
        { ps with kv := slab.toKVCache } out.turn
        (PolicySpan.allExact out.turn.modelOutput.size).toArray receipt? macKey numQueries p hAcc
  have hTraceHides :
      ∀ (turnIndex : Nat) (tb : TraceTableBuilder) (traceSeed : ByteArray),
        (commitTrace turnIndex out.turn.tokens.size numQueries tb traceSeed).1.zkrsCommit.encoding.hidesQueries
          numQueries :=
    fun turnIndex tb traceSeed =>
      commitTrace_hides_queries turnIndex out.turn.tokens.size numQueries tb traceSeed
  exact ⟨hZeroRef.2, hStrict, hZeroGapSpans, hZeroLogitGap, hProofZeroAct, hTraceHides⟩

end KVProve

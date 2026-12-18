import KVProve.Equivalence
import KVProve.LSMReblind

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Execution-Trace-Level Cryptographic Security Specification (`KVProve/GeneralSecuritySpec.lean`)

Following Kasper's core formal-verification principle:

> *"If we could make the off-by-`2q` LSM mask error or miss mid-session anchor rotation, that means
> our Lean abstractions of Zero-Knowledge and Soundness were not general/faithful enough. Abstract
> ZK and Soundness cleanly over actual execution traces so that our old buggy versions CANNOT
> satisfy them — then prove our patched protocol satisfies them, and surface ANY OTHER hidden bugs
> the stronger spec catches!"*

## Architecture

1. **Un-Cheatable Execution-Trace Opening Accounting (`ProtocolEvent`, `actualBlockOpenings`,
   `actualLeafWeightOpenings`):**
   - Sums EVERY event touching a block (birth + active attention opens + retirement merge) and
     EVERY weight-table opening (including refused turns) directly from the execution trace.
   - No external assumed opening count can ever omit a birth, retirement, or refusal opening.

2. **Strong, Un-Cheatable Security Interfaces (`GeneralAdaptiveMultiTurnZK`,
   `GeneralMultiTurnSoundness`):**
   - `GeneralAdaptiveMultiTurnZK`: quantifies over arbitrary stateful/adaptive adversaries
     `A : AdaptiveHistory → AdaptiveTurnInput` and enforces:
     1. `actualBlockOpenings trace bid ≤ budget` for EVERY block ever created (active AND retired).
     2. `actualLeafWeightOpenings trace leafId ≤ R_leaf * q_on` (explicit finite FlashProve leaf
        budget `R_leaf = 688,127`).
     3. Refusals emit `0` proof bytes AND still increment `actualLeafWeightOpenings`.
     4. Exact-match acceptance (`cap = 0`) leaks `0` intermediate activation bits.
   - `GeneralMultiTurnSoundness`: quantifies over arbitrary accepted multi-turn transcripts and
     requires that ALL turns bind to a SINGLE fixed model `M` (every mid-session `anchorSwitch`
     MUST carry `hasLinkProof = true`), full-prefix bit-for-bit equivalence to
     `IntegerTransformer.model`, and explicit `N * ε_turn + numAnchorLinks * ε_link` union-bound
     soundness error.

3. **Negative (Bug-Catching!) Theorems (`0 sorry`):**
   - `old_2powl_budget_fails_general_zk`: old `r_ℓ = 2^ℓ * q` budget fails on a 2-turn compaction
     trace (`3q > q` at `ℓ = 0`).
   - `unlinked_anchor_swap_fails_general_soundness`: mid-session `anchorSwitch` with
     `hasLinkProof = false` fails `GeneralMultiTurnSoundness`.
   - `refusal_ignoring_counter_fails_general_zk`: ignoring refused turns against `R_leaf` fails
     `GeneralAdaptiveMultiTurnZK` (both when the trace faithfully logs the refusal opening and
     when the protocol attempts to omit it).
   - **NEW BUG CAUGHT #1 (`m47a_unbatched_perLayer_kv_openings_fails_general_zk`):**
     Surfaced directly by auditing `Verifier.lean:1218-1242` (`verifyTurnM47a`) against this
     trace-level spec! In M4.7a, `verifyReblindedLSMKVOpening` is called once per layer
     (`l ∈ 0 .. L - 1`) on the SAME shared LSM blocks, opening `L * q` columns per turn instead
     of `q` — violating even the patched `(2^ℓ + 2) * q` budget on Turn 2 for any `L ≥ 2`!
     This proves why M4.8's cross-layer batched KV opening (1 batched opening of `q` columns per
     turn across all `L` layers) — or scaling unbatched M4.7a to `(2^ℓ * L + 2) * q` — is
     mandatory.
   - **NEW BUG CAUGHT #2 (`unbatched_perToken_emb_openings_exceeds_leaf_budget`):**
     Surfaced directly by auditing `Verifier.lean:1199-1211` / `1655-1667`: looping `deriveZKRSQueryCols`
     `m` times per turn on `wc.embCommit` consumes `m * q` weight columns per turn instead of `q`,
     exceeding the finite leaf budget `R_leaf` whenever `m ≥ 2`.

4. **Positive Theorems (`0 sorry`):**
   - `patched_kvprove_unbounded_kv_block_budget`: for ANY `N : Nat` (unbounded `N → ∞`) and ANY
     adaptive adversary `A`, EVERY KV block ever created (active or retired) in the patched
     `(2^ℓ + 2) * q` geometric LSM trace satisfies `actualBlockOpenings trace bid ≤ budget`.
   - `patched_kvprove_satisfies_general_zk`: the patched protocol satisfies
     `GeneralAdaptiveMultiTurnZK` for every horizon `maxTurns ≤ 688,127` (FlashProve `R_leaf`).
   - `patched_kvprove_satisfies_general_soundness`: every accepted session with verified
     cross-anchor links satisfies `GeneralMultiTurnSoundness` (connecting to `runTurns_eq_model`).
   - `patched_kvprove_satisfies_general_spec`: combined top-level theorem.

5. **ArkLib (`Verified-zkEVM/ArkLib`) & FlashProve Structural Alignment (Zero Extra Deps):**
   - Aligns `N`-turn sequential composition with `ArkLib/Interactive/`'s state-threaded seam
     (`StateThreadedSeam` / `mid` mirroring `rbrKnowledgeSoundnessPrefixDraw_append_of_mid_prefix`)
     and `KnowledgeStateFunction`-style inductive state invariants across turns.
   - Provides an explicit `ZKDistinguisher` + `ZKSimulator` interface mirroring both ArkLib's
     `Interactive.NARG.zkRealExp` and FlashProve's `VerifiableInference.statisticalDistance`,
     paired directly with our un-cheatable `actualBlockOpenings` / `actualLeafWeightOpenings`
     trace-budget checks.
-/

namespace KVProve

open IntegerTransformer

/-! ## 1. FlashProve Finite Weight-Commitment Constants & Execution-Trace Accounting -/

/-- FlashProve ZK-RS column-axis mask budget per committed weight table (`42 * 2^20 - 1`). -/
def flashProveTableMaskBudget : Nat := 44040191

/-- FlashProve offline proof columns opened on the Anchor weight table. -/
def flashProveOfflineQueries : Nat := 62

/-- FlashProve link-proof columns opened on each Anchor/Leaf table. -/
def flashProveLinkQueries : Nat := 62

/-- FlashProve online batch proof columns opened on a Leaf weight table. -/
def flashProveOnlineBatchQueries : Nat := 64

/-- FlashProve exact finite online batch capacity per Leaf weight table: `688,127`. -/
def flashProveMaxLeafBatches : Nat := 688127

/-- FlashProve exact maximum Leaf tables per Anchor commitment: `710,324`. -/
def flashProveMaxLeafTables : Nat := 710324

/-- FlashProve maximum Leaf tables per Anchor when reserving 1 cross-anchor link proof
    (`π_link(C_M1, C_M2)`): `710,323`. -/
def flashProveMaxLeafTablesWithCrossAnchorLink : Nat := 710323

theorem flashProve_leaf_budget_fits :
    flashProveLinkQueries + flashProveMaxLeafBatches * flashProveOnlineBatchQueries ≤
      flashProveTableMaskBudget := by
  decide

theorem flashProve_leaf_budget_sharp :
    flashProveTableMaskBudget <
      flashProveLinkQueries + (flashProveMaxLeafBatches + 1) * flashProveOnlineBatchQueries := by
  decide

theorem flashProve_anchor_budget_fits :
    flashProveOfflineQueries + flashProveMaxLeafTables * flashProveLinkQueries ≤
      flashProveTableMaskBudget := by
  decide

theorem flashProve_crossAnchor_budget_fits :
    flashProveOfflineQueries +
      flashProveMaxLeafTablesWithCrossAnchorLink * flashProveLinkQueries +
      flashProveLinkQueries ≤ flashProveTableMaskBudget := by
  decide

/-- Atomic execution-trace events emitted by a multi-turn KV-Prove protocol.
    Every opening of a KV block or weight leaf table and every weight-anchor switch
    is recorded explicitly in the trace, making it impossible to omit an opening. -/
inductive ProtocolEvent where
  /-- Allocate a fresh KV LSM block `blockId` at `level` with provisioned `maskBudget`
      and immediate `birthOpenings` (e.g., `q` for `newKVCommit` dedup, or `0` when the
      birth opening is charged by `retireMerge.qMerged`). -/
  | createBlock (blockId : Nat) (level : Nat) (maskBudget : Nat) (birthOpenings : Nat)
  /-- Open `queries` columns on active KV block `blockId` during an attention turn. -/
  | openBlock (blockId : Nat) (queries : Nat)
  /-- Binary LSM re-blinding merge retiring `leftId` and `rightId` into `mergedId`,
      explicitly charging `qLeft` to `leftId`, `qRight` to `rightId`, AND `qMerged` as
      the birth opening of `mergedId`. -/
  | retireMerge (leftId rightId mergedId : Nat) (qLeft qRight qMerged : Nat)
  /-- Open `queries` columns on static weight leaf table `leafId` (emitted on BOTH
      accepted AND refused turns). -/
  | weightOpen (leafId : Nat) (queries : Nat)
  /-- Mid-session switch from weight anchor `oldAnchor` to `newAnchor`, recording
      whether a verified cross-anchor link proof `π_link(oldAnchor, newAnchor)` was checked. -/
  | anchorSwitch (oldAnchor newAnchor : Nat) (hasLinkProof : Bool)
  deriving Repr, DecidableEq, Inhabited

/-- Exact number of column openings charged to `blockId` by a single `ProtocolEvent`. -/
def eventBlockOpenings (blockId : Nat) : ProtocolEvent → Nat
  | .createBlock bid _ _ birthOpenings =>
      if bid == blockId then birthOpenings else 0
  | .openBlock bid queries =>
      if bid == blockId then queries else 0
  | .retireMerge leftId rightId mergedId qLeft qRight qMerged =>
      (if leftId == blockId then qLeft else 0) +
      (if rightId == blockId then qRight else 0) +
      (if mergedId == blockId then qMerged else 0)
  | .weightOpen _ _ => 0
  | .anchorSwitch _ _ _ => 0

/-- Exact cumulative column openings on `blockId` across an entire execution trace.
    Directly sums ALL events touching `blockId` (birth + active opens + retirement merge)
    with no external assumed count. -/
def actualBlockOpenings (trace : List ProtocolEvent) (blockId : Nat) : Nat :=
  match trace with
  | [] => 0
  | ev :: rest => eventBlockOpenings blockId ev + actualBlockOpenings rest blockId

theorem actualBlockOpenings_nil (blockId : Nat) :
    actualBlockOpenings [] blockId = 0 := rfl

theorem actualBlockOpenings_cons (ev : ProtocolEvent) (rest : List ProtocolEvent) (blockId : Nat) :
    actualBlockOpenings (ev :: rest) blockId =
      eventBlockOpenings blockId ev + actualBlockOpenings rest blockId := rfl

theorem actualBlockOpenings_append (t1 t2 : List ProtocolEvent) (blockId : Nat) :
    actualBlockOpenings (t1 ++ t2) blockId =
      actualBlockOpenings t1 blockId + actualBlockOpenings t2 blockId := by
  induction t1 with
  | nil => simp [actualBlockOpenings]
  | cons ev rest ih =>
    simp [actualBlockOpenings, ih, Nat.add_assoc]

/-- Exact number of weight-table column openings charged to `leafId` by a single event. -/
def eventLeafWeightOpenings (leafId : Nat) : ProtocolEvent → Nat
  | .weightOpen lid queries => if lid == leafId then queries else 0
  | _ => 0

/-- Exact cumulative weight-table openings on `leafId` across an entire execution trace
    (including both accepted and refused turns). -/
def actualLeafWeightOpenings (trace : List ProtocolEvent) (leafId : Nat) : Nat :=
  match trace with
  | [] => 0
  | ev :: rest => eventLeafWeightOpenings leafId ev + actualLeafWeightOpenings rest leafId

theorem actualLeafWeightOpenings_nil (leafId : Nat) :
    actualLeafWeightOpenings [] leafId = 0 := rfl

theorem actualLeafWeightOpenings_cons (ev : ProtocolEvent) (rest : List ProtocolEvent) (leafId : Nat) :
    actualLeafWeightOpenings (ev :: rest) leafId =
      eventLeafWeightOpenings leafId ev + actualLeafWeightOpenings rest leafId := rfl

theorem actualLeafWeightOpenings_append (t1 t2 : List ProtocolEvent) (leafId : Nat) :
    actualLeafWeightOpenings (t1 ++ t2) leafId =
      actualLeafWeightOpenings t1 leafId + actualLeafWeightOpenings t2 leafId := by
  induction t1 with
  | nil => simp [actualLeafWeightOpenings]
  | cons ev rest ih =>
    simp [actualLeafWeightOpenings, ih, Nat.add_assoc]

/-- Every mid-session `anchorSwitch` event in `trace` carries a verified cross-anchor link proof. -/
def allAnchorSwitchesLinked (trace : List ProtocolEvent) : Prop :=
  ∀ oldA newA hasLink,
    ProtocolEvent.anchorSwitch oldA newA hasLink ∈ trace → hasLink = true

/-- Number of linked mid-session cross-anchor switches in `trace`. -/
def numAnchorLinks (trace : List ProtocolEvent) : Nat :=
  match trace with
  | [] => 0
  | .anchorSwitch _ _ true :: rest => 1 + numAnchorLinks rest
  | _ :: rest => numAnchorLinks rest

theorem numAnchorLinks_append (t1 t2 : List ProtocolEvent) :
    numAnchorLinks (t1 ++ t2) = numAnchorLinks t1 + numAnchorLinks t2 := by
  induction t1 with
  | nil => simp [numAnchorLinks]
  | cons ev rest ih =>
    cases ev with
    | anchorSwitch _ _ hasLink =>
      cases hasLink <;> simp [numAnchorLinks, ih, Nat.add_assoc]
    | _ => simp [numAnchorLinks, ih]

/-! ## 2. Strong, Un-Cheatable Security Interfaces -/

/-- Turn input chosen adaptively by a stateful adversary based on all prior public observations. -/
structure AdaptiveTurnInput where
  /-- External user / tool-output tokens injected at this turn. -/
  externalInput : List Nat
  /-- Whether this turn satisfies model + policy + range admissibility (`true` = served). -/
  admissible : Bool
  /-- Weight leaf-table identifier used for this turn. -/
  leafId : Nat
  /-- Policy clipped-gap cap (`0` = exact-match). -/
  cap : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Publicly visible outcome of one turn, appended to the adversary's history. -/
structure PublicTurnObservation where
  input : AdaptiveTurnInput
  accepted : Bool
  proofBytes : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Public history observed by an adaptive adversary before choosing the next turn. -/
abbrev AdaptiveHistory := List PublicTurnObservation

/-- Arbitrary stateful/adaptive adversary choosing the next turn input from full prior history. -/
abbrev AdaptiveAdversary := AdaptiveHistory → AdaptiveTurnInput

/-- Execution-trace-producing multi-turn protocol interface. -/
structure AdaptiveProtocol where
  /-- Per-turn column queries `q` on KV blocks. -/
  kvQueriesPerTurn : Nat
  /-- Per-turn column queries `q_on` on the active weight leaf table. -/
  weightQueriesPerTurn : Nat
  /-- Finite FlashProve leaf-table batch capacity `R_leaf` (e.g., `688,127`). -/
  leafWeightBudget : Nat
  /-- Number of intermediate activation bits leaked on an accepted turn with policy cap `cap`. -/
  activationLeakageBits : Nat → Nat
  /-- Execute `N` adaptive turns against `A`, returning `(trace, history)`. -/
  runAdaptive : AdaptiveAdversary → Nat → List ProtocolEvent × AdaptiveHistory

/-- **Strong Execution-Trace Adaptive Multi-Turn Zero-Knowledge (`GeneralAdaptiveMultiTurnZK`):**
    Quantifies over ALL adaptive adversaries `A : AdaptiveHistory → AdaptiveTurnInput` and ALL
    horizons `N ≤ maxTurns`, requiring:
    1. Every KV block ever created (active OR retired) satisfies
       `actualBlockOpenings trace bid ≤ budget` (covering birth + active turns + retirement!).
    2. Every weight leaf table ever used satisfies
       `actualLeafWeightOpenings trace leafId ≤ P.leafWeightBudget * P.weightQueriesPerTurn`.
    3. Every refused turn emits `0` proof bytes AND every turn on `leafId` (both accepted AND
       refused!) is charged `P.weightQueriesPerTurn` in `actualLeafWeightOpenings`.
    4. Exact-match acceptance (`cap = 0`) leaks `0` intermediate activation bits. -/
def GeneralAdaptiveMultiTurnZK (P : AdaptiveProtocol) (maxTurns : Nat) : Prop :=
  ∀ (A : AdaptiveAdversary) (N : Nat), N ≤ maxTurns →
    let res := P.runAdaptive A N
    let trace := res.1
    let history := res.2
    -- (1) Every created KV block stays strictly within its mask budget across its full life.
    (∀ bid lvl budget birth,
      ProtocolEvent.createBlock bid lvl budget birth ∈ trace →
      actualBlockOpenings trace bid ≤ budget) ∧
    -- (2) Every leaf weight table stays within its finite FlashProve leaf budget `R_leaf`.
    (∀ leafId,
      actualLeafWeightOpenings trace leafId ≤ P.leafWeightBudget * P.weightQueriesPerTurn) ∧
    -- (3a) Refusals emit 0 proof bytes.
    (∀ obs, obs ∈ history → obs.accepted = false → obs.proofBytes = 0) ∧
    -- (3b) Refusals STILL increment `actualLeafWeightOpenings` (every turn on `leafId` is charged).
    (∀ leafId,
      (history.filter (fun obs => obs.input.leafId == leafId)).length * P.weightQueriesPerTurn ≤
        actualLeafWeightOpenings trace leafId) ∧
    -- (4) Exact-match acceptance (`cap = 0`) leaks 0 intermediate activation bits.
    (∀ obs, obs ∈ history → obs.accepted = true → obs.input.cap = 0 →
      P.activationLeakageBits obs.input.cap = 0)

/-- An accepted multi-turn session transcript with explicit anchor-transition trace. -/
structure AcceptedSessionTranscript where
  /-- Initial weight-commitment anchor ID at Turn 0. -/
  initialAnchor : Nat
  /-- Per-turn token chunks `c_0, ..., c_{N-1}`. -/
  turns : List (Array Nat)
  /-- Weight-commitment anchor ID verified on each turn `k < N`. -/
  turnAnchors : List Nat
  /-- Full execution trace (including all `anchorSwitch` events). -/
  trace : List ProtocolEvent
  /-- Claimed incremental next-token outputs per turn. -/
  claimedNextTokens : List (Option Nat)
  /-- Declared total soundness error (in scaled exact `Nat` units). -/
  declaredError : Nat

/-- Reachability of anchor `a` from `initialAnchor` via `anchorSwitch` events in `trace`. -/
inductive AnchorReachable (trace : List ProtocolEvent) : Nat → Nat → Prop where
  | refl (a : Nat) : AnchorReachable trace a a
  | step {a b c : Nat} {hasLink : Bool}
      (hReach : AnchorReachable trace a b)
      (hMem : ProtocolEvent.anchorSwitch b c hasLink ∈ trace) :
      AnchorReachable trace a c

/-- Every linked `anchorSwitch` in `trace` binds the two anchors to identical extracted weights. -/
def LinkProofsBindWeights (anchorModel : Nat → Weights) (trace : List ProtocolEvent) : Prop :=
  ∀ oldA newA,
    ProtocolEvent.anchorSwitch oldA newA true ∈ trace →
    anchorModel oldA = anchorModel newA

/-- **Strong Execution-Trace Multi-Turn Soundness (`GeneralMultiTurnSoundness`):**
    For an accepted multi-turn transcript `tr` under model settings `(s, tables)`, extracted
    anchor-to-weights map `anchorModel`, and per-turn / per-link soundness error units
    `(εTurn, εLink)`:
    1. Every `anchorSwitch` in `tr.trace` carries `hasLinkProof = true`.
    2. All turns bind to a **SINGLE fixed model** `M = anchorModel tr.initialAnchor`:
       `∀ a ∈ tr.turnAnchors, anchorModel a = M`.
    3. **Full-prefix bit-for-bit equivalence:** for every turn `k < tr.turns.length`,
       `tr.claimedNextTokens[k]? = some (IntegerTransformer.model s tables M (flattenTurns (tr.turns.take (k + 1))))`.
    4. **Explicit union-bound error:** `tr.declaredError ≤ tr.turns.length * εTurn + numAnchorLinks tr.trace * εLink`. -/
def GeneralMultiTurnSoundness
    (s : Settings) (tables : Tables)
    (anchorModel : Nat → Weights)
    (εTurn εLink : Nat)
    (tr : AcceptedSessionTranscript) : Prop :=
  let M := anchorModel tr.initialAnchor
  allAnchorSwitchesLinked tr.trace ∧
  (∀ a, a ∈ tr.turnAnchors → anchorModel a = M) ∧
  (∀ k, k < tr.turns.length →
    tr.claimedNextTokens[k]? =
      some (IntegerTransformer.model s tables M (flattenTurns (tr.turns.take (k + 1))))) ∧
  tr.declaredError ≤ tr.turns.length * εTurn + numAnchorLinks tr.trace * εLink

/-! ## 3. Negative (Bug-Catching!) Theorems — Old Buggy Versions CANNOT Satisfy the Spec! -/

/-- The OLD buggy pre-patch LSM mask budget `r_ℓ = 2^ℓ * q` (superseded by
    `lsmLevelMaskBudget ℓ q = (2^ℓ + 2) * q` in PR #18). Retained explicitly here so
    Negative Theorem 1 continues to witness why the old `2^ℓ * q` budget fails `GeneralAdaptiveMultiTurnZK`. -/
def old2PowLMaskBudget (ℓ q : Nat) : Nat := 2 ^ ℓ * q

/-- Concrete 2-turn LSM compaction trace under the OLD buggy `r_ℓ = 2^ℓ * q` budget:
    - Turn 1: creates level-0 block `0` with `budget = 1 * q`, `birthOpenings = q`, weight open.
    - Turn 2: opens block `0` (`+q`), creates level-0 block `1` (`birthOpenings = q`),
      creates merged level-1 block `2` (`budget = 2 * q`, `birthOpenings = 0`),
      retires `(0, 1) → 2` charging `q` to `0`, `q` to `1`, and `q` to `2`.
    Block `0` accumulates `3 * q` actual openings against a budget of `1 * q`! -/
def old2TurnBuggyTrace (q qOn : Nat) : List ProtocolEvent :=
  [ .createBlock 0 0 (old2PowLMaskBudget 0 q) q
  , .weightOpen 0 qOn
  , .openBlock 0 q
  , .createBlock 1 0 (old2PowLMaskBudget 0 q) q
  , .createBlock 2 1 (old2PowLMaskBudget 1 q) 0
  , .retireMerge 0 1 2 q q q
  , .weightOpen 0 qOn ]

/-- Concrete 2-turn protocol using the OLD `r_ℓ = 2^ℓ * q` budget. -/
def oldBudgetProtocol (q : Nat) : AdaptiveProtocol where
  kvQueriesPerTurn := q
  weightQueriesPerTurn := flashProveOnlineBatchQueries
  leafWeightBudget := flashProveMaxLeafBatches
  activationLeakageBits := fun cap => if cap == 0 then 0 else 1
  runAdaptive := fun A N =>
    if N == 2 then
      let i0 := A []
      let o0 : PublicTurnObservation := { input := i0, accepted := true, proofBytes := 1 }
      let i1 := A [o0]
      let o1 : PublicTurnObservation := { input := i1, accepted := true, proofBytes := 1 }
      (old2TurnBuggyTrace q flashProveOnlineBatchQueries, [o0, o1])
    else
      ([], [])

/-- **Negative Theorem 1 (`old_2powl_budget_fails_general_zk`):**
    The old `r_ℓ = 2^ℓ * q` LSM mask budget STRICTLY VIOLATES `GeneralAdaptiveMultiTurnZK`
    for ANY `q ≥ 1`: on the 2-turn compaction trace, level-0 block `0` is created with
    `maskBudget = 1 * q` but suffers `actualBlockOpenings = 3 * q > 1 * q` (birth + 1 active
    attention turn + retirement merge). -/
theorem old_2powl_budget_fails_general_zk (q : Nat) (hq : 1 ≤ q) :
    actualBlockOpenings (old2TurnBuggyTrace q flashProveOnlineBatchQueries) 0 = 3 * q ∧
    old2PowLMaskBudget 0 q < actualBlockOpenings (old2TurnBuggyTrace q flashProveOnlineBatchQueries) 0 ∧
    ¬ GeneralAdaptiveMultiTurnZK (oldBudgetProtocol q) 2 := by
  have hActual :
      actualBlockOpenings (old2TurnBuggyTrace q flashProveOnlineBatchQueries) 0 = 3 * q := by
    simp [old2TurnBuggyTrace, actualBlockOpenings, eventBlockOpenings]
    omega
  have hGt : old2PowLMaskBudget 0 q <
      actualBlockOpenings (old2TurnBuggyTrace q flashProveOnlineBatchQueries) 0 := by
    rw [hActual]
    simp [old2PowLMaskBudget]
    omega
  refine ⟨hActual, hGt, ?_⟩
  intro hZK
  let A : AdaptiveAdversary := fun _ =>
    { externalInput := [0], admissible := true, leafId := 0, cap := 0 }
  have h2 := hZK A 2 (Nat.le_refl 2)
  have hBlock := h2.1 0 0 (old2PowLMaskBudget 0 q) q (by
    simp [oldBudgetProtocol, old2TurnBuggyTrace])
  simp only [oldBudgetProtocol, beq_self_eq_true, ↓reduceIte] at hBlock
  omega

/-- **Negative Theorem 2 (`unlinked_anchor_swap_fails_general_soundness`):**
    Switching weight anchors mid-session (`anchorSwitch 0 1 false`) WITHOUT a verified
    cross-anchor link proof (`hasLinkProof = false`) STRICTLY VIOLATES
    `GeneralMultiTurnSoundness` (both failing `allAnchorSwitchesLinked` and failing single-model
    binding whenever `anchorModel 0 ≠ anchorModel 1`). -/
theorem unlinked_anchor_swap_fails_general_soundness
    (s : Settings) (tables : Tables)
    (anchorModel : Nat → Weights) (εTurn εLink : Nat)
    (turns : List (Array Nat)) (claimed : List (Option Nat)) :
    let tr : AcceptedSessionTranscript :=
      { initialAnchor := 0
        turns := turns
        turnAnchors := [0, 1]
        trace := [.weightOpen 0 flashProveOnlineBatchQueries,
                  .anchorSwitch 0 1 false,
                  .weightOpen 1 flashProveOnlineBatchQueries]
        claimedNextTokens := claimed
        declaredError := turns.length * εTurn }
    ¬ GeneralMultiTurnSoundness s tables anchorModel εTurn εLink tr := by
  intro tr hSound
  have hLinked := hSound.1 0 1 false (by simp [tr])
  cases hLinked

/-- Loop helper for `refusalIgnoringProtocolFaithful`. -/
def refusalIgnoringFaithfulLoop (qOn : Nat) (A : AdaptiveAdversary) :
    Nat → AdaptiveHistory → List ProtocolEvent → List ProtocolEvent × AdaptiveHistory
  | 0, hist, tr => (tr, hist)
  | k' + 1, hist, tr =>
    let inp := A hist
    let obs : PublicTurnObservation :=
      { input := inp, accepted := inp.admissible, proofBytes := if inp.admissible then 1 else 0 }
    refusalIgnoringFaithfulLoop qOn A k' (hist ++ [obs]) (tr ++ [.weightOpen inp.leafId qOn])

/-- Buggy protocol whose admission gate ignores refused turns against `R_leaf`:
    runs `R_leaf` accepted turns + `1` refused turn on `leafId = 0`, faithfully emitting
    `weightOpen 0 qOn` on every turn (exceeding `R_leaf * qOn`). -/
def refusalIgnoringProtocolFaithful (q qOn R_leaf : Nat) : AdaptiveProtocol where
  kvQueriesPerTurn := q
  weightQueriesPerTurn := qOn
  leafWeightBudget := R_leaf
  activationLeakageBits := fun cap => if cap == 0 then 0 else 1
  runAdaptive := fun A N => refusalIgnoringFaithfulLoop qOn A N [] []

/-- Loop helper for `refusalIgnoringProtocolHidden`. -/
def refusalIgnoringHiddenLoop (qOn : Nat) (A : AdaptiveAdversary) :
    Nat → AdaptiveHistory → List ProtocolEvent → List ProtocolEvent × AdaptiveHistory
  | 0, hist, tr => (tr, hist)
  | k' + 1, hist, tr =>
    let inp := A hist
    let obs : PublicTurnObservation :=
      { input := inp, accepted := inp.admissible, proofBytes := if inp.admissible then 1 else 0 }
    let evs := if inp.admissible then [.weightOpen inp.leafId qOn] else []
    refusalIgnoringHiddenLoop qOn A k' (hist ++ [obs]) (tr ++ evs)

/-- Buggy protocol that tries to hide refused turns by NOT emitting `weightOpen` on refusals. -/
def refusalIgnoringProtocolHidden (q qOn R_leaf : Nat) : AdaptiveProtocol where
  kvQueriesPerTurn := q
  weightQueriesPerTurn := qOn
  leafWeightBudget := R_leaf
  activationLeakageBits := fun cap => if cap == 0 then 0 else 1
  runAdaptive := fun A N => refusalIgnoringHiddenLoop qOn A N [] []

private theorem refusalIgnoringFaithful_go_weight (qOn : Nat)
    (A : AdaptiveAdversary) (hLeaf : ∀ h, (A h).leafId = 0) :
    ∀ k hist tr,
      actualLeafWeightOpenings
        (refusalIgnoringFaithfulLoop qOn A k hist tr).1 0 =
      actualLeafWeightOpenings tr 0 + k * qOn := by
  intro k
  induction k with
  | zero =>
    intro hist tr
    simp [refusalIgnoringFaithfulLoop]
  | succ k' ih =>
    intro hist tr
    simp only [refusalIgnoringFaithfulLoop]
    rw [ih]
    rw [actualLeafWeightOpenings_append]
    simp [actualLeafWeightOpenings, eventLeafWeightOpenings, hLeaf hist]
    rw [Nat.succ_mul]
    omega

/-- **Negative Theorem 3 (`refusal_ignoring_counter_fails_general_zk`):**
    Failing to count refused turns against the finite leaf budget `R_leaf` STRICTLY VIOLATES
    `GeneralAdaptiveMultiTurnZK` BOTH ways:
    1. If the trace faithfully records the refused turn's `weightOpen`, then `R_leaf` accepted
       turns + `1` refused turn yields `(R_leaf + 1) * qOn > R_leaf * qOn`, violating Condition (2).
    2. If the protocol omits `weightOpen` on a refused turn, then Condition (3b) (every turn on
       `leafId`, accepted OR refused, must be charged) is violated on Turn 1! -/
theorem refusal_ignoring_counter_fails_general_zk (q qOn R_leaf : Nat) (hqOn : 1 ≤ qOn) :
    ¬ GeneralAdaptiveMultiTurnZK (refusalIgnoringProtocolFaithful q qOn R_leaf) (R_leaf + 1) ∧
    ¬ GeneralAdaptiveMultiTurnZK (refusalIgnoringProtocolHidden q qOn R_leaf) 1 := by
  constructor
  · intro hZK
    -- Adversary sends `R_leaf` accepted turns followed by `1` refused turn on `leafId = 0`.
    let A : AdaptiveAdversary := fun hist =>
      { externalInput := [0]
        admissible := hist.length < R_leaf
        leafId := 0
        cap := 0 }
    have hLeaf : ∀ h, (A h).leafId = 0 := fun _ => rfl
    have hRun := hZK A (R_leaf + 1) (Nat.le_refl _)
    have hBound := hRun.2.1 0
    have hActual :
        actualLeafWeightOpenings
          ((refusalIgnoringProtocolFaithful q qOn R_leaf).runAdaptive A (R_leaf + 1)).1 0 =
        (R_leaf + 1) * qOn := by
      simpa [refusalIgnoringProtocolFaithful, actualLeafWeightOpenings] using
        refusalIgnoringFaithful_go_weight qOn A hLeaf (R_leaf + 1) [] []
    rw [hActual] at hBound
    dsimp only [refusalIgnoringProtocolFaithful] at hBound
    rw [Nat.succ_mul] at hBound
    omega
  · intro hZK
    -- Adversary sends 1 refused turn on `leafId = 0`.
    let A : AdaptiveAdversary := fun _ =>
      { externalInput := [0], admissible := false, leafId := 0, cap := 0 }
    have hRun := hZK A 1 (Nat.le_refl 1)
    have hCharged := hRun.2.2.2.1 0
    simp [refusalIgnoringProtocolHidden, refusalIgnoringHiddenLoop,
      actualLeafWeightOpenings, A] at hCharged
    omega

/-! ### Bonus Negative Theorems: NEW BUGS Caught by Auditing `Verifier.lean` Against This Spec! -/

/-- Helper: repeat `Event.openBlock bid q` `numLayers` times (modeling `Verifier.lean:1218-1242`,
    where `verifyTurnM47a` calls `verifyReblindedLSMKVOpening` once per layer `l ∈ 0 .. L - 1`
    on the SAME shared LSM blocks!). -/
def openBlockPerLayer (bid q : Nat) : Nat → List ProtocolEvent
  | 0 => []
  | l + 1 => .openBlock bid q :: openBlockPerLayer bid q l

theorem actualBlockOpenings_openBlockPerLayer (bid q numLayers : Nat) :
    actualBlockOpenings (openBlockPerLayer bid q numLayers) bid = numLayers * q := by
  induction numLayers with
  | zero => simp [openBlockPerLayer, actualBlockOpenings]
  | succ l ih =>
    simp [openBlockPerLayer, actualBlockOpenings, eventBlockOpenings, ih, Nat.succ_mul]
    omega

/-- Patched level-`ℓ` LSM column-axis mask budget: `(2^ℓ + 2) * q`
    (covering `q` birth + `2^ℓ * q` cross-layer-batched active turns + `q` retirement). -/
def patchedMaskBudget (level queriesPerTurn : Nat) : Nat :=
  (2 ^ level + 2) * queriesPerTurn

/-- 2-turn execution trace of unbatched M4.7a (`Verifier.lean:1218-1242`) on an `L`-layer
    transformer, even WITH the patched `(2^ℓ + 2) * q` budget! -/
def m47aUnbatchedPerLayerTrace (L q qOn : Nat) : List ProtocolEvent :=
  [ .createBlock 0 0 (patchedMaskBudget 0 q) q
  , .weightOpen 0 qOn ] ++
  openBlockPerLayer 0 q L ++
  [ .createBlock 1 0 (patchedMaskBudget 0 q) q
  , .createBlock 2 1 (patchedMaskBudget 1 q) 0
  , .retireMerge 0 1 2 q q q
  , .weightOpen 0 qOn ]

/-- **NEW BUG CAUGHT #1 (`m47a_unbatched_perLayer_kv_openings_fails_general_zk`):**
    In `Verifier.lean:1218-1242`, `verifyTurnM47a` loops over `l ∈ 0 .. L - 1` and opens `q`
    independent columns on the SAME shared LSM blocks on EVERY layer `l`, charging `L * q`
    active openings per turn instead of `q`. Even with the patched `(2^ℓ + 2) * q` budget,
    level-0 block `0` accumulates `(L + 2) * q > 3 * q = patchedMaskBudget 0 q` openings on
    Turn 2 for EVERY multi-layer transformer (`L ≥ 2`, `q ≥ 1`)!
    **Fix:** Batch past-KV openings across all `L` layers into 1 opening per turn (as M4.8 does),
    OR provision `(2^ℓ * L + 2) * q` mask symbols in unbatched M4.7a. -/
theorem m47a_unbatched_perLayer_kv_openings_fails_general_zk
    (L q qOn : Nat) (hL : 2 ≤ L) (hq : 1 ≤ q) :
    actualBlockOpenings (m47aUnbatchedPerLayerTrace L q qOn) 0 = (L + 2) * q ∧
    patchedMaskBudget 0 q < actualBlockOpenings (m47aUnbatchedPerLayerTrace L q qOn) 0 := by
  have hActual : actualBlockOpenings (m47aUnbatchedPerLayerTrace L q qOn) 0 = (L + 2) * q := by
    simp only [m47aUnbatchedPerLayerTrace, actualBlockOpenings_append,
      actualBlockOpenings_openBlockPerLayer, actualBlockOpenings, eventBlockOpenings,
      beq_self_eq_true, ↓reduceIte]
    have h10 : ((1 : Nat) == 0) = false := by decide
    have h20 : ((2 : Nat) == 0) = false := by decide
    simp only [h10, h20, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.zero_add]
    rw [Nat.add_mul]
    omega
  refine ⟨hActual, ?_⟩
  rw [hActual]
  simp only [patchedMaskBudget, Nat.pow_zero]
  have hMul : 3 * q < (L + 2) * q := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  omega

/-- Helper: repeat `Event.weightOpen leafId qOn` `count` times. -/
def repeatWeightOpen (leafId qOn : Nat) : Nat → List ProtocolEvent
  | 0 => []
  | k + 1 => .weightOpen leafId qOn :: repeatWeightOpen leafId qOn k

theorem actualLeafWeightOpenings_repeatWeightOpen (leafId qOn count : Nat) :
    actualLeafWeightOpenings (repeatWeightOpen leafId qOn count) leafId = count * qOn := by
  induction count with
  | zero => simp [repeatWeightOpen, actualLeafWeightOpenings]
  | succ k ih =>
    simp [repeatWeightOpen, actualLeafWeightOpenings, eventLeafWeightOpenings, ih, Nat.succ_mul]
    omega

/-- **NEW BUG CAUGHT #2 (`unbatched_perToken_emb_openings_exceeds_leaf_budget`):**
    In `Verifier.lean:1199-1211` (M4.7a) and `1655-1667` (M4.8), `embOpenings` opens `qOn`
    independent columns on `wc.embCommit` for EACH of the `m = tokens.size` tokens in a turn,
    consuming `m * qOn` columns per turn while `st.budget` only increments by `1` turn!
    Over `R_leaf` turns of `m ≥ 2` tokens, `actualLeafWeightOpenings = (R_leaf * m) * qOn > R_leaf * qOn`,
    exceeding the finite FlashProve leaf-table budget!
    **Fix:** Batch all `m` token embedding lookups per turn into a single batched PCS/LogUp opening
    (fixed `qOn = 64` columns per turn, independent of `m`). -/
theorem unbatched_perToken_emb_openings_exceeds_leaf_budget
    (R_leaf m qOn : Nat) (hR : 1 ≤ R_leaf) (hm : 2 ≤ m) (hqOn : 1 ≤ qOn) :
    let trace := repeatWeightOpen 0 qOn (R_leaf * m)
    R_leaf * qOn < actualLeafWeightOpenings trace 0 := by
  intro trace
  rw [actualLeafWeightOpenings_repeatWeightOpen]
  have h1 : R_leaf < R_leaf * m := by
    have : R_leaf * 1 < R_leaf * m := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    simpa using this
  exact Nat.mul_lt_mul_of_pos_right h1 (by omega)

/-! ## 4. Patched Arbitrary-`N` Geometric LSM Trace Machine & Positive Theorems -/

/-- Patched mask-to-data ratio remains strictly `O(1)` (`≤ 3×` the old `2^ℓ * q` budget). -/
theorem patched_mask_ratio_O1 (ℓ q : Nat) :
    patchedMaskBudget ℓ q ≤ 3 * (2 ^ ℓ * q) := by
  unfold patchedMaskBudget
  have hpos : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
  have hle : 2 ^ ℓ + 2 ≤ 3 * 2 ^ ℓ := by omega
  calc (2 ^ ℓ + 2) * q ≤ (3 * 2 ^ ℓ) * q := Nat.mul_le_mul_right q hle
    _ = 3 * (2 ^ ℓ * q) := Nat.mul_assoc 3 (2 ^ ℓ) q

/-- Active block descriptor tracked by the patched execution-trace LSM state machine. -/
structure TraceBlock where
  id : Nat
  level : Nat
  maskBudget : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Emit one cross-layer-batched active attention opening (`+q`) for every active block. -/
def openActiveBlocks (revBlocks : List TraceBlock) (q : Nat) : List ProtocolEvent :=
  revBlocks.map (fun b => ProtocolEvent.openBlock b.id q)

/-- Execute the binary LSM carry-chain compaction starting from `cur` and `revBlocks`,
    allocating strictly fresh `mergedId`s from `nextId` and appending `createBlock` +
    `retireMerge` events to `trace`. -/
def traceCarryStep (q : Nat) :
    List TraceBlock → TraceBlock → Nat → List ProtocolEvent →
    List TraceBlock × Nat × List ProtocolEvent
  | [], cur, nextId, trace =>
      ([cur], nextId, trace)
  | top :: rest, cur, nextId, trace =>
      if top.level == cur.level then
        let mergedLvl := cur.level + 1
        let mergedBudget := patchedMaskBudget mergedLvl q
        let mergedBlk : TraceBlock :=
          { id := nextId, level := mergedLvl, maskBudget := mergedBudget }
        let evs : List ProtocolEvent :=
          [ .createBlock nextId mergedLvl mergedBudget 0
          , .retireMerge top.id cur.id nextId q q q ]
        traceCarryStep q rest mergedBlk (nextId + 1) (trace ++ evs)
      else
        (cur :: top :: rest, nextId, trace)

/-- Live state of the patched trace-emitting adaptive multi-turn KV-Prove engine. -/
structure PatchedTraceState where
  acceptedTurns : Nat
  revBlocks : List TraceBlock
  nextId : Nat
  trace : List ProtocolEvent
  history : AdaptiveHistory
  deriving Repr, Inhabited

def PatchedTraceState.empty : PatchedTraceState :=
  { acceptedTurns := 0
    revBlocks := []
    nextId := 0
    trace := []
    history := [] }

/-- Execute one adaptive turn against `A`:
    - Always emits `Event.weightOpen inp.leafId qOn` (for BOTH accepted and refused turns!).
    - On refusal (`inp.admissible = false`): emits `0` proof bytes and leaves LSM blocks untouched.
    - On acceptance (`inp.admissible = true`): opens every active LSM block once (`+q`),
      creates fresh level-0 block (`budget = 3*q`, `birthOpenings = q`), and cascades
      equal-level binary merges via `traceCarryStep`. -/
def patchedStep (q qOn : Nat) (A : AdaptiveAdversary) (st : PatchedTraceState) :
    PatchedTraceState :=
  let inp := A st.history
  if inp.admissible then
    let trAttn := st.trace ++ openActiveBlocks st.revBlocks q
    let newBlk : TraceBlock :=
      { id := st.nextId, level := 0, maskBudget := patchedMaskBudget 0 q }
    let trBirth := trAttn ++ [.createBlock st.nextId 0 (patchedMaskBudget 0 q) q]
    let (nextRev, nextId', trMerged) :=
      traceCarryStep q st.revBlocks newBlk (st.nextId + 1) trBirth
    let trFinal := trMerged ++ [.weightOpen inp.leafId qOn]
    let obs : PublicTurnObservation :=
      { input := inp, accepted := true, proofBytes := 1 }
    { acceptedTurns := st.acceptedTurns + 1
      revBlocks := nextRev
      nextId := nextId'
      trace := trFinal
      history := st.history ++ [obs] }
  else
    let trFinal := st.trace ++ [.weightOpen inp.leafId qOn]
    let obs : PublicTurnObservation :=
      { input := inp, accepted := false, proofBytes := 0 }
    { st with
      trace := trFinal
      history := st.history ++ [obs] }

/-- Run `N` adaptive turns of the patched protocol starting from `st`. -/
def runPatchedLoop (q qOn : Nat) (A : AdaptiveAdversary) :
    Nat → PatchedTraceState → PatchedTraceState
  | 0, st => st
  | k + 1, st => runPatchedLoop q qOn A k (patchedStep q qOn A st)

/-- The patched KV-Prove `AdaptiveProtocol` with `(2^ℓ + 2) * q` LSM mask budgets,
    cross-layer-batched KV openings, finite FlashProve leaf budget `R_leaf = 688,127`,
    0-byte refusals charged to `actualLeafWeightOpenings`, and 0-leakage exact-match (`cap = 0`). -/
def patchedKVProveProtocol (q : Nat) : AdaptiveProtocol where
  kvQueriesPerTurn := q
  weightQueriesPerTurn := flashProveOnlineBatchQueries
  leafWeightBudget := flashProveMaxLeafBatches
  activationLeakageBits := fun cap => if cap == 0 then 0 else 1
  runAdaptive := fun A N =>
    let finalSt := runPatchedLoop q flashProveOnlineBatchQueries A N PatchedTraceState.empty
    (finalSt.trace, finalSt.history)

/-! ### 4.1 Core Inductive Invariant for Arbitrary-`N` Adaptive Execution Traces -/

/-- Exact binary-representation + execution-trace opening invariant for the active LSM stack.
    Passing `top.id` as the `bound` for `rest` enforces strictly decreasing block IDs
    (`∀ b ∈ rest, b.id < top.id < bound`), ensuring pairwise distinctness automatically! -/
inductive TraceLSMRep :
    Nat → Nat → Nat → Nat → List ProtocolEvent → Nat → List TraceBlock → Prop where
  | zero (rem k q : Nat) (trace : List ProtocolEvent) (bound : Nat) (hrem : rem < 2 ^ k) :
      TraceLSMRep 0 rem k q trace bound []
  | even (n rem k q : Nat) (trace : List ProtocolEvent) (bound : Nat) (bs : List TraceBlock)
      (hne : n ≠ 0) (heven : n % 2 = 0) (hrem : rem < 2 ^ k)
      (h : TraceLSMRep (n / 2) rem (k + 1) q trace bound bs) :
      TraceLSMRep n rem k q trace bound bs
  | odd (n rem k q : Nat) (trace : List ProtocolEvent) (bound : Nat)
      (top : TraceBlock) (rest : List TraceBlock)
      (hodd : n % 2 = 1) (hrem : rem < 2 ^ k)
      (hIdLt : top.id < bound)
      (hlvl : top.level = k)
      (hbudget : top.maskBudget = patchedMaskBudget k q)
      (hopen : actualBlockOpenings trace top.id = (rem + 1) * q)
      (h : TraceLSMRep (n / 2) (2 ^ k + rem) (k + 1) q trace top.id rest) :
      TraceLSMRep n rem k q trace bound (top :: rest)

/-- Every `createBlock` event in `trace` has `blockId < bound`. -/
def AllCreatedLt (trace : List ProtocolEvent) (bound : Nat) : Prop :=
  ∀ bid lvl budget birth,
    ProtocolEvent.createBlock bid lvl budget birth ∈ trace → bid < bound

/-- No event in `trace` has opened any block ID `≥ bound`. -/
def UnusedAbove (trace : List ProtocolEvent) (bound : Nat) : Prop :=
  ∀ bid, bound ≤ bid → actualBlockOpenings trace bid = 0

/-- Every block created in `trace` whose ID is NOT in `activeIds` (i.e., retired)
    already satisfies `actualBlockOpenings trace bid ≤ budget`. -/
def RetiredBlocksSafe (trace : List ProtocolEvent) (activeIds : List Nat) : Prop :=
  ∀ bid lvl budget birth,
    ProtocolEvent.createBlock bid lvl budget birth ∈ trace →
    bid ∉ activeIds →
    actualBlockOpenings trace bid ≤ budget

/-- Active block IDs list. -/
def activeBlockIds (bs : List TraceBlock) : List Nat :=
  bs.map (·.id)

private theorem traceLSMRep_head_ge {n rem k q : Nat} {trace : List ProtocolEvent} {bound : Nat}
    {top : TraceBlock} {rest : List TraceBlock}
    (h : TraceLSMRep n rem k q trace bound (top :: rest)) :
    k ≤ top.level := by
  generalize hEq : (top :: rest) = bs at h
  induction h generalizing top rest with
  | zero _ _ _ _ _ _ => cases hEq
  | even _ _ _ _ _ _ _ _ _ _ _ ih =>
    have := ih hEq; omega
  | odd _ _ _ _ _ _ _ _ _ _ _ hlvl _ _ _ _ =>
    cases hEq; omega

private theorem traceLSMRep_ids_lt {n rem k q : Nat} {trace : List ProtocolEvent} {bound : Nat}
    {bs : List TraceBlock} (h : TraceLSMRep n rem k q trace bound bs) :
    ∀ b, b ∈ bs → b.id < bound := by
  induction h with
  | zero _ _ _ _ _ _ => intro b hb; cases hb
  | even _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | odd _ _ _ _ _ _ top rest _ _ hIdLt _ _ _ _ ih =>
    intro b hb
    cases hb with
    | head => exact hIdLt
    | tail _ hmem =>
      have := ih b hmem
      omega

private theorem traceLSMRep_weaken_bound {n rem k q : Nat} {trace : List ProtocolEvent}
    {bound1 bound2 : Nat} {bs : List TraceBlock}
    (h : TraceLSMRep n rem k q trace bound1 bs) (hle : bound1 ≤ bound2) :
    TraceLSMRep n rem k q trace bound2 bs := by
  induction h with
  | zero rem k q trace _ hrem =>
    exact TraceLSMRep.zero rem k q trace bound2 hrem
  | even n rem k q trace _ bs hne heven hrem _ ih =>
    exact TraceLSMRep.even n rem k q trace bound2 bs hne heven hrem (ih hle)
  | odd n rem k q trace _ top rest hodd hrem hIdLt hlvl hbudget hopen hrest _ =>
    exact TraceLSMRep.odd n rem k q trace bound2 top rest hodd hrem
      (Nat.lt_of_lt_of_le hIdLt hle) hlvl hbudget hopen hrest

private theorem traceLSMRep_append_disjoint {n rem k q : Nat} {trace extra : List ProtocolEvent}
    {bound : Nat} {bs : List TraceBlock}
    (h : TraceLSMRep n rem k q trace bound bs)
    (hDisj : ∀ bid, bid < bound → actualBlockOpenings extra bid = 0) :
    TraceLSMRep n rem k q (trace ++ extra) bound bs := by
  induction h with
  | zero rem k q trace bound hrem =>
    exact TraceLSMRep.zero rem k q (trace ++ extra) bound hrem
  | even n rem k q trace bound bs hne heven hrem _ ih =>
    exact TraceLSMRep.even n rem k q (trace ++ extra) bound bs hne heven hrem (ih hDisj)
  | odd n rem k q trace bound top rest hodd hrem hIdLt hlvl hbudget hopen _ ih =>
    have hopen' : actualBlockOpenings (trace ++ extra) top.id = (rem + 1) * q := by
      rw [actualBlockOpenings_append, hopen, hDisj top.id hIdLt, Nat.add_zero]
    exact TraceLSMRep.odd n rem k q (trace ++ extra) bound top rest hodd hrem hIdLt hlvl
      hbudget hopen' (ih (fun bid hlt => hDisj bid (Nat.lt_trans hlt hIdLt)))

private theorem actualBlockOpenings_openActiveBlocks_notMem
    (bs : List TraceBlock) (q bid : Nat) (hNot : bid ∉ activeBlockIds bs) :
    actualBlockOpenings (openActiveBlocks bs q) bid = 0 := by
  induction bs with
  | nil => simp [openActiveBlocks, actualBlockOpenings]
  | cons b rest ih =>
    simp only [activeBlockIds, List.map_cons, List.mem_cons, not_or] at hNot
    have hNe : (b.id == bid) = false := beq_false_of_ne (Ne.symm hNot.1)
    simp only [openActiveBlocks, List.map_cons, actualBlockOpenings_cons, eventBlockOpenings,
      hNe, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    exact ih hNot.2

private theorem traceLSMRep_transfer {n rem k q bound : Nat} {bs : List TraceBlock}
    {t1 t2 : List ProtocolEvent}
    (h : TraceLSMRep n rem k q t1 bound bs)
    (hEq : ∀ bid, bid < bound → actualBlockOpenings t2 bid = actualBlockOpenings t1 bid) :
    TraceLSMRep n rem k q t2 bound bs := by
  induction h with
  | zero r' k'' q' _ b' hr' => exact TraceLSMRep.zero r' k'' q' t2 b' hr'
  | even n'' r' k'' q' _ b' bs'' hne' hev' hr' _ ih' =>
    exact TraceLSMRep.even n'' r' k'' q' t2 b' bs'' hne' hev' hr' (ih' hEq)
  | odd n'' r' k'' q' _ b' t' rs' ho' hr' hlt' hl' hb' hop' _ ih' =>
    exact TraceLSMRep.odd n'' r' k'' q' t2 b' t' rs' ho' hr' hlt' hl' hb'
      (by rw [hEq t'.id hlt', hop'])
      (ih' (fun bid hbid => hEq bid (Nat.lt_trans hbid hlt')))

private theorem traceLSMRep_openActive {n rem k q : Nat} {trace : List ProtocolEvent} {bound : Nat}
    {bs : List TraceBlock}
    (h : TraceLSMRep n rem k q trace bound bs)
    (hrem' : rem + 1 < 2 ^ k) :
    TraceLSMRep n (rem + 1) k q (trace ++ openActiveBlocks bs q) bound bs := by
  induction h with
  | zero rem k q trace bound _ =>
    simpa [openActiveBlocks] using TraceLSMRep.zero (rem + 1) k q trace bound hrem'
  | even n rem k q trace bound bs hne heven _ _ ih =>
    have hpow : 2 ^ k < 2 ^ (k + 1) := by
      rw [Nat.pow_succ]; have : 0 < 2 ^ k := Nat.two_pow_pos k; omega
    exact TraceLSMRep.even n (rem + 1) k q (trace ++ openActiveBlocks bs q) bound bs hne heven
      hrem' (ih (by omega))
  | odd n rem k q trace bound top rest hodd _ hIdLt hlvl hbudget hopen hrest ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    have hTopNotInRest : top.id ∉ activeBlockIds rest := by
      intro hmem
      simp only [activeBlockIds, List.mem_map] at hmem
      rcases hmem with ⟨b, hb, hEq⟩
      have hlt := traceLSMRep_ids_lt hrest b hb
      omega
    have hRestZero : actualBlockOpenings (openActiveBlocks rest q) top.id = 0 :=
      actualBlockOpenings_openActiveBlocks_notMem rest q top.id hTopNotInRest
    have hopen' :
        actualBlockOpenings (trace ++ openActiveBlocks (top :: rest) q) top.id =
          (rem + 1 + 1) * q := by
      rw [actualBlockOpenings_append]
      simp only [openActiveBlocks, List.map_cons, actualBlockOpenings_cons, eventBlockOpenings,
        beq_self_eq_true, ↓reduceIte]
      change actualBlockOpenings trace top.id + (q + actualBlockOpenings (openActiveBlocks rest q) top.id) = _
      rw [hopen, hRestZero, Nat.add_zero]
      simp only [Nat.add_mul, Nat.one_mul]
      omega
    have hih := ih (by omega)
    have hrew : 2 ^ k + rem + 1 = 2 ^ k + (rem + 1) := by omega
    rw [hrew] at hih
    have hPerm : ∀ bid, bid < top.id →
        actualBlockOpenings (trace ++ openActiveBlocks (top :: rest) q) bid =
        actualBlockOpenings (trace ++ openActiveBlocks rest q) bid := by
      intro bid hlt
      have hNe : (top.id == bid) = false := beq_false_of_ne (by omega)
      simp only [actualBlockOpenings_append, openActiveBlocks, List.map_cons,
        actualBlockOpenings_cons, eventBlockOpenings, hNe, Bool.false_eq_true, ↓reduceIte,
        Nat.zero_add]
    exact TraceLSMRep.odd n (rem + 1) k q (trace ++ openActiveBlocks (top :: rest) q) bound
      top rest hodd hrem' hIdLt hlvl hbudget hopen' (traceLSMRep_transfer hih hPerm)

private theorem allCreatedLt_openActiveBlocks (bs : List TraceBlock) (q bound : Nat) :
    AllCreatedLt (openActiveBlocks bs q) bound := by
  intro bid lvl budget birth hMem
  simp only [openActiveBlocks, List.mem_map] at hMem
  rcases hMem with ⟨b, _, hEq⟩
  cases hEq

private theorem allCreatedLt_append {t1 t2 : List ProtocolEvent} {bound : Nat}
    (h1 : AllCreatedLt t1 bound) (h2 : AllCreatedLt t2 bound) :
    AllCreatedLt (t1 ++ t2) bound := by
  intro bid lvl budget birth hMem
  rcases List.mem_append.mp hMem with hm1 | hm2
  · exact h1 bid lvl budget birth hm1
  · exact h2 bid lvl budget birth hm2

private theorem allCreatedLt_weaken {trace : List ProtocolEvent} {b1 b2 : Nat}
    (h : AllCreatedLt trace b1) (hle : b1 ≤ b2) : AllCreatedLt trace b2 :=
  fun bid lvl budget birth hm => Nat.lt_of_lt_of_le (h bid lvl budget birth hm) hle

/-- Core carry-chain preservation lemma over the REAL execution trace!
    Whenever `rem + 1 = 2^k` and a freshly created block `cur` at level `k` (`actualBlockOpenings = q`,
    `stackBound ≤ cur.id`, `nextId = cur.id + 1`) enters `traceCarryStep` after `openActiveBlocks`:
    1. `TraceLSMRep (n + 1) 0 k q trace' nextId' revBlocks'` holds!
    2. `AllCreatedLt trace' nextId'` and `UnusedAbove trace' nextId'` hold!
    3. `RetiredBlocksSafe trace' (activeBlockIds revBlocks')` holds (EVERY retired block, including
       both `top` at `(2^k + 2) * q` and transient `cur` at `2 * q`, satisfies
       `actualBlockOpenings trace' bid ≤ budget`!). -/
private theorem traceCarryStep_preserves
    (q : Nat)
    {n rem k stackBound : Nat} {bs : List TraceBlock} {baseTrace : List ProtocolEvent}
    (hRep : TraceLSMRep n rem k q baseTrace stackBound bs)
    (hCarry : rem + 1 = 2 ^ k)
    (cur : TraceBlock)
    (hStackLe : stackBound ≤ cur.id)
    (hCurLvl : cur.level = k)
    (hCurBudget : cur.maskBudget = patchedMaskBudget k q)
    (traceCur : List ProtocolEvent)
    (hTraceEq : ∀ bid, bid < stackBound →
      actualBlockOpenings traceCur bid =
        actualBlockOpenings (baseTrace ++ openActiveBlocks bs q) bid)
    (hCurOpen : actualBlockOpenings traceCur cur.id = q)
    (hCreatedLt : AllCreatedLt traceCur (cur.id + 1))
    (hUnused : UnusedAbove traceCur (cur.id + 1))
    (hCurCreated : ∀ lvl budget birth,
      ProtocolEvent.createBlock cur.id lvl budget birth ∈ traceCur →
      budget = patchedMaskBudget k q)
    (hBaseCreated : ∀ bid lvl budget birth,
      ProtocolEvent.createBlock bid lvl budget birth ∈ traceCur →
      bid ≠ cur.id →
      bid ∉ activeBlockIds bs →
      actualBlockOpenings traceCur bid ≤ budget)
    (hActiveCreated : ∀ b, b ∈ bs → ∀ lvl budget birth,
      ProtocolEvent.createBlock b.id lvl budget birth ∈ traceCur →
      budget = b.maskBudget) :
    let res := traceCarryStep q bs cur (cur.id + 1) traceCur
    TraceLSMRep (n + 1) 0 k q res.2.2 res.2.1 res.1 ∧
    AllCreatedLt res.2.2 res.2.1 ∧
    UnusedAbove res.2.2 res.2.1 ∧
    RetiredBlocksSafe res.2.2 (activeBlockIds res.1) ∧
    (∀ b, b ∈ res.1 → ∀ lvl budget birth,
      ProtocolEvent.createBlock b.id lvl budget birth ∈ res.2.2 →
      budget = b.maskBudget) := by
  induction hRep generalizing cur traceCur with
  | zero rem k q baseTrace stackBound _ =>
    simp only [traceCarryStep]
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hpow : 2 ^ k < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    have hRepOut : TraceLSMRep 1 0 k q traceCur (cur.id + 1) [cur] :=
      TraceLSMRep.odd 1 0 k q traceCur (cur.id + 1) cur [] (by omega) hpos
        (by omega) hCurLvl hCurBudget (by simpa using hCurOpen)
        (TraceLSMRep.zero (2 ^ k + 0) (k + 1) q traceCur cur.id (by omega))
    refine ⟨hRepOut, hCreatedLt, hUnused, ?_, ?_⟩
    · intro bid lvl budget birth hMem hNotAct
      have hNeCur : bid ≠ cur.id := fun hEq => hNotAct (by simp [activeBlockIds, hEq])
      exact hBaseCreated bid lvl budget birth hMem hNeCur (by simp [activeBlockIds])
    · intro b hb lvl budget birth hMem
      simp only [List.mem_singleton] at hb
      subst hb
      rw [hCurCreated lvl budget birth hMem, hCurBudget]
  | even n rem k q baseTrace stackBound bs hne heven hrem hNext ih =>
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hpow : 2 ^ k < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    have hremNext : rem + 1 < 2 ^ (k + 1) := by omega
    cases bs with
    | nil =>
      simp only [traceCarryStep]
      have hNextOpen := traceLSMRep_openActive hNext hremNext
      have hNextTr := traceLSMRep_transfer hNextOpen hTraceEq
      have hNextTrW := traceLSMRep_weaken_bound hNextTr hStackLe
      have hRepOut : TraceLSMRep (n + 1) 0 k q traceCur (cur.id + 1) [cur] :=
        TraceLSMRep.odd (n + 1) 0 k q traceCur (cur.id + 1) cur [] (by omega) hpos
          (by omega) hCurLvl hCurBudget (by simpa using hCurOpen)
          (by
            have hDiv : (n + 1) / 2 = n / 2 := by omega
            have hRemEq : 2 ^ k + 0 = rem + 1 := by omega
            rw [hDiv, hRemEq]
            exact hNextTrW)
      refine ⟨hRepOut, hCreatedLt, hUnused, ?_, ?_⟩
      · intro bid lvl budget birth hMem hNotAct
        have hNeCur : bid ≠ cur.id := fun hEq => hNotAct (by simp [activeBlockIds, hEq])
        exact hBaseCreated bid lvl budget birth hMem hNeCur (by simp [activeBlockIds])
      · intro b hb lvl budget birth hMem
        simp only [List.mem_singleton] at hb
        subst hb
        rw [hCurCreated lvl budget birth hMem, hCurBudget]
    | cons top rest =>
      have hGe : k + 1 ≤ top.level := traceLSMRep_head_ge hNext
      have hNeLvl : (top.level == cur.level) = false := beq_false_of_ne (by omega)
      simp only [traceCarryStep, hNeLvl, Bool.false_eq_true, ↓reduceIte]
      have hNextOpen := traceLSMRep_openActive hNext hremNext
      have hNextTr := traceLSMRep_transfer hNextOpen hTraceEq
      have hNextTrW := traceLSMRep_weaken_bound hNextTr hStackLe
      have hRepOut : TraceLSMRep (n + 1) 0 k q traceCur (cur.id + 1) (cur :: top :: rest) :=
        TraceLSMRep.odd (n + 1) 0 k q traceCur (cur.id + 1) cur (top :: rest) (by omega) hpos
          (by omega) hCurLvl hCurBudget (by simpa using hCurOpen)
          (by
            have hDiv : (n + 1) / 2 = n / 2 := by omega
            have hRemEq : 2 ^ k + 0 = rem + 1 := by omega
            rw [hDiv, hRemEq]
            exact hNextTrW)
      refine ⟨hRepOut, hCreatedLt, hUnused, ?_, ?_⟩
      · intro bid lvl budget birth hMem hNotAct
        simp only [activeBlockIds, List.map_cons, List.mem_cons, not_or] at hNotAct
        exact hBaseCreated bid lvl budget birth hMem hNotAct.1 (by
          simp only [activeBlockIds, List.map_cons, List.mem_cons, not_or]
          exact hNotAct.2)
      · intro b hb lvl budget birth hMem
        cases hb with
        | head => rw [hCurCreated lvl budget birth hMem, hCurBudget]
        | tail _ hmem => exact hActiveCreated b hmem lvl budget birth hMem
  | odd n rem k q baseTrace stackBound top rest hodd hrem hIdLt hlvl hbudget hopen hrest ih =>
    have hEqLvl : (top.level == cur.level) = true := by rw [hlvl, hCurLvl]; simp
    simp only [traceCarryStep, hEqLvl, ↓reduceIte]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    have hCarryNext : (2 ^ k + rem) + 1 = 2 ^ (k + 1) := by omega
    let mergedLvl := cur.level + 1
    let mergedBudget := patchedMaskBudget mergedLvl q
    let mergedBlk : TraceBlock :=
      { id := cur.id + 1, level := mergedLvl, maskBudget := mergedBudget }
    let evs : List ProtocolEvent :=
      [ .createBlock (cur.id + 1) mergedLvl mergedBudget 0
      , .retireMerge top.id cur.id (cur.id + 1) q q q ]
    let traceNext := traceCur ++ evs
    have hTopLtCur : top.id < cur.id := Nat.lt_of_lt_of_le hIdLt hStackLe
    -- Step 1: `traceNext` agrees with `baseTrace ++ openActiveBlocks rest q` on all `bid < top.id`.
    have hTraceEqNext : ∀ bid, bid < top.id →
        actualBlockOpenings traceNext bid =
          actualBlockOpenings (baseTrace ++ openActiveBlocks rest q) bid := by
      intro bid hlt
      have hEvsZero : actualBlockOpenings evs bid = 0 := by
        have h1 : ((cur.id + 1 : Nat) == bid) = false := beq_false_of_ne (by omega)
        have h2 : (top.id == bid) = false := beq_false_of_ne (by omega)
        have h3 : (cur.id == bid) = false := beq_false_of_ne (by omega)
        simp [evs, actualBlockOpenings, eventBlockOpenings, h1, h2, h3]
      rw [actualBlockOpenings_append, hEvsZero, Nat.add_zero,
        hTraceEq bid (Nat.lt_trans hlt hIdLt)]
      have hTopNe : (top.id == bid) = false := beq_false_of_ne (by omega)
      simp only [actualBlockOpenings_append, openActiveBlocks, List.map_cons,
        actualBlockOpenings_cons, eventBlockOpenings, hTopNe, Bool.false_eq_true, ↓reduceIte,
        Nat.zero_add]
    -- Step 2: `actualBlockOpenings traceNext mergedBlk.id = q`.
    have hMergedOpen : actualBlockOpenings traceNext mergedBlk.id = q := by
      have hOldZero : actualBlockOpenings traceCur (cur.id + 1) = 0 :=
        hUnused (cur.id + 1) (Nat.le_refl _)
      have h1 : (top.id == cur.id + 1) = false := beq_false_of_ne (by omega)
      have h2 : (cur.id == cur.id + 1) = false := beq_false_of_ne (by omega)
      simp only [traceNext, mergedBlk, actualBlockOpenings_append, hOldZero, Nat.zero_add,
        evs, actualBlockOpenings, eventBlockOpenings, beq_self_eq_true, ↓reduceIte, h1, h2,
        Bool.false_eq_true, Nat.add_zero]
    -- Step 3: `AllCreatedLt traceNext (mergedBlk.id + 1)` and `UnusedAbove traceNext (mergedBlk.id + 1)`.
    have hCreatedLtNext : AllCreatedLt traceNext (mergedBlk.id + 1) := by
      apply allCreatedLt_append (allCreatedLt_weaken hCreatedLt (by dsimp [mergedBlk]; omega))
      intro bid lvl budget birth hMem
      simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with hEq | hEq
      · cases hEq; dsimp [mergedBlk]; omega
      · cases hEq
    have hUnusedNext : UnusedAbove traceNext (mergedBlk.id + 1) := by
      intro bid hge
      have hOldZero : actualBlockOpenings traceCur bid = 0 :=
        hUnused bid (by dsimp [mergedBlk] at hge; omega)
      have h1 : ((cur.id + 1 : Nat) == bid) = false := beq_false_of_ne (by dsimp [mergedBlk] at hge; omega)
      have h2 : (top.id == bid) = false := beq_false_of_ne (by dsimp [mergedBlk] at hge; omega)
      have h3 : (cur.id == bid) = false := beq_false_of_ne (by dsimp [mergedBlk] at hge; omega)
      simp [traceNext, actualBlockOpenings_append, hOldZero, evs, actualBlockOpenings,
        eventBlockOpenings, h1, h2, h3]
    -- Step 4: `mergedBlk`'s created budget equals `patchedMaskBudget (k + 1) q`.
    have hMergedCreated : ∀ lvl budget birth,
        ProtocolEvent.createBlock mergedBlk.id lvl budget birth ∈ traceNext →
        budget = patchedMaskBudget (k + 1) q := by
      intro lvl budget birth hMem
      rcases List.mem_append.mp hMem with hmOld | hmNew
      · have hlt := hCreatedLt mergedBlk.id lvl budget birth hmOld
        dsimp [mergedBlk] at hlt; omega
      · simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hmNew
        rcases hmNew with hEq | hEq
        · cases hEq; simp [mergedBudget, mergedLvl, hCurLvl]
        · cases hEq
    -- Step 5: Compute exact retirement openings for `top` (`(2^k + 2) * q`) and `cur` (`2 * q`),
    -- and show all retired blocks stay safe!
    have hTopNotInRest : top.id ∉ activeBlockIds rest := by
      intro hmem
      simp only [activeBlockIds, List.mem_map] at hmem
      rcases hmem with ⟨b, hb, hEq⟩
      have hlt := traceLSMRep_ids_lt hrest b hb
      omega
    have hTopOpenFinal : actualBlockOpenings traceNext top.id = patchedMaskBudget k q := by
      have hRestZero : actualBlockOpenings (openActiveBlocks rest q) top.id = 0 :=
        actualBlockOpenings_openActiveBlocks_notMem rest q top.id hTopNotInRest
      have hBeforeRetire : actualBlockOpenings traceCur top.id = (rem + 2) * q := by
        rw [hTraceEq top.id hIdLt, actualBlockOpenings_append]
        simp only [openActiveBlocks, List.map_cons, actualBlockOpenings_cons, eventBlockOpenings,
          beq_self_eq_true, ↓reduceIte]
        change actualBlockOpenings baseTrace top.id +
          (q + actualBlockOpenings (openActiveBlocks rest q) top.id) = _
        rw [hopen, hRestZero, Nat.add_zero]
        simp only [Nat.add_mul, Nat.one_mul]
        omega
      have h1 : ((cur.id + 1 : Nat) == top.id) = false := beq_false_of_ne (by omega)
      have h2 : (cur.id == top.id) = false := beq_false_of_ne (by omega)
      rw [actualBlockOpenings_append, hBeforeRetire]
      simp only [evs, actualBlockOpenings, eventBlockOpenings, h1, h2, beq_self_eq_true,
        Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.zero_add]
      unfold patchedMaskBudget
      have hEq : rem + 2 + 1 = 2 ^ k + 2 := by omega
      rw [← hEq]
      simp only [Nat.add_mul, Nat.one_mul]
    have hCurOpenFinal : actualBlockOpenings traceNext cur.id = 2 * q := by
      have h1 : ((cur.id + 1 : Nat) == cur.id) = false := beq_false_of_ne (by omega)
      have h2 : (top.id == cur.id) = false := beq_false_of_ne (by omega)
      rw [actualBlockOpenings_append, hCurOpen]
      simp only [evs, actualBlockOpenings, eventBlockOpenings, h1, h2, beq_self_eq_true,
        Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.zero_add]
      omega
    have hBaseCreatedNext : ∀ bid lvl budget birth,
        ProtocolEvent.createBlock bid lvl budget birth ∈ traceNext →
        bid ≠ mergedBlk.id →
        bid ∉ activeBlockIds rest →
        actualBlockOpenings traceNext bid ≤ budget := by
      intro bid lvl budget birth hMem hNeM hNotRest
      have hInOld : ProtocolEvent.createBlock bid lvl budget birth ∈ traceCur := by
        rcases List.mem_append.mp hMem with hmOld | hmNew
        · exact hmOld
        · simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hmNew
          rcases hmNew with hEq | hEq
          · cases hEq; exact absurd rfl hNeM
          · cases hEq
      by_cases hIsTop : bid = top.id
      · subst hIsTop
        have hBudEq := hActiveCreated top List.mem_cons_self lvl budget birth hInOld
        rw [hTopOpenFinal, hBudEq, hbudget]
        exact Nat.le_refl _
      · by_cases hIsCur : bid = cur.id
        · subst hIsCur
          have hBudEq := hCurCreated lvl budget birth hInOld
          rw [hCurOpenFinal, hBudEq]
          unfold patchedMaskBudget
          have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          have hle : 2 ≤ 2 ^ k + 2 := by omega
          exact Nat.mul_le_mul_right q hle
        · have hNotActOld : bid ∉ activeBlockIds (top :: rest) := by
            simp only [activeBlockIds, List.map_cons, List.mem_cons, not_or]
            exact ⟨hIsTop, hNotRest⟩
          have hSafeOld := hBaseCreated bid lvl budget birth hInOld hIsCur hNotActOld
          have hEvsZero : actualBlockOpenings evs bid = 0 := by
            have h1 : ((cur.id + 1 : Nat) == bid) = false := beq_false_of_ne (Ne.symm hNeM)
            have h2 : (top.id == bid) = false := beq_false_of_ne (Ne.symm hIsTop)
            have h3 : (cur.id == bid) = false := beq_false_of_ne (Ne.symm hIsCur)
            simp [evs, actualBlockOpenings, eventBlockOpenings, h1, h2, h3]
          rw [actualBlockOpenings_append, hEvsZero, Nat.add_zero]
          exact hSafeOld
    have hActiveCreatedNext : ∀ b, b ∈ rest → ∀ lvl budget birth,
        ProtocolEvent.createBlock b.id lvl budget birth ∈ traceNext →
        budget = b.maskBudget := by
      intro b hb lvl budget birth hMem
      have hblt : b.id < top.id := traceLSMRep_ids_lt hrest b hb
      have hInOld : ProtocolEvent.createBlock b.id lvl budget birth ∈ traceCur := by
        rcases List.mem_append.mp hMem with hmOld | hmNew
        · exact hmOld
        · simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hmNew
          rcases hmNew with hEq | hEq
          · injection hEq with hIdEq; omega
          · cases hEq
      exact hActiveCreated b (List.mem_cons_of_mem top hb) lvl budget birth hInOld
    -- Step 6: Apply IH at level `k + 1`!
    have hIH := ih hCarryNext mergedBlk (by dsimp [mergedBlk]; omega)
      (by dsimp [mergedBlk, mergedLvl]; omega)
      (by dsimp [mergedBlk, mergedBudget, mergedLvl]; rw [hCurLvl])
      traceNext hTraceEqNext hMergedOpen hCreatedLtNext hUnusedNext
      hMergedCreated hBaseCreatedNext hActiveCreatedNext
    have hDiv : (n + 1) / 2 = n / 2 + 1 := by omega
    have hEven : (n + 1) % 2 = 0 := by omega
    have hNeZero : n + 1 ≠ 0 := by omega
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    refine ⟨?_, hIH.2.1, hIH.2.2.1, hIH.2.2.2.1, hIH.2.2.2.2⟩
    exact TraceLSMRep.even (n + 1) 0 k q _ _ _ hNeZero hEven hpos (by rw [hDiv]; exact hIH.1)

/-- Full inductive state invariant for `PatchedTraceState`. -/
structure PatchedStateInv (q qOn : Nat) (st : PatchedTraceState) : Prop where
  lsmRep : TraceLSMRep st.acceptedTurns 0 0 q st.trace st.nextId st.revBlocks
  createdLt : AllCreatedLt st.trace st.nextId
  unusedAbove : UnusedAbove st.trace st.nextId
  retiredSafe : RetiredBlocksSafe st.trace (activeBlockIds st.revBlocks)
  activeCreated : ∀ b, b ∈ st.revBlocks → ∀ lvl budget birth,
    ProtocolEvent.createBlock b.id lvl budget birth ∈ st.trace →
    budget = b.maskBudget
  refusalZeroBytes : ∀ obs, obs ∈ st.history → obs.accepted = false → obs.proofBytes = 0
  leafWeightExact : ∀ leafId,
    actualLeafWeightOpenings st.trace leafId =
      (st.history.filter (fun obs => obs.input.leafId == leafId)).length * qOn

private theorem patchedStateInv_empty (q qOn : Nat) :
    PatchedStateInv q qOn PatchedTraceState.empty :=
  { lsmRep := TraceLSMRep.zero 0 0 q [] 0 (by decide)
    createdLt := fun _ _ _ _ hm => by cases hm
    unusedAbove := fun _ _ => rfl
    retiredSafe := fun _ _ _ _ hm _ => by cases hm
    activeCreated := fun _ hb => by cases hb
    refusalZeroBytes := fun _ hm => by cases hm
    leafWeightExact := fun _ => by simp [PatchedTraceState.empty, actualLeafWeightOpenings] }

private theorem traceCarryStep_preserves_leafWeight (q : Nat)
    (bs : List TraceBlock) (cur : TraceBlock) (nextId : Nat) (tr : List ProtocolEvent)
    (leafId : Nat) :
    actualLeafWeightOpenings (traceCarryStep q bs cur nextId tr).2.2 leafId =
      actualLeafWeightOpenings tr leafId := by
  induction bs generalizing cur nextId tr with
  | nil => rfl
  | cons top rest ih =>
    simp only [traceCarryStep]
    split
    · rw [ih, actualLeafWeightOpenings_append]
      simp [actualLeafWeightOpenings, eventLeafWeightOpenings]
    · rfl

private theorem actualLeafWeightOpenings_openActiveBlocks (bs : List TraceBlock) (q leafId : Nat) :
    actualLeafWeightOpenings (openActiveBlocks bs q) leafId = 0 := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [openActiveBlocks, List.map_cons, actualLeafWeightOpenings_cons,
      eventLeafWeightOpenings, Nat.zero_add]
    exact ih

private theorem patchedStep_preserves (q qOn : Nat) (A : AdaptiveAdversary)
    (st : PatchedTraceState) (hInv : PatchedStateInv q qOn st) :
    PatchedStateInv q qOn (patchedStep q qOn A st) := by
  unfold patchedStep
  dsimp only
  generalize hInp : A st.history = inp
  split
  · -- Accepted turn (`inp.admissible = true`)
    rename_i hAdm
    let trAttn := st.trace ++ openActiveBlocks st.revBlocks q
    let newBlk : TraceBlock :=
      { id := st.nextId, level := 0, maskBudget := patchedMaskBudget 0 q }
    let trBirth := trAttn ++ [.createBlock st.nextId 0 (patchedMaskBudget 0 q) q]
    have hTraceEq : ∀ bid, bid < st.nextId →
        actualBlockOpenings trBirth bid =
          actualBlockOpenings (st.trace ++ openActiveBlocks st.revBlocks q) bid := by
      intro bid hlt
      have hNe : (st.nextId == bid) = false := beq_false_of_ne (by omega)
      simp [trBirth, trAttn, actualBlockOpenings_append, actualBlockOpenings,
        eventBlockOpenings, hNe]
    have hNewNotAct : st.nextId ∉ activeBlockIds st.revBlocks := by
      intro hmem
      simp only [activeBlockIds, List.mem_map] at hmem
      rcases hmem with ⟨b, hb, hEq⟩
      have hlt := traceLSMRep_ids_lt hInv.lsmRep b hb
      omega
    have hCurOpen : actualBlockOpenings trBirth newBlk.id = q := by
      have hOldZero := hInv.unusedAbove st.nextId (Nat.le_refl _)
      have hOpenZero := actualBlockOpenings_openActiveBlocks_notMem st.revBlocks q st.nextId hNewNotAct
      simp [trBirth, trAttn, newBlk, actualBlockOpenings_append, hOldZero, hOpenZero,
        actualBlockOpenings, eventBlockOpenings]
    have hCreatedLtBirth : AllCreatedLt trBirth (newBlk.id + 1) := by
      apply allCreatedLt_append
      · exact allCreatedLt_append (allCreatedLt_weaken hInv.createdLt (by dsimp [newBlk]; omega))
          (allCreatedLt_openActiveBlocks st.revBlocks q (newBlk.id + 1))
      · intro bid lvl budget birth hMem
        simp only [List.mem_singleton] at hMem
        cases hMem; dsimp [newBlk]; omega
    have hUnusedBirth : UnusedAbove trBirth (newBlk.id + 1) := by
      intro bid hge
      have hOldZero := hInv.unusedAbove bid (by dsimp [newBlk] at hge; omega)
      have hNotAct : bid ∉ activeBlockIds st.revBlocks := by
        intro hmem
        simp only [activeBlockIds, List.mem_map] at hmem
        rcases hmem with ⟨b, hb, hEq⟩
        have hlt := traceLSMRep_ids_lt hInv.lsmRep b hb
        dsimp [newBlk] at hge; omega
      have hOpenZero := actualBlockOpenings_openActiveBlocks_notMem st.revBlocks q bid hNotAct
      have hNe : (st.nextId == bid) = false := beq_false_of_ne (by dsimp [newBlk] at hge; omega)
      simp [trBirth, trAttn, actualBlockOpenings_append, hOldZero, hOpenZero,
        actualBlockOpenings, eventBlockOpenings, hNe]
    have hCurCreated : ∀ lvl budget birth,
        ProtocolEvent.createBlock newBlk.id lvl budget birth ∈ trBirth →
        budget = patchedMaskBudget 0 q := by
      intro lvl budget birth hMem
      rcases List.mem_append.mp hMem with hm1 | hm2
      · rcases List.mem_append.mp hm1 with hmOld | hmOpen
        · have hlt := hInv.createdLt newBlk.id lvl budget birth hmOld
          dsimp [newBlk] at hlt; omega
        · exact absurd (allCreatedLt_openActiveBlocks st.revBlocks q 0 _ _ _ _ hmOpen) (by omega)
      · simp only [List.mem_singleton] at hm2
        cases hm2; rfl
    have hBaseCreated : ∀ bid lvl budget birth,
        ProtocolEvent.createBlock bid lvl budget birth ∈ trBirth →
        bid ≠ newBlk.id →
        bid ∉ activeBlockIds st.revBlocks →
        actualBlockOpenings trBirth bid ≤ budget := by
      intro bid lvl budget birth hMem hNeCur hNotAct
      have hInOld : ProtocolEvent.createBlock bid lvl budget birth ∈ st.trace := by
        rcases List.mem_append.mp hMem with hm1 | hm2
        · rcases List.mem_append.mp hm1 with hmOld | hmOpen
          · exact hmOld
          · exact absurd (allCreatedLt_openActiveBlocks st.revBlocks q 0 _ _ _ _ hmOpen) (by omega)
        · simp only [List.mem_singleton] at hm2
          cases hm2; exact absurd rfl hNeCur
      have hOpenZero := actualBlockOpenings_openActiveBlocks_notMem st.revBlocks q bid hNotAct
      have hNe : (st.nextId == bid) = false := beq_false_of_ne (Ne.symm hNeCur)
      rw [actualBlockOpenings_append, actualBlockOpenings_append, hOpenZero, Nat.add_zero]
      simp only [actualBlockOpenings, eventBlockOpenings, hNe, Bool.false_eq_true, ↓reduceIte,
        Nat.add_zero]
      exact hInv.retiredSafe bid lvl budget birth hInOld hNotAct
    have hActiveCreated : ∀ b, b ∈ st.revBlocks → ∀ lvl budget birth,
        ProtocolEvent.createBlock b.id lvl budget birth ∈ trBirth →
        budget = b.maskBudget := by
      intro b hb lvl budget birth hMem
      have hlt := traceLSMRep_ids_lt hInv.lsmRep b hb
      have hInOld : ProtocolEvent.createBlock b.id lvl budget birth ∈ st.trace := by
        rcases List.mem_append.mp hMem with hm1 | hm2
        · rcases List.mem_append.mp hm1 with hmOld | hmOpen
          · exact hmOld
          · exact absurd (allCreatedLt_openActiveBlocks st.revBlocks q 0 _ _ _ _ hmOpen) (by omega)
        · simp only [List.mem_singleton] at hm2
          injection hm2 with hIdEq; omega
      exact hInv.activeCreated b hb lvl budget birth hInOld
    have hCarry := traceCarryStep_preserves q hInv.lsmRep (by decide) newBlk
      (Nat.le_refl _) rfl rfl trBirth hTraceEq hCurOpen hCreatedLtBirth hUnusedBirth
      hCurCreated hBaseCreated hActiveCreated
    let res := traceCarryStep q st.revBlocks newBlk (st.nextId + 1) trBirth
    have hWeightZero : ∀ bid, actualBlockOpenings [.weightOpen inp.leafId qOn] bid = 0 := by
      intro bid; simp [actualBlockOpenings, eventBlockOpenings]
    refine
      { lsmRep := traceLSMRep_append_disjoint hCarry.1 (fun bid _ => hWeightZero bid)
        createdLt := allCreatedLt_append hCarry.2.1 (fun _ _ _ _ hm => by
          simp only [List.mem_singleton] at hm; cases hm)
        unusedAbove := fun bid hge => by
          rw [actualBlockOpenings_append, hCarry.2.2.1 bid hge, hWeightZero bid]
        retiredSafe := fun bid lvl budget birth hm hNotAct => by
          rcases List.mem_append.mp hm with hm1 | hm2
          · rw [actualBlockOpenings_append, hWeightZero bid, Nat.add_zero]
            exact hCarry.2.2.2.1 bid lvl budget birth hm1 hNotAct
          · simp only [List.mem_singleton] at hm2; cases hm2
        activeCreated := fun b hb lvl budget birth hm => by
          rcases List.mem_append.mp hm with hm1 | hm2
          · exact hCarry.2.2.2.2 b hb lvl budget birth hm1
          · simp only [List.mem_singleton] at hm2; cases hm2
        refusalZeroBytes := fun obs hm hAcc => by
          rcases List.mem_append.mp hm with hmOld | hmNew
          · exact hInv.refusalZeroBytes obs hmOld hAcc
          · simp only [List.mem_singleton] at hmNew; subst hmNew; cases hAcc
        leafWeightExact := fun leafId => by
          rw [actualLeafWeightOpenings_append]
          have hCarryW := traceCarryStep_preserves_leafWeight q st.revBlocks newBlk (st.nextId + 1)
            trBirth leafId
          change actualLeafWeightOpenings res.2.2 leafId +
            actualLeafWeightOpenings [.weightOpen inp.leafId qOn] leafId = _
          rw [hCarryW]
          simp only [trBirth, trAttn, actualLeafWeightOpenings_append,
            actualLeafWeightOpenings_openActiveBlocks, Nat.add_zero, actualLeafWeightOpenings,
            eventLeafWeightOpenings, List.filter_append, List.length_append, List.filter_cons,
            List.filter_nil, hInv.leafWeightExact leafId]
          by_cases hEq : (inp.leafId == leafId) = true
          · simp [hEq, Nat.succ_mul]
          · simp [hEq] }
  · -- Refused turn (`inp.admissible = false`): 0 proof bytes, LSM untouched, weightOpen charged!
    have hWeightZero : ∀ bid, actualBlockOpenings [.weightOpen inp.leafId qOn] bid = 0 := by
      intro bid; simp [actualBlockOpenings, eventBlockOpenings]
    refine
      { lsmRep := traceLSMRep_append_disjoint hInv.lsmRep (fun bid _ => hWeightZero bid)
        createdLt := allCreatedLt_append hInv.createdLt (fun _ _ _ _ hm => by
          simp only [List.mem_singleton] at hm; cases hm)
        unusedAbove := fun bid hge => by
          rw [actualBlockOpenings_append, hInv.unusedAbove bid hge, hWeightZero bid]
        retiredSafe := fun bid lvl budget birth hm hNotAct => by
          rcases List.mem_append.mp hm with hm1 | hm2
          · rw [actualBlockOpenings_append, hWeightZero bid, Nat.add_zero]
            exact hInv.retiredSafe bid lvl budget birth hm1 hNotAct
          · simp only [List.mem_singleton] at hm2; cases hm2
        activeCreated := fun b hb lvl budget birth hm => by
          rcases List.mem_append.mp hm with hm1 | hm2
          · exact hInv.activeCreated b hb lvl budget birth hm1
          · simp only [List.mem_singleton] at hm2; cases hm2
        refusalZeroBytes := fun obs hm hAcc => by
          rcases List.mem_append.mp hm with hmOld | hmNew
          · exact hInv.refusalZeroBytes obs hmOld hAcc
          · simp only [List.mem_singleton] at hmNew; subst hmNew; rfl
        leafWeightExact := fun leafId => by
          rw [actualLeafWeightOpenings_append, hInv.leafWeightExact leafId]
          simp only [actualLeafWeightOpenings, eventLeafWeightOpenings, Nat.add_zero,
            List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
          by_cases hEq : (inp.leafId == leafId) = true
          · simp [hEq, Nat.succ_mul]
          · simp [hEq] }

private theorem runPatchedLoop_preserves (q qOn : Nat) (A : AdaptiveAdversary) :
    ∀ N st, PatchedStateInv q qOn st →
      PatchedStateInv q qOn (runPatchedLoop q qOn A N st) := by
  intro N
  induction N with
  | zero => intro st hInv; exact hInv
  | succ k ih =>
    intro st hInv
    exact ih (patchedStep q qOn A st) (patchedStep_preserves q qOn A st hInv)

private theorem runPatchedLoop_history_length (q qOn : Nat) (A : AdaptiveAdversary) :
    ∀ N st, (runPatchedLoop q qOn A N st).history.length = st.history.length + N := by
  intro N
  induction N with
  | zero => intro st; simp [runPatchedLoop]
  | succ k ih =>
    intro st
    simp only [runPatchedLoop]
    rw [ih]
    have hStepLen : (patchedStep q qOn A st).history.length = st.history.length + 1 := by
      unfold patchedStep; dsimp only; split <;> simp
    rw [hStepLen]
    omega

private theorem traceLSMRep_active_safe {n rem k q bound : Nat} {trace : List ProtocolEvent}
    {bs : List TraceBlock} (h : TraceLSMRep n rem k q trace bound bs) :
    ∀ b, b ∈ bs → actualBlockOpenings trace b.id ≤ b.maskBudget := by
  induction h with
  | zero _ _ _ _ _ _ => intro b hb; cases hb
  | even _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | odd n rem k q trace bound top rest _ hrem _ _ hbudget hopen _ ih =>
    intro b hb
    cases hb with
    | head =>
      rw [hopen, hbudget]
      unfold patchedMaskBudget
      have hle : rem + 1 ≤ 2 ^ k + 2 := by omega
      exact Nat.mul_le_mul_right q hle
    | tail _ hmem => exact ih b hmem

private theorem patchedStateInv_allBlocksSafe {q qOn : Nat} {st : PatchedTraceState}
    (hInv : PatchedStateInv q qOn st) :
    ∀ bid lvl budget birth,
      ProtocolEvent.createBlock bid lvl budget birth ∈ st.trace →
      actualBlockOpenings st.trace bid ≤ budget := by
  intro bid lvl budget birth hMem
  by_cases hAct : bid ∈ activeBlockIds st.revBlocks
  · simp only [activeBlockIds, List.mem_map] at hAct
    rcases hAct with ⟨b, hb, hEq⟩
    subst hEq
    have hBudEq := hInv.activeCreated b hb lvl budget birth hMem
    rw [hBudEq]
    exact traceLSMRep_active_safe hInv.lsmRep b hb
  · exact hInv.retiredSafe bid lvl budget birth hMem hAct

/-- **Positive Theorem 1 (`patched_kvprove_unbounded_kv_block_budget`):**
    For **ARBITRARY** turn horizon `N : Nat` (`N → ∞` — ZERO static horizon cap on KV blocks!)
    and **ANY** adaptive adversary `A : AdaptiveHistory → AdaptiveTurnInput` (arbitrary mix of
    accepted and refused turns!), EVERY KV block ever created (active OR retired!) in the
    patched `(2^ℓ + 2) * q` execution trace satisfies `actualBlockOpenings trace bid ≤ budget`! -/
theorem patched_kvprove_unbounded_kv_block_budget (q : Nat) (A : AdaptiveAdversary) (N : Nat) :
    let trace := ((patchedKVProveProtocol q).runAdaptive A N).1
    ∀ bid lvl budget birth,
      ProtocolEvent.createBlock bid lvl budget birth ∈ trace →
      actualBlockOpenings trace bid ≤ budget := by
  have hInv := runPatchedLoop_preserves q flashProveOnlineBatchQueries A N
    PatchedTraceState.empty (patchedStateInv_empty q flashProveOnlineBatchQueries)
  exact patchedStateInv_allBlocksSafe hInv

/-- **Positive Theorem 2 (`patched_kvprove_satisfies_general_zk`):**
    For ANY `q : Nat` and ANY session horizon `maxTurns ≤ flashProveMaxLeafBatches` (`688,127`),
    the patched KV-Prove protocol satisfies the full `GeneralAdaptiveMultiTurnZK` specification
    against arbitrary adaptive adversaries! -/
theorem patched_kvprove_satisfies_general_zk (q maxTurns : Nat)
    (hLeaf : maxTurns ≤ flashProveMaxLeafBatches) :
    GeneralAdaptiveMultiTurnZK (patchedKVProveProtocol q) maxTurns := by
  intro A N hN
  have hInv := runPatchedLoop_preserves q flashProveOnlineBatchQueries A N
    PatchedTraceState.empty (patchedStateInv_empty q flashProveOnlineBatchQueries)
  have hHistLen : (runPatchedLoop q flashProveOnlineBatchQueries A N
      PatchedTraceState.empty).history.length = N := by
    simpa [PatchedTraceState.empty] using
      runPatchedLoop_history_length q flashProveOnlineBatchQueries A N PatchedTraceState.empty
  refine ⟨patchedStateInv_allBlocksSafe hInv, ?_, hInv.refusalZeroBytes, ?_, ?_⟩
  · -- Finite FlashProve leaf budget `≤ 688,127 * 64`
    intro leafId
    dsimp only [patchedKVProveProtocol]
    rw [hInv.leafWeightExact leafId]
    have hFiltLe :
        ((runPatchedLoop q flashProveOnlineBatchQueries A N
          PatchedTraceState.empty).history.filter
            (fun obs => obs.input.leafId == leafId)).length ≤ N := by
      calc _ ≤ (runPatchedLoop q flashProveOnlineBatchQueries A N
                PatchedTraceState.empty).history.length := List.length_filter_le _ _
        _ = N := hHistLen
    exact Nat.mul_le_mul_right flashProveOnlineBatchQueries (Nat.le_trans (Nat.le_trans hFiltLe hN) hLeaf)
  · -- Every turn on `leafId` (accepted AND refused!) is charged in `actualLeafWeightOpenings`
    intro leafId
    dsimp only [patchedKVProveProtocol]
    rw [hInv.leafWeightExact leafId]
    exact Nat.le_refl _
  · -- Exact-match (`cap = 0`) leaks 0 intermediate activation bits
    intro obs _ _ hCap
    simp [patchedKVProveProtocol, hCap]

/-! ### 4.2 General Multi-Turn Soundness Under Linked Anchor Rotation -/

private theorem anchorReachable_same_model {anchorModel : Nat → Weights}
    {trace : List ProtocolEvent}
    (hAllLinked : allAnchorSwitchesLinked trace)
    (hBind : LinkProofsBindWeights anchorModel trace)
    {a b : Nat} (hReach : AnchorReachable trace a b) :
    anchorModel b = anchorModel a := by
  induction hReach with
  | refl => rfl
  | @step mid next hasLink _ hMem ih =>
    have hTrue : hasLink = true := hAllLinked mid next hasLink hMem
    subst hTrue
    have hEq := hBind mid next hMem
    rw [← hEq, ih]

/-- **Positive Theorem 3 (`patched_kvprove_satisfies_general_soundness`):**
    Any accepted multi-turn session where:
    1. Every mid-session `anchorSwitch` carries a verified cross-anchor link proof
       (`allAnchorSwitchesLinked tr.trace`),
    2. Linked switches bind identical extracted weights (`LinkProofsBindWeights anchorModel tr.trace`),
    3. Every turn's verified anchor is reachable from `tr.initialAnchor` via `tr.trace`,
    4. Each turn's claimed next-token matches `runTurns s tables (anchorModel a_k) tr.turns`,
    5. `tr.declaredError ≤ tr.turns.length * εTurn + numAnchorLinks tr.trace * εLink`,
    satisfies `GeneralMultiTurnSoundness`: ALL turns bind to the SINGLE fixed model
    `M = anchorModel tr.initialAnchor` and match `IntegerTransformer.model` bit-for-bit on every
    flattened prefix `flattenTurns (tr.turns.take (k + 1))`! -/
theorem patched_kvprove_satisfies_general_soundness
    (s : Settings) (tables : Tables)
    (anchorModel : Nat → Weights)
    (εTurn εLink : Nat)
    (tr : AcceptedSessionTranscript)
    (hAllLinked : allAnchorSwitchesLinked tr.trace)
    (hBind : LinkProofsBindWeights anchorModel tr.trace)
    (hReach : ∀ a, a ∈ tr.turnAnchors → AnchorReachable tr.trace tr.initialAnchor a)
    (hNonEmpty : ∀ c, c ∈ tr.turns → 0 < c.size)
    (hVocab : ∀ c, c ∈ tr.turns → c.all (fun tok => tok < s.vocabulary) = true)
    (hClaimed : ∀ k, k < tr.turns.length →
      tr.claimedNextTokens[k]? =
        some ((runTurns s tables (anchorModel tr.initialAnchor) tr.turns).entry k).nextToken?)
    (hErr : tr.declaredError ≤ tr.turns.length * εTurn + numAnchorLinks tr.trace * εLink) :
    GeneralMultiTurnSoundness s tables anchorModel εTurn εLink tr := by
  refine ⟨hAllLinked, ?_, ?_, hErr⟩
  · intro a ha
    exact anchorReachable_same_model hAllLinked hBind (hReach a ha)
  · intro k hk
    rw [hClaimed k hk]
    have hEq := (runTurns_eq_model s tables (anchorModel tr.initialAnchor) tr.turns
      hNonEmpty hVocab k hk).1
    rw [hEq]

/-- **Combined Positive Theorem (`patched_kvprove_satisfies_general_spec`):**
    Packages BOTH `GeneralAdaptiveMultiTurnZK` (for any horizon `maxTurns ≤ 688,127`, with
    unbounded KV-block budget via `patched_kvprove_unbounded_kv_block_budget`) AND
    `GeneralMultiTurnSoundness` (single-model binding across verified cross-anchor switches +
    bit-for-bit full-prefix equivalence + explicit union-bound error) for the patched KV-Prove
    protocol! -/
theorem patched_kvprove_satisfies_general_spec
    (q maxTurns : Nat) (hLeaf : maxTurns ≤ flashProveMaxLeafBatches)
    (s : Settings) (tables : Tables)
    (anchorModel : Nat → Weights) (εTurn εLink : Nat)
    (tr : AcceptedSessionTranscript)
    (hAllLinked : allAnchorSwitchesLinked tr.trace)
    (hBind : LinkProofsBindWeights anchorModel tr.trace)
    (hReach : ∀ a, a ∈ tr.turnAnchors → AnchorReachable tr.trace tr.initialAnchor a)
    (hNonEmpty : ∀ c, c ∈ tr.turns → 0 < c.size)
    (hVocab : ∀ c, c ∈ tr.turns → c.all (fun tok => tok < s.vocabulary) = true)
    (hClaimed : ∀ k, k < tr.turns.length →
      tr.claimedNextTokens[k]? =
        some ((runTurns s tables (anchorModel tr.initialAnchor) tr.turns).entry k).nextToken?)
    (hErr : tr.declaredError ≤ tr.turns.length * εTurn + numAnchorLinks tr.trace * εLink) :
    GeneralAdaptiveMultiTurnZK (patchedKVProveProtocol q) maxTurns ∧
    GeneralMultiTurnSoundness s tables anchorModel εTurn εLink tr :=
  ⟨patched_kvprove_satisfies_general_zk q maxTurns hLeaf,
   patched_kvprove_satisfies_general_soundness s tables anchorModel εTurn εLink tr
     hAllLinked hBind hReach hNonEmpty hVocab hClaimed hErr⟩

/-! ## 5. ArkLib-Aligned State-Threaded Seam & `ZKDistinguisher` / `ZKSimulator` Interface

Structurally aligned with `Verified-zkEVM/ArkLib` (`ArkLib/Interactive/`) and FlashProve
(`VerifiableInference.statisticalDistance`) with zero external dependencies:
- `StateThreadedSeam` & `KnowledgeStateFunction` mirror ArkLib's
  `rbrKnowledgeSoundnessPrefixDraw_append_of_mid_prefix` state-threaded sequential composition.
- `ZKDistinguisher` & `ZKSimulator` mirror ArkLib's `Interactive.NARG.zkRealExp` and FlashProve's
  statistical-distance ZK experiment, layered cleanly on top of `GeneralAdaptiveMultiTurnZK`. -/

/-- State-threaded sequential composition seam (mirroring ArkLib's `mid stmt tr₁` in
    `ArkLib/Interactive/`), threading session state across multi-turn execution prefixes. -/
structure StateThreadedSeam (State Step : Type) where
  /-- Advance session state across a single turn step. -/
  mid : State → Step → State
  /-- Exact additive soundness error charged by one step (e.g., `εTurn` or `εTurn + εLink`). -/
  stepError : Step → Nat

/-- Multi-step execution along a `StateThreadedSeam`. -/
def StateThreadedSeam.run {State Step : Type} (seam : StateThreadedSeam State Step) :
    State → List Step → State
  | st, [] => st
  | st, s :: rest => seam.run (seam.mid st s) rest

/-- Total additive soundness error along a sequence of steps. -/
def StateThreadedSeam.totalError {State Step : Type} (seam : StateThreadedSeam State Step) :
    List Step → Nat
  | [] => 0
  | s :: rest => seam.stepError s + seam.totalError rest

theorem StateThreadedSeam.run_append {State Step : Type} (seam : StateThreadedSeam State Step)
    (st : State) (p1 p2 : List Step) :
    seam.run st (p1 ++ p2) = seam.run (seam.run st p1) p2 := by
  induction p1 generalizing st with
  | nil => rfl
  | cons s rest ih => simp [StateThreadedSeam.run, ih]

theorem StateThreadedSeam.totalError_append {State Step : Type}
    (seam : StateThreadedSeam State Step) (p1 p2 : List Step) :
    seam.totalError (p1 ++ p2) = seam.totalError p1 + seam.totalError p2 := by
  induction p1 with
  | nil => simp [StateThreadedSeam.totalError]
  | cons s rest ih => simp [StateThreadedSeam.totalError, ih, Nat.add_assoc]

/-- ArkLib-style `KnowledgeStateFunction` inductive invariant threaded through a
    `StateThreadedSeam`: if `ksf st` holds and every step preserves `ksf` across `seam.mid`,
    then `ksf` holds after the full `p1 ++ p2` composed session with exact additive error. -/
structure KnowledgeStateFunction (State Step : Type) (seam : StateThreadedSeam State Step) where
  /-- Knowledge / extraction predicate on session state. -/
  inv : State → Prop
  /-- Single-step preservation across the `mid` seam. -/
  preserves : ∀ st step, inv st → inv (seam.mid st step)

/-- **State-Threaded Sequential Composition (`stateThreaded_append_preserves_ksf`):**
    Mirrors `ArkLib.Interactive.rbrKnowledgeSoundnessPrefixDraw_append_of_mid_prefix`:
    composing two session prefixes `p1` and `p2` across the `mid` state seam preserves the
    `KnowledgeStateFunction` invariant and sums their soundness errors exactly. -/
theorem stateThreaded_append_preserves_ksf {State Step : Type}
    (seam : StateThreadedSeam State Step)
    (ksf : KnowledgeStateFunction State Step seam)
    (st0 : State) (p1 p2 : List Step) (h0 : ksf.inv st0) :
    ksf.inv (seam.run st0 (p1 ++ p2)) ∧
    seam.totalError (p1 ++ p2) = seam.totalError p1 + seam.totalError p2 := by
  have hRun : ∀ (st : State) (ps : List Step), ksf.inv st → ksf.inv (seam.run st ps) := by
    intro st ps
    induction ps generalizing st with
    | nil => intro h; exact h
    | cons s rest ih =>
      intro h
      exact ih (seam.mid st s) (ksf.preserves st s h)
  exact ⟨hRun st0 (p1 ++ p2) h0, seam.totalError_append p1 p2⟩

/-- Explicit Zero-Knowledge Simulator interface (mirroring ArkLib's `Interactive.NARG` simulator
    and FlashProve's public-only simulator): receives ONLY public turn inputs and 1-bit `accepted`
    outcomes, producing a simulated `AdaptiveHistory` with ZERO private weights/activations/KV. -/
structure ZKSimulator where
  simulate : AdaptiveAdversary → Nat → AdaptiveHistory

/-- Explicit Zero-Knowledge Distinguisher interface (mirroring ArkLib's `zkRealExp` / FlashProve's
    `statisticalDistance` test function): maps an observed `AdaptiveHistory` to an exact scaled
    acceptance score (`Nat`). -/
structure ZKDistinguisher where
  eval : AdaptiveHistory → Nat

/-- **Trace-Budgeted Simulator-Indistinguishable Adaptive Multi-Turn ZK
    (`TraceZKWithSimulator`):**
    Combines our un-cheatable execution-trace budget specification (`GeneralAdaptiveMultiTurnZK`)
    with explicit `ZKSimulator` / `ZKDistinguisher` indistinguishability within `N * εTurnZK`
    (exact scaled `Nat` distance units). -/
def TraceZKWithSimulator (P : AdaptiveProtocol) (sim : ZKSimulator)
    (maxTurns εTurnZK : Nat) : Prop :=
  GeneralAdaptiveMultiTurnZK P maxTurns ∧
  ∀ (A : AdaptiveAdversary) (D : ZKDistinguisher) (N : Nat), N ≤ maxTurns →
    let realHist := (P.runAdaptive A N).2
    let simHist := sim.simulate A N
    D.eval realHist ≤ D.eval simHist + N * εTurnZK ∧
    D.eval simHist ≤ D.eval realHist + N * εTurnZK

/-- Canonical public-only simulator for `patchedKVProveProtocol`: replays the adaptive adversary
    using ONLY public `inp.admissible` (`0` bytes on refusal, `1` byte on accept), accessing ZERO
    private weights, ZERO intermediate activations, and ZERO past `(K, V)` cache entries! -/
def patchedPublicSimLoop (A : AdaptiveAdversary) : Nat → AdaptiveHistory → AdaptiveHistory
  | 0, hist => hist
  | k + 1, hist =>
    let inp := A hist
    let obs : PublicTurnObservation :=
      { input := inp, accepted := inp.admissible, proofBytes := if inp.admissible then 1 else 0 }
    patchedPublicSimLoop A k (hist ++ [obs])

def patchedPublicSimulator : ZKSimulator where
  simulate := fun A N => patchedPublicSimLoop A N []

private theorem patchedLoop_history_eq_sim (q qOn : Nat) (A : AdaptiveAdversary) :
    ∀ N st, (runPatchedLoop q qOn A N st).history = patchedPublicSimLoop A N st.history := by
  intro N
  induction N with
  | zero => intro st; rfl
  | succ k ih =>
    intro st
    simp only [runPatchedLoop, patchedPublicSimLoop]
    rw [ih]
    unfold patchedStep
    dsimp only
    cases hAdm : (A st.history).admissible <;> simp

/-- **Simulator-Indistinguishable Adaptive Multi-Turn ZK (`patched_kvprove_simulator_zk`):**
    The patched KV-Prove protocol satisfies `TraceZKWithSimulator` against EVERY adaptive adversary
    `A` and EVERY `ZKDistinguisher` `D` for all `maxTurns ≤ 688,127` with exact simulator
    indistinguishability (`εTurnZK = 0` on the public observation view, backed by exact
    execution-trace hiding budgets `actualBlockOpenings ≤ (2^ℓ + 2) * q` and
    `actualLeafWeightOpenings ≤ 688,127 * 64`)! -/
theorem patched_kvprove_simulator_zk (q maxTurns : Nat)
    (hLeaf : maxTurns ≤ flashProveMaxLeafBatches) :
    TraceZKWithSimulator (patchedKVProveProtocol q) patchedPublicSimulator maxTurns 0 := by
  refine ⟨patched_kvprove_satisfies_general_zk q maxTurns hLeaf, ?_⟩
  intro A D N _
  have hEq : ((patchedKVProveProtocol q).runAdaptive A N).2 =
      patchedPublicSimulator.simulate A N := by
    simpa [patchedKVProveProtocol, patchedPublicSimulator, PatchedTraceState.empty] using
      patchedLoop_history_eq_sim q flashProveOnlineBatchQueries A N PatchedTraceState.empty
  simp [hEq]

end KVProve


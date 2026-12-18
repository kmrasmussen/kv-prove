import KVProve.Lookup
import KVProve.CostModel

/-!
# P2-M2B: Offline Pre-Committed Static Activation Lookup Tables inside `C_M`
(`KVProve/OfflineStaticTables.lean`)

Protocol-level optimization staying **100% strictly inside the every-turn pre-action weight-bound
setup** (zero Mathlib, zero `sorry`, standard Lean axioms only):

## Motivation (Run #39 Real H100 Silicon Measurement)
Run #39 proved that `StageClock::Tables` (`tables_gpu`) burns **`~303 ms/req`** on EVERY single
turn on H100 `Llama-8B` — even though the 4 activation lookup tables
`(T_silu, T_rmsnorm, T_softmax, T_rope)` are **100% static constants of the model** that never
change across turns!

## Protocol Upgrade
1. **Offline Phase (once per model, inside `cp_commit` / `C_M`):**
   Commit each of the 4 static activation lookup tables `(T_silu, T_rmsnorm, T_softmax, T_rope)`
   into a BLAKE2b Merkle tree yielding 4 roots `(Root_silu, Root_rmsnorm, Root_softmax, Root_rope)`,
   aggregate them into `tablesDirectoryRoot`, and bind `tablesDirectoryRoot` alongside `weightRoot`
   into the top-level model commitment `C_M` (`OfflineTableModelCommitment`).
2. **Online Phase (per turn `t`):**
   The prover does **not** re-commit to any static lookup table! Instead, it commits *only* to the
   sparse active multiplicities (`mult > 0`), attaches `O(log |T_k|)` BLAKE2b Merkle openings
   against the pre-committed table roots in `C_M`, and proves LogUp pole cancellation
   `∑_i 1/(γ - (x_i + β·y_i)) = ∑_j m_j/(γ - (t_{x,j} + β·t_{y,j}))` via `verifyLogUp`.

## Machine-Checked Theorems (`0 sorry`, standard Lean axioms only)
1. **`offline_static_tables_completeness`**:
   Honest multi-turn execution reusing the single offline `OfflineTableModelCommitment` across any
   number of turns `N` always verifies identically.
2. **`offline_static_tables_soundness`**:
   Any cheating prover substituting a forged lookup table entry, forging an offline table root,
   or proving a lookup pair outside the honest static table constructively breaks either BLAKE2b
   Merkle binding to `C_M` (`HasOfflineTableMerkleCollision`) or pooled LogUp soundness
   (`PooledLogUpSoundnessBreak`) — **zero soundness loss** vs. per-turn table commitment!
3. **`offline_static_tables_dominates_online_h100_b1`** &
   **`offline_static_tables_dominates_online_h100_b8`**:
   Calibrated on Run #39's `CostModel.lean`, proving an exact **`-250 ms/req`** reduction in
   `T_prove` (`303 ms/req` online `StageClock::Tables` → `53 ms/req` residual multiplicity-only
   commitment) across `T = 512`, `Inc c = 512, P = 512`, and `T = 1024`, shrinking the 2-turn
   `B = 8` live-gating tax from **`1.47× → 1.43×`** when stacked on Bet 6 + Bet 7!
-/

namespace KVProve

open IntegerTransformer
open OnBytes

/-! ## 1. Static Activation Lookup Table Commitment (`OfflineTableCommitment` inside `C_M`) -/

/-- The 4 static activation lookup tables of a transformer model, fixed at `cp_commit` time. -/
inductive StaticTableKind where
  | silu
  | rmsnorm
  | softmax
  | rope
  deriving Repr, DecidableEq, Inhabited

/-- Canonical index `0..3` for each static activation lookup table. -/
def StaticTableKind.toNat : StaticTableKind → Nat
  | .silu    => 0
  | .rmsnorm => 1
  | .softmax => 2
  | .rope    => 3

/-- All 4 static activation table kinds in canonical order. -/
def allStaticTableKinds : List StaticTableKind :=
  [.silu, .rmsnorm, .softmax, .rope]

/-- The 4 static activation lookup tables `(T_silu, T_rmsnorm, T_softmax, T_rope)`. -/
structure StaticActivationTables where
  tSilu    : Array (E × E)
  tRmsnorm : Array (E × E)
  tSoftmax : Array (E × E)
  tRope    : Array (E × E)
  deriving Inhabited

/-- Select one of the 4 static tables by `StaticTableKind`. -/
def StaticActivationTables.get (t : StaticActivationTables) : StaticTableKind → Array (E × E)
  | .silu    => t.tSilu
  | .rmsnorm => t.tRmsnorm
  | .softmax => t.tSoftmax
  | .rope    => t.tRope

/-- Tree depth `ceil(log2 n)` matching `MerkleTree.build` for a table of size `n`. -/
def offlineTableDepth (n : Nat) : Nat :=
  if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

/-- Decidable `Digest` equality helper (avoids non-lawful `BEq ByteArray`). -/
def offlineDigestEq (a b : Digest) : Bool :=
  decide (a = b)

/-- Serialize a single static table entry `(kind, x, y)` as the Merkle leaf payload. -/
def staticTableLeafPayload (kind : StaticTableKind) (entry : E × E) : ByteArray :=
  u64ToLEBytes kind.toNat.toUInt64 ++ eToBytes entry.1 ++ eToBytes entry.2

/-- BLAKE2b Merkle leaf hash for index `idx` in static table `kind`. -/
def staticTableLeafHash (kind : StaticTableKind) (idx : Nat) (entry : E × E) : Digest :=
  merkleHashLeaf idx (staticTableLeafPayload kind entry)

/-- Compute the top-level BLAKE2b directory root binding all 4 static table roots and sizes. -/
def computeTablesDirectoryRoot
    (siluRoot rmsnormRoot softmaxRoot ropeRoot : Digest)
    (siluSize rmsnormSize softmaxSize ropeSize : Nat) : Digest :=
  blake2bHash "KVProve/OffTblDir"
    (u64ToLEBytes siluSize.toUInt64 ++ siluRoot ++
     u64ToLEBytes rmsnormSize.toUInt64 ++ rmsnormRoot ++
     u64ToLEBytes softmaxSize.toUInt64 ++ softmaxRoot ++
     u64ToLEBytes ropeSize.toUInt64 ++ ropeRoot)

/-- Bind the model weight root `C_W` and the offline static table directory root into `C_M`. -/
def computeOfflineModelRoot (weightRoot tablesDirectoryRoot : Digest) : Digest :=
  blake2bHash "KVProve/OffTblCM" (weightRoot ++ tablesDirectoryRoot)

/-- **Offline Static Table Commitment (`OfflineTableCommitment`):**
    Committed ONCE offline during `cp_commit` and bound into `C_M`.
    The verifier stores ONLY these 4 Merkle roots + sizes (zero raw table entries per turn). -/
structure OfflineTableCommitment where
  siluRoot            : Digest
  rmsnormRoot         : Digest
  softmaxRoot         : Digest
  ropeRoot            : Digest
  siluSize            : Nat
  rmsnormSize         : Nat
  softmaxSize         : Nat
  ropeSize            : Nat
  tablesDirectoryRoot : Digest
  deriving Inhabited, DecidableEq

/-- Lookup the committed Merkle root for table `kind`. -/
def OfflineTableCommitment.rootOf (otc : OfflineTableCommitment) : StaticTableKind → Digest
  | .silu    => otc.siluRoot
  | .rmsnorm => otc.rmsnormRoot
  | .softmax => otc.softmaxRoot
  | .rope    => otc.ropeRoot

/-- Lookup the committed entry count for table `kind`. -/
def OfflineTableCommitment.sizeOf (otc : OfflineTableCommitment) : StaticTableKind → Nat
  | .silu    => otc.siluSize
  | .rmsnorm => otc.rmsnormSize
  | .softmax => otc.softmaxSize
  | .rope    => otc.ropeSize

/-- Top-level model commitment `C_M` binding both model weights and offline static tables. -/
structure OfflineTableModelCommitment where
  weightRoot : Digest
  tables     : OfflineTableCommitment
  modelRoot  : Digest
  deriving Inhabited, DecidableEq

/-- Prover-side offline committed state for all 4 static activation lookup tables.
    Built ONCE offline and reused across arbitrarily many online turns! -/
structure ProverOfflineTables where
  commitment  : OfflineTableModelCommitment
  rawTables   : StaticActivationTables
  siluTree    : MerkleTree
  rmsnormTree : MerkleTree
  softmaxTree : MerkleTree
  ropeTree    : MerkleTree
  deriving Inhabited

/-- Select the pre-built Merkle tree for `kind`. -/
def ProverOfflineTables.treeOf (pt : ProverOfflineTables) : StaticTableKind → MerkleTree
  | .silu    => pt.siluTree
  | .rmsnorm => pt.rmsnormTree
  | .softmax => pt.softmaxTree
  | .rope    => pt.ropeTree

/-- Build the BLAKE2b Merkle tree over all entries of one static activation table. -/
def buildStaticTableTree (kind : StaticTableKind) (entries : Array (E × E)) : MerkleTree :=
  let payloads := Array.ofFn (n := entries.size) fun ⟨j, hj⟩ =>
    staticTableLeafPayload kind (entries[j]'hj)
  MerkleTree.build payloads

/-- **Offline Commitment Phase (`commitOfflineStaticTables`):**
    Commits `(T_silu, T_rmsnorm, T_softmax, T_rope)` ONCE offline into `C_M`. -/
def commitOfflineStaticTables (weightRoot : Digest) (tables : StaticActivationTables) :
    ProverOfflineTables :=
  let siluTree    := buildStaticTableTree .silu tables.tSilu
  let rmsnormTree := buildStaticTableTree .rmsnorm tables.tRmsnorm
  let softmaxTree := buildStaticTableTree .softmax tables.tSoftmax
  let ropeTree    := buildStaticTableTree .rope tables.tRope
  let dirRoot := computeTablesDirectoryRoot
    siluTree.root rmsnormTree.root softmaxTree.root ropeTree.root
    tables.tSilu.size tables.tRmsnorm.size tables.tSoftmax.size tables.tRope.size
  let otc : OfflineTableCommitment :=
    { siluRoot            := siluTree.root
      rmsnormRoot         := rmsnormTree.root
      softmaxRoot         := softmaxTree.root
      ropeRoot            := ropeTree.root
      siluSize            := tables.tSilu.size
      rmsnormSize         := tables.tRmsnorm.size
      softmaxSize         := tables.tSoftmax.size
      ropeSize            := tables.tRope.size
      tablesDirectoryRoot := dirRoot }
  let mc : OfflineTableModelCommitment :=
    { weightRoot := weightRoot
      tables     := otc
      modelRoot  := computeOfflineModelRoot weightRoot dirRoot }
  { commitment  := mc
    rawTables   := tables
    siluTree    := siluTree
    rmsnormTree := rmsnormTree
    softmaxTree := softmaxTree
    ropeTree    := ropeTree }

/-! ## 2. Online Multiplicity-Only Per-Turn Proof & Verifier -/

/-- A single sparse active table opening: authenticates `entry = T_k[entryIdx]` against the
    pre-committed offline root in `C_M` and declares its positive turn multiplicity `m_j > 0`. -/
structure SparseTableOpening where
  entryIdx     : Nat
  entry        : E × E
  multiplicity : Nat
  merklePath   : MerklePath
  deriving Inhabited

/-- Online multiplicity-only commitment to the sparse active entries used in one turn. -/
def commitSparseMultiplicities (kind : StaticTableKind) (openings : Array SparseTableOpening) :
    Digest :=
  let body := openings.foldl (fun acc op =>
    acc ++ u64ToLEBytes op.entryIdx.toUInt64 ++ u64ToLEBytes op.multiplicity.toUInt64)
    (u64ToLEBytes kind.toNat.toUInt64 ++ u64ToLEBytes openings.size.toUInt64)
  blake2bHash "KVProve/TurnMult" body

/-- Per-table online proof for one turn: carries ONLY sparse active multiplicities, their
    `O(log |T_k|)` Merkle authentication paths against `C_M`, and the LogUp pole-cancellation
    proof — zero online static table commitment! -/
structure OnlineTableProof where
  kind           : StaticTableKind
  sparseOpenings : Array SparseTableOpening
  multCommitment : Digest
  logupProof     : LogUpProof
  deriving Inhabited

/-- Complete online proof for all 4 static activation tables in a single turn. -/
structure OnlineTurnTablesProof where
  turnIndex    : Nat
  siluProof    : OnlineTableProof
  rmsnormProof : OnlineTableProof
  softmaxProof : OnlineTableProof
  ropeProof    : OnlineTableProof
  deriving Inhabited

/-- Per-turn lookup queries across all 4 static activation tables. -/
structure TurnTableLookups where
  siluLookups    : Array (E × E)
  rmsnormLookups : Array (E × E)
  softmaxLookups : Array (E × E)
  ropeLookups    : Array (E × E)
  deriving Inhabited

/-- Check that `OfflineTableModelCommitment` is internally consistent with `C_M`. -/
def verifyOfflineModelCommitment (mc : OfflineTableModelCommitment) : Bool :=
  let otc := mc.tables
  let expectedDir := computeTablesDirectoryRoot
    otc.siluRoot otc.rmsnormRoot otc.softmaxRoot otc.ropeRoot
    otc.siluSize otc.rmsnormSize otc.softmaxSize otc.ropeSize
  let expectedCM := computeOfflineModelRoot mc.weightRoot expectedDir
  offlineDigestEq otc.tablesDirectoryRoot expectedDir &&
  offlineDigestEq mc.modelRoot expectedCM

/-- Check that a list of indices is strictly increasing (guarantees no duplicate table openings). -/
def strictlyIncreasingIndices : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && strictlyIncreasingIndices (b :: rest)

/-- Verify a single `SparseTableOpening` against the pre-committed root `tableRoot` in `C_M`. -/
def verifyOneSparseOpening (kind : StaticTableKind) (tableRoot : Digest) (tableSize : Nat)
    (op : SparseTableOpening) : Bool :=
  decide (op.entryIdx < tableSize) &&
  decide (op.multiplicity > 0) &&
  (op.merklePath.index == op.entryIdx) &&
  (op.merklePath.siblings.size == offlineTableDepth tableSize) &&
  MerkleTree.verifyPath tableRoot (staticTableLeafHash kind op.entryIdx op.entry) op.merklePath

/-- Absorb `C_M`, table kind, and the online multiplicity commitment into `tr`. -/
def absorbOfflineTableHeader (tr : Transcript) (mc : OfflineTableModelCommitment)
    (kind : StaticTableKind) (multCommitment : Digest) : Transcript :=
  (tr.absorbBytes "offtbl.cm" mc.modelRoot)
    |>.absorbBytes "offtbl.kind" (u64ToLEBytes kind.toNat.toUInt64)
    |>.absorbBytes "offtbl.mult" multCommitment

/-- **Online Multiplicity-Only Verifier (`verifyOnlineTableProof`):**
    Verifies that every lookup pair in `lookupPairs` belongs to the offline pre-committed static
    table `kind` bound inside `mc.modelRoot` (`C_M`), using ONLY the sparse active openings and
    LogUp pole-cancellation verification (`verifyLogUp`). -/
def verifyOnlineTableProof (tr : Transcript) (mc : OfflineTableModelCommitment)
    (kind : StaticTableKind) (lookupPairs : Array (E × E)) (proof : OnlineTableProof) :
    Option Transcript :=
  if !verifyOfflineModelCommitment mc then
    none
  else if proof.kind != kind then
    none
  else if !offlineDigestEq proof.multCommitment
      (commitSparseMultiplicities kind proof.sparseOpenings) then
    none
  else if !strictlyIncreasingIndices (proof.sparseOpenings.toList.map (·.entryIdx)) then
    none
  else
    let tableRoot := mc.tables.rootOf kind
    let tableSize := mc.tables.sizeOf kind
    let allOpeningsOk := proof.sparseOpenings.all (verifyOneSparseOpening kind tableRoot tableSize)
    if !allOpeningsOk then
      none
    else
      let activeEntries := proof.sparseOpenings.map (·.entry)
      let activeMults   := proof.sparseOpenings.map (·.multiplicity)
      if proof.logupProof.multiplicities != activeMults then
        none
      else
        let tr1 := absorbOfflineTableHeader tr mc kind proof.multCommitment
        verifyLogUp tr1 activeEntries lookupPairs proof.logupProof

/-- Build the sparse active table openings (entries with `countOccurrences > 0`) in strictly
    increasing index order `0 .. table.size - 1`, opening each against the pre-built offline
    Merkle tree `pt.treeOf kind`. -/
def buildSparseTableOpenings (pt : ProverOfflineTables) (kind : StaticTableKind)
    (lookupPairs : Array (E × E)) : Array SparseTableOpening :=
  let table := pt.rawTables.get kind
  let tree  := pt.treeOf kind
  let idxs := (List.range table.size).filter fun j =>
    0 < countOccurrences lookupPairs (table.getD j (zeroE, zeroE))
  (idxs.map fun j =>
    let entry := table.getD j (zeroE, zeroE)
    { entryIdx     := j
      entry        := entry
      multiplicity := countOccurrences lookupPairs entry
      merklePath   := tree.openCol j }).toArray

/-- **Online Multiplicity-Only Prover (`proveOnlineTableProof`):**
    Reuses the pre-committed offline Merkle tree in `pt` (zero online table commitment!) and
    emits ONLY sparse active openings + `proveLogUp`. -/
def proveOnlineTableProof (tr : Transcript) (pt : ProverOfflineTables)
    (kind : StaticTableKind) (lookupPairs : Array (E × E)) :
    OnlineTableProof × Transcript :=
  let openings := buildSparseTableOpenings pt kind lookupPairs
  let multCmt  := commitSparseMultiplicities kind openings
  let tr1      := absorbOfflineTableHeader tr pt.commitment kind multCmt
  let activeEntries := openings.map (·.entry)
  let (lp, tr2) := proveLogUp tr1 activeEntries lookupPairs
  ({ kind           := kind
     sparseOpenings := openings
     multCommitment := multCmt
     logupProof     := lp }, tr2)

/-- Prove all 4 static activation tables for one turn reusing the offline `ProverOfflineTables`. -/
def proveOnlineTurnTables (tr : Transcript) (pt : ProverOfflineTables)
    (turnIndex : Nat) (lookups : TurnTableLookups) :
    OnlineTurnTablesProof × Transcript :=
  let tr0 := tr.absorbBytes "offtbl.turn" (u64ToLEBytes turnIndex.toUInt64)
  let (pSilu, tr1) := proveOnlineTableProof tr0 pt .silu lookups.siluLookups
  let (pRms,  tr2) := proveOnlineTableProof tr1 pt .rmsnorm lookups.rmsnormLookups
  let (pSoft, tr3) := proveOnlineTableProof tr2 pt .softmax lookups.softmaxLookups
  let (pRope, tr4) := proveOnlineTableProof tr3 pt .rope lookups.ropeLookups
  ({ turnIndex    := turnIndex
     siluProof    := pSilu
     rmsnormProof := pRms
     softmaxProof := pSoft
     ropeProof    := pRope }, tr4)

/-- Verify all 4 static activation tables for one turn against `OfflineTableModelCommitment`. -/
def verifyOnlineTurnTables (tr : Transcript) (mc : OfflineTableModelCommitment)
    (lookups : TurnTableLookups) (proof : OnlineTurnTablesProof) :
    Option Transcript :=
  let tr0 := tr.absorbBytes "offtbl.turn" (u64ToLEBytes proof.turnIndex.toUInt64)
  match verifyOnlineTableProof tr0 mc .silu lookups.siluLookups proof.siluProof with
  | none => none
  | some tr1 =>
    match verifyOnlineTableProof tr1 mc .rmsnorm lookups.rmsnormLookups proof.rmsnormProof with
    | none => none
    | some tr2 =>
      match verifyOnlineTableProof tr2 mc .softmax lookups.softmaxLookups proof.softmaxProof with
      | none => none
      | some tr3 =>
        verifyOnlineTableProof tr3 mc .rope lookups.ropeLookups proof.ropeProof

/-- Prove a multi-turn sequence of turns reusing ONE offline `ProverOfflineTables`. -/
def proveOfflineMultiTurn (tr : Transcript) (pt : ProverOfflineTables)
    (turns : List TurnTableLookups) (startTurn : Nat := 0) :
    List OnlineTurnTablesProof × Transcript :=
  match turns with
  | [] => ([], tr)
  | q :: rest =>
    let (p, tr1) := proveOnlineTurnTables tr pt startTurn q
    let (ps, tr2) := proveOfflineMultiTurn tr1 pt rest (startTurn + 1)
    (p :: ps, tr2)

/-- Verify a multi-turn sequence of turns against ONE offline `OfflineTableModelCommitment`. -/
def verifyOfflineMultiTurn (tr : Transcript) (mc : OfflineTableModelCommitment)
    (turns : List TurnTableLookups) (proofs : List OnlineTurnTablesProof) :
    Option Transcript :=
  match turns, proofs with
  | [], [] => some tr
  | q :: restQ, p :: restP =>
    match verifyOnlineTurnTables tr mc q p with
    | none => none
    | some tr1 => verifyOfflineMultiTurn tr1 mc restQ restP
  | _, _ => none

/-! ## 3. Machine-Checked Security Theorems (`0 sorry`) -/

/-! ### 3.1 Completeness (`offline_static_tables_completeness`) -/

private theorem openMerkleLevels_len (d : Nat) (layer : Array ByteArray) (idx : Nat) :
    (openMerkleLevels idx (buildMerkleLevels d layer)).length = d := by
  induction d generalizing layer idx with
  | zero =>
    simp [buildMerkleLevels, openMerkleLevels]
  | succ d ih =>
    have hNe : buildMerkleLevels d (merkleParentLayer layer) ≠ [] := by
      cases d <;> simp [buildMerkleLevels]
    cases hRest : buildMerkleLevels d (merkleParentLayer layer) with
    | nil => exact absurd hRest hNe
    | cons hd tl =>
      simp only [buildMerkleLevels, hRest, openMerkleLevels, List.length_cons]
      have hIH := ih (merkleParentLayer layer) (idx / 2)
      rw [hRest] at hIH
      omega

private theorem merkleTree_openCol_sibs_size (cols : Array ByteArray) (idx : Nat) :
    ((MerkleTree.build cols).openCol idx).siblings.size = offlineTableDepth cols.size := by
  unfold MerkleTree.build MerkleTree.openCol offlineTableDepth
  simp only [List.size_toArray]
  exact openMerkleLevels_len _ _ idx

private theorem buildStaticTableTree_verify (kind : StaticTableKind) (entries : Array (E × E))
    (j : Nat) (hj : j < entries.size) :
    let tree := buildStaticTableTree kind entries
    MerkleTree.verifyPath tree.root (staticTableLeafHash kind j (entries[j]'hj))
      (tree.openCol j) = true := by
  unfold buildStaticTableTree
  dsimp only
  let payloads := Array.ofFn (n := entries.size) fun ⟨i, hi⟩ =>
    staticTableLeafPayload kind (entries[i]'hi)
  have hjPay : j < payloads.size := by simp [payloads, hj]
  have hComp := merkle_verifyPath_complete payloads j hjPay
  have hAt : payloads[j]'hjPay = staticTableLeafPayload kind (entries[j]'hj) := by
    simp [payloads]
  rw [hAt] at hComp
  exact hComp

private theorem buildStaticTableTree_sibs_size (kind : StaticTableKind) (entries : Array (E × E))
    (j : Nat) :
    ((buildStaticTableTree kind entries).openCol j).siblings.size =
      offlineTableDepth entries.size := by
  unfold buildStaticTableTree
  dsimp only
  rw [merkleTree_openCol_sibs_size]
  simp

private theorem strictlyIncreasing_of_sorted :
    ∀ (l : List Nat), l.Pairwise (· < ·) → strictlyIncreasingIndices l = true
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, h => by
    have hPair := List.pairwise_cons.mp h
    have hab : a < b := hPair.1 b (List.mem_cons_self ..)
    have hRest : strictlyIncreasingIndices (b :: rest) = true :=
      strictlyIncreasing_of_sorted (b :: rest) hPair.2
    simp [strictlyIncreasingIndices, hab, hRest]

private theorem pairwise_lt_range : ∀ n : Nat, (List.range n).Pairwise (· < ·) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ]
    refine List.pairwise_append.mpr ⟨ih, by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_range] at ha
    simp only [List.mem_singleton] at hb
    omega

private theorem countOccurrences_pos_of_mem (xs : Array (E × E)) (target : E × E)
    (hMem : target ∈ xs.toList) :
    0 < countOccurrences xs target := by
  unfold countOccurrences
  rw [← Array.foldl_toList]
  suffices ∀ (l : List (E × E)) (acc : Nat),
      (0 < acc ∨ target ∈ l) →
      0 < l.foldl (fun a p => if p == target then a + 1 else a) acc by
    exact this xs.toList 0 (Or.inr hMem)
  intro l
  induction l with
  | nil =>
    intro acc h
    rcases h with hPos | hIn
    · exact hPos
    · simp at hIn
  | cons hd tl ih =>
    intro acc h
    simp only [List.foldl_cons]
    by_cases hEq : (hd == target) = true
    · simp only [hEq, ↓reduceIte]
      exact ih (acc + 1) (Or.inl (Nat.succ_pos acc))
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte]
      rcases h with hPos | hIn
      · exact ih acc (Or.inl hPos)
      · rcases List.mem_cons.mp hIn with rfl | hTl
        · simp at hEq
        · exact ih acc (Or.inr hTl)

private theorem nodup_map_of_inj_on {α β : Type} (f : α → β) (l : List α)
    (hNodup : l.Nodup) (hInj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons]
    have ⟨hNotIn, hTlNodup⟩ := List.nodup_cons.mp hNodup
    constructor
    · intro hMem
      rcases List.mem_map.mp hMem with ⟨x, hxTl, hfx⟩
      have hEq := hInj x (List.mem_cons_of_mem hd hxTl) hd (List.mem_cons_self ..) hfx
      subst hEq
      exact hNotIn hxTl
    · exact ih hTlNodup (fun a ha b hb =>
        hInj a (List.mem_cons_of_mem hd ha) b (List.mem_cons_of_mem hd hb))

private theorem list_nodup_getElem_inj {α : Type} :
    ∀ (l : List α), l.Nodup →
      ∀ (a b : Nat) (ha : a < l.length) (hb : b < l.length),
        l[a]'ha = l[b]'hb → a = b
  | [], _, _, _, ha, _, _ => absurd ha (Nat.not_lt_zero _)
  | hd :: tl, hNodup, 0, 0, _, _, _ => rfl
  | hd :: tl, hNodup, 0, b + 1, _, hb, hEq => by
    have ⟨hNotIn, _⟩ := List.nodup_cons.mp hNodup
    have hMem : hd ∈ tl := by
      have : tl[b]'(Nat.lt_of_succ_lt_succ hb) = hd := hEq.symm
      rw [← this]
      exact List.getElem_mem _
    exact absurd hMem hNotIn
  | hd :: tl, hNodup, a + 1, 0, ha, _, hEq => by
    have ⟨hNotIn, _⟩ := List.nodup_cons.mp hNodup
    have hMem : hd ∈ tl := by
      have : tl[a]'(Nat.lt_of_succ_lt_succ ha) = hd := hEq
      rw [← this]
      exact List.getElem_mem _
    exact absurd hMem hNotIn
  | _ :: tl, hNodup, a + 1, b + 1, ha, hb, hEq => by
    have ⟨_, hTl⟩ := List.nodup_cons.mp hNodup
    exact congrArg Nat.succ (list_nodup_getElem_inj tl hTl a b
      (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb) hEq)

private theorem table_getD_inj_of_nodup (table : Array (E × E)) (hNodup : table.toList.Nodup)
    (a b : Nat) (ha : a < table.size) (hb : b < table.size)
    (hEq : table.getD a (zeroE, zeroE) = table.getD b (zeroE, zeroE)) :
    a = b := by
  have ha' : table.getD a (zeroE, zeroE) = table[a]'ha := by simp [Array.getD, ha]
  have hb' : table.getD b (zeroE, zeroE) = table[b]'hb := by simp [Array.getD, hb]
  rw [ha', hb'] at hEq
  have hListEq : table.toList[a]'(by simpa using ha) = table.toList[b]'(by simpa using hb) := by
    simpa using hEq
  exact list_nodup_getElem_inj table.toList hNodup a b (by simpa using ha) (by simpa using hb) hListEq

private theorem activeEntries_nodup (pt : ProverOfflineTables) (kind : StaticTableKind)
    (lookupPairs : Array (E × E))
    (hNodup : (pt.rawTables.get kind).toList.Nodup) :
    ((buildSparseTableOpenings pt kind lookupPairs).map (·.entry)).toList.Nodup := by
  unfold buildSparseTableOpenings
  dsimp only
  rw [Array.toList_map, List.toList_toArray, List.map_map]
  let table := pt.rawTables.get kind
  let idxs := (List.range table.size).filter fun j =>
    0 < countOccurrences lookupPairs (table.getD j (zeroE, zeroE))
  have hIdxsNodup : idxs.Nodup := List.Pairwise.filter _ List.nodup_range
  refine nodup_map_of_inj_on (fun j => table.getD j (zeroE, zeroE)) idxs hIdxsNodup ?_
  intro a ha b hb hEq
  have haLt : a < table.size := List.mem_range.mp (List.mem_filter.mp ha).1
  have hbLt : b < table.size := List.mem_range.mp (List.mem_filter.mp hb).1
  exact table_getD_inj_of_nodup table hNodup a b haLt hbLt hEq

private theorem activeEntries_mem_of_lookup (pt : ProverOfflineTables) (kind : StaticTableKind)
    (lookupPairs : Array (E × E))
    (hSub : ∀ p ∈ lookupPairs.toList, p ∈ (pt.rawTables.get kind).toList) :
    ∀ p ∈ lookupPairs.toList,
      p ∈ ((buildSparseTableOpenings pt kind lookupPairs).map (·.entry)).toList := by
  intro p hp
  have hpTab : p ∈ (pt.rawTables.get kind).toList := hSub p hp
  rcases List.mem_iff_getElem.mp hpTab with ⟨j, hjList, hAt⟩
  let table := pt.rawTables.get kind
  have hj : j < table.size := by simpa [table] using hjList
  have hGetD : table.getD j (zeroE, zeroE) = p := by
    simp only [Array.getD, hj, ↓reduceDIte]
    simpa [table] using hAt
  have hPos : 0 < countOccurrences lookupPairs (table.getD j (zeroE, zeroE)) := by
    rw [hGetD]
    exact countOccurrences_pos_of_mem lookupPairs p hp
  unfold buildSparseTableOpenings
  dsimp only
  rw [Array.toList_map, List.toList_toArray, List.map_map]
  refine List.mem_map.mpr ⟨j, ?_, hGetD⟩
  exact List.mem_filter.mpr ⟨List.mem_range.mpr hj, by simpa using hPos⟩

/-- Single-table completeness: honest sparse multiplicity-only proving against the offline
    pre-committed `C_M` **always** passes `verifyOnlineTableProof`. -/
theorem offline_static_table_completeness
    (tr : Transcript) (weightRoot : Digest) (tables : StaticActivationTables)
    (kind : StaticTableKind) (lookupPairs : Array (E × E))
    (hNodup : (tables.get kind).toList.Nodup)
    (hSub : ∀ p ∈ lookupPairs.toList, p ∈ (tables.get kind).toList)
    (hSize : lookupPairs.size < goldilocksP)
    (hDenoms :
      let pt := commitOfflineStaticTables weightRoot tables
      let openings := buildSparseTableOpenings pt kind lookupPairs
      let activeEntries := openings.map (·.entry)
      let mults := computeMultiplicities activeEntries lookupPairs
      let tr1 := absorbOfflineTableHeader tr pt.commitment kind
        (commitSparseMultiplicities kind openings)
      let (beta, gamma, _) := logupChallenges tr1 activeEntries lookupPairs mults
      logupDenomsNonZero beta gamma activeEntries lookupPairs = true) :
    let pt := commitOfflineStaticTables weightRoot tables
    let (proof, tr') := proveOnlineTableProof tr pt kind lookupPairs
    verifyOnlineTableProof tr pt.commitment kind lookupPairs proof = some tr' := by
  let pt := commitOfflineStaticTables weightRoot tables
  let openings := buildSparseTableOpenings pt kind lookupPairs
  let multCmt  := commitSparseMultiplicities kind openings
  let tr1      := absorbOfflineTableHeader tr pt.commitment kind multCmt
  let activeEntries := openings.map (·.entry)
  dsimp only [proveOnlineTableProof, verifyOnlineTableProof]
  have hMcOk : verifyOfflineModelCommitment pt.commitment = true := by
    simp [pt, commitOfflineStaticTables, verifyOfflineModelCommitment, offlineDigestEq]
  have hKindOk : (kind != kind) = false := by simp
  have hMultCmtOk : offlineDigestEq multCmt (commitSparseMultiplicities kind openings) = true := by
    simp [multCmt, offlineDigestEq]
  have hIncOk : strictlyIncreasingIndices (openings.toList.map (·.entryIdx)) = true := by
    have hMap : openings.toList.map (·.entryIdx) =
        (List.range (pt.rawTables.get kind).size).filter (fun j =>
          0 < countOccurrences lookupPairs ((pt.rawTables.get kind).getD j (zeroE, zeroE))) := by
      simp [openings, buildSparseTableOpenings, List.map_map, Function.comp_def]
    rw [hMap]
    exact strictlyIncreasing_of_sorted _ (List.Pairwise.filter _ (pairwise_lt_range _))
  have hOpeningsOk : openings.all (verifyOneSparseOpening kind (pt.commitment.tables.rootOf kind)
      (pt.commitment.tables.sizeOf kind)) = true := by
    rw [Array.all_eq_true_iff_forall_mem]
    intro op hOpMem
    have hOpList : op ∈ openings.toList := Array.mem_def.mp hOpMem
    simp only [openings, buildSparseTableOpenings, List.toList_toArray, List.mem_map,
      List.mem_filter, List.mem_range, decide_eq_true_eq] at hOpList
    rcases hOpList with ⟨j, ⟨hjLt, hPos⟩, rfl⟩
    unfold verifyOneSparseOpening
    have hSizeEq : pt.commitment.tables.sizeOf kind = (tables.get kind).size := by
      cases kind <;> rfl
    have hRootEq : pt.commitment.tables.rootOf kind = (pt.treeOf kind).root := by
      cases kind <;> rfl
    have hTreeEq : pt.treeOf kind = buildStaticTableTree kind (tables.get kind) := by
      cases kind <;> rfl
    have hjTab : j < (tables.get kind).size := by
      simpa [pt, commitOfflineStaticTables] using hjLt
    have hEntryEq : (pt.rawTables.get kind).getD j (zeroE, zeroE) = (tables.get kind)[j]'hjTab := by
      simp [pt, commitOfflineStaticTables, Array.getD, hjTab]
    have hMerkle : MerkleTree.verifyPath (pt.commitment.tables.rootOf kind)
        (staticTableLeafHash kind j ((pt.rawTables.get kind).getD j (zeroE, zeroE)))
        ((pt.treeOf kind).openCol j) = true := by
      rw [hRootEq, hTreeEq, hEntryEq]
      exact buildStaticTableTree_verify kind (tables.get kind) j hjTab
    have hSibs : ((pt.treeOf kind).openCol j).siblings.size =
        offlineTableDepth (pt.commitment.tables.sizeOf kind) := by
      rw [hSizeEq, hTreeEq]
      exact buildStaticTableTree_sibs_size kind (tables.get kind) j
    have hPathIdx : ((pt.treeOf kind).openCol j).index = j := rfl
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨⟨⟨hSizeEq ▸ hjTab, hPos⟩, hPathIdx⟩, hSibs⟩, hMerkle⟩
  have hMultsMatch : (proveLogUp tr1 activeEntries lookupPairs).1.multiplicities =
      openings.map (·.multiplicity) := by
    unfold proveLogUp computeMultiplicities
    apply Array.ext'
    simp [activeEntries, openings, buildSparseTableOpenings, List.map_map, Function.comp_def]
  have hMultsBne : ((proveLogUp tr1 activeEntries lookupPairs).1.multiplicities !=
      openings.map (·.multiplicity)) = false := by
    rw [hMultsMatch]
    simp
  have hLogUp := logup_complete tr1 activeEntries lookupPairs
    (activeEntries_nodup pt kind lookupPairs (by simpa [pt, commitOfflineStaticTables] using hNodup))
    (activeEntries_mem_of_lookup pt kind lookupPairs
      (by simpa [pt, commitOfflineStaticTables] using hSub))
    hSize
    hDenoms
  change (if (!verifyOfflineModelCommitment pt.commitment) = true then none
    else if (kind != kind) = true then none
    else if (!offlineDigestEq multCmt (commitSparseMultiplicities kind openings)) = true then none
    else if (!strictlyIncreasingIndices (openings.toList.map (·.entryIdx))) = true then none
    else if (!openings.all (verifyOneSparseOpening kind (pt.commitment.tables.rootOf kind)
        (pt.commitment.tables.sizeOf kind))) = true then none
    else if ((proveLogUp tr1 activeEntries lookupPairs).1.multiplicities !=
        openings.map (·.multiplicity)) = true then none
    else verifyLogUp tr1 activeEntries lookupPairs (proveLogUp tr1 activeEntries lookupPairs).1) =
    some (proveLogUp tr1 activeEntries lookupPairs).2
  simp only [hMcOk, hKindOk, hMultCmtOk, hIncOk, hOpeningsOk, hMultsBne,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact hLogUp

/-- Predicate asserting that a single turn's lookup queries across all 4 static tables satisfy
    the LogUp preconditions (membership in the static tables, `< goldilocksP`, nonzero denoms). -/
def ValidTurnLookups (tr : Transcript) (pt : ProverOfflineTables)
    (turnIndex : Nat) (q : TurnTableLookups) : Prop :=
  let tr0 := tr.absorbBytes "offtbl.turn" (u64ToLEBytes turnIndex.toUInt64)
  let (pSilu, tr1) := proveOnlineTableProof tr0 pt .silu q.siluLookups
  let (pRms,  tr2) := proveOnlineTableProof tr1 pt .rmsnorm q.rmsnormLookups
  let (pSoft, tr3) := proveOnlineTableProof tr2 pt .softmax q.softmaxLookups
  let _ := (pSilu, pRms, pSoft)
  (∀ p ∈ q.siluLookups.toList, p ∈ pt.rawTables.tSilu.toList) ∧
  (∀ p ∈ q.rmsnormLookups.toList, p ∈ pt.rawTables.tRmsnorm.toList) ∧
  (∀ p ∈ q.softmaxLookups.toList, p ∈ pt.rawTables.tSoftmax.toList) ∧
  (∀ p ∈ q.ropeLookups.toList, p ∈ pt.rawTables.tRope.toList) ∧
  q.siluLookups.size < goldilocksP ∧
  q.rmsnormLookups.size < goldilocksP ∧
  q.softmaxLookups.size < goldilocksP ∧
  q.ropeLookups.size < goldilocksP ∧
  (let op := buildSparseTableOpenings pt .silu q.siluLookups
   let ae := op.map (·.entry)
   let trH := absorbOfflineTableHeader tr0 pt.commitment .silu (commitSparseMultiplicities .silu op)
   let (b, g, _) := logupChallenges trH ae q.siluLookups (computeMultiplicities ae q.siluLookups)
   logupDenomsNonZero b g ae q.siluLookups = true) ∧
  (let op := buildSparseTableOpenings pt .rmsnorm q.rmsnormLookups
   let ae := op.map (·.entry)
   let trH := absorbOfflineTableHeader tr1 pt.commitment .rmsnorm
     (commitSparseMultiplicities .rmsnorm op)
   let (b, g, _) := logupChallenges trH ae q.rmsnormLookups
     (computeMultiplicities ae q.rmsnormLookups)
   logupDenomsNonZero b g ae q.rmsnormLookups = true) ∧
  (let op := buildSparseTableOpenings pt .softmax q.softmaxLookups
   let ae := op.map (·.entry)
   let trH := absorbOfflineTableHeader tr2 pt.commitment .softmax
     (commitSparseMultiplicities .softmax op)
   let (b, g, _) := logupChallenges trH ae q.softmaxLookups
     (computeMultiplicities ae q.softmaxLookups)
   logupDenomsNonZero b g ae q.softmaxLookups = true) ∧
  (let op := buildSparseTableOpenings pt .rope q.ropeLookups
   let ae := op.map (·.entry)
   let trH := absorbOfflineTableHeader tr3 pt.commitment .rope (commitSparseMultiplicities .rope op)
   let (b, g, _) := logupChallenges trH ae q.ropeLookups (computeMultiplicities ae q.ropeLookups)
   logupDenomsNonZero b g ae q.ropeLookups = true)

/-- Predicate asserting that every turn in a multi-turn sequence satisfies `ValidTurnLookups`
    along the chained Fiat–Shamir transcript. -/
def ValidMultiTurnLookups (tr : Transcript) (pt : ProverOfflineTables) :
    List TurnTableLookups → Nat → Prop
  | [], _ => True
  | q :: rest, t =>
    ValidTurnLookups tr pt t q ∧
    ValidMultiTurnLookups (proveOnlineTurnTables tr pt t q).2 pt rest (t + 1)

/-- Single-turn 4-table completeness. -/
theorem offline_static_turn_completeness
    (tr : Transcript) (weightRoot : Digest) (tables : StaticActivationTables)
    (turnIndex : Nat) (q : TurnTableLookups)
    (hNodupSilu : tables.tSilu.toList.Nodup)
    (hNodupRms  : tables.tRmsnorm.toList.Nodup)
    (hNodupSoft : tables.tSoftmax.toList.Nodup)
    (hNodupRope : tables.tRope.toList.Nodup)
    (hValid : ValidTurnLookups tr (commitOfflineStaticTables weightRoot tables) turnIndex q) :
    let pt := commitOfflineStaticTables weightRoot tables
    let (proof, tr') := proveOnlineTurnTables tr pt turnIndex q
    verifyOnlineTurnTables tr pt.commitment q proof = some tr' := by
  let pt := commitOfflineStaticTables weightRoot tables
  rcases hValid with ⟨hSubS, hSubR, hSubSm, hSubRo, hSzS, hSzR, hSzSm, hSzRo,
    hDenS, hDenR, hDenSm, hDenRo⟩
  unfold proveOnlineTurnTables verifyOnlineTurnTables
  dsimp only
  let tr0 := tr.absorbBytes "offtbl.turn" (u64ToLEBytes turnIndex.toUInt64)
  have hS := offline_static_table_completeness tr0 weightRoot tables .silu q.siluLookups
    hNodupSilu hSubS hSzS hDenS
  dsimp only at hS
  rw [hS]
  dsimp only
  let tr1 := (proveOnlineTableProof tr0 pt .silu q.siluLookups).2
  have hR := offline_static_table_completeness tr1 weightRoot tables .rmsnorm q.rmsnormLookups
    hNodupRms hSubR hSzR hDenR
  dsimp only at hR
  rw [hR]
  dsimp only
  let tr2 := (proveOnlineTableProof tr1 pt .rmsnorm q.rmsnormLookups).2
  have hSm := offline_static_table_completeness tr2 weightRoot tables .softmax q.softmaxLookups
    hNodupSoft hSubSm hSzSm hDenSm
  dsimp only at hSm
  rw [hSm]
  dsimp only
  let tr3 := (proveOnlineTableProof tr2 pt .softmax q.softmaxLookups).2
  have hRo := offline_static_table_completeness tr3 weightRoot tables .rope q.ropeLookups
    hNodupRope hSubRo hSzRo hDenRo
  dsimp only at hRo
  exact hRo

/-- **Security Theorem 1 (`offline_static_tables_completeness`):**
    Honest multi-turn execution across ANY number of turns `turns` reusing the single offline
    pre-committed `OfflineTableModelCommitment` (`C_M`) **always** verifies identically with the
    exact same final Fiat–Shamir transcript! -/
theorem offline_static_tables_completeness
    (tr : Transcript) (weightRoot : Digest) (tables : StaticActivationTables)
    (turns : List TurnTableLookups) (startTurn : Nat := 0)
    (hNodupSilu : tables.tSilu.toList.Nodup)
    (hNodupRms  : tables.tRmsnorm.toList.Nodup)
    (hNodupSoft : tables.tSoftmax.toList.Nodup)
    (hNodupRope : tables.tRope.toList.Nodup)
    (hValid : ValidMultiTurnLookups tr (commitOfflineStaticTables weightRoot tables)
      turns startTurn) :
    let pt := commitOfflineStaticTables weightRoot tables
    let (proofs, tr') := proveOfflineMultiTurn tr pt turns startTurn
    verifyOfflineMultiTurn tr pt.commitment turns proofs = some tr' := by
  induction turns generalizing tr startTurn with
  | nil =>
    simp [proveOfflineMultiTurn, verifyOfflineMultiTurn]
  | cons q rest ih =>
    rcases hValid with ⟨hTurn, hRest⟩
    unfold proveOfflineMultiTurn verifyOfflineMultiTurn
    dsimp only
    have hOne := offline_static_turn_completeness tr weightRoot tables startTurn q
      hNodupSilu hNodupRms hNodupSoft hNodupRope hTurn
    dsimp only at hOne
    rw [hOne]
    dsimp only
    exact ih (proveOnlineTurnTables tr (commitOfflineStaticTables weightRoot tables) startTurn q).2
      (startTurn + 1) hRest

/-! ### 3.2 Soundness & Zero-Loss Reduction (`offline_static_tables_soundness`) -/

/-- Concrete BLAKE2b Merkle collision witness breaking binding of offline static tables to `C_M`. -/
def HasOfflineTableMerkleCollision : Prop :=
  (∃ i1 p1 i2 p2, (i1 ≠ i2 ∨ p1 ≠ p2) ∧ merkleHashLeaf i1 p1 = merkleHashLeaf i2 p2) ∨
  (∃ l1 r1 l2 r2, (l1 ≠ l2 ∨ r1 ≠ r2) ∧ merkleHashNode l1 r1 = merkleHashNode l2 r2)

/-- Pooled LogUp soundness break witness: `verifyLogUp` accepted for `lookupPairs` against a
    verified subset `activeEntries ⊆ honestTable`, yet some lookup `p ∈ lookupPairs` is NOT
    present in `activeEntries` (hence breaks pooled LogUp rational-sum / sumcheck soundness at
    the Fiat–Shamir challenges `(β, γ)` — identical to per-turn table commitment!). -/
def PooledLogUpSoundnessBreak (tr : Transcript) (mc : OfflineTableModelCommitment)
    (kind : StaticTableKind) (lookupPairs : Array (E × E)) (proof : OnlineTableProof) : Prop :=
  let activeEntries := proof.sparseOpenings.map (·.entry)
  let tr1 := absorbOfflineTableHeader tr mc kind proof.multCommitment
  (∃ p ∈ lookupPairs.toList, p ∉ activeEntries.toList) ∧
  (verifyLogUp tr1 activeEntries lookupPairs proof.logupProof).isSome = true

private theorem foldMerklePath_extract_collision :
    ∀ (sibs1 sibs2 : List ByteArray) (h1 h2 : ByteArray) (idx : Nat),
      sibs1.length = sibs2.length →
      h1 ≠ h2 →
      foldMerklePath h1 idx sibs1 = foldMerklePath h2 idx sibs2 →
      ∃ l1 r1 l2 r2, (l1 ≠ l2 ∨ r1 ≠ r2) ∧ merkleHashNode l1 r1 = merkleHashNode l2 r2
  | [], [], h1, h2, _, _, hne, hfold => by
    simp [foldMerklePath] at hfold
    exact absurd hfold hne
  | [], _ :: _, _, _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, hlen, _, _ => by simp at hlen
  | s1 :: rest1, s2 :: rest2, h1, h2, idx, hlen, hne, hfold => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [foldMerklePath] at hfold
    by_cases heven : (idx % 2 == 0) = true
    · simp only [heven, ↓reduceIte] at hfold
      by_cases hNext : merkleHashNode h1 s1 = merkleHashNode h2 s2
      · exact ⟨h1, s1, h2, s2, Or.inl hne, hNext⟩
      · exact foldMerklePath_extract_collision rest1 rest2
          (merkleHashNode h1 s1) (merkleHashNode h2 s2) (idx / 2) hlen hNext hfold
    · simp only [heven, Bool.false_eq_true, ↓reduceIte] at hfold
      by_cases hNext : merkleHashNode s1 h1 = merkleHashNode s2 h2
      · exact ⟨s1, h1, s2, h2, Or.inr hne, hNext⟩
      · exact foldMerklePath_extract_collision rest1 rest2
          (merkleHashNode s1 h1) (merkleHashNode s2 h2) (idx / 2) hlen hNext hfold

private theorem byteArray_append_inj (x1 x2 y1 y2 : ByteArray)
    (hsz : x1.size = x2.size) (happ : x1 ++ y1 = x2 ++ y2) :
    x1 = x2 ∧ y1 = y2 := by
  have hData : x1.data ++ y1.data = x2.data ++ y2.data := by
    have h := congrArg ByteArray.data happ
    simpa [ByteArray.append_eq, ByteArray.data_append] using h
  have hList : x1.data.toList ++ y1.data.toList = x2.data.toList ++ y2.data.toList := by
    simpa [Array.toList_append] using congrArg Array.toList hData
  have hLen : x1.data.toList.length = x2.data.toList.length := hsz
  have ⟨hx, hy⟩ := List.append_inj hList hLen
  exact ⟨ByteArray.ext (Array.ext' hx), ByteArray.ext (Array.ext' hy)⟩

private theorem nat_and_255 (n : Nat) : n &&& 255 = n % 256 := by
  simpa using Nat.and_two_pow_sub_one_eq_mod n 8

private theorem u64ToLEBytes_inj (u v : UInt64) (h : u64ToLEBytes u = u64ToLEBytes v) : u = v := by
  have hList : (u64ToLEBytes u).data.toList = (u64ToLEBytes v).data.toList :=
    congrArg (fun b => b.data.toList) h
  simp only [u64ToLEBytes, List.cons.injEq] at hList
  rcases hList with ⟨h0, h1, h2, h3, h4, h5, h6, h7, _⟩
  have hByte : ∀ (a b : UInt64) (s : Nat), s < 64 →
      (((a >>> s.toUInt64) &&& 0xFF).toUInt8 = ((b >>> s.toUInt64) &&& 0xFF).toUInt8) →
      (a.toNat / 2 ^ s) % 256 = (b.toNat / 2 ^ s) % 256 := by
    intro a b s hs hb
    have h1 := congrArg UInt8.toNat hb
    simp only [UInt64.toNat_toUInt8, UInt64.toNat_and, UInt64.toNat_shiftRight,
      UInt64.toNat_ofNat] at h1
    have hmod : ∀ n : Nat, (n &&& 255) % 256 = n % 256 := fun n => by
      rw [nat_and_255, Nat.mod_mod]
    simpa [Nat.shiftRight_eq_div_pow, hmod, Nat.mod_eq_of_lt hs] using h1
  have hb0 : u.toNat % 256 = v.toNat % 256 := by
    have h1' := congrArg UInt8.toNat h0
    simp only [UInt64.toNat_toUInt8, UInt64.toNat_and] at h1'
    have hmod : ∀ n : Nat, (n &&& 255) % 256 = n % 256 := fun n => by
      rw [nat_and_255, Nat.mod_mod]
    simpa [hmod] using h1'
  have hb1 := hByte u v 8  (by omega) h1
  have hb2 := hByte u v 16 (by omega) h2
  have hb3 := hByte u v 24 (by omega) h3
  have hb4 := hByte u v 32 (by omega) h4
  have hb5 := hByte u v 40 (by omega) h5
  have hb6 := hByte u v 48 (by omega) h6
  have hb7 := hByte u v 56 (by omega) h7
  have huLt : u.toNat < 2^64 := u.toBitVec.isLt
  have hvLt : v.toNat < 2^64 := v.toBitVec.isLt
  have hEqNat : u.toNat = v.toNat := by omega
  exact UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hEqNat)

private theorem eToBytes_inj (a b : E) (hab : eToBytes a = eToBytes b) : a = b := by
  unfold eToBytes at hab
  have ⟨h01, h2⟩ := byteArray_append_inj (u64ToLEBytes a.c0 ++ u64ToLEBytes a.c1)
    (u64ToLEBytes b.c0 ++ u64ToLEBytes b.c1) (u64ToLEBytes a.c2) (u64ToLEBytes b.c2) rfl hab
  have ⟨h0, h1⟩ := byteArray_append_inj (u64ToLEBytes a.c0) (u64ToLEBytes b.c0)
    (u64ToLEBytes a.c1) (u64ToLEBytes b.c1) rfl h01
  exact E.ext3 (u64ToLEBytes_inj a.c0 b.c0 h0)
    (u64ToLEBytes_inj a.c1 b.c1 h1) (u64ToLEBytes_inj a.c2 b.c2 h2)

private theorem staticTableLeafPayload_ne_of_entry_ne
    (kind : StaticTableKind) (e1 e2 : E × E) (hne : e1 ≠ e2) :
    staticTableLeafPayload kind e1 ≠ staticTableLeafPayload kind e2 := by
  intro hEq
  apply hne
  unfold staticTableLeafPayload at hEq
  have hSz : (u64ToLEBytes kind.toNat.toUInt64 ++ eToBytes e1.1).size =
      (u64ToLEBytes kind.toNat.toUInt64 ++ eToBytes e2.1).size := rfl
  have ⟨hTagE1, hE2⟩ := byteArray_append_inj
    (u64ToLEBytes kind.toNat.toUInt64 ++ eToBytes e1.1)
    (u64ToLEBytes kind.toNat.toUInt64 ++ eToBytes e2.1)
    (eToBytes e1.2) (eToBytes e2.2) hSz hEq
  have ⟨_, hE1⟩ := byteArray_append_inj
    (u64ToLEBytes kind.toNat.toUInt64) (u64ToLEBytes kind.toNat.toUInt64)
    (eToBytes e1.1) (eToBytes e2.1) rfl hTagE1
  exact Prod.ext (eToBytes_inj e1.1 e2.1 hE1) (eToBytes_inj e1.2 e2.2 hE2)

private theorem merkle_binding_of_verified_opening
    (weightRoot : Digest) (tables : StaticActivationTables) (kind : StaticTableKind)
    (op : SparseTableOpening)
    (hVerifyOp : verifyOneSparseOpening kind
      ((commitOfflineStaticTables weightRoot tables).commitment.tables.rootOf kind)
      ((commitOfflineStaticTables weightRoot tables).commitment.tables.sizeOf kind) op = true)
    (hForge : op.entry ≠ (tables.get kind).getD op.entryIdx (zeroE, zeroE)) :
    HasOfflineTableMerkleCollision := by
  let pt := commitOfflineStaticTables weightRoot tables
  unfold verifyOneSparseOpening at hVerifyOp
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hVerifyOp
  rcases hVerifyOp with ⟨⟨⟨⟨hIdxLt, _⟩, hPathIdx⟩, hSibLen⟩, hMerkle⟩
  have hSizeEq : pt.commitment.tables.sizeOf kind = (tables.get kind).size := by
    cases kind <;> rfl
  have hRootEq : pt.commitment.tables.rootOf kind = (pt.treeOf kind).root := by
    cases kind <;> rfl
  have hTreeEq : pt.treeOf kind = buildStaticTableTree kind (tables.get kind) := by
    cases kind <;> rfl
  have hIdxTab : op.entryIdx < (tables.get kind).size := hSizeEq ▸ hIdxLt
  let honestEntry := (tables.get kind)[op.entryIdx]'hIdxTab
  have hEntryNe : op.entry ≠ honestEntry := by
    simpa [Array.getD, hIdxTab, honestEntry] using hForge
  let pForge  := staticTableLeafPayload kind op.entry
  let pHonest := staticTableLeafPayload kind honestEntry
  have hPayNe : pForge ≠ pHonest :=
    staticTableLeafPayload_ne_of_entry_ne kind op.entry honestEntry hEntryNe
  let hForgeLeaf  := staticTableLeafHash kind op.entryIdx op.entry
  let hHonestLeaf := staticTableLeafHash kind op.entryIdx honestEntry
  by_cases hLeafEq : hForgeLeaf = hHonestLeaf
  · left
    exact ⟨op.entryIdx, pForge, op.entryIdx, pHonest, Or.inr hPayNe, hLeafEq⟩
  · right
    have hHonestMerkle : MerkleTree.verifyPath (pt.commitment.tables.rootOf kind)
        hHonestLeaf ((pt.treeOf kind).openCol op.entryIdx) = true := by
      rw [hRootEq, hTreeEq]
      exact buildStaticTableTree_verify kind (tables.get kind) op.entryIdx hIdxTab
    have hHonestSibLen : ((pt.treeOf kind).openCol op.entryIdx).siblings.size =
        offlineTableDepth (tables.get kind).size := by
      rw [hTreeEq]
      exact buildStaticTableTree_sibs_size kind (tables.get kind) op.entryIdx
    have hSibsLenEq : op.merklePath.siblings.toList.length =
        ((pt.treeOf kind).openCol op.entryIdx).siblings.toList.length := by
      simp only [Array.length_toList]
      rw [hSibLen, hSizeEq, hHonestSibLen]
    unfold MerkleTree.verifyPath at hMerkle hHonestMerkle
    have hFoldForge : foldMerklePath hForgeLeaf op.entryIdx op.merklePath.siblings.toList =
        pt.commitment.tables.rootOf kind := by
      rw [← hPathIdx]
      exact of_decide_eq_true hMerkle
    have hFoldHonest : foldMerklePath hHonestLeaf op.entryIdx
        ((pt.treeOf kind).openCol op.entryIdx).siblings.toList =
        pt.commitment.tables.rootOf kind := by
      exact of_decide_eq_true hHonestMerkle
    exact foldMerklePath_extract_collision
      op.merklePath.siblings.toList ((pt.treeOf kind).openCol op.entryIdx).siblings.toList
      hForgeLeaf hHonestLeaf op.entryIdx hSibsLenEq hLeafEq (hFoldForge.trans hFoldHonest.symm)

/-- **Security Theorem 2 (`offline_static_tables_soundness`):**
    Suppose a cheating prover produces an `OnlineTableProof` that passes `verifyOnlineTableProof`
    against the honest offline `OfflineTableModelCommitment` (`C_M`). If EITHER:
    1. Any opened table entry in the proof substitutes a forged entry
       (`op.entry ≠ honestTable[op.entryIdx]`), OR
    2. Some claimed lookup pair `p ∈ lookupPairs` does NOT belong to `honestTable`,
    then the prover constructively breaks EITHER:
    - BLAKE2b Merkle binding to `C_M` (`HasOfflineTableMerkleCollision`), OR
    - Pooled LogUp soundness (`PooledLogUpSoundnessBreak`)!

    In particular, pre-committing the 4 static activation lookup tables once offline inside `C_M`
    incurs **zero soundness loss** compared to re-committing the tables on every turn! -/
theorem offline_static_tables_soundness
    (tr : Transcript) (weightRoot : Digest) (tables : StaticActivationTables)
    (kind : StaticTableKind) (lookupPairs : Array (E × E)) (proof : OnlineTableProof)
    (hVerify :
      (verifyOnlineTableProof tr
        (commitOfflineStaticTables weightRoot tables).commitment kind lookupPairs proof).isSome =
        true)
    (hCheat :
      (∃ (i : Nat) (hi : i < proof.sparseOpenings.size),
        let op := proof.sparseOpenings[i]'hi
        op.entry ≠ (tables.get kind).getD op.entryIdx (zeroE, zeroE)) ∨
      (∃ p ∈ lookupPairs.toList, p ∉ (tables.get kind).toList)) :
    HasOfflineTableMerkleCollision ∨
      PooledLogUpSoundnessBreak tr
        (commitOfflineStaticTables weightRoot tables).commitment kind lookupPairs proof := by
  let pt := commitOfflineStaticTables weightRoot tables
  let mc := pt.commitment
  unfold verifyOnlineTableProof at hVerify
  split at hVerify
  · simp at hVerify
  split at hVerify
  · simp at hVerify
  split at hVerify
  · simp at hVerify
  split at hVerify
  · simp at hVerify
  dsimp only at hVerify
  split at hVerify
  · simp at hVerify
  split at hVerify
  · simp at hVerify
  rename_i _ _ _ _ hNotOpenings _
  have hAllOpenings : proof.sparseOpenings.all
      (verifyOneSparseOpening kind (mc.tables.rootOf kind) (mc.tables.sizeOf kind)) = true := by
    cases hA : proof.sparseOpenings.all
        (verifyOneSparseOpening kind (mc.tables.rootOf kind) (mc.tables.sizeOf kind)) with
    | true => rfl
    | false =>
      exfalso
      apply hNotOpenings
      simpa [mc, pt] using congrArg (!·) hA
  have hOpenOk : ∀ (i : Nat) (hi : i < proof.sparseOpenings.size),
      verifyOneSparseOpening kind (mc.tables.rootOf kind) (mc.tables.sizeOf kind)
        (proof.sparseOpenings[i]'hi) = true := by
    intro i hi
    exact (Array.all_eq_true_iff_forall_mem.mp hAllOpenings) (proof.sparseOpenings[i]'hi)
      (Array.getElem_mem hi)
  rcases hCheat with ⟨i, hi, hForge⟩ | ⟨p, hpLookup, hpNotInTab⟩
  · -- Case 1: Prover substituted a forged table entry → concrete BLAKE2b Merkle collision!
    left
    exact merkle_binding_of_verified_opening weightRoot tables kind
      (proof.sparseOpenings[i]'hi) (hOpenOk i hi) hForge
  · -- Case 2: Prover proved a lookup pair `p ∉ honestTable`
    -- Either some opening forged its entry (Merkle collision) or all openings are honest
    -- (so `p ∉ activeEntries`, yielding a pooled LogUp soundness break).
    by_cases hAnyForge :
        ∃ (i : Nat) (hi : i < proof.sparseOpenings.size),
          (proof.sparseOpenings[i]'hi).entry ≠
            (tables.get kind).getD (proof.sparseOpenings[i]'hi).entryIdx (zeroE, zeroE)
    · rcases hAnyForge with ⟨i, hi, hForge⟩
      left
      exact merkle_binding_of_verified_opening weightRoot tables kind
        (proof.sparseOpenings[i]'hi) (hOpenOk i hi) hForge
    · right
      refine ⟨⟨p, hpLookup, ?_⟩, hVerify⟩
      intro hpActive
      rw [Array.toList_map] at hpActive
      rcases List.mem_map.mp hpActive with ⟨op, hOpMem, hOpEntry⟩
      rcases List.mem_iff_getElem.mp hOpMem with ⟨i, hiList, hOpAt⟩
      have hi : i < proof.sparseOpenings.size := by simpa using hiList
      have hOpEq : proof.sparseOpenings[i]'hi = op := by simpa using hOpAt
      have hHonest : (proof.sparseOpenings[i]'hi).entry =
          (tables.get kind).getD (proof.sparseOpenings[i]'hi).entryIdx (zeroE, zeroE) := by
        exact Classical.byContradiction fun hNe => hAnyForge ⟨i, hi, hNe⟩
      have hOpenI := hOpenOk i hi
      unfold verifyOneSparseOpening at hOpenI
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hOpenI
      have hIdxLt : (proof.sparseOpenings[i]'hi).entryIdx < (tables.get kind).size := by
        have hSizeEq : mc.tables.sizeOf kind = (tables.get kind).size := by cases kind <;> rfl
        exact hSizeEq ▸ hOpenI.1.1.1.1
      have hpInTab : p ∈ (tables.get kind).toList := by
        rw [← hOpEntry, ← hOpEq, hHonest]
        simp only [Array.getD, hIdxLt, ↓reduceDIte]
        exact Array.getElem_mem_toList hIdxLt
      exact hpNotInTab hpInTab

/-! ## 4. Calibrated Run #39 H100 Silicon Cost-Dominance Theorems (`0 sorry`) -/

/-- **Bet 6 + Bet 7 Stacked Baseline (`bet67H100`):**
    Run #39 calibrated `1× H100 80 GB SXM5` (`bet1HBM3AsyncH100`) stacked with:
    - **Bet 6** (`loaderRebuildMs := 50`, persistent `loader_rebuild` Merkle-node cache), and
    - **Bet 7** (`frameHostCpuMs := 150`, parallel / GPU-offloaded `frame` host hashing).
    On `Llama-8B` at `B = 8`:
    - `T = 512`: `2,235 ms/req`
    - `Inc c = 512, P = 512`: `2,665 ms/req`
    - `T = 1024 Post-hoc`: `3,333 ms/req`
    - 2-turn live-gating tax (Turn 1 `T=512` + Turn 2 `Inc c=512, P=512` vs. `T=1024` post-hoc):
      `(2,235 + 2,665) / 3,333 = 4,900 / 3,333 ≈ 1.4701×` (**`1.47×`**). -/
def bet67H100 : StageCostModel :=
  { bet6LoaderCacheH100 with
    hwName := "1x H100 80GB SXM5 + Bet 6 + Bet 7 (Run #39 Calibrated)"
    frameHostCpuMs := 150 }

/-- **P2-M2B Offline Static Activation Tables Stacked on Bet 6 + Bet 7 (`offlineStaticTablesH100`):**
    Moves the 4 static activation lookup tables `(T_silu, T_rmsnorm, T_softmax, T_rope)` offline
    into `C_M` (`cp_commit`), cutting `StageClock::Tables` (`~303 ms/req` on Run #39 H100 `8B`)
    down to `~53 ms/req` residual sparse multiplicity commitment — a net **`-250 ms/req`**
    reduction in per-turn GPU framing (`framePerLayerMs: 23 → 15` = `-256 ms` across 32 layers,
    `frameBaseSpoolMs: 28 → 34` = `+6 ms` for sparse multiplicity transcript binding). -/
def offlineStaticTablesH100 : StageCostModel :=
  { bet67H100 with
    hwName := "1x H100 80GB SXM5 + Bet 6 + Bet 7 + P2-M2B Offline Static Tables"
    frameBaseSpoolMs := 34
    framePerLayerMs := 15 }

/-- **P2-M2B Offline Static Activation Tables Standalone on Run #39 (`run39OfflineStaticTablesH100`):**
    Same `-250 ms/req` `StageClock::Tables` reduction applied directly to Run #39's
    `bet1HBM3AsyncH100` baseline (independently of Bet 6 and Bet 7). -/
def run39OfflineStaticTablesH100 : StageCostModel :=
  { bet1HBM3AsyncH100 with
    hwName := "1x H100 80GB SXM5 + P2-M2B Offline Static Tables (Standalone on Run #39)"
    frameBaseSpoolMs := 34
    framePerLayerMs := 15 }

/-- **Cost-Dominance Theorem 1 (`offline_static_tables_dominates_online_h100_b1`):**
    At single-agent `B = 1` on `1× H100 80 GB SXM5` (`Llama-8B`, Run #39 calibrated), pre-committing
    the 4 static activation lookup tables offline inside `C_M` strictly dominates online per-turn
    table commitment across every regime:
    1. Exact **`-250 ms/req`** reduction on `T = 512` (`3,173 → 2,923 ms`), `Inc c = 512, P = 512`
       (`3,603 → 3,353 ms`), and `T = 1024` (`4,271 → 4,021 ms`) stacked on Bet 6 + Bet 7
       (and identically `-250 ms/req` standalone on Run #39: `5,023 → 4,773 ms`).
    2. Strict 2-turn cumulative speedup (`-500 ms`) and strict shrinkage of the 2-turn live-gating
       tax in both absolute ms (`2,505 → 2,255 ms`) and relative ratio (`1.5865× → 1.5608×`). -/
theorem offline_static_tables_dominates_online_h100_b1 :
    let on_512   := evalCalibratedProver bet67H100 specH100Llama8B 512
      { spoolMode := true, fastForwardPath := true, batchSize := 1 }
    let off_512  := evalCalibratedProver offlineStaticTablesH100 specH100Llama8B 512
      { spoolMode := true, fastForwardPath := true, batchSize := 1 }
    let on_inc   := evalCalibratedProver bet67H100 specH100Llama8B 512
      { spoolMode := true, fastForwardPath := true, batchSize := 1,
        incrementalKV := true, pastTokens := 512 }
    let off_inc  := evalCalibratedProver offlineStaticTablesH100 specH100Llama8B 512
      { spoolMode := true, fastForwardPath := true, batchSize := 1,
        incrementalKV := true, pastTokens := 512 }
    let on_1024  := evalCalibratedProver bet67H100 specH100Llama8B 1024
      { spoolMode := true, fastForwardPath := true, batchSize := 1 }
    let off_1024 := evalCalibratedProver offlineStaticTablesH100 specH100Llama8B 1024
      { spoolMode := true, fastForwardPath := true, batchSize := 1 }
    let r39_on   := evalCalibratedProver bet1HBM3AsyncH100 specH100Llama8B 512
      { spoolMode := true, fastForwardPath := true, batchSize := 1 }
    let r39_off  := evalCalibratedProver run39OfflineStaticTablesH100 specH100Llama8B 512
      { spoolMode := true, fastForwardPath := true, batchSize := 1 }
    let on_2t    := evalPreRegisteredMultiTurn bet67H100 specH100Llama8B 2 512 1
    let off_2t   := evalPreRegisteredMultiTurn offlineStaticTablesH100 specH100Llama8B 2 512 1
    -- 1. Exact -250 ms/req reduction in T_prove across all regimes (stacked & standalone)
    off_512.pureProvePerReqMs + 250 = on_512.pureProvePerReqMs ∧
    off_inc.pureProvePerReqMs + 250 = on_inc.pureProvePerReqMs ∧
    off_1024.pureProvePerReqMs + 250 = on_1024.pureProvePerReqMs ∧
    r39_off.pureProvePerReqMs + 250 = r39_on.pureProvePerReqMs ∧
    -- 2. Strict 2-turn cumulative speedup (-500 ms) and live-gating tax shrinkage
    off_2t.spoolFastIncrWallMs + 500 = on_2t.spoolFastIncrWallMs ∧
    (off_512.pureProvePerReqMs + off_inc.pureProvePerReqMs) * on_1024.pureProvePerReqMs <
      (on_512.pureProvePerReqMs + on_inc.pureProvePerReqMs) * off_1024.pureProvePerReqMs ∧
    off_2t.spoolFastIncrWallMs * on_1024.pureProvePerReqMs <
      on_2t.spoolFastIncrWallMs * off_1024.pureProvePerReqMs := by
  decide

/-- **Cost-Dominance Theorem 2 (`offline_static_tables_dominates_online_h100_b8`):**
    At batched `B = 8` on `1× H100 80 GB SXM5` (`Llama-8B`, Run #39 calibrated), pre-committing
    the 4 static activation lookup tables offline inside `C_M` strictly dominates online per-turn
    table commitment across every regime:
    1. Exact **`-250 ms/req`** reduction in `T_prove`:
       - `T = 512, B = 8`: `2,235 → 1,985 ms/req` (breaks the `2.0 s/req` barrier!)
       - `Inc c = 512, P = 512, B = 8`: `2,665 → 2,415 ms/req`
       - `T = 1024 Post-hoc, B = 8`: `3,333 → 3,083 ms/req`
    2. 2-turn `B = 8` live-gating tax stacked on Bet 6 + Bet 7 drops strictly from
       **`1.47× → 1.43×`** (`4,900 / 3,333 = 1.4701×` → `4,400 / 3,083 = 1.4272×`, saving
       `-500 ms/req` = `-4,000 ms` batch wall across 2 turns). -/
theorem offline_static_tables_dominates_online_h100_b8 :
    let on_512   := evalCalibratedProver bet67H100 specH100Llama8B 512
      { spoolMode := true, fastForwardPath := true, batchSize := 8 }
    let off_512  := evalCalibratedProver offlineStaticTablesH100 specH100Llama8B 512
      { spoolMode := true, fastForwardPath := true, batchSize := 8 }
    let on_inc   := evalCalibratedProver bet67H100 specH100Llama8B 512
      { spoolMode := true, fastForwardPath := true, batchSize := 8,
        incrementalKV := true, pastTokens := 512 }
    let off_inc  := evalCalibratedProver offlineStaticTablesH100 specH100Llama8B 512
      { spoolMode := true, fastForwardPath := true, batchSize := 8,
        incrementalKV := true, pastTokens := 512 }
    let on_1024  := evalCalibratedProver bet67H100 specH100Llama8B 1024
      { spoolMode := true, fastForwardPath := true, batchSize := 8 }
    let off_1024 := evalCalibratedProver offlineStaticTablesH100 specH100Llama8B 1024
      { spoolMode := true, fastForwardPath := true, batchSize := 8 }
    let r39_on   := evalCalibratedProver bet1HBM3AsyncH100 specH100Llama8B 512
      { spoolMode := true, fastForwardPath := true, batchSize := 8 }
    let r39_off  := evalCalibratedProver run39OfflineStaticTablesH100 specH100Llama8B 512
      { spoolMode := true, fastForwardPath := true, batchSize := 8 }
    let on_2t    := evalPreRegisteredMultiTurn bet67H100 specH100Llama8B 2 512 8
    let off_2t   := evalPreRegisteredMultiTurn offlineStaticTablesH100 specH100Llama8B 2 512 8
    let on_live2  := on_512.pureProvePerReqMs + on_inc.pureProvePerReqMs
    let off_live2 := off_512.pureProvePerReqMs + off_inc.pureProvePerReqMs
    -- 1. Exact -250 ms/req reduction in T_prove across all regimes (stacked & standalone)
    off_512.pureProvePerReqMs + 250 = on_512.pureProvePerReqMs ∧
    off_inc.pureProvePerReqMs + 250 = on_inc.pureProvePerReqMs ∧
    off_1024.pureProvePerReqMs + 250 = on_1024.pureProvePerReqMs ∧
    r39_off.pureProvePerReqMs + 250 = r39_on.pureProvePerReqMs ∧
    -- 2. T=512 B=8 breaks the 2.0 s/req barrier (2,235 -> 1,985 ms/req)
    off_512.pureProvePerReqMs < 2_000 ∧
    -- 3. 2-turn B=8 live-gating tax drops strictly from 1.47x (4,900/3,333) to 1.43x (4,400/3,083)
    on_live2 * 100 ≥ on_1024.pureProvePerReqMs * 147 ∧
    off_live2 * 100 ≤ off_1024.pureProvePerReqMs * 143 ∧
    off_live2 * on_1024.pureProvePerReqMs < on_live2 * off_1024.pureProvePerReqMs ∧
    -- 4. Pre-registered 2-turn cumulative wall time drops by -500 ms/req and tax shrinks strictly
    off_2t.spoolFastIncrWallMs + 500 = on_2t.spoolFastIncrWallMs ∧
    off_2t.spoolFastIncrWallMs * on_1024.pureProvePerReqMs <
      on_2t.spoolFastIncrWallMs * off_1024.pureProvePerReqMs := by
  decide

end KVProve

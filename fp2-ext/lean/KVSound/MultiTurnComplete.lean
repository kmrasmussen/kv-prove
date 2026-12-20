-- SPDX-License-Identifier: Apache-2.0
/-
KVSound/MultiTurnComplete.lean:
Conditional multi-stack and multi-turn completeness, on FlashProve 2's compiled ROM library.

What this file proves (no `sorry`, no `admit`, no custom axioms):
1. `committed_release_check`: for a `part : Committed Name Secret` and a committer that satisfies
   `CommittedHonestComplete` (which *assumes* the stack's IOP strategy is accepted,
   `attemptsAccepted`, plus byte-format facts), FlashProve 2's `part.release` produces files that
   `part.check` accepts at every `SearchesFind h`.
2. `MultiStackProtocol.complete_whereFound` / `complete_under_endRule` / `complete_rom`:
   FlashProve 2's 2-stack compiled completeness (`CompileCompleteWhereFound`) generalised to `n`
   committed stacks. Under `HonestComplete` (per-stack acceptance as above, and *assumed* batch
   acceptance `batchAccepted`, i.e. `AcceptedWhereFound` with `P.holds … = true`), the prover's files
   are accepted at every `SearchesFind h`, and fail with probability ≤ 1/2^250 over the random
   oracle (via `endRule_rare`).
3. `KVSession.multiTurn_complete_whereFound` / `_under_endRule` / `_rom`: the composition of (2)
   over a T-turn `KVSession`, with `C_W` and each `C_kv[t]` released once.

What it assumes, and what it does not show:
- Per-turn circuit completeness is assumed, not proved: `HonestProver.turnComplete` contains
  `batchAccepted`. It is assumed at the compiled level. FlashProve 2's KL layer derives the
  corresponding compiled-level fact from IOP acceptance (`laidOutFoundBatch`, `KL/WorkIop.lean`);
  this file does not reduce to that IOP level.
- Per-stack IOP acceptance (`CommittedHonestComplete.attemptsAccepted`) is likewise assumed.
- Everything is stated over `S : KVSession T`, so an instance must also supply #50's `KVSession`
  hypotheses, including `allSessionLabelsNodup`, which is false for the current prover.
- The honest prover's `outputs` are arbitrary: nothing requires them to satisfy `spec`. Acceptance
  comes from `turnComplete`. `honest_turnStepClaim_iff_fullRun` is proved but not used by the
  headline theorems. The `turnTap = N.run` conjunct of `multiTurn_complete_whereFound` is a
  functional identity (from `honestKVBlocks_evalTurn_eq_fullRun`), independent of the protocol.
- No instance of `KVSession`, `HonestProver`, `CommittedHonestComplete` or
  `MultiStackProtocol.HonestComplete` is constructed, and `proveHonest` (a Lean definition) is
  not shown to match KV-Prove's prover.
-/
import KVSound.MultiTurnKV
import FaceProof.ProverGeneral
import FaceProof.CompileCompleteWhereFound
import FaceProof.WorkEnd

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace KVSound
open VerifiableInference FlashProve.Compiler HashCore.Game
open HashCore hiding Bytes
open KL.Eval.Transformer
open MeasureTheory

attribute [-simp] evaluate_hash

/-! ## 1. ROM failure bound from `SearchesFind` via `endRule_rare` -/

/-- Any deterministic boolean oracle algorithm that outputs `true` whenever `SearchesFind h` holds
fails under `uniformRandomOracle` with probability at most `1 / 2^250` (via FlashProve 2's
`endRule_rare` and `searchesFind_on`). -/
theorem prob_false_le_of_searchesFind (alg : DeterministicOracleAlgorithm Bool)
    (hComplete : ∀ h : Hash, SearchesFind h → alg.evaluate h = true) :
    Prob alg.asExperimentStep {b | b = false} ≤ 1 / 2 ^ 250 := by
  obtain ⟨E, hMeas, hBound, hEq⟩ := endRule_rare
  refine le_trans ?_ hBound
  rw [Prob]
  have hle : ∀ h : Hash, eventProbability (alg.asExperimentStep.run h) {b | b = false} ≤
      E.indicator (fun _ => (1 : ℝ≥0∞)) h := by
    intro h
    rw [FlashProve.Compiler.Proof.run_step]
    by_cases hE : h ∈ E
    · rw [Set.indicator_of_mem hE]
      calc eventProbability (PMF.pure (alg.evaluate h)) {b | b = false}
          ≤ eventProbability (PMF.pure (alg.evaluate h)) Set.univ := PMF.toOuterMeasure_mono _ (Set.subset_univ _)
        _ = 1 := by simp [eventProbability]; cases alg.evaluate h <;> simp
    · rw [Set.indicator_of_notMem hE]
      have hFind : SearchesFind h := by
        have hs := searchesFind_on h
        rwa [hEq h hE] at hs
      have hTrue : alg.evaluate h = true := hComplete h hFind
      simp [eventProbability, hTrue]
  calc ∫⁻ h, eventProbability (alg.asExperimentStep.run h) {b | b = false} ∂uniformRandomOracle
      ≤ ∫⁻ h, E.indicator (fun _ => (1 : ℝ≥0∞)) h ∂uniformRandomOracle := lintegral_mono hle
    _ = uniformRandomOracle E := lintegral_indicator_one hMeas

/-! ## 2. Generic Single-Stack Completeness (`committed_release_check`) -/

section SingleStack
variable {Name Secret : Type} [DecidableEq Name]

/-- What an honest committer `prover : part.Prover` owes so that FlashProve 2's `part.release`
produces a valid weights file and valid copy names files for every copy `1 ≤ copy ≤ part.copies`.
Every condition is on the underlying IOP strategy and formatting; none is a hash assumption.
`attemptsAccepted` is the stack's IOP acceptance, assumed here, not proved. -/
structure CommittedHonestComplete (part : Committed Name Secret) (pieces : List Bytes)
    (prover : part.Prover) : Prop where
  copiesLt : part.copies < 2 ^ 32
  sealNameNe : part.sealName ≠ part.anchor.1
  sealSaltLen : ∀ string, Coins pieces.length string → ∀ anchorRoot point : Bytes,
    anchorRoot.length = 32 → point.length = 32 →
    (part.answer string prover.secret prover.randomness point).1.length = 32
  sealAnsLen : ∀ string, Coins pieces.length string → ∀ anchorRoot point : Bytes,
    anchorRoot.length = 32 → point.length = 32 →
    (part.answer string prover.secret prover.randomness point).2.length = part.answerLength
  optionsValid : ∀ string, Coins pieces.length string → ∀ anchorRoot point : Bytes,
    anchorRoot.length = 32 → point.length = 32 →
    ∀ second, ((prover.attempts string anchorRoot point second).1).all (·.toNat ≤ 1)
  opensSealFirst : ∀ string, Coins pieces.length string → ∀ anchorRoot point : Bytes,
    anchorRoot.length = 32 → point.length = 32 →
    ∀ second, ∃ next, (prover.attempts string anchorRoot point second).2 =
      .answer [part.sealName] [0] false next
  attemptsAccepted : ∀ string, Coins pieces.length string → ∀ anchorRoot point : Bytes,
    anchorRoot.length = 32 → point.length = 32 →
    (prover.attempts string anchorRoot point).AcceptedWhereFound (part.rounds string)
      [(part.anchor.1, part.anchor.2, part.leaf string prover.secret prover.randomness),
       (part.sealName, part.sealShape, part.sealLeaf string prover.secret prover.randomness anchorRoot point)]
      (fun _ res outcome =>
        res.1 = outcome ∧
        res.1.length = part.indexLength ∧
        ∀ copy, 1 ≤ copy → copy ≤ part.copies →
          (res.2 copy).length = part.valuesLength ∧
          part.linked res.1 copy (res.2 copy) = true)

/-- Single-stack completeness (`Committed.release` ⇒ `Committed.check`), assuming
`CommittedHonestComplete`. At every hash function `h` where PoW searches succeed
(`SearchesFind h`), running `part.release` on the committer produces:
1. the exact commitment `part.commit pieces prover.secret prover.randomness`, and
2. `weightsFile` and `namesFile copy` accepted by `part.check` for every copy `1 ≤ copy ≤ part.copies`,
returning the exact `Link` (`statement`, `roots`, `data`) expected by downstream batch checks. -/
theorem committed_release_check (part : Committed Name Secret) (pieces : List Bytes)
    (prover : part.Prover) (hc : CommittedHonestComplete part pieces prover)
    (h : Hash) (hFind : SearchesFind h)
    {copy : ℕ} (hCopyLo : 1 ≤ copy) (hCopyHi : copy ≤ part.copies) :
    let string := (drawString pieces).evaluate h
    let rel := (part.release string prover).evaluate h
    rel.commitment = (part.commit pieces prover.secret prover.randomness).evaluate h ∧
    Check.at h (part.check string rel.commitment rel.weightsFile (rel.namesFile copy) none) =
      some { statement := (rel.statement copy).evaluate h
             roots := [(part.copy.1, part.copy.2, ((part.copy.2.build (prover.copy string copy)).evaluate h).root)]
             data := rel.data copy } := by
  intro string rel
  refine ⟨Committed.release_commitment h part pieces prover, ?_⟩
  have hCoins : Coins pieces.length string := coins_drawString h pieces
  set anchor := (part.anchor.2.build (part.leaf string prover.secret prover.randomness)).evaluate h
  set copies := ((List.range part.copies).mapM fun i => part.copy.2.build (prover.copy string (i + 1))).evaluate h
  set copyHashes := (copies.mapM fun tree => hash (tagged 21 tree.root)).evaluate h
  set lvls := (levels copyHashes).evaluate h
  set point := (part.point anchor.root).evaluate h
  set sealed := (part.sealShape.build (part.sealLeaf string prover.secret prover.randomness anchor.root point)).evaluate h
  set commit := (part.commitment sealed.root).evaluate h
  set start := part.configuration ++ (part.fileHashes).evaluate h
  set oracles : List (Name × TreeShape × Leaves) :=
    [(part.anchor.1, part.anchor.2, part.leaf string prover.secret prover.randomness),
     (part.sealName, part.sealShape, part.sealLeaf string prover.secret prover.randomness anchor.root point)]
  have hAnchorLen : anchor.root.length = 32 := part.anchor.2.length_root h _
  have hPointLen : point.length = 32 := part.length_point h _
  have hSealRootLen : sealed.root.length = 32 := part.sealShape.length_root h _
  have hCopiesEq : copies = (List.range part.copies).map fun i => (part.copy.2.build (prover.copy string (i + 1))).evaluate h := by
    simp [copies, evaluate_mapM]
  have hCopyHashesEq : copyHashes = copies.map fun tree => (FlashProve.Compiler.hash (tagged 21 tree.root)).evaluate h := by
    simp [copyHashes, evaluate_mapM]
  have hCopyHashesLen : copyHashes.length = part.copies := by
    simp [hCopyHashesEq, hCopiesEq]
  have hCopyHashes32 : ∀ d ∈ copyHashes, d.length = 32 := by
    intro d hd
    rw [hCopyHashesEq, List.mem_map] at hd
    obtain ⟨t, _, rfl⟩ := hd
    exact length_hash h _
  have hTopLen : (top lvls).length = 32 := length_top h hCopyHashes32
  have hTreesEq : treesOf h oracles = [(part.anchor.1, anchor), (part.sealName, sealed)] := rfl
  have hRootsEq : rootsOf h oracles = [(part.anchor.1, part.anchor.2, anchor.root), (part.sealName, part.sealShape, sealed.root)] := rfl
  have hWrite := Attempts.AcceptedWhereFound.write h hFind
    (hc.attemptsAccepted string hCoins anchor.root point hAnchorLen hPointLen)
    part.label (fun opts => start ++ opts ++ sealed.root ++ top lvls) []
  rw [hTreesEq, hRootsEq] at hWrite
  set written := ((prover.attempts string anchor.root point).write true part.label
    (fun opts => start ++ opts ++ sealed.root ++ top lvls) [(part.anchor.1, anchor), (part.sealName, sealed)]).evaluate h
  obtain ⟨hOptLen, outcome, ⟨hIdxEq, hIdxLen, hValsOk⟩, hReadRounds⟩ := hWrite
  rw [List.append_nil] at hReadRounds
  have hOptValid : written.1.all (·.toNat ≤ 1) = true := by
    have h1 := hc.optionsValid string hCoins anchor.root point hAnchorLen hPointLen
    dsimp only [written]
    simp only [Attempts.write, evaluate_bind, evaluate_pure]
    split
    · simp only [evaluate_bind, evaluate_pure]; exact h1 true
    · exact h1 false
  have hFoundSeal : List.lookup part.sealName [(part.anchor.1, anchor), (part.sealName, sealed)] = some sealed := by
    simp [List.lookup, beq_false_of_ne hc.sealNameNe]
  obtain ⟨moreProof, hProofOpens⟩ := Attempts.write_opens h
    (hc.opensSealFirst string hCoins anchor.root point hAnchorLen hPointLen) hFoundSeal
    true part.label (fun opts => start ++ opts ++ sealed.root ++ top lvls)
  -- Unseal succeeds on `written.2.1`
  have hUnseal : Reading.at h (part.unseal sealed.root) written.2.1 = some (anchor.root, written.2.1) := by
    rw [hProofOpens]
    have hSalt := hc.sealSaltLen string hCoins anchor.root point hAnchorLen hPointLen
    have hAns := hc.sealAnsLen string hCoins anchor.root point hAnchorLen hPointLen
    exact part.at_unseal h hAnchorLen hSalt hAns rfl moreProof
  -- Identify `rel`'s fields explicitly
  have hRelComm : rel.commitment = commit := by
    simp only [rel, Committed.release, evaluate_bind, evaluate_pure]; rfl
  have hRelWeights : rel.weightsFile = written.1 ++ sealed.root ++ top lvls ++ written.2.2.1.1 ++ written.2.1 := by
    simp only [rel, Committed.release, evaluate_bind, evaluate_pure]; rfl
  have hCopyTree : copies.getD (copy - 1) default = (part.copy.2.build (prover.copy string copy)).evaluate h := by
    rw [hCopiesEq, List.getD_eq_getElem _ _ (by simp; omega)]
    simp [show copy - 1 + 1 = copy by omega]
  have hRelNames : rel.namesFile copy =
      littleEndian 4 copy ++ ((part.copy.2.build (prover.copy string copy)).evaluate h).root ++
        neighbours lvls [copy - 1] ++ written.2.2.1.2 copy := by
    simp only [rel, Committed.release, evaluate_bind, evaluate_pure]
    change littleEndian 4 copy ++ (copies.getD (copy - 1) default).root ++
        neighbours lvls [copy - 1] ++ written.2.2.1.2 copy = _
    rw [hCopyTree]
  have hHeadTake : rel.weightsFile.take (66 + part.indexLength) =
      written.1 ++ sealed.root ++ top lvls ++ written.2.2.1.1 := by
    rw [hRelWeights]
    have hL : (written.1 ++ sealed.root ++ top lvls ++ written.2.2.1.1).length = 66 + part.indexLength := by
      simp [hOptLen, hSealRootLen, hTopLen, hIdxLen]; omega
    rw [List.take_left' hL]
  have hRelStmt : (rel.statement copy).evaluate h =
      digestBytes commit ++
        (FlashProve.Compiler.hash (tagged 9 (written.1 ++ sealed.root ++ top lvls ++ written.2.2.1.1))).evaluate h ++
        (FlashProve.Compiler.hash (tagged 9 (littleEndian 4 copy ++
          ((part.copy.2.build (prover.copy string copy)).evaluate h).root ++
          written.2.2.1.2 copy))).evaluate h := by
    have h1 : (rel.statement copy).evaluate h =
        digestBytes rel.commitment ++
          (FlashProve.Compiler.hash (tagged 9 (rel.weightsFile.take (66 + part.indexLength)))).evaluate h ++
          (FlashProve.Compiler.hash (tagged 9 (littleEndian 4 copy ++ (copies.getD (copy - 1) default).root ++ written.2.2.1.2 copy))).evaluate h := by
      simp only [rel, Committed.release, evaluate_bind, evaluate_pure]; rfl
    rw [h1, hRelComm, hHeadTake, hCopyTree]
  have hRelData : rel.data copy = (written.2.2.1.1, written.2.2.1.2 copy) := by
    simp only [rel, Committed.release, evaluate_bind, evaluate_pure]; rfl
  -- Now evaluate `Committed.check` step by step!
  have hWeightsPart : Check.at h (Reading.whole rel.weightsFile do
      let options ← read 2
      let sealRoot ← read 32
      let copiesRoot ← read 32
      let index ← read part.indexLength
      guard (options.all (·.toNat ≤ 1) ∧ (← part.commitment sealRoot) = rel.commitment)
      let statement := part.configuration ++ (← part.fileHashes) ++ options ++ sealRoot ++ copiesRoot
      (if (none : Option Digest) = none then do
          let anchorRoot ← part.unseal sealRoot
          guard ((← (part.rounds string options).start part.label statement
            [(part.anchor.1, part.anchor.2, anchorRoot), (part.sealName, part.sealShape, sealRoot)]) = index)
        else do
          guard ((none : Option Digest) = some (← part.keep rel.commitment rel.weightsFile))
          set ([] : Bytes))
      pure (options ++ sealRoot ++ copiesRoot ++ index, copiesRoot, index)) =
      some (written.1 ++ sealed.root ++ top lvls ++ written.2.2.1.1, top lvls, written.2.2.1.1) := by
    rw [Reading.at_whole, hRelWeights]
    simp only [List.append_assoc]
    simp only [Reading.at_bind, Reading.at_read_append h hOptLen, Reading.at_read_append h hSealRootLen,
      Reading.at_read_append h hTopLen, Reading.at_read_append h hIdxLen, Option.bind_some,
      Reading.at_liftM, Reading.at_guard, hRelComm]
    have hg1 : (written.1.all (·.toNat ≤ 1) = true ∧ (part.commitment sealed.root).evaluate h = commit) :=
      ⟨hOptValid, rfl⟩
    rw [if_pos hg1, Option.bind_some, if_pos trivial, Reading.at_bind, hUnseal, Option.bind_some]
    have hStmtEq : part.configuration ++ ((part.fileHashes).evaluate h ++ (written.1 ++ (sealed.root ++ top lvls))) =
        start ++ written.1 ++ sealed.root ++ top lvls := by simp [start, List.append_assoc]
    rw [Reading.at_bind, hStmtEq, hReadRounds, Option.bind_some, Reading.at_guard,
      if_pos hIdxEq.symm, Option.bind_some, Reading.at_pure]
    simp [finished]
  -- Names file check
  obtain ⟨hValLen, hLinked⟩ := hValsOk copy hCopyLo hCopyHi
  have hCopyNum : number (littleEndian 4 copy) = copy :=
    number_littleEndian (lt_of_le_of_lt hCopyHi hc.copiesLt)
  have hCopyRootLen : ((part.copy.2.build (prover.copy string copy)).evaluate h).root.length = 32 :=
    part.copy.2.length_root h _
  have hCopyHashAt : copyHashes.getD (copy - 1) [] =
      (FlashProve.Compiler.hash (tagged 21 ((part.copy.2.build (prover.copy string copy)).evaluate h).root)).evaluate h := by
    rw [hCopyHashesEq, List.getD_eq_getElem _ _ (by rw [hCopiesEq]; simp; omega)]
    rw [List.getElem_map]
    have hcget : copies[copy - 1]'(by rw [hCopiesEq]; simp; omega) = copies.getD (copy - 1) default := by
      rw [List.getD_eq_getElem _ _ (by rw [hCopiesEq]; simp; omega)]
    rw [hcget, hCopyTree]
  have hCheckPaths : Reading.at h (checkPaths part.copies (top lvls)
      [(copy - 1, (FlashProve.Compiler.hash (tagged 21 ((part.copy.2.build (prover.copy string copy)).evaluate h).root)).evaluate h)])
      (neighbours lvls [copy - 1] ++ written.2.2.1.2 copy) = some ((), written.2.2.1.2 copy) := by
    have hcp := checkPaths_neighbours h hCopyHashes32 (places := [copy - 1])
      (by intro p hp; simp only [List.mem_singleton] at hp; subst hp; rw [hCopyHashesLen]; omega)
      (written.2.2.1.2 copy)
    rw [hCopyHashesLen] at hcp
    simpa only [List.map_singleton, hCopyHashAt] using hcp
  have hNamesPart : Check.at h (Reading.whole (rel.namesFile copy) do
      let copyB ← read 4
      let root ← read 32
      guard (1 ≤ number copyB)
      checkPaths part.copies (top lvls) [(number copyB - 1, ← hash (tagged 21 root))]
      let values ← read part.valuesLength
      guard (part.linked written.2.2.1.1 (number copyB) values)
      pure ({ statement := digestBytes rel.commitment ++
                (← hash (tagged 9 (written.1 ++ sealed.root ++ top lvls ++ written.2.2.1.1))) ++
                (← hash (tagged 9 (copyB ++ root ++ values)))
              roots := [(part.copy.1, part.copy.2, root)]
              data := (written.2.2.1.1, values) } : Link Name)) =
      some { statement := (rel.statement copy).evaluate h
             roots := [(part.copy.1, part.copy.2, ((part.copy.2.build (prover.copy string copy)).evaluate h).root)]
             data := rel.data copy } := by
    rw [Reading.at_whole, hRelNames]
    simp only [List.append_assoc]
    simp only [Reading.at_bind, Reading.at_read_append h (length_of_littleEndian 4 copy),
      Reading.at_read_append h hCopyRootLen, Option.bind_some, Reading.at_guard, hCopyNum,
      if_pos hCopyLo, Reading.at_liftM]
    rw [hCheckPaths, Option.bind_some, Reading.at_read_all h hValLen, Option.bind_some]
    dsimp only
    rw [if_pos hLinked, Option.bind_some, Reading.at_pure]
    simp [finished, hRelComm, hRelStmt, hRelData, List.append_assoc]
  unfold Committed.check
  rw [Check.at_bind, hWeightsPart, Option.bind_some]
  exact hNamesPart

end SingleStack

/-! ## 3. Multi-Stack (`n` stacks) Honest Prover & Completeness -/

section MultiStackComplete

/-- Evaluates `m` release algorithms sequentially. -/
def releaseFin {Name : Type} : ∀ {m : ℕ},
    (Fin m → DeterministicOracleAlgorithm (Release Name)) →
    DeterministicOracleAlgorithm (Fin m → Release Name)
  | 0, _ => pure Fin.elim0
  | m + 1, f => do
      let hd ← f 0
      let tl ← releaseFin fun i : Fin m => f i.succ
      pure (Fin.cons hd tl)

theorem releaseFin_eval {Name : Type} (h : Hash) : ∀ {m : ℕ}
    (f : Fin m → DeterministicOracleAlgorithm (Release Name)) (i : Fin m),
    ((releaseFin f).evaluate h) i = (f i).evaluate h
  | 0, _, i => i.elim0
  | m + 1, f, i => by
    simp only [releaseFin, evaluate_bind, evaluate_pure]
    refine Fin.cases rfl (fun j => ?_) i
    exact releaseFin_eval h (fun k => f k.succ) j

/-- Concatenates `m` per-stack statement algorithms in `Fin m` order (matching `stackStatements`). -/
def stackStatementAlg {Name : Type} : ∀ {m : ℕ},
    (Fin m → Release Name) → (Fin m → ℕ) → DeterministicOracleAlgorithm Bytes
  | 0, _, _ => pure []
  | m + 1, rels, copies => do
      let s0 ← (rels 0).statement (copies 0)
      let stl ← stackStatementAlg (fun i : Fin m => rels i.succ) (fun i : Fin m => copies i.succ)
      pure (s0 ++ stl)

theorem stackStatementAlg_eval {Name : Type} (h : Hash) : ∀ {m : ℕ}
    (rels : Fin m → Release Name) (copies : Fin m → ℕ) (links : Fin m → Link Name),
    (∀ i, (links i).statement = ((rels i).statement (copies i)).evaluate h) →
    (stackStatementAlg rels copies).evaluate h = stackStatements links
  | 0, _, _, _, _ => by simp [stackStatementAlg, stackStatements]
  | m + 1, rels, copies, links, he => by
    simp only [stackStatementAlg, stackStatements, evaluate_bind, evaluate_pure, he 0]
    congr 1
    exact stackStatementAlg_eval h (fun i => rels i.succ) (fun i => copies i.succ)
      (fun i => links i.succ) (fun i => he i.succ)

/-- Concatenates `m` per-stack copy tree lists in `Fin m` order (matching `treesOf` / `stackRoots`). -/
def stackTrees {Name : Type} : ∀ {m : ℕ},
    (Fin m → Release Name) → (Fin m → ℕ) → List (Name × Tree)
  | 0, _, _ => []
  | m + 1, rels, copies => (rels 0).trees (copies 0) ++ stackTrees (fun i : Fin m => rels i.succ) (fun i : Fin m => copies i.succ)

/-- Builds the `List (Name × TreeShape × Leaves)` for `m` stacks in `Fin m` order. -/
def stackOracles {Name : Type} : ∀ {m : ℕ},
    (Fin m → Name × TreeShape × Leaves) → List (Name × TreeShape × Leaves)
  | 0, _ => []
  | m + 1, f => f 0 :: stackOracles (fun i : Fin m => f i.succ)

theorem checkFin_complete {Name : Type} (h : Hash) : ∀ {m : ℕ}
    {f : Fin m → Check (Link Name)} {links : Fin m → Link Name},
    (∀ i, Check.at h (f i) = some (links i)) →
    Check.at h (checkFin f) = some links
  | 0, _, links, _ => by
    simp only [checkFin, Check.at_pure, Option.some.injEq]
    funext i; exact i.elim0
  | m + 1, f, links, hf => by
    simp only [checkFin, Check.at_bind, hf 0, Option.bind_some,
      checkFin_complete h (links := fun i : Fin m => links i.succ) (fun i => hf i.succ),
      Check.at_pure, Option.some.injEq]
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

theorem treesOf_stackOracles {Name : Type} (h : Hash) : ∀ {m : ℕ}
    (oracles : Fin m → Name × TreeShape × Leaves)
    (rels : Fin m → Release Name) (copies : Fin m → ℕ),
    (∀ i, (rels i).trees (copies i) = [((oracles i).1, ((oracles i).2.1.build (oracles i).2.2).evaluate h)]) →
    treesOf h (stackOracles oracles) = stackTrees rels copies
  | 0, _, _, _, _ => rfl
  | m + 1, oracles, rels, copies, hr => by
    simp only [stackOracles, treesOf, List.map_cons, stackTrees, hr 0, List.singleton_append]
    congr 1
    exact treesOf_stackOracles h (fun i => oracles i.succ) (fun i => rels i.succ)
      (fun i => copies i.succ) (fun i => hr i.succ)

theorem rootsOf_stackOracles {Name : Type} (h : Hash) : ∀ {m : ℕ}
    (oracles : Fin m → Name × TreeShape × Leaves)
    (links : Fin m → Link Name),
    (∀ i, (links i).roots = [((oracles i).1, (oracles i).2.1, (((oracles i).2.1.build (oracles i).2.2).evaluate h).root)]) →
    rootsOf h (stackOracles oracles) = stackRoots links
  | 0, _, _, _ => rfl
  | m + 1, oracles, links, hr => by
    simp only [stackOracles, rootsOf, List.map_cons, stackRoots, hr 0, List.singleton_append]
    congr 1
    exact rootsOf_stackOracles h (fun i => oracles i.succ) (fun i => links i.succ) (fun i => hr i.succ)

variable {n : ℕ} {Secret : Fin n → Type} (P : MultiStackProtocol n Secret)

/-- Honest batch prover for an `n`-stack `MultiStackProtocol`.
Each stack `i : Fin n` selects its own copy index `copy i ∈ [1, (P.stack i).copies]`. -/
structure MultiStackProtocol.Prover where
  copy : Fin n → ℕ
  free : Bytes
  seat : ℕ → Seat
  attempts : List Bytes → (Fin n → Bytes × Bytes) → Attempts P.Name P.Outcome

/-- The three 32-byte seals of a slot (request, name, zero-verdict), matching `Protocol.seals`. -/
def MultiStackProtocol.seals (seat : Seat) (name : Bytes) :
    DeterministicOracleAlgorithm (Bytes × Bytes × Bytes) := do
  let replySeal ← hash (tagged 23 (seat.replySalt ++ seat.replyMask))
  let head := P.prompts.head seat.prompt
  let text := P.prompts.text seat.prompt
  pure (← hash (tagged 6 (seat.salt ++ seat.masks ++ head ++ replySeal ++ wordBytes text ++ wordBytes seat.output)),
    ← hash (tagged 26 (seat.nameSalt ++ name)),
    littleEndian 32 0)

/-- Writes the `n`-stack batch proof and client slot openings from ALREADY-COMPUTED stack
`Release`s `rels : Fin n → Release P.Name`, so that a multi-turn prover can release `C_W` and each
`C_kv[j]` once and reuse the releases in several turns. Which copy each turn uses is the prover's
`copy` field; nothing here forces different turns to use different copies. -/
def MultiStackProtocol.proveFromRels (rels : Fin n → Release P.Name) (prover : P.Prover)
    (name : ℕ → Bytes) : DeterministicOracleAlgorithm (ℕ → MultiStackFiles n) := do
  let string ← drawString P.randomString
  let seals ← (List.range P.slots).mapM fun slot => P.seals (prover.seat slot) (name slot)
  let slotTree ← levels (← seals.mapM fun (req, nm, verd) => hash (tagged 22 (req ++ nm ++ verd)))
  let stmts ← stackStatementAlg rels prover.copy
  let before := P.configuration ++ stmts
  let after := top slotTree ++ prover.free
  let datas : Fin n → Bytes × Bytes := fun i => (rels i).data (prover.copy i)
  let (options, proof, _, _) ← (prover.attempts string datas).write (retry := true) P.label
    (before ++ · ++ after) (stackTrees rels prover.copy)
  let batchFile := options ++ top slotTree ++ prover.free ++ proof
  let stackFiles : Fin n → Bytes × Bytes := fun i => ((rels i).weightsFile, (rels i).namesFile (prover.copy i))
  pure fun slot =>
    let seat := prover.seat slot
    let (_, nm, verd) := seals.getD slot default
    let client := [0] ++ littleEndian 4 slot ++ nm ++ verd ++ seat.salt ++ seat.masks ++
      seat.replySalt ++ seat.replyMask ++ neighbours slotTree [slot]
    ⟨stackFiles, batchFile, client⟩

/-- Full standalone `n`-stack prover: releases all `n` stacks and builds the batch + client files. -/
def MultiStackProtocol.prove (committers : ∀ i : Fin n, (P.stack i).Prover) (prover : P.Prover)
    (name : ℕ → Bytes) : DeterministicOracleAlgorithm ((Fin n → Commitment) × (ℕ → MultiStackFiles n)) := do
  let string ← drawString P.randomString
  let rels ← releaseFin fun i => (P.stack i).release string (committers i)
  let filesOf ← P.proveFromRels rels prover name
  pure (fun i => (rels i).commitment, filesOf)

/-- What the honest batch prover owes for an `n`-stack `MultiStackProtocol` at a given `slot`:
valid copy bounds, valid seat byte lengths, and `AcceptedWhereFound` for the batch IOP rounds.
`batchAccepted` (including `P.holds … = true`) is the per-turn circuit completeness; it is a
hypothesis here, stated at the compiled level. -/
structure MultiStackProtocol.BatchHonestComplete
    (committers : ∀ i : Fin n, (P.stack i).Prover) (prover : P.Prover) (slot : ℕ) : Prop where
  copyLo : ∀ i : Fin n, 1 ≤ prover.copy i
  copyHi : ∀ i : Fin n, prover.copy i ≤ (P.stack i).copies
  freeLen : prover.free.length = 32
  slotLt : slot < P.slots
  slotsLt : P.slots < 2 ^ 32
  saltLen : (prover.seat slot).salt.length = 40
  replySaltLen : (prover.seat slot).replySalt.length = 40
  replyMaskLen : (prover.seat slot).replyMask.length = 20
  batchAccepted : ∀ string, Coins P.randomString.length string → ∀ datas : Fin n → Bytes × Bytes,
    (∀ i : Fin n, (datas i).1.length = (P.stack i).indexLength ∧
      (datas i).2.length = (P.stack i).valuesLength ∧
      (P.stack i).linked (datas i).1 (prover.copy i) (datas i).2 = true) →
    (prover.attempts string datas).AcceptedWhereFound (fun opts => P.rounds string opts datas)
      (stackOracles fun i => ((P.stack i).copy.1, (P.stack i).copy.2, (committers i).copy string (prover.copy i)))
      (fun _ res outcome =>
        res = outcome ∧
        (prover.seat slot).masks.length = P.maskLength outcome ∧
        P.holds false outcome slot (prover.seat slot).masks (some (prover.seat slot).replyMask)
          (prover.seat slot).prompt (prover.seat slot).output = true)

/-- Combined honest completeness premise for all `n` stacks + the batch prover. -/
structure MultiStackProtocol.HonestComplete
    (committers : ∀ i : Fin n, (P.stack i).Prover) (prover : P.Prover) (slot : ℕ) : Prop where
  stackOk : ∀ i : Fin n, CommittedHonestComplete (P.stack i) P.randomString (committers i)
  batch : P.BatchHonestComplete committers prover slot

/-- Multi-stack completeness from pre-built stack releases, assuming `HonestComplete`:
if `rels i = ((P.stack i).release string (committers i)).evaluate h` for all `i : Fin n`,
then `P.proveFromRels rels prover name` produces files accepted by `P.verify` at every `SearchesFind h`. -/
theorem MultiStackProtocol.proveFromRels_verify_whereFound
    (committers : ∀ i : Fin n, (P.stack i).Prover) (prover : P.Prover) (names : ℕ → Bytes)
    {slot : ℕ} (hc : P.HonestComplete committers prover slot)
    (h : Hash) (hFind : SearchesFind h) :
    let string := (drawString P.randomString).evaluate h
    let rels : Fin n → Release P.Name := fun i => ((P.stack i).release string (committers i)).evaluate h
    let cs : Fin n → Commitment := fun i => (rels i).commitment
    let files := (P.proveFromRels rels prover names).evaluate h slot
    (∀ i : Fin n, cs i = ((P.stack i).commit P.randomString (committers i).secret (committers i).randomness).evaluate h) ∧
    (P.verify cs (prover.seat slot).prompt (prover.seat slot).output files).evaluate h = true := by
  intro string rels cs files
  have hCoins : Coins P.randomString.length string := coins_drawString h P.randomString
  have hStacks : ∀ i : Fin n,
      cs i = ((P.stack i).commit P.randomString (committers i).secret (committers i).randomness).evaluate h ∧
      Check.at h ((P.stack i).check string (cs i) (rels i).weightsFile ((rels i).namesFile (prover.copy i)) none) =
        some { statement := ((rels i).statement (prover.copy i)).evaluate h
               roots := [((P.stack i).copy.1, (P.stack i).copy.2,
                 (((P.stack i).copy.2.build ((committers i).copy string (prover.copy i))).evaluate h).root)]
               data := (rels i).data (prover.copy i) } :=
    fun i => committed_release_check (P.stack i) P.randomString (committers i) (hc.stackOk i) h hFind
      (hc.batch.copyLo i) (hc.batch.copyHi i)
  refine ⟨fun i => (hStacks i).1, ?_⟩
  -- Build the evaluated `Link`s and verify `checkStacks`
  let links : Fin n → Link P.Name := fun i =>
    { statement := ((rels i).statement (prover.copy i)).evaluate h
      roots := [((P.stack i).copy.1, (P.stack i).copy.2,
        (((P.stack i).copy.2.build ((committers i).copy string (prover.copy i))).evaluate h).root)]
      data := (rels i).data (prover.copy i) }
  have hFilesStack : files.stackFiles = fun i => ((rels i).weightsFile, (rels i).namesFile (prover.copy i)) := by
    simp only [files, MultiStackProtocol.proveFromRels, evaluate_bind, evaluate_pure]
  have hCheckStacks : Check.at h (P.checkStacks string cs files.stackFiles) = some links := by
    unfold MultiStackProtocol.checkStacks
    rw [hFilesStack]
    refine checkFin_complete h fun i => ?_
    exact (hStacks i).2
  -- Verify each `datas i := (rels i).data (prover.copy i)` meets the length + linked invariants
  have hDatasOk : ∀ i : Fin n,
      ((rels i).data (prover.copy i)).1.length = (P.stack i).indexLength ∧
      ((rels i).data (prover.copy i)).2.length = (P.stack i).valuesLength ∧
      (P.stack i).linked ((rels i).data (prover.copy i)).1 (prover.copy i) ((rels i).data (prover.copy i)).2 = true := by
    intro i
    set p := P.stack i
    set c := committers i
    set anchor := (p.anchor.2.build (p.leaf string c.secret c.randomness)).evaluate h
    set copies := ((List.range p.copies).mapM fun k => p.copy.2.build (c.copy string (k + 1))).evaluate h
    set copyHashes := (copies.mapM fun tree => FlashProve.Compiler.hash (tagged 21 tree.root)).evaluate h
    set lvls := (levels copyHashes).evaluate h
    set point := (p.point anchor.root).evaluate h
    set sealed := (p.sealShape.build (p.sealLeaf string c.secret c.randomness anchor.root point)).evaluate h
    have hW := Attempts.AcceptedWhereFound.write h hFind
      ((hc.stackOk i).attemptsAccepted string hCoins anchor.root point (p.anchor.2.length_root h _) (p.length_point h _))
      p.label (fun opts => p.configuration ++ (p.fileHashes).evaluate h ++ opts ++ sealed.root ++ top lvls) []
    have hT : treesOf h [(p.anchor.1, p.anchor.2, p.leaf string c.secret c.randomness),
        (p.sealName, p.sealShape, p.sealLeaf string c.secret c.randomness anchor.root point)] =
        [(p.anchor.1, anchor), (p.sealName, sealed)] := rfl
    rw [hT] at hW
    obtain ⟨_, _, ⟨_, hIdxLen, hValsOk⟩, _⟩ := hW
    obtain ⟨hValLen, hLnk⟩ := hValsOk (prover.copy i) (hc.batch.copyLo i) (hc.batch.copyHi i)
    simp only [rels, Committed.release, evaluate_bind, evaluate_pure]
    exact ⟨hIdxLen, hValLen, hLnk⟩
  -- Unpack `proveFromRels`
  set seals := ((List.range P.slots).mapM fun s => P.seals (prover.seat s) (names s)).evaluate h
  set slotHashes := (seals.mapM fun (req, nm, verd) => FlashProve.Compiler.hash (tagged 22 (req ++ nm ++ verd))).evaluate h
  set slotLvls := (levels slotHashes).evaluate h
  set stmts := (stackStatementAlg rels prover.copy).evaluate h
  set datas : Fin n → Bytes × Bytes := fun i => (rels i).data (prover.copy i)
  have hSealsEq : seals = (List.range P.slots).map fun s => (P.seals (prover.seat s) (names s)).evaluate h := by
    simp [seals, evaluate_mapM]
  have hSlotHashesEq : slotHashes = seals.map fun (req, nm, verd) => (FlashProve.Compiler.hash (tagged 22 (req ++ nm ++ verd))).evaluate h := by
    simp [slotHashes, evaluate_mapM]
  have hSlotHashesLen : slotHashes.length = P.slots := by simp [hSlotHashesEq, hSealsEq]
  have hSlotHashes32 : ∀ d ∈ slotHashes, d.length = 32 := by
    intro d hd
    rw [hSlotHashesEq, List.mem_map] at hd
    obtain ⟨_, _, rfl⟩ := hd
    exact length_hash h _
  have hSlotTopLen : (top slotLvls).length = 32 := length_top h hSlotHashes32
  have hStmtsEq : stmts = stackStatements links :=
    stackStatementAlg_eval h rels prover.copy links (fun _ => rfl)
  -- Match `stackTrees rels prover.copy` with `treesOf h (stackOracles ...)`
  let oracles : Fin n → P.Name × TreeShape × Leaves :=
    fun i => ((P.stack i).copy.1, (P.stack i).copy.2, (committers i).copy string (prover.copy i))
  have hRelTrees : ∀ i : Fin n,
      (rels i).trees (prover.copy i) =
        [((oracles i).1, ((oracles i).2.1.build (oracles i).2.2).evaluate h)] := by
    intro i
    have hlo := hc.batch.copyLo i
    have hhi := hc.batch.copyHi i
    simp only [rels, Committed.release, evaluate_bind, evaluate_pure, evaluate_mapM]
    have hget : (((List.range (P.stack i).copies).map fun k =>
        ((P.stack i).copy.2.build ((committers i).copy string (k + 1))).evaluate h).getD (prover.copy i - 1) default) =
        ((P.stack i).copy.2.build ((committers i).copy string (prover.copy i))).evaluate h := by
      rw [List.getD_eq_getElem _ _ (by simp; omega)]
      simp [show prover.copy i - 1 + 1 = prover.copy i by omega]
    rw [hget]
  have hTreesEq : treesOf h (stackOracles oracles) = stackTrees rels prover.copy :=
    treesOf_stackOracles h oracles rels prover.copy hRelTrees
  have hRootsEq : rootsOf h (stackOracles oracles) = stackRoots links :=
    rootsOf_stackOracles h oracles links (fun _ => rfl)
  -- Apply `Attempts.AcceptedWhereFound.write` to the batch proof!
  have hBatchWrite := Attempts.AcceptedWhereFound.write h hFind
    (hc.batch.batchAccepted string hCoins datas hDatasOk)
    P.label (fun opts => (P.configuration ++ stmts) ++ opts ++ (top slotLvls ++ prover.free)) []
  rw [hTreesEq, hRootsEq] at hBatchWrite
  set written := ((prover.attempts string datas).write true P.label
    (fun opts => (P.configuration ++ stmts) ++ opts ++ (top slotLvls ++ prover.free))
    (stackTrees rels prover.copy)).evaluate h
  obtain ⟨hOptLen, outcome, ⟨_, hMaskLen, hHolds⟩, hReadBatch⟩ := hBatchWrite
  rw [List.append_nil] at hReadBatch
  -- Verify `batchRest`
  have hFilesBatch : files.batch = written.1 ++ top slotLvls ++ prover.free ++ written.2.1 := by
    simp only [files, MultiStackProtocol.proveFromRels, evaluate_bind, evaluate_pure]
    rfl
  have hBatchRest : Check.at h (P.batchRest string files.batch links) = some (top slotLvls, outcome) := by
    unfold MultiStackProtocol.batchRest
    rw [Reading.at_whole, hFilesBatch]
    simp only [List.append_assoc, Reading.at_bind, Reading.at_read_append h hOptLen,
      Reading.at_read_append h hSlotTopLen, Reading.at_read_append h hc.batch.freeLen,
      Option.bind_some]
    have hLinksData : (fun i => (links i).data) = datas := rfl
    have hStmtMatch : P.configuration ++ (stackStatements links ++ (written.1 ++ (top slotLvls ++ prover.free))) =
        (P.configuration ++ stmts) ++ written.1 ++ (top slotLvls ++ prover.free) := by
      rw [hStmtsEq]; simp [List.append_assoc]
    rw [hLinksData, hStmtMatch, hReadBatch, Option.bind_some, Reading.at_pure]
    rfl
  have hCheckBatch : Check.at h (P.checkBatch cs files) = some (top slotLvls, outcome) := by
    unfold MultiStackProtocol.checkBatch
    rw [Check.at_bind, Check.at_liftM, Option.bind_some, Check.at_bind, hCheckStacks, Option.bind_some]
    exact hBatchRest
  -- Verify `clientRest`
  set seat := prover.seat slot
  set slotSeal := (P.seals seat (names slot)).evaluate h
  have hSaltLen : seat.salt.length = 40 := hc.batch.saltLen
  have hReplySaltLen : seat.replySalt.length = 40 := hc.batch.replySaltLen
  have hReplyMaskLen : seat.replyMask.length = 20 := hc.batch.replyMaskLen
  have hSealsAt : seals.getD slot default = slotSeal := by
    rw [hSealsEq, List.getD_eq_getElem _ _ (by simp; exact hc.batch.slotLt)]
    simp only [List.getElem_map, List.getElem_range]
    rfl
  have hFilesClient : files.client =
      [0] ++ littleEndian 4 slot ++ slotSeal.2.1 ++ slotSeal.2.2 ++ seat.salt ++ seat.masks ++
        seat.replySalt ++ seat.replyMask ++ neighbours slotLvls [slot] := by
    simp only [files, MultiStackProtocol.proveFromRels, evaluate_bind, evaluate_pure]
    change [0] ++ littleEndian 4 slot ++ (seals.getD slot default).2.1 ++ (seals.getD slot default).2.2 ++
      seat.salt ++ seat.masks ++ seat.replySalt ++ seat.replyMask ++ neighbours slotLvls [slot] = _
    rw [hSealsAt]
  have hOtherLen : (slotSeal.2.1 ++ slotSeal.2.2).length = 64 := by
    simp only [slotSeal, MultiStackProtocol.seals, evaluate_bind, evaluate_pure, List.length_append,
      length_hash, length_of_littleEndian]
  have hSlotNum : number (littleEndian 4 slot) = slot :=
    number_littleEndian (lt_trans hc.batch.slotLt hc.batch.slotsLt)
  have hSlotHashAt : slotHashes.getD slot [] =
      (FlashProve.Compiler.hash (tagged 22 (slotSeal.1 ++ (slotSeal.2.1 ++ slotSeal.2.2)))).evaluate h := by
    rw [hSlotHashesEq, List.getD_eq_getElem _ _ (by rw [hSealsEq]; simp; exact hc.batch.slotLt)]
    rw [List.getElem_map]
    have hsget : seals[slot]'(by rw [hSealsEq]; simp; exact hc.batch.slotLt) = seals.getD slot default := by
      rw [List.getD_eq_getElem _ _ (by rw [hSealsEq]; simp; exact hc.batch.slotLt)]
    rw [hsget, hSealsAt]
    simp only [List.append_assoc]
  have hReqSeal :
      (FlashProve.Compiler.hash (tagged 6 (seat.salt ++ seat.masks ++ P.prompts.head seat.prompt ++
        (FlashProve.Compiler.hash (tagged 23 (seat.replySalt ++ seat.replyMask))).evaluate h ++
        wordBytes (P.prompts.text seat.prompt) ++ wordBytes seat.output))).evaluate h = slotSeal.1 := by
    simp only [slotSeal, MultiStackProtocol.seals, evaluate_bind, evaluate_pure]
  have hClientCheck : Check.at h (P.clientRest false seat.prompt seat.output files.client (top slotLvls, outcome)) = some () := by
    unfold MultiStackProtocol.clientRest
    rw [Reading.at_whole, hFilesClient]
    have hAssoc : [0] ++ littleEndian 4 slot ++ slotSeal.2.1 ++ slotSeal.2.2 ++ seat.salt ++ seat.masks ++
        seat.replySalt ++ seat.replyMask ++ neighbours slotLvls [slot] =
        [0] ++ (littleEndian 4 slot ++ ((slotSeal.2.1 ++ slotSeal.2.2) ++
          (seat.salt ++ (seat.masks ++ (seat.replySalt ++ (seat.replyMask ++ neighbours slotLvls [slot])))))) := by
      simp [List.append_assoc]
    rw [hAssoc]
    simp only [Reading.at_bind, Reading.at_read_append h (show ([0] : Bytes).length = 1 by rfl),
      Reading.at_read_append h (length_of_littleEndian 4 slot),
      Reading.at_read_append h hOtherLen,
      Reading.at_read_append h hSaltLen,
      Reading.at_read_append h hMaskLen, Option.bind_some, if_pos trivial,
      Reading.at_read_append h hReplySaltLen,
      Reading.at_read_append h hReplyMaskLen,
      Reading.at_liftM, Reading.at_pure, hReqSeal, hSlotNum]
    rw [checkPaths_one h hSlotHashesLen hSlotHashes32 hc.batch.slotLt hSlotHashAt,
      Option.bind_some, Reading.at_guard, if_pos hHolds]
    rfl
  -- Combine into `P.verify`!
  simp only [MultiStackProtocol.verify, evaluate_bind, evaluate_pure]
  have hFull : (P.checkClient false cs seat.prompt seat.output files).run.evaluate h = some () := by
    change Check.at h (P.checkClient false cs seat.prompt seat.output files) = some ()
    unfold MultiStackProtocol.checkClient
    rw [Check.at_bind, hCheckBatch, Option.bind_some]
    exact hClientCheck
  rw [hFull]; rfl

/-- `MultiStackProtocol.complete_whereFound`: assuming `HonestComplete` (per-stack and batch IOP
acceptance, assumed), at every hash function `h` where PoW searches succeed (`SearchesFind h`),
`P.prove` produces commitments matching `Committed.commit` on all `n` stacks and files accepted by
`P.verify`. -/
theorem MultiStackProtocol.complete_whereFound
    (committers : ∀ i : Fin n, (P.stack i).Prover) (prover : P.Prover) (names : ℕ → Bytes)
    {slot : ℕ} (hc : P.HonestComplete committers prover slot)
    (h : Hash) (hFind : SearchesFind h) :
    let out := (P.prove committers prover names).evaluate h
    (∀ i : Fin n, out.1 i = ((P.stack i).commit P.randomString (committers i).secret (committers i).randomness).evaluate h) ∧
    (P.verify out.1 (prover.seat slot).prompt (prover.seat slot).output (out.2 slot)).evaluate h = true := by
  have hCore := P.proveFromRels_verify_whereFound committers prover names hc h hFind
  have hEq : (releaseFin fun i => (P.stack i).release ((drawString P.randomString).evaluate h) (committers i)).evaluate h =
      fun i => ((P.stack i).release ((drawString P.randomString).evaluate h) (committers i)).evaluate h := by
    funext i; exact releaseFin_eval h _ i
  simpa only [MultiStackProtocol.prove, evaluate_bind, evaluate_pure, hEq] using hCore

/-- Corollary (`MultiStackProtocol.complete_under_endRule`): under the same hypotheses and
FlashProve 2's `endRule.on h`, `P.prove` is accepted for every `h : Hash`. -/
theorem MultiStackProtocol.complete_under_endRule
    (committers : ∀ i : Fin n, (P.stack i).Prover) (prover : P.Prover) (names : ℕ → Bytes)
    {slot : ℕ} (hc : P.HonestComplete committers prover slot) (h : Hash) :
    let out := (P.prove committers prover names).evaluate (endRule.on h)
    (∀ i : Fin n, out.1 i = ((P.stack i).commit P.randomString (committers i).secret (committers i).randomness).evaluate (endRule.on h)) ∧
    (P.verify out.1 (prover.seat slot).prompt (prover.seat slot).output (out.2 slot)).evaluate (endRule.on h) = true :=
  P.complete_whereFound committers prover names hc (endRule.on h) (searchesFind_on h)

/-- `MultiStackProtocol.complete_rom`: under the same hypotheses, over `uniformRandomOracle`,
the `n`-stack prover fails `P.verify` with probability at most `1 / 2^250`. -/
theorem MultiStackProtocol.complete_rom
    (committers : ∀ i : Fin n, (P.stack i).Prover) (prover : P.Prover) (names : ℕ → Bytes)
    {slot : ℕ} (hc : P.HonestComplete committers prover slot) :
    Prob (do
      let out ← (P.prove committers prover names).asExperimentStep
      (P.verify out.1 (prover.seat slot).prompt (prover.seat slot).output (out.2 slot)).asExperimentStep)
      {b | b = false} ≤ 1 / 2 ^ 250 := by
  let alg : DeterministicOracleAlgorithm Bool := do
    let out ← P.prove committers prover names
    P.verify out.1 (prover.seat slot).prompt (prover.seat slot).output (out.2 slot)
  have hStep : (do
      let out ← (P.prove committers prover names).asExperimentStep
      (P.verify out.1 (prover.seat slot).prompt (prover.seat slot).output (out.2 slot)).asExperimentStep) =
      alg.asExperimentStep := by
    have hBind : ∀ {α β : Type} (a : DeterministicOracleAlgorithm α) (f : α → DeterministicOracleAlgorithm β),
        (a >>= f).asExperimentStep = a.asExperimentStep.bind fun x => (f x).asExperimentStep := by
      intro α β a f
      induction a with
      | done x => rfl
      | query q k ih =>
        show RandomizedOracleAlgorithm.query q (fun d => (k d >>= f).asExperimentStep) =
          RandomizedOracleAlgorithm.query q (fun d => (k d).asExperimentStep.bind fun x => (f x).asExperimentStep)
        exact congrArg _ (funext fun d => ih d)
    exact (hBind _ _).symm
  rw [hStep]
  refine prob_false_le_of_searchesFind alg fun h hFind => ?_
  simp only [alg, evaluate_bind]
  exact (P.complete_whereFound committers prover names hc h hFind).2

end MultiStackComplete

/-! ## 4. Incremental KV-cache computation (functional facts, no protocol) -/

section HonestKVBlocks
variable {T : ℕ}

/-- Incremental KV-cache block computation: turn `t`'s exported KV block is computed with
`KL.Eval.Transformer.evalTurn` on the spliced previous KV blocks `j < t`, without re-running `N`
on previous turns' tokens. -/
def honestKVBlockAux (turnLen : Fin T → ℕ) (N : KL.Eval.Network scheme)
    (texts : Fin T → List Token) : ℕ → List KV
  | t =>
    if h : t < T then
      let L := N.layers.length
      let B := (N.layers.take L).flatten.length
      let P := offsetOf turnLen t
      let prev : Fin T → List KV := fun j =>
        if _ : j.val < t then honestKVBlockAux turnLen N texts j.val else []
      (evalTurn N P (spliceCache B turnLen prev t) (texts ⟨t, h⟩) L).2
    else []

/-- Turn `t`'s honestly computed KV-cache block (`Fin T → List KV`). -/
def honestKVBlocks (turnLen : Fin T → ℕ) (N : KL.Eval.Network scheme)
    (texts : Fin T → List Token) (t : Fin T) : List KV :=
  honestKVBlockAux turnLen N texts t.val

/-- Every turn `t`'s `honestKVBlocks` satisfies `TurnExportEq`, the KV export equation of
`MultiTurnKV`'s single-turn claim. (That a concrete circuit checks it is not shown here.) -/
theorem honestKVBlocks_export_eq (turnLen : Fin T → ℕ) (N : KL.Eval.Network scheme)
    (texts : Fin T → List Token) (t : Fin T) :
    TurnExportEq turnLen N t (honestKVBlocks turnLen N texts)
      (honestKVBlocks turnLen N texts t) (texts t) := by
  unfold TurnExportEq
  have hDef : honestKVBlocks turnLen N texts t =
      (evalTurn N (offsetOf turnLen t.val)
        (spliceCache (N.layers.take N.layers.length).flatten.length turnLen
          (fun j : Fin T => if j.val < t.val then honestKVBlockAux turnLen N texts j.val else []) t.val)
        (texts t) N.layers.length).2 := by
    unfold honestKVBlocks
    rw [honestKVBlockAux]
    simp [t.isLt]
  have hSplice :
      spliceCache (N.layers.take N.layers.length).flatten.length turnLen
        (fun j : Fin T => if j.val < t.val then honestKVBlockAux turnLen N texts j.val else []) t.val =
      spliceCache (N.layers.take N.layers.length).flatten.length turnLen
        (honestKVBlocks turnLen N texts) t.val :=
    spliceCache_congr fun j hj => by simp [hj, honestKVBlocks]
  rw [hDef, hSplice]
  dsimp only
  intro ℓ _ pos _ _
  exact ⟨rfl, rfl⟩

/-- Incremental-vs-full equivalence (a functional identity, independent of the protocol).
When each turn's `(prompt ++ output).length = turnLen t`, for every turn `t` and every in-turn
position `j < (texts t).length`:
1. The spliced honest KV blocks agree with full-history `kvOf N (histOf texts t) L` everywhere
   below `(histOf texts t).length`, AND
2. Turn `t`'s incremental KV-cached evaluation `turnTap` produces the EXACT SAME `logits`,
   `saturated`, and `activation` as FlashProve 2's full-conversation `N.run greatest`. -/
theorem honestKVBlocks_evalTurn_eq_fullRun (turnLen : Fin T → ℕ) (N : KL.Eval.Network scheme)
    (greatest : ℕ) (texts : Fin T → List Token)
    (hlen : ∀ j : Fin T, (texts j).length = turnLen j) (t : Fin T) :
    let L := N.layers.length
    let B := (N.layers.take L).flatten.length
    let K := honestKVBlocks turnLen N texts
    let cache := spliceCache B turnLen K t.val
    let P := offsetOf turnLen t.val
    (∀ ℓ < B, Agree (histOf texts t.val).length (cache.getD ℓ default)
      ((kvOf N (histOf texts t.val) L).getD ℓ default)) ∧
    ∀ j < (texts t).length,
      (N.run greatest).logits (histOf texts t.val ++ (texts t).take (j + 1)) =
        scheme.logits N.ends (turnTap N greatest P cache (texts t) L j).1 ∧
      (N.run greatest).saturated (histOf texts t.val ++ (texts t).take (j + 1)) =
        (turnTap N greatest P cache (texts t) L j).2 ∧
      ∀ i, (N.run greatest).activation (histOf texts t.val ++ (texts t).take (j + 1)) i =
        scheme.activation (turnTap N greatest P cache (texts t) i j).1 := by
  intro L B K cache P
  have hAgree : ∀ ℓ < B, Agree (histOf texts t.val).length (cache.getD ℓ default)
      ((kvOf N (histOf texts t.val) L).getD ℓ default) := fun ℓ hℓ => by
    rw [show cache.getD ℓ default = spliceBlock turnLen K t.val ℓ from spliceCache_getD hℓ]
    exact multiTurn_kv_agree N K hlen (honestKVBlocks_export_eq turnLen N texts) t.val (Nat.le_of_lt t.isLt) ℓ hℓ
  refine ⟨hAgree, fun j hj => ?_⟩
  have hP : (histOf texts t.val).length = P := histOf_length hlen t.val
  rw [← hP]
  exact run_eq_turn_of_agree N greatest (histOf texts t.val) (texts t) j hj cache hAgree

/-- `TurnStepClaim` ↔ `FullRunSatisfies` for the incremental KV blocks: with `honestKVBlocks` as
the KV secrets, `TurnStepClaim` at turn `t` holds if and only if the turn's outputs satisfy
`FullRunSatisfies` against FlashProve 2's full-conversation `N.run greatest`.
Proved but not used by the headline completeness theorems below. -/
theorem honest_turnStepClaim_iff_fullRun (turnLen : Fin T → ℕ) (greatest : ℕ)
    (spec : Fin T → TurnOutputSpec) (N : KL.Eval.Network scheme)
    (prompts outputs : Fin T → List Token)
    (hlen : ∀ j : Fin T, (prompts j ++ outputs j).length = turnLen j)
    (t : Fin T) :
    let K := honestKVBlocks turnLen N (fun j => prompts j ++ outputs j)
    let secrets : ∀ i : Fin (t.val + 2), TurnSecret t.val i :=
      fun i => if h : i.val = 0 then (by simp [TurnSecret, h]; exact N)
               else (by simp [TurnSecret, h]; exact K ⟨i.val - 1, by omega⟩)
    TurnStepClaim turnLen greatest spec t secrets (prompts t) (outputs t) ↔
      FullRunSatisfies (spec t) N greatest
        (histOf (fun j => prompts j ++ outputs j) t.val) (prompts t) (outputs t) := by
  intro K secrets
  have hModel : turnModel secrets = N := rfl
  have hKVs : ∀ j : Fin T, j.val < t.val → turnKVs secrets j = K j := fun j hj => by
    have hle : j.val ≤ t.val := Nat.le_of_lt hj
    simp only [turnKVs, hle, ↓reduceDIte, turnKV, secrets]
    rfl
  have hExpSelf : turnKV secrets t le_rfl = K t := by
    simp only [turnKV, secrets]
    rfl
  have hSplice : spliceCache (N.layers.take N.layers.length).flatten.length turnLen (turnKVs secrets) t.val =
      spliceCache (N.layers.take N.layers.length).flatten.length turnLen K t.val :=
    spliceCache_congr hKVs
  have hEq := (honestKVBlocks_evalTurn_eq_fullRun turnLen N greatest (fun j => prompts j ++ outputs j) hlen t).2
  unfold TurnStepClaim FullRunSatisfies
  dsimp only
  rw [hModel, hSplice, hExpSelf]
  have hL : (fun j : Fin (prompts t ++ outputs t).length =>
      (N.run greatest).logits (histOf (fun j => prompts j ++ outputs j) t.val ++ (prompts t ++ outputs t).take (j.val + 1))) =
      fun j : Fin (prompts t ++ outputs t).length =>
        scheme.logits N.ends (turnTap N greatest (offsetOf turnLen t.val)
          (spliceCache (N.layers.take N.layers.length).flatten.length turnLen K t.val)
          (prompts t ++ outputs t) N.layers.length j.val).1 :=
    funext fun j => (hEq j.val j.isLt).1
  have hSat : (fun j : Fin (prompts t ++ outputs t).length =>
      (N.run greatest).saturated (histOf (fun j => prompts j ++ outputs j) t.val ++ (prompts t ++ outputs t).take (j.val + 1))) =
      fun j : Fin (prompts t ++ outputs t).length =>
        (turnTap N greatest (offsetOf turnLen t.val)
          (spliceCache (N.layers.take N.layers.length).flatten.length turnLen K t.val)
          (prompts t ++ outputs t) N.layers.length j.val).2 :=
    funext fun j => (hEq j.val j.isLt).2.1
  have hAct : (fun (j : Fin (prompts t ++ outputs t).length) (i : ℕ) =>
      (N.run greatest).activation (histOf (fun j => prompts j ++ outputs j) t.val ++ (prompts t ++ outputs t).take (j.val + 1)) i) =
      fun (j : Fin (prompts t ++ outputs t).length) (i : ℕ) =>
        scheme.activation (turnTap N greatest (offsetOf turnLen t.val)
          (spliceCache (N.layers.take N.layers.length).flatten.length turnLen K t.val)
          (prompts t ++ outputs t) i j.val).1 :=
    funext fun j => funext fun i => (hEq j.val j.isLt).2.2 i
  rw [hL, hSat, hAct]
  have hexp : TurnExportEq turnLen N t (turnKVs secrets) (K t) (prompts t ++ outputs t) := by
    unfold TurnExportEq
    dsimp only
    rw [hSplice]
    exact honestKVBlocks_export_eq turnLen N (fun j => prompts j ++ outputs j) t
  exact ⟨fun ⟨_, _, hSpec⟩ => hSpec, fun hSpec => ⟨hlen t, hexp, hSpec⟩⟩

end HonestKVBlocks

/-! ## 5. Multi-turn `KVSession` prover and conditional completeness -/

namespace KVSession
variable {T : ℕ} (S : KVSession T)

/-- An honest prover for a `T`-turn `KVSession`, as a Lean structure:
- commits once to the model `N` via `modelCommitter : S.modelPart.Prover` (`secret = N`);
- commits once per turn `t : Fin T` to the incrementally computed KV block
  `honestKVBlocks S.turnLen N (fun j => prompts j ++ outputs j) t` via `kvCommitter t`;
- has a per-turn batch prover `turnProver t : (S.turnProto t).Prover` at slot `slot t`, with
  `(prompts t, outputs t)` seated. Its `copy` choice is unconstrained.

The fields `modelComplete`, `kvComplete` and `turnComplete` are hypotheses: they assume per-stack
IOP acceptance and per-turn circuit completeness (`batchAccepted`, with `P.holds … = true`).
`outputs` is arbitrary: nothing requires it to satisfy `S.spec`. This is a model, not shown to
match KV-Prove's prover. -/
structure HonestProver where
  N : KL.Eval.Network scheme
  prompts : Fin T → List Token
  outputs : Fin T → List Token
  lenOk : ∀ t : Fin T, (prompts t ++ outputs t).length = S.turnLen t
  modelCommitter : S.modelPart.Prover
  modelSecretEq : modelCommitter.secret = N
  kvCommitter : ∀ t : Fin T, (S.kvPart t).Prover
  kvSecretEq : ∀ t : Fin T,
    (kvCommitter t).secret = honestKVBlocks S.turnLen N (fun j => prompts j ++ outputs j) t
  turnProver : ∀ t : Fin T, (S.turnProto t).Prover
  slot : Fin T → ℕ
  names : Fin T → ℕ → Bytes
  seatPromptEq : ∀ t : Fin T, ((turnProver t).seat (slot t)).prompt = prompts t
  seatOutputEq : ∀ t : Fin T, ((turnProver t).seat (slot t)).output = outputs t
  modelComplete : CommittedHonestComplete S.modelPart S.randomString modelCommitter
  kvComplete : ∀ t : Fin T, CommittedHonestComplete (S.kvPart t) S.randomString (kvCommitter t)
  turnComplete : ∀ t : Fin T,
    (S.turnProto t).BatchHonestComplete
      (fun i : Fin (t.val + 2) =>
        Fin.cases (motive := fun i => ((S.turnProto t).stack i).Prover)
          modelCommitter (fun j => kvCommitter ⟨j.val, by omega⟩) i)
      (turnProver t) (slot t)

/-- Turn `t`'s `Fin (t + 2)` stack committers assembled from the shared `modelCommitter` and
per-turn `kvCommitter 0 .. t`. -/
def HonestProver.turnCommitters {S : KVSession T} (P : S.HonestProver) (t : Fin T) :
    ∀ i : Fin (t.val + 2), ((S.turnProto t).stack i).Prover :=
  fun i => Fin.cases (motive := fun i => ((S.turnProto t).stack i).Prover)
    P.modelCommitter (fun j => P.kvCommitter ⟨j.val, by omega⟩) i

/-- Helper: runs `Fin m` dependent algorithms sequentially and collects their results. -/
def runFin : ∀ {m : ℕ} {α : Fin m → Type},
    ((i : Fin m) → DeterministicOracleAlgorithm (α i)) →
    DeterministicOracleAlgorithm ((i : Fin m) → α i)
  | 0, _, _ => pure fun i => i.elim0
  | m + 1, α, f => do
      let hd ← f 0
      let tl ← runFin (α := fun i : Fin m => α i.succ) (fun i : Fin m => f i.succ)
      pure fun i => Fin.cases (motive := α) hd tl i

theorem runFin_eval (h : Hash) : ∀ {m : ℕ} {α : Fin m → Type}
    (f : (i : Fin m) → DeterministicOracleAlgorithm (α i)) (i : Fin m),
    ((runFin f).evaluate h) i = (f i).evaluate h
  | 0, _, _, i => i.elim0
  | m + 1, α, f, i => by
    simp only [runFin, evaluate_bind, evaluate_pure]
    refine Fin.cases rfl (fun j => ?_) i
    exact runFin_eval h (α := fun k : Fin m => α k.succ) (fun k => f k.succ) j

/-- The honest session prover as a Lean definition (`KVSession.proveHonest`). It is not shown to
match KV-Prove's implementation; for example it draws one random string, releases every stack
before any turn, and knows every prompt and output up front. Steps:
1. Draws the public random string `drawString S.randomString`.
2. Commits & releases the model `N` once (`modelRel`), producing the single shared `C_W`.
3. For each turn `t : Fin T`, commits & releases turn `t`'s incremental KV block once (`kvRels t`),
   producing `C_kv[t]`.
4. For each turn `t : Fin T`, builds turn `t`'s `(t + 2)`-stack batch proof and client slot opening
   using `modelRel` and `kvRels 0 .. t` (via `MultiStackProtocol.proveFromRels`), producing `SessionProof T`. -/
def proveHonest (P : S.HonestProver) : DeterministicOracleAlgorithm (Commitment × SessionProof T) := do
  let string ← drawString S.randomString
  let modelRel ← S.modelPart.release string P.modelCommitter
  let kvRels ← releaseFin fun t : Fin T => (S.kvPart t).release string (P.kvCommitter t)
  let turnFiles ← runFin (α := fun t : Fin T => MultiStackFiles (t.val + 2)) fun t : Fin T => do
    let rels : Fin (t.val + 2) → Release S.Name :=
      fun i => Fin.cases modelRel (fun j => kvRels ⟨j.val, by omega⟩) i
    let filesOf ← (S.turnProto t).proveFromRels rels (P.turnProver t) (P.names t)
    pure (filesOf (P.slot t))
  pure (modelRel.commitment,
    { kvCommitments := fun t => (kvRels t).commitment
      prompts := P.prompts
      outputs := P.outputs
      files := turnFiles })

/-- `KVSession.multiTurn_complete_whereFound` (conditional: `P : S.HonestProver` carries the
assumed per-stack and per-turn acceptance, and `S` carries #50's `KVSession` hypotheses).
At every hash function `h` where PoW searches succeed (`SearchesFind h`),
running `S.proveHonest P` produces `(C_W, π)` such that:
1. `C_W` is the exact commitment to the honest model `P.N`,
2. For every turn `t : Fin T`, `π.kvCommitments t` is the exact commitment to the incrementally
   computed KV block `honestKVBlocks S.turnLen P.N ... t`,
3. `S.verifySession C_W π` accepts (`= true`), and
4. every turn's incremental KV-cached evaluation `turnTap` equals FlashProve 2's full-conversation
   `P.N.run S.greatest` on `histOf ... t ++ turnText.take (j + 1)`. This conjunct is the functional
   identity `honestKVBlocks_evalTurn_eq_fullRun`; it does not depend on the protocol. -/
theorem multiTurn_complete_whereFound (P : S.HonestProver) (h : Hash) (hFind : SearchesFind h) :
    let out := (S.proveHonest P).evaluate h
    out.1 = (S.modelPart.commit S.randomString P.N P.modelCommitter.randomness).evaluate h ∧
    (∀ t : Fin T, out.2.kvCommitments t =
      ((S.kvPart t).commit S.randomString
        (honestKVBlocks S.turnLen P.N (fun j => P.prompts j ++ P.outputs j) t)
        (P.kvCommitter t).randomness).evaluate h) ∧
    (S.verifySession out.1 out.2).evaluate h = true ∧
    (∀ t : Fin T, ∀ j < (P.prompts t ++ P.outputs t).length,
      let texts := fun k => P.prompts k ++ P.outputs k
      let K := honestKVBlocks S.turnLen P.N texts
      let L := P.N.layers.length
      let B := (P.N.layers.take L).flatten.length
      (P.N.run S.greatest).logits (histOf texts t.val ++ (texts t).take (j + 1)) =
        scheme.logits P.N.ends (turnTap P.N S.greatest (offsetOf S.turnLen t.val)
          (spliceCache B S.turnLen K t.val) (texts t) L j).1 ∧
      (P.N.run S.greatest).saturated (histOf texts t.val ++ (texts t).take (j + 1)) =
        (turnTap P.N S.greatest (offsetOf S.turnLen t.val)
          (spliceCache B S.turnLen K t.val) (texts t) L j).2) := by
  intro out
  set string := (drawString S.randomString).evaluate h
  set modelRel := (S.modelPart.release string P.modelCommitter).evaluate h
  set kvRels : Fin T → Release S.Name := fun t => ((S.kvPart t).release string (P.kvCommitter t)).evaluate h
  have hKvRelsEq : (releaseFin fun t : Fin T => (S.kvPart t).release string (P.kvCommitter t)).evaluate h = kvRels := by
    funext t; exact releaseFin_eval h _ t
  have hOut1 : out.1 = modelRel.commitment := by
    simp only [out, proveHonest, evaluate_bind, evaluate_pure]; rfl
  have hOutKV : ∀ t : Fin T, out.2.kvCommitments t = (kvRels t).commitment := fun t => by
    simp only [out, proveHonest, evaluate_bind, evaluate_pure]
    exact congrArg Release.commitment (congrFun hKvRelsEq t)
  have hOutPrompts : out.2.prompts = P.prompts := by
    simp only [out, proveHonest, evaluate_bind, evaluate_pure]
  have hOutOutputs : out.2.outputs = P.outputs := by
    simp only [out, proveHonest, evaluate_bind, evaluate_pure]
  have hOutFiles : ∀ t : Fin T,
      out.2.files t = ((S.turnProto t).proveFromRels
        (fun i => Fin.cases modelRel (fun j => kvRels ⟨j.val, by omega⟩) i)
        (P.turnProver t) (P.names t)).evaluate h (P.slot t) := fun t => by
    have hstep1 : out.2.files t =
        ((runFin (α := fun t' : Fin T => MultiStackFiles (t'.val + 2)) fun t' : Fin T => do
          let rels : Fin (t'.val + 2) → Release S.Name :=
            fun i => Fin.cases modelRel
              (fun j => ((releaseFin fun k => (S.kvPart k).release string (P.kvCommitter k)).evaluate h) ⟨j.val, by omega⟩) i
          let filesOf ← (S.turnProto t').proveFromRels rels (P.turnProver t') (P.names t')
          pure (filesOf (P.slot t'))).evaluate h) t := by
      simp only [out, proveHonest, evaluate_bind, evaluate_pure]; rfl
    rw [hstep1, runFin_eval]
    simp only [evaluate_bind, evaluate_pure, hKvRelsEq]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hOut1, ← P.modelSecretEq]
    exact Committed.release_commitment h S.modelPart S.randomString P.modelCommitter
  · intro t
    rw [hOutKV t, ← P.kvSecretEq t]
    exact Committed.release_commitment h (S.kvPart t) S.randomString (P.kvCommitter t)
  · unfold verifySession
    rw [verifyFin_evaluate]
    intro t
    have hTurnHC : (S.turnProto t).HonestComplete (P.turnCommitters t) (P.turnProver t) (P.slot t) :=
      ⟨fun i => Fin.cases (motive := fun i => CommittedHonestComplete ((S.turnProto t).stack i) S.randomString (P.turnCommitters t i))
          P.modelComplete (fun j => P.kvComplete ⟨j.val, by omega⟩) i,
       P.turnComplete t⟩
    have hCore := ((S.turnProto t).proveFromRels_verify_whereFound
      (P.turnCommitters t) (P.turnProver t) (P.names t) hTurnHC h hFind).2
    let relsTarget : Fin (t.val + 2) → Release S.Name :=
      fun i => Fin.cases (motive := fun _ => Release S.Name) modelRel (fun j => kvRels ⟨j.val, by omega⟩) i
    have hRelsEq : (fun i : Fin (t.val + 2) =>
        (((S.turnProto t).stack i).release string (P.turnCommitters t i)).evaluate h) = relsTarget := by
      funext i
      refine Fin.cases rfl (fun j => rfl) i
    have hCsEq : turnCommits out.1 out.2.kvCommitments t = fun i => (relsTarget i).commitment := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [relsTarget, turnCommits_zero, hOut1]
      · simp [relsTarget, turnCommits_succ, hOutKV]
    rw [hCsEq, hOutPrompts, hOutOutputs, hOutFiles t, ← P.seatPromptEq t, ← P.seatOutputEq t]
    have hCong : ∀ r₁ r₂ : Fin (t.val + 2) → Release S.Name, r₁ = r₂ →
        ((S.turnProto t).verify (fun i => (r₁ i).commitment)
          ((P.turnProver t).seat (P.slot t)).prompt ((P.turnProver t).seat (P.slot t)).output
          (((S.turnProto t).proveFromRels r₁ (P.turnProver t) (P.names t)).evaluate h (P.slot t))).evaluate h = true →
        ((S.turnProto t).verify (fun i => (r₂ i).commitment)
          ((P.turnProver t).seat (P.slot t)).prompt ((P.turnProver t).seat (P.slot t)).output
          (((S.turnProto t).proveFromRels r₂ (P.turnProver t) (P.names t)).evaluate h (P.slot t))).evaluate h = true :=
      fun _ _ e hok => e ▸ hok
    exact hCong _ _ hRelsEq hCore
  · intro t j hj
    have hEq := (honestKVBlocks_evalTurn_eq_fullRun S.turnLen P.N S.greatest
      (fun k => P.prompts k ++ P.outputs k) P.lenOk t).2 j hj
    exact ⟨hEq.1, hEq.2.1⟩

/-- Corollary (`KVSession.multiTurn_complete_under_endRule`): under the same hypotheses and
FlashProve 2's `endRule.on h`, `S.verifySession` accepts `S.proveHonest P` for every `h : Hash`. -/
theorem multiTurn_complete_under_endRule (P : S.HonestProver) (h : Hash) :
    let out := (S.proveHonest P).evaluate (endRule.on h)
    out.1 = (S.modelPart.commit S.randomString P.N P.modelCommitter.randomness).evaluate (endRule.on h) ∧
    (∀ t : Fin T, out.2.kvCommitments t =
      ((S.kvPart t).commit S.randomString
        (honestKVBlocks S.turnLen P.N (fun j => P.prompts j ++ P.outputs j) t)
        (P.kvCommitter t).randomness).evaluate (endRule.on h)) ∧
    (S.verifySession out.1 out.2).evaluate (endRule.on h) = true := by
  have hAll := S.multiTurn_complete_whereFound P (endRule.on h) (searchesFind_on h)
  exact ⟨hAll.1, hAll.2.1, hAll.2.2.1⟩

/-- `KVSession.multiTurn_complete_rom`: under the same hypotheses, over `uniformRandomOracle`,
`S.proveHonest P` fails `S.verifySession` with probability at most `1 / 2^250` (for all `T` turns
together; the bound does not depend on `T`). -/
theorem multiTurn_complete_rom (P : S.HonestProver) :
    Prob (do
      let out ← (S.proveHonest P).asExperimentStep
      (S.verifySession out.1 out.2).asExperimentStep)
      {b | b = false} ≤ 1 / 2 ^ 250 := by
  let alg : DeterministicOracleAlgorithm Bool := do
    let out ← S.proveHonest P
    S.verifySession out.1 out.2
  have hStep : (do
      let out ← (S.proveHonest P).asExperimentStep
      (S.verifySession out.1 out.2).asExperimentStep) =
      alg.asExperimentStep := by
    have hBind : ∀ {α β : Type} (a : DeterministicOracleAlgorithm α) (f : α → DeterministicOracleAlgorithm β),
        (a >>= f).asExperimentStep = a.asExperimentStep.bind fun x => (f x).asExperimentStep := by
      intro α β a f
      induction a with
      | done x => rfl
      | query q k ih =>
        show RandomizedOracleAlgorithm.query q (fun d => (k d >>= f).asExperimentStep) =
          RandomizedOracleAlgorithm.query q (fun d => (k d).asExperimentStep.bind fun x => (f x).asExperimentStep)
        exact congrArg _ (funext fun d => ih d)
    exact (hBind _ _).symm
  rw [hStep]
  refine prob_false_le_of_searchesFind alg fun h hFind => ?_
  simp only [alg, evaluate_bind]
  exact (S.multiTurn_complete_whereFound P h hFind).2.2.1

end KVSession

end KVSound

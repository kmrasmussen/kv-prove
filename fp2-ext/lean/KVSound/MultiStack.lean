-- SPDX-License-Identifier: Apache-2.0
/-
KVSound/MultiStack.lean:
Generalizes FlashProve 2's 2-stack compiler ROM soundness (`Face/Compiler.lean`,
`FaceProof/RoundBatch.lean`, `FaceProof/RoundGame.lean`, `FaceProof/RoundSound.lean`)
to an arbitrary number `n : ℕ` of committed stacks `stacks : (i : Fin n) → Committed Name (Secret i)`.

Reuses FlashProve 2's actual compiled ROM machinery directly — zero `sorry`, zero custom axioms:
- `Committed`, `Committed.check`, `Committed.extractor`, `Committed.commit` (`Face/Compiler.lean`)
- `check_linked`, `LinkForm` (`FaceProof/RoundLink.lean`)
- `Family.fair` (`FaceProof/RoundFair.lean`)
- `fair_prob_le`, `Ended`, `reach_asks`, `sumL_reach` (`FaceProof/RoundGame.lean`)
- `Ended.extractor`, `Proof.commit_binds` (`FaceProof/RoundBind.lean`)
- `SealedAt`, `sealedAt`, `sealed_stable` (`FaceProof/RoundSeal.lean`)
- `Z.start_sound`, `eq_of_starts`, `first_take`, `first_digAt`, `dataAt_stable`, `namedAt_stable` (`FaceProof/RoundFamily.lean`)
- `rest_sealed` (`FaceProof/RoundSound.lean`)
-/
import FaceProof.RoundSound

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace KVSound
open VerifiableInference FlashProve.Compiler HashCore.Game
open HashCore hiding Bytes
open MeasureTheory

/-! ## 1. Multi-commitment collision error and `gameN` -/

/-- Collision bound from `fair_prob_le` with `k` extra digest places per query and `N` total queries. -/
def multiCollisionError (k N : ℕ) : ℝ≥0∞ :=
  ((((k + 11) * (N * (N + 1) / 2) : ℕ) : ℝ≥0∞) / 2 ^ 256)

theorem multiCollisionError_five (n : ℕ) : multiCollisionError 5 (n + 1) = collisionError n :=
  collision_eq n

/-- Concatenates the 32-byte digests of a list of commitments into one even-length query string. -/
def commitBytes : List Commitment → Bytes
  | [] => []
  | c :: cs => (digOfDigest c).bytes ++ commitBytes cs

theorem commitBytes_length (cs : List Commitment) : (commitBytes cs).length = 32 * cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [commitBytes, Dig.length_bytes, ih]; omega

theorem use_commitBytes (cs : List Commitment) : use (commitBytes cs) = 0 :=
  use_even ⟨16 * cs.length, by rw [commitBytes_length]; omega⟩

theorem digAt_commitBytes : ∀ (cs : List Commitment) (i : ℕ) (hi : i < cs.length),
    digAt (commitBytes cs) (32 * i) = digOfDigest cs[i]
  | c :: cs, 0, _ => by
    have := Game.digAt_eq [] (commitBytes cs) (digOfDigest c) (n := 0) rfl
    simpa [commitBytes] using this
  | c :: cs, i + 1, hi => by
    have ih := digAt_commitBytes cs i (by simpa using hi)
    have hlen : (digOfDigest c).bytes.length = 32 := Dig.length_bytes _
    unfold digAt at ih ⊢
    simp only [commitBytes, List.getElem_cons_succ]
    rw [List.drop_append, hlen, show 32 * (i + 1) - 32 = 32 * i by omega,
      List.drop_eq_nil_of_le (by omega), List.nil_append]
    exact ih

/-- Generalization of `FlashProve.Compiler.game₂` to any finite list of commitments `coms : C → List Commitment`
(up to `m` commitments) and any extra-places bound `k`. Only ONE silent dummy query is inserted between
`committer` and `second`, so every commitment `d ∈ coms c` is seen in `places X` simultaneously. -/
theorem gameN {C β γ State ρ : Type} (coms : C → List Commitment) {m k : ℕ}
    (hlen : ∀ c, (coms c).length ≤ m)
    {X : Bytes → List Dig} (few : ∀ x, (X x).length ≤ k)
    (zero_places : ∀ x, use x = 0 → ∀ i < m, digAt x (32 * i) ∈ X x)
    {Φ Ψ : _root_.HashCore.Game.Fn → Log → ℝ≥0∞} {B : ℝ≥0∞}
    (fair : FairMean Φ Ψ) (bound : ∀ g L, sumL (Ψ g) L ≤ B) (T : Set _root_.HashCore.Game.Fn)
    {cq pq V : ℕ}
    {committer : Alg (C × State)} {second : State → Alg γ} {third : C → γ → DeterministicOracleAlgorithm β}
    {res : C → QueryLog → γ → β → ρ} {E : Set ρ}
    (hc : committer.QueryBound cq) (hp : ∀ s, (second s).QueryBound pq)
    (hv : ∀ c v, (third c v).asExperimentStep.QueryBound V)
    (cover : ∀ h c log v H,
      Good X H → Of (fn h) H → Logged h H (asks h (third c v)) →
      (∀ (φ : Log → ℝ≥0∞) (top : ℝ≥0∞) (w : Bytes → ℝ≥0∞), (∀ τ, φ τ ≤ top) →
        (∀ τ, use (site τ) ≠ 2 ∧ use (site τ) ≠ 44 → φ τ = 0) →
        (∀ τ, τ <:+ H → φ τ ≤ w (site τ)) →
        sumL φ H ≤ ((cq + pq : ℕ) : ℝ≥0∞) * top + ((asks h (third c v)).map w).sum) →
      (∀ d ∈ coms c, Ended X (cq + pq) h d log (asks h (third c v)) H) →
      short (fn h) ∉ T →
      res c log v ((third c v).evaluate h) ∈ E →
      1 ≤ sumL (Φ (short (fn h))) H) :
    Prob (committer.withQueryLog.bind fun a => (second a.1.2).bind fun v =>
        (third a.1.1 v).asExperimentStep.bind fun r => .done (res a.1.1 a.2 v r)) E
      ≤ ∫⁻ h, (if short (fn h) ∈ T then 1 else 0) ∂μ + (multiCollisionError k (cq + pq + V + 1) + B) := by
  let a' : Alg ρ := committer.withQueryLog.bind fun a =>
    .query (bitsOfBytes (commitBytes (coms a.1.1))) fun _ =>
      (second a.1.2).bind fun v => (third a.1.1 v).asExperimentStep.bind fun r => .done (res a.1.1 a.2 v r)
  refine le_trans (le_of_eq (lintegral_congr fun h => ?_) : _ ≤ Prob a' E) ?_
  · refine congrArg (eventProbability · E) (run_congr (fun _ => ?_) _)
    rfl
  have cut : ∀ h r ys, Reach h a' [] r ys → ∃ c st log v xs zs u,
      Reach h committer [] (c, st) xs ∧ preimage log = preAt (logOf h xs) ∧
      Reach h (second st) (bitsOfBytes (commitBytes (coms c)) :: xs) v zs ∧
      Reach h (third c v).asExperimentStep zs u ys ∧
      r = res c log v u := fun h r ys e => by
    obtain ⟨⟨⟨c, st⟩, log⟩, xs, e1, e⟩ := reach_bind e
    obtain ⟨v, zs, e2, e⟩ := reach_bind (a := second st) e
    obtain ⟨u, ws, e3, rfl, rfl⟩ := reach_bind e
    obtain ⟨e1, e0⟩ := reach_log e1
    exact ⟨c, st, log, v, xs, zs, u, e1, by rw [← preimage_eq, e0]; simp, e2, e3, rfl⟩
  unfold multiCollisionError
  refine fair_prob_le few fair bound T (fun h r ys e => ?_) fun h r ys e hm nt kg => ?_
  · obtain ⟨c, st, log, v, xs, zs, u, e1, -, e2, e3, -⟩ := cut h r ys e
    have := (e1.bound hc).2; have := (e2.bound (hp _)).2; have := (e3.bound (hv _ _)).2
    simp only [List.length_cons, List.length_nil] at *; omega
  · obtain ⟨c, st, log, v, xs, zs, u, e1, e0, e2, e3, rfl⟩ := cut h r ys e
    obtain ⟨rfl, lg, ac⟩ := reach_asks _ _ e3
    have s1 := suffix_logOf (h := h) (reach_suffix e2)
    rw [logOf_bytes] at s1
    have s2 := s1.trans (suffix_logOf (h := h) (reach_suffix e3))
    have hacc : ∀ (φ : Log → ℝ≥0∞) (top : ℝ≥0∞) (w : Bytes → ℝ≥0∞), (∀ τ, φ τ ≤ top) →
        (∀ τ, use (site τ) ≠ 2 ∧ use (site τ) ≠ 44 → φ τ = 0) →
        (∀ τ, τ <:+ logOf h ys → φ τ ≤ w (site τ)) →
        sumL φ (logOf h ys) ≤ ((cq + pq : ℕ) : ℝ≥0∞) * top + ((asks h (third c v)).map w).sum := fun φ top w t z p => by
      rw [Nat.cast_add, add_mul]
      refine (ac φ w p).trans (add_le_add ((sumL_reach t (hp _) e2).trans (add_le_add ?_ le_rfl)) le_rfl)
      have first : sumL φ (logOf h xs) ≤ cq * top := by simpa [logOf, mkLog, sumL] using sumL_reach t hc e1
      rw [logOf_bytes, push]
      split
      · exact first
      · rw [sumL, z _ (by
          simp only [site, List.headD_cons]
          rw [use_commitBytes]; omega), zero_add]; exact first
    refine cover h c log v _ kg (of_logOf ys) lg hacc (fun d md => ⟨kg, of_logOf ys, lg, ⟨_, (suffix_push _ _ _).trans s2, e0, fun y q => ?_⟩,
      hacc⟩) nt hm
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 md
    have pl : digOfDigest (coms c)[i] ∈ places X (commitBytes (coms c)) := by
      rw [← digAt_commitBytes (coms c) i hi]
      exact extra_mem (zero_places _ (use_commitBytes _) i (lt_of_lt_of_le hi (hlen c)))
    have q' := kg.mem_of_seen s2 q (seen_place ((of_logOf xs).mem_push _) pl)
    have k' := kg.mono s2
    unfold push at q' k'
    split at q'
    · exact q'
    · next n =>
      rw [if_neg n] at k'
      refine (List.mem_cons.1 q').resolve_left fun z => k'.2.1 (Finset.mem_union_left _ ?_)
      rw [← (Prod.mk.inj z).2]; exact List.mem_toFinset.2 pl

/-! ## 2. Sequential checking and serialization of `n` committed stacks -/

section StackHelpers
variable {Name : Type}

/-- Runs `m` checks indexed by `Fin m` in order, collecting their `Link`s. -/
def checkFin : ∀ {m : ℕ}, (Fin m → Check (Link Name)) → Check (Fin m → Link Name)
  | 0, _ => pure Fin.elim0
  | m + 1, f => do
      let hd ← f 0
      let tl ← checkFin (fun i : Fin m => f i.succ)
      pure (Fin.cons hd tl)

theorem checkFin_does {h : Hash} {H : Log} : ∀ {m : ℕ} {f : Fin m → Check (Link Name)}
    {links : Fin m → Link Name} {qs : List Bytes},
    Check.Does h (checkFin f) links qs → Logged h H qs →
    ∃ q : Fin m → List Bytes,
      (∀ i : Fin m, Check.Does h (f i) (links i) (q i) ∧ Logged h H (q i)) ∧
      ∀ w : Bytes → ℝ≥0∞, (qs.map w).sum = ∑ i : Fin m, ((q i).map w).sum
  | 0, _, _, _, run, _ => by
    obtain ⟨_, rfl⟩ := Check.does_pure.1 run
    exact ⟨Fin.elim0, fun i => i.elim0, fun _ => by simp⟩
  | m + 1, f, links, qs, run, lg => by
    unfold checkFin at run
    rw [Check.does_bind] at run
    obtain ⟨hd, q0, qrest, r0, run, rfl⟩ := run
    rw [Check.does_bind] at run
    obtain ⟨tl, q1, q2, r1, r2, rfl⟩ := run
    obtain ⟨el, rfl⟩ := Check.does_pure.1 r2
    subst el
    simp only [List.append_nil, logged_append] at lg ⊢
    obtain ⟨qtl, htl, hsum⟩ := checkFin_does r1 lg.2
    refine ⟨Fin.cons q0 qtl, fun i => Fin.cases ⟨r0, lg.1⟩ htl i, fun w => ?_⟩
    rw [List.map_append, List.sum_append, hsum w, Fin.sum_univ_succ]
    rfl

/-- Concatenates the 96-byte statements of `m` checked stack links. -/
def stackStatements : ∀ {m : ℕ}, (Fin m → Link Name) → Bytes
  | 0, _ => []
  | m + 1, links => (links 0).statement ++ stackStatements (fun i : Fin m => links i.succ)

/-- Concatenates the copy tree roots of `m` checked stack links. -/
def stackRoots : ∀ {m : ℕ}, (Fin m → Link Name) → List (Name × TreeShape × Bytes)
  | 0, _ => []
  | m + 1, links => (links 0).roots ++ stackRoots (fun i : Fin m => links i.succ)

theorem stackStatements_length : ∀ {m : ℕ} {links : Fin m → Link Name},
    (∀ i, (links i).statement.length = 96) → (stackStatements links).length = 96 * m
  | 0, _, _ => by simp [stackStatements]
  | m + 1, links, hl => by
    simp only [stackStatements, List.length_append, hl 0, stackStatements_length (fun i => hl i.succ)]
    omega

theorem stackStatements_split : ∀ {m : ℕ} {links : Fin m → Link Name}
    {cs : Fin m → Commitment} {head names : Fin m → Dig},
    (∀ i, (links i).statement = digestBytes (cs i) ++ (head i).bytes ++ (names i).bytes) →
    ∀ i : Fin m, ∃ pre suf : Bytes,
      pre.length = 96 * i.val + 32 ∧
      stackStatements links = pre ++ ((head i).bytes ++ ((names i).bytes ++ suf))
  | 0, _, _, _, _, _, i => i.elim0
  | m + 1, links, cs, head, names, he, i => by
    have hl : ∀ j : Fin (m + 1), (links j).statement.length = 96 := fun j => by
      have lc : (digestBytes (cs j)).length = 32 := length_littleEndian _ _
      rw [he j, List.length_append, List.length_append, lc, Dig.length_bytes, Dig.length_bytes]
    refine Fin.cases ?_ (fun j => ?_) i
    · have lc0 : (digestBytes (cs 0)).length = 32 := length_littleEndian _ _
      refine ⟨digestBytes (cs 0), stackStatements (fun k : Fin m => links k.succ),
        by simp [lc0], ?_⟩
      simp [stackStatements, he 0, List.append_assoc]
    · obtain ⟨pre, suf, hpre, hsplit⟩ :=
        stackStatements_split (links := fun k => links k.succ) (cs := fun k => cs k.succ)
          (head := fun k => head k.succ) (names := fun k => names k.succ) (fun k => he k.succ) j
      refine ⟨(links 0).statement ++ pre, suf, by simp [hl 0, hpre]; omega, ?_⟩
      simp [stackStatements, hsplit, List.append_assoc]

theorem stackRoots_regular : ∀ {m : ℕ} {links : Fin m → Link Name},
    (∀ i, ∀ e ∈ (links i).roots, e.2.1.Regular) →
    ∀ e ∈ stackRoots links, e.2.1.Regular
  | 0, _, _, _, he => nomatch he
  | m + 1, links, hr, e, he => by
    rcases List.mem_append.1 he with h0 | htl
    · exact hr 0 e h0
    · exact stackRoots_regular (fun i => hr i.succ) e htl

theorem oraclesAt_stackRoots {H : Log} : ∀ {m : ℕ} {links : Fin m → Link Name}
    {nameOf : Fin m → Name} {shapeOf : Fin m → TreeShape} {rootOf : Fin m → Bytes}
    {oracleOf : Fin m → Oracle},
    (∀ i, (links i).roots = [(nameOf i, shapeOf i, rootOf i)]) →
    (∀ i, oracleAt H (shapeOf i) (Dig.ofBytes (rootOf i)) = oracleOf i) →
    oraclesAt H (stackRoots links) = List.ofFn fun i : Fin m => (nameOf i, oracleOf i)
  | 0, _, _, _, _, _, _, _ => rfl
  | m + 1, links, nameOf, shapeOf, rootOf, oracleOf, hr, ho => by
    simp only [stackRoots, hr 0, List.singleton_append, oraclesAt, List.map_cons, ho 0, List.ofFn_succ]
    congr 1
    exact oraclesAt_stackRoots (fun i => hr i.succ) (fun i => ho i.succ)

end StackHelpers

/-! ## 3. Multi-stack protocol definition and verifier -/

/-- Proof files for an `n`-stack batch proof: per-stack `(weightsFile, namesFile)`,
plus the batch proof and the client's slot opening. -/
structure MultiStackFiles (n : ℕ) where
  stackFiles : Fin n → Bytes × Bytes
  batch : Bytes
  client : Bytes

/-- A FlashProve 2 compiled protocol parameterized by an arbitrary number `n : ℕ` of committed stacks. -/
structure MultiStackProtocol (n : ℕ) (Secret : Fin n → Type) where
  Name : Type
  Outcome : Type
  [names : DecidableEq Name]
  randomString : List Bytes
  stack : ∀ i : Fin n, Committed Name (Secret i)
  configuration : Bytes
  label : String
  slots : ℕ
  prompts : PromptForm
  rounds : List Bytes → Bytes → (Fin n → Bytes × Bytes) → Rounds Name Outcome
  maskLength : Outcome → ℕ
  holds : Bool → Outcome → ℕ → Bytes → Option Bytes → List Token → List Token → Bool

attribute [instance] MultiStackProtocol.names

namespace MultiStackProtocol
variable {n : ℕ} {Secret : Fin n → Type} (P : MultiStackProtocol n Secret)

/-- Offset where `stackStatements links` begins inside `firstInput P.label statement`. -/
def batchAt : ℕ := 36 + (labelBytes P.label).length + P.configuration.length

/-- Checks all `n` committed stacks sequentially via FlashProve 2's `Committed.check`. -/
def checkStacks (string : List Bytes) (cs : Fin n → Commitment)
    (files : Fin n → Bytes × Bytes) : Check (Fin n → Link P.Name) :=
  checkFin fun i => (P.stack i).check string (cs i) (files i).1 (files i).2 none

/-- The batch proof check behind the `n` committed stack checks. -/
def batchRest (string : List Bytes) (file : Bytes) (links : Fin n → Link P.Name) :
    Check (Bytes × P.Outcome) :=
  Reading.whole file do
    let options ← read 2
    let slotsRoot ← read 32
    let free ← read 32
    let statement := P.configuration ++ stackStatements links ++ options ++ slotsRoot ++ free
    let rounds := P.rounds string options (fun i => (links i).data)
    pure (slotsRoot, ← rounds.start P.label statement (stackRoots links))

/-- Checks the random string, all `n` committed stacks, and the batch proof. -/
def checkBatch (cs : Fin n → Commitment) (files : MultiStackFiles n) :
    Check (Bytes × P.Outcome) := do
  let string ← drawString P.randomString
  let links ← P.checkStacks string cs files.stackFiles
  P.batchRest string files.batch links

/-- The client's slot opening check (identical to FlashProve 2's `Protocol.clientRest`). -/
def clientRest (textOnly : Bool) (prompt output : List Token)
    (clientFile : Bytes) (batch : Bytes × P.Outcome) : Check Unit :=
  Reading.whole clientFile do
    let form ← read 1
    let slot ← read 4
    let otherSeals ← read 64
    let salt ← read 40
    let masks ← read (P.maskLength batch.2)
    let (replySeal, replyMask) ← (if form = [0] then do
        let salt ← read 40
        let mask ← read 20
        pure (← hash (tagged 23 (salt ++ mask)), some mask)
      else do
        guard (textOnly ∧ form = [1])
        pure (← read 32, none))
    let head := P.prompts.head prompt
    let text := P.prompts.text prompt
    let requestSeal ← hash (tagged 6 (salt ++ masks ++ head ++ replySeal ++ wordBytes text ++ wordBytes output))
    checkPaths P.slots batch.1 [(number slot, ← hash (tagged 22 (requestSeal ++ otherSeals)))]
    guard (P.holds textOnly batch.2 (number slot) masks replyMask prompt output)

/-- Full client check: batch + client slot opening. -/
def checkClient (textOnly : Bool) (cs : Fin n → Commitment) (prompt output : List Token)
    (files : MultiStackFiles n) : Check Unit := do
  let batch ← P.checkBatch cs files
  P.clientRest textOnly prompt output files.client batch

/-- Full deterministic verifier decision for an `n`-stack proof. -/
def verify (cs : Fin n → Commitment) (prompt output : List Token)
    (files : MultiStackFiles n) : DeterministicOracleAlgorithm Bool := do
  pure (← (P.checkClient false cs prompt output files).run).isSome

/-- What a batch enforces at each slot over ALL `n` extracted secrets. -/
abbrev Goal : Type := (∀ i : Fin n, Secret i) → P.Outcome → ℕ → Sealed → Prop

def replyGoal (claim : (∀ i : Fin n, Secret i) → List Token → List Token → Prop) : P.Goal :=
  fun secrets outcome slot sealed =>
    ∀ prompt, P.prompts.sealed prompt = sealed.prompt →
      P.holds false outcome slot sealed.masks sealed.replyMask prompt sealed.output →
        claim secrets prompt sealed.output

/-! ## 4. Round-by-round soundness and regularity for `n` stacks -/

structure RoundByRound (extract : ∀ i : Fin n, Oracle → Option (Secret i))
    (goal : P.Goal) (error : Errors) where
  Good : List Bytes → Prop
  Fixes : ∀ i : Fin n, List Bytes → Bytes × Bytes → Oracle → Secret i → Prop
  Separates : Fin n → Oracle → Bytes → Prop
  sampleError : Fin n → ℝ≥0∞
  sample : ∀ i : Fin n, (P.stack i).Samples (Separates i) (sampleError i)
  stackErrors : Fin n → Bytes → List ℝ≥0∞
  batchErrors : Bytes → List ℝ≥0∞
  string : chance P.randomString (¬ Good ·) ≤ error.string
  total : ∀ (os : Fin n → Bytes) (ob : Bytes),
    (∑ i : Fin n, (sampleError i + (stackErrors i (os i)).sum)) + (batchErrors ob).sum ≤ error.total
  ties : ∀ i : Fin n, ∀ string, Good string → ∀ anchor point,
    (P.stack i).anchor.2.Holds anchor → point.length = 32 → Separates i anchor point →
    (P.stack i).TiesAt string (stackErrors i)
      (fun anchor data copy => ∃ s ∈ extract i anchor, Fixes i string data copy s) anchor point
  batch : ∀ string, Good string → ∀ options (datas : Fin n → Bytes × Bytes) (copies : Fin n → Oracle)
    (slots : ℕ → Sealed),
    (∀ i : Fin n, (P.stack i).copy.2.Holds (copies i)) →
    (P.rounds string options datas).Enforces
      (fun outcome => ∀ secrets : (∀ i : Fin n, Secret i),
        (∀ i : Fin n, Fixes i string (datas i) (copies i) (secrets i)) →
        ∀ slot < P.slots, goal secrets outcome slot (slots slot))
      (List.ofFn fun i : Fin n => ((P.stack i).copy.1, copies i)) (batchErrors options)

/-- All `2n + 1` protocol labels: the batch label, plus `(label, sampleLabel)` for each stack. -/
def allLabels : List String :=
  P.label :: (List.finRange n).flatMap fun i => [(P.stack i).label, (P.stack i).sampleLabel]

structure RoundByRound.Regular {extract goal error}
    (S : P.RoundByRound extract goal error) : Prop where
  stackReg : ∀ i : Fin n, (P.stack i).Regular error.round (S.stackErrors i)
  sample : ∀ i : Fin n, S.sampleError i ≤ error.round
  batch : ∀ string options datas,
    (P.rounds string options datas).Regular error.round (S.batchErrors options) 0 0
  masks : ∃ short long, ∀ options, ∃ length ∈ [short, long], ∀ string datas oracles,
    (P.rounds string options datas).Enforces (P.maskLength · = length) oracles []
  words : ∃ Fits, P.prompts.Parses Fits ∧ ∀ textOnly outcome slot masks replyMask prompt output,
    P.holds textOnly outcome slot masks replyMask prompt output → Fits prompt ∧
      ∀ word ∈ (P.prompts.text prompt).length :: output.length :: P.prompts.text prompt ++ output,
        word < 2 ^ 32
  label : ShortLabel P.label
  labels : P.allLabels.Nodup
  pieces : ∀ piece ∈ P.randomString, piece.length ≤ 62

/-! ## 5. `clientRest` lemma (reusing FlashProve 2's `SealedAt`) -/

theorem clientRest_sealed {X : Bytes → List Dig} {h : Hash} {H : Log} (good : Good X H)
    {textOnly : Bool} {prompt output : List Token}
    {clientFile root : Bytes} {outcome : P.Outcome} {qs : List Bytes}
    (run : Check.Does h (P.clientRest textOnly prompt output clientFile (root, outcome)) () qs)
    (logged : Logged h H qs) :
    let slot := number ((clientFile.drop 1).take 4)
    Silent qs ∧ slot < P.slots ∧ ∃ masks mask reply verdict,
      P.holds textOnly outcome slot masks mask prompt output ∧
      (textOnly = false → mask = some reply) ∧
      (∀ {Fits}, Words P.prompts Fits prompt output →
        SealedAt P.prompts Fits P.slots (P.maskLength outcome) H (Dig.ofBytes root) slot
          ⟨masks, reply, verdict, P.prompts.sealed prompt, output⟩) := by
  unfold clientRest at run
  rw [Reading.does_whole] at run
  rw [Reading.read_bind] at run
  obtain ⟨form, _, lf, ef, run⟩ := run
  rw [Reading.read_bind] at run
  obtain ⟨slot, _, lslot, rfl, run⟩ := run
  rw [ef, List.drop_left' lf, List.take_left' lslot]
  rw [Reading.read_bind] at run
  obtain ⟨others, _, -, -, run⟩ := run
  rw [Reading.read_bind] at run
  obtain ⟨salt, _, ls, -, run⟩ := run
  rw [Reading.read_bind] at run
  obtain ⟨masks, _, lm, -, run⟩ := run
  rw [Reading.does_bind] at run
  obtain ⟨⟨reply, mask⟩, _, q2, _, r2, run, rfl⟩ := run
  simp only [] at run
  rw [Reading.lift_bind] at run
  obtain ⟨_, run, rfl⟩ := run
  rw [Reading.lift_bind] at run
  obtain ⟨_, run, rfl⟩ := run
  rw [Reading.does_bind] at run
  obtain ⟨_, _, q3, _, paths, run, rfl⟩ := run
  rw [Reading.does_guard] at run
  obtain ⟨holds, -, rfl⟩ := run
  simp only [asks_hash, evaluate_hash, logged_append, logged_cons, logged_nil, and_true, List.append_nil] at logged paths ⊢
  obtain ⟨l2, l6, l22, l3⟩ := logged
  obtain ⟨quiet, path⟩ := checkPaths_down good paths l3 (by simp) (by simp [Dig.length_bytes])
  obtain ⟨lt, path⟩ := path _ List.mem_cons_self
  rw [ofBytes_hash] at path
  have first : Silent q2 ∧ reply.length = 32 ∧ (textOnly = false → mask = some (behind H (Dig.ofBytes reply) 40)) := by
    split at r2
    · rw [Reading.read_bind] at r2
      obtain ⟨salt', _, ls', -, r2⟩ := r2
      rw [Reading.read_bind] at r2
      obtain ⟨mask', _, -, -, r2⟩ := r2
      rw [Reading.lift_bind] at r2
      obtain ⟨_, r2, rfl⟩ := r2
      rw [Reading.does_pure] at r2
      obtain ⟨e, rfl, rfl⟩ := r2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      simp only [asks_hash, evaluate_hash, logged_append, logged_cons, logged_nil, and_true, List.append_nil] at l2 ⊢
      exact ⟨by simp [use_tagged], Dig.length_bytes _, fun _ => by rw [ofBytes_hash, behind_eq good (by omega) l2 ls']⟩
    · rw [Reading.guard_bind] at r2
      obtain ⟨text, r2⟩ := r2
      rw [Reading.read_bind] at r2
      obtain ⟨d, _, ld, -, r2⟩ := r2
      rw [Reading.does_pure] at r2
      obtain ⟨e, rfl, rfl⟩ := r2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨silent_nil, ld, fun h => by simp [h] at text⟩
  refine ⟨by simp [first.1, quiet, use_tagged], lt, masks, mask, _, _, holds, first.2.2, fun w =>
    ⟨prompt, ⟨w, rfl⟩, lm, _, _, salt, Dig.ofBytes reply, ls, path, good.pre l22, ?_, rfl, rfl⟩⟩
  rw [tagged_eq, name_hInput, sealInput]
  dsimp only
  rw [bytes_ofBytes first.2.1]
  exact good.pre l6

/-! ## 6. Label distinctness and `Family` construction for `n` stacks -/

namespace RoundByRound.Regular
variable {P} {extract : ∀ i : Fin n, Oracle → Option (Secret i)} {goal : P.Goal} {error : Errors}
variable {S : P.RoundByRound extract goal error} (K : S.Regular)

def maskLength (options : Bytes) : ℕ := (K.masks.choose_spec.choose_spec options).choose

def tied (_ : S.Regular) (i : Fin n) (string : List Bytes) (anchor : Oracle) (data : Bytes × Bytes) (copy : Oracle) : Prop :=
  ∃ s ∈ extract i anchor, S.Fixes i string data copy s

include K

theorem ties_stack (i : Fin n) (string : List Bytes) (good : S.Good string) :
    (P.stack i).Ties string (S.sampleError i) (S.stackErrors i) (K.tied i string) :=
  Committed.ties_of_samples (S.sample i) (S.ties i string good)

theorem shortStack (i : Fin n) : ShortLabel (P.stack i).label :=
  (K.stackReg i).2.2.2 _ (by simp)

theorem shortSample (i : Fin n) : ShortLabel (P.stack i).sampleLabel :=
  (K.stackReg i).2.2.2 _ (by simp)

/-- Label-distinctness consequences from `K.labels : P.allLabels.Nodup`. -/
theorem label_ne_stack (i : Fin n) : P.label ≠ (P.stack i).label := by
  have h := (List.nodup_cons.1 K.labels).1
  intro he; apply h; rw [he]
  exact List.mem_flatMap.2 ⟨i, List.mem_finRange i, by simp⟩

theorem label_ne_sample (i : Fin n) : P.label ≠ (P.stack i).sampleLabel := by
  have h := (List.nodup_cons.1 K.labels).1
  intro he; apply h; rw [he]
  exact List.mem_flatMap.2 ⟨i, List.mem_finRange i, by simp⟩

theorem stack_disjoint_of_ne {i j : Fin n} (hij : i ≠ j) :
    List.Disjoint [(P.stack i).label, (P.stack i).sampleLabel] [(P.stack j).label, (P.stack j).sampleLabel] := by
  have hpair := (List.nodup_flatMap.1 (List.nodup_cons.1 K.labels).2).2
  have hpw := List.pairwise_iff_getElem.1 hpair
  have hget : ∀ (k : Fin n) (hk : k.val < (List.finRange n).length), (List.finRange n)[k.val]'hk = k :=
    fun k _ => by simp [Fin.ext_iff]
  have hlbl : ∀ (a b : Fin n), a = b →
      [(P.stack a).label, (P.stack a).sampleLabel] = [(P.stack b).label, (P.stack b).sampleLabel] := by
    rintro a _ rfl; rfl
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · have h := hpw i.val j.val (by simp) (by simp) hlt
    simp only [Function.onFun] at h
    rwa [hlbl _ i (hget i _), hlbl _ j (hget j _)] at h
  · have h := hpw j.val i.val (by simp) (by simp) hgt
    simp only [Function.onFun] at h
    rw [hlbl _ j (hget j _), hlbl _ i (hget i _)] at h
    exact h.symm

theorem stack_ne_sample (i j : Fin n) : (P.stack i).label ≠ (P.stack j).sampleLabel := by
  by_cases hij : i = j
  · subst hij
    have h1 := (List.nodup_flatMap.1 (List.nodup_cons.1 K.labels).2).1 i (List.mem_finRange i)
    exact (List.nodup_cons.1 h1).1 ∘ fun e => by simp [e]
  · intro he
    exact K.stack_disjoint_of_ne hij (a := (P.stack i).label) (by simp) (by simp [he])

theorem stack_inj {i j : Fin n} (h : (P.stack i).label = (P.stack j).label) : i = j := by
  by_contra hij
  exact K.stack_disjoint_of_ne hij (a := (P.stack i).label) (by simp) (by simp [h])

theorem sample_inj {i j : Fin n} (h : (P.stack i).sampleLabel = (P.stack j).sampleLabel) : i = j := by
  by_contra hij
  exact K.stack_disjoint_of_ne hij (a := (P.stack i).sampleLabel) (by simp) (by simp [h])

/-- Extra digest places `X` for the `n`-stack protocol. Length is always `≤ 2 * n + 2`. -/
def places (x : Bytes) : List Dig :=
  if use x = 7 then List.ofFn fun i : Fin n => digAt x (P.stack i).rootAt
  else if use x = 9 then [digAt x 4]
  else if use x = 6 then
    [replyAt P.prompts K.words.choose K.masks.choose x,
     replyAt P.prompts K.words.choose K.masks.choose_spec.choose x]
  else if use x = 0 then (List.range n).map fun i => digAt x (32 * i)
  else if Starts P.label x then
    digAt x (P.batchAt + 96 * n + 2) ::
      (List.finRange n).flatMap fun i =>
        [digAt x (P.batchAt + 96 * i.val + 32), digAt x (P.batchAt + 96 * i.val + 64)]
  else match (List.finRange n).find? fun i => decide (Starts (P.stack i).label x) with
    | some i => [digAt x ((P.stack i).at + 2), digAt x ((P.stack i).at + 34)]
    | none => match (List.finRange n).find? fun i => decide (Starts (P.stack i).sampleLabel x) with
      | some i => [digAt x (P.stack i).pointAt]
      | none => []

theorem few (x : Bytes) : (K.places x).length ≤ 2 * n + 2 := by
  unfold places
  split_ifs
  · simp; omega
  · simp
  · simp
  · simp; omega
  · simp only [List.length_cons, List.length_flatMap, List.length_cons, List.length_nil]
    have : ((List.finRange n).map (fun _ : Fin n => 2)).sum = 2 * n := by
      rw [List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]; omega
    simp only [Nat.reduceAdd]
    rw [this]; omega
  · split
    · simp
    · split <;> simp

theorem zero_places (x : Bytes) (u : use x = 0) (i : ℕ) (hi : i < n) :
    digAt x (32 * i) ∈ K.places x := by
  unfold places
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos u]
  exact List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩

theorem nine (y : Bytes) (u : use y = 9) : digAt y 4 ∈ K.places y := by
  simp [places, u]

theorem seven (i : Fin n) (y : Bytes) (u : use y = 7) :
    digAt y (P.stack i).rootAt ∈ K.places y := by
  simp [places, u]

theorem six (options y : Bytes) (u : use y = 6) :
    replyAt P.prompts K.words.choose (K.maskLength options) y ∈ K.places y := by
  have m : K.maskLength options ∈ _ := (K.masks.choose_spec.choose_spec options).choose_spec.1
  rcases List.mem_pair.1 m with e | e <;> simp [places, u, e]

theorem findStack_first (i : Fin n) (st : Bytes) :
    ((List.finRange n).find? fun j => decide (Starts (P.stack j).label (firstInput (P.stack i).label st))) = some i := by
  have hi : i ∈ List.finRange n := List.mem_finRange i
  have hfind : ∃ j, ((List.finRange n).find? fun j =>
      decide (Starts (P.stack j).label (firstInput (P.stack i).label st))) = some j := by
    rw [← Option.isSome_iff_exists, List.find?_isSome]
    exact ⟨i, hi, decide_eq_true (starts_first _ _)⟩
  obtain ⟨j, hj⟩ := hfind
  have hst' := List.find?_some hj
  have hst : Starts (P.stack j).label (firstInput (P.stack i).label st) := of_decide_eq_true hst'
  have heq : j = i := K.stack_inj (eq_of_starts (K.shortStack j) (K.shortStack i) hst)
  rwa [heq] at hj

theorem findStack_sample_none (i : Fin n) (st : Bytes) :
    ((List.finRange n).find? fun j => decide (Starts (P.stack j).label (firstInput (P.stack i).sampleLabel st))) = none := by
  rw [List.find?_eq_none]
  intro j _ h
  exact K.stack_ne_sample j i (eq_of_starts (K.shortStack j) (K.shortSample i) (of_decide_eq_true h))

theorem findSample_first (i : Fin n) (st : Bytes) :
    ((List.finRange n).find? fun j => decide (Starts (P.stack j).sampleLabel (firstInput (P.stack i).sampleLabel st))) = some i := by
  have hi : i ∈ List.finRange n := List.mem_finRange i
  have hfind : ∃ j, ((List.finRange n).find? fun j =>
      decide (Starts (P.stack j).sampleLabel (firstInput (P.stack i).sampleLabel st))) = some j := by
    rw [← Option.isSome_iff_exists, List.find?_isSome]
    exact ⟨i, hi, decide_eq_true (starts_first _ _)⟩
  obtain ⟨j, hj⟩ := hfind
  have hst' := List.find?_some hj
  have hst : Starts (P.stack j).sampleLabel (firstInput (P.stack i).sampleLabel st) := of_decide_eq_true hst'
  have heq : j = i := K.sample_inj (eq_of_starts (K.shortSample j) (K.shortSample i) hst)
  rwa [heq] at hj

theorem not_batch_of_stack (i : Fin n) (st : Bytes) :
    ¬ Starts P.label (firstInput (P.stack i).label st) := fun h =>
  K.label_ne_stack i (eq_of_starts K.label (K.shortStack i) h)

theorem not_batch_of_sample (i : Fin n) (st : Bytes) :
    ¬ Starts P.label (firstInput (P.stack i).sampleLabel st) := fun h =>
  K.label_ne_sample i (eq_of_starts K.label (K.shortSample i) h)

theorem stack_places (i : Fin n) (st : Bytes) :
    digAt (firstInput (P.stack i).label st) ((P.stack i).at + 2) ∈ K.places (firstInput (P.stack i).label st) ∧
    digAt (firstInput (P.stack i).label st) ((P.stack i).at + 34) ∈ K.places (firstInput (P.stack i).label st) := by
  unfold places
  rw [use_firstInput, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (K.not_batch_of_stack i st), K.findStack_first i st]
  simp

theorem sample_place (i : Fin n) (st : Bytes) :
    digAt (firstInput (P.stack i).sampleLabel st) (P.stack i).pointAt ∈ K.places (firstInput (P.stack i).sampleLabel st) := by
  unfold places
  rw [use_firstInput, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (K.not_batch_of_sample i st), K.findStack_sample_none i st, K.findSample_first i st]
  simp

def outcomeClaim (string : List Bytes) (options : Bytes) (datas : Fin n → Bytes × Bytes)
    (copies : Fin n → Oracle) (slots : ℕ → Sealed) (outcome : P.Outcome) : Prop :=
  P.maskLength outcome = K.maskLength options ∧
    ∀ secrets : (∀ i : Fin n, Secret i),
      (∀ i : Fin n, S.Fixes i string (datas i) (copies i) (secrets i)) →
      ∀ slot < P.slots, goal secrets outcome slot (slots slot)

def batchAtSpot (string : List Bytes) (options : Bytes) (datas : Fin n → Bytes × Bytes)
    (copies : Fin n → Oracle) (slots : ℕ → Sealed) : Spot P.Name :=
  ⟨P.Outcome, K.outcomeClaim string options datas copies slots,
    P.rounds string options datas,
    List.ofFn fun i : Fin n => ((P.stack i).copy.1, copies i),
    S.batchErrors options⟩

def batchSpot (string : List Bytes) (L : Log) (x : Bytes) : Spot P.Name :=
  K.batchAtSpot string
    ((x.drop (P.batchAt + 96 * n)).take 2)
    (fun i => dataAt L (digAt x (P.batchAt + 96 * i.val + 32)) (digAt x (P.batchAt + 96 * i.val + 64)))
    (fun i => (P.stack i).namedAt L (digAt x (P.batchAt + 96 * i.val + 64)))
    (sealedAt P.prompts K.words.choose P.slots (K.maskLength ((x.drop (P.batchAt + 96 * n)).take 2)) L
      (digAt x (P.batchAt + 96 * n + 2)))

def spot (string : List Bytes) (L : Log) (x : Bytes) : Spot P.Name :=
  if Starts P.label x then K.batchSpot string L x
  else match (List.finRange n).find? fun i => decide (Starts (P.stack i).label x) with
    | some i => (P.stack i).spot string (S.stackErrors i) (K.tied i string) L x
    | none => match (List.finRange n).find? fun i => decide (Starts (P.stack i).sampleLabel x) with
      | some i => (P.stack i).sampleSpot string (S.sampleError i) (S.stackErrors i) (K.tied i string) L x
      | none => K.batchSpot string L x

def family : Family P.Name where
  X := K.places
  bound := error.round
  start g τ := K.spot (stringAt g P.randomString) τ (site τ)
  string g g' e := by
    have : stringAt g P.randomString = stringAt g' P.randomString :=
      List.map_congr_left fun piece _ => by rw [e _ (use_tagged (by omega) _)]
    simp only [this]

theorem stack_spot (i : Fin n) (string : List Bytes) (L : Log) (st : Bytes) :
    K.spot string L (firstInput (P.stack i).label st) =
      (P.stack i).spot string (S.stackErrors i) (K.tied i string) L (firstInput (P.stack i).label st) := by
  unfold spot
  rw [if_neg (K.not_batch_of_stack i st), K.findStack_first i st]

theorem sample_spot (i : Fin n) (string : List Bytes) (L : Log) (st : Bytes) :
    K.spot string L (firstInput (P.stack i).sampleLabel st) =
      (P.stack i).sampleSpot string (S.sampleError i) (S.stackErrors i) (K.tied i string) L
        (firstInput (P.stack i).sampleLabel st) := by
  unfold spot
  rw [if_neg (K.not_batch_of_sample i st), K.findStack_sample_none i st, K.findSample_first i st]

theorem batch_spot (string : List Bytes) (L : Log) (st : Bytes) :
    K.spot string L (firstInput P.label st) = K.batchSpot string L (firstInput P.label st) := by
  unfold spot
  rw [if_pos (starts_first _ _)]

theorem batchSpot_stable {string : List Bytes} {st : Bytes} {d : Dig} {L H : Log}
    (good : Game.Good K.places H) (s : (firstInput P.label st, d) :: L <:+ H) :
    K.batchSpot string ((firstInput P.label st, d) :: L) (firstInput P.label st) =
      K.batchSpot string H (firstInput P.label st) := by
  have hplaces : K.places (firstInput P.label st) =
      digAt (firstInput P.label st) (P.batchAt + 96 * n + 2) ::
        (List.finRange n).flatMap fun i =>
          [digAt (firstInput P.label st) (P.batchAt + 96 * i.val + 32),
           digAt (firstInput P.label st) (P.batchAt + 96 * i.val + 64)] := by
    unfold places
    rw [use_firstInput, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos (starts_first _ _)]
  have mRoot : digAt (firstInput P.label st) (P.batchAt + 96 * n + 2) ∈
      seen K.places ((firstInput P.label st, d) :: L) :=
    seen_place List.mem_cons_self (extra_mem (by rw [hplaces]; exact List.mem_cons_self))
  have mHead (i : Fin n) : digAt (firstInput P.label st) (P.batchAt + 96 * i.val + 32) ∈
      seen K.places ((firstInput P.label st, d) :: L) :=
    seen_place List.mem_cons_self (extra_mem (by
      rw [hplaces]; exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i, by simp⟩)))
  have mNames (i : Fin n) : digAt (firstInput P.label st) (P.batchAt + 96 * i.val + 64) ∈
      seen K.places ((firstInput P.label st, d) :: L) :=
    seen_place List.mem_cons_self (extra_mem (by
      rw [hplaces]; exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i, by simp⟩)))
  unfold batchSpot
  congr 1
  · funext i
    exact (dataAt_stable good s (mHead i) (mNames i)).symm
  · funext i
    exact (namedAt_stable good s (mNames i) (K.stackReg i).2.1 K.nine).symm
  · exact (sealed_stable good s mRoot (K.six _)).symm

theorem string_eq {h : Hash} :
    (drawString P.randomString).evaluate h = stringAt (short (fn h)) P.randomString := by
  rw [drawString, evaluate_mapM]
  refine List.map_congr_left fun piece m => ?_
  have := K.pieces piece m
  have := length_hInput 11 piece
  rw [evaluate_hash, short_eq (by rw [tagged_eq]; omega)]
  rfl

omit K in
theorem silent_string {h : Hash} : Silent (asks h (drawString P.randomString)) := fun y m => by
  simp only [drawString, asks_mapM, asks_hash, List.mem_flatMap, List.mem_singleton] at m
  obtain ⟨a, -, rfl⟩ := m
  rw [use_tagged (by omega)]; omega

theorem words_sealed {textOnly outcome slot masks mask prompt output}
    (holds : P.holds textOnly outcome slot masks mask prompt output) :
    Words P.prompts K.words.choose prompt output :=
  ⟨K.words.choose_spec.1, K.words.choose_spec.2 _ _ _ _ _ _ _ holds⟩

/-! ## 7. Core batch soundness in a good log `H` (reusable in multi-turn proofs!) -/

/-- What an accepted `n`-stack batch shows in a good log `H`:
every stack `i : Fin n` extracts `some (secrets i)` under `cs i` in `H`, and every sealed slot
satisfies `goal secrets outcome slot e`. -/
def Shows (H : Log) (cs : Fin n → Commitment) (root : Bytes) (outcome : P.Outcome) : Prop :=
  ∃ (secrets : ∀ i : Fin n, Secret i) (options : Bytes),
    (∀ i : Fin n, (P.stack i).Under H (cs i) (extract i) (some (secrets i))) ∧
    P.maskLength outcome = K.maskLength options ∧
    ∀ slot < P.slots, ∀ e,
      SealedAt P.prompts K.words.choose P.slots (K.maskLength options) H (Dig.ofBytes root) slot e →
      goal secrets outcome slot e

/-- **Batch soundness in any family `Z`** whose `start` agrees with `K.batchSpot` on `P.label`.
Making this parametric in `Z` lets `MultiTurnKV.lean` reuse it inside one unified multi-turn `Family`! -/
theorem batch_rest_sound {h : Hash} {H : Log} (Z : Family P.Name)
    (goodZ : Game.Good Z.X H) (goodK : Game.Good K.places H)
    (bound : Z.bound = error.round) {string : List Bytes}
    (start : ∀ st d L, Z.start (short (fn h)) ((firstInput P.label st, d) :: L) =
      K.batchSpot string ((firstInput P.label st, d) :: L) (firstInput P.label st))
    (of : Of (fn h) H) (fine : S.Good string)
    {cs : Fin n → Commitment} {links : Fin n → Link P.Name}
    (hlinks : ∀ i : Fin n, LinkForm Z h H (P.stack i) (K.tied i string) (cs i) (links i))
    {file root : Bytes} {outcome : P.Outcome} {qs : List Bytes}
    (run : Check.Does h (P.batchRest string file links) (root, outcome) qs)
    (logged : Logged h H qs) :
    (∃ options, (qs.map (Z.weight (short (fn h)) H)).sum ≤ (S.batchErrors options).sum) ∧
    ((∀ τ, τ <:+ H → ¬ Z.Bad (short (fn h)) τ) → K.Shows H cs root outcome) := by
  unfold batchRest at run
  rw [Reading.does_whole] at run
  rw [Reading.read_bind] at run
  obtain ⟨options, _, lo, -, run⟩ := run
  rw [Reading.read_bind] at run
  obtain ⟨slots, _, ls, -, run⟩ := run
  rw [Reading.read_bind] at run
  obtain ⟨free, _, lf, -, run⟩ := run
  rw [Reading.does_bind] at run
  obtain ⟨found, _, q3, _, r3, run, rfl⟩ := run
  rw [Reading.does_pure] at run
  obtain ⟨e, rfl, rfl⟩ := run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  simp only [List.append_nil] at logged ⊢
  -- Unpack each stack's LinkForm via Choice
  choose head names copyRoot y e1 e2 e3 e4 my uy e5 using hlinks
  have hstlen : ∀ i : Fin n, (links i).statement.length = 96 := fun i => by
    have lc : (digestBytes (cs i)).length = 32 := length_littleEndian _ _
    rw [e1 i, List.length_append, List.length_append, lc, Dig.length_bytes, Dig.length_bytes]
  have htotlen : (stackStatements links).length = 96 * n := stackStatements_length hstlen
  set st := P.configuration ++ stackStatements links ++ options ++ root ++ free with hst
  have x0 : ((firstInput P.label st).drop (P.batchAt + 96 * n)).take 2 = options := by
    rw [show st = (P.configuration ++ stackStatements links) ++ (options ++ (root ++ free)) by simp [hst]]
    exact first_take _ _ _ _ (by simp [batchAt, htotlen]; omega) lo
  have xRoot : digAt (firstInput P.label st) (P.batchAt + 96 * n + 2) = Dig.ofBytes root := by
    rw [show st = (P.configuration ++ stackStatements links ++ options) ++ (root ++ free) by simp [hst]]
    exact first_digAt _ _ _ _ (by simp [batchAt, htotlen, lo]; omega) ls
  have xStack : ∀ i : Fin n,
      digAt (firstInput P.label st) (P.batchAt + 96 * i.val + 32) = head i ∧
      digAt (firstInput P.label st) (P.batchAt + 96 * i.val + 64) = names i := fun i => by
    obtain ⟨pre, suf, hpre, hsplit⟩ := stackStatements_split e1 i
    constructor
    · rw [show st = (P.configuration ++ pre) ++ ((head i).bytes ++ ((names i).bytes ++ suf ++ options ++ root ++ free))
        by simp [hst, hsplit]]
      rw [first_digAt _ _ _ _ (by simp [batchAt, hpre]; omega) (Dig.length_bytes _), Dig.ofBytes_bytes]
    · rw [show st = (P.configuration ++ pre ++ (head i).bytes) ++ ((names i).bytes ++ (suf ++ options ++ root ++ free))
        by simp [hst, hsplit]]
      rw [first_digAt _ _ _ _ (by simp [batchAt, hpre, Dig.length_bytes]; omega) (Dig.length_bytes _), Dig.ofBytes_bytes]
  have eo : oraclesAt H (stackRoots links) =
      List.ofFn fun i : Fin n => ((P.stack i).copy.1, (P.stack i).namedAt H (names i)) :=
    oraclesAt_stackRoots e2 e4
  have hreg : ∀ e ∈ stackRoots links, e.2.1.Regular :=
    stackRoots_regular fun i e he => by
      rw [e2 i] at he; simp only [List.mem_singleton] at he; subst he; exact (K.stackReg i).2.1
  have hdatas : (fun i => (links i).data) = fun i => dataAt H (head i) (names i) := funext e3
  obtain ⟨cost3, sound⟩ := Z.start_sound goodZ of (errors := S.batchErrors options)
    (claim := K.outcomeClaim string options (fun i => (links i).data)
      (fun i => (P.stack i).namedAt H (names i))
      (sealedAt P.prompts K.words.choose P.slots (K.maskLength options) H (Dig.ofBytes root)))
    r3 logged hreg (bound ▸ K.batch _ _ _) fun d L s => by
      rw [start, K.batchSpot_stable goodK s, batchSpot, x0, xRoot]
      simp only [batchAtSpot]
      have hxH : (fun i : Fin n => dataAt H (digAt (firstInput P.label st) (P.batchAt + 96 * i.val + 32))
          (digAt (firstInput P.label st) (P.batchAt + 96 * i.val + 64))) = fun i => (links i).data := by
        funext i; rw [(xStack i).1, (xStack i).2, ← e3 i]
      have hxN : (fun i : Fin n => (P.stack i).namedAt H
          (digAt (firstInput P.label st) (P.batchAt + 96 * i.val + 64))) =
          fun i => (P.stack i).namedAt H (names i) := by
        funext i; rw [(xStack i).2]
      have hxO : (List.ofFn fun i : Fin n => ((P.stack i).copy.1, (P.stack i).namedAt H
          (digAt (firstInput P.label st) (P.batchAt + 96 * i.val + 64)))) =
          oraclesAt H (stackRoots links) := by
        rw [eo]; congr 1; funext i; rw [(xStack i).2]
      rw [hxH, hxN, hxO]
  refine ⟨⟨options, cost3⟩, fun nb => ?_⟩
  have hties : ∀ i : Fin n, K.tied i string ((P.stack i).openAt H (digAt (y i) (P.stack i).rootAt))
      (links i).data ((P.stack i).namedAt H (names i)) := fun i => e5 i nb
  choose secrets hsec hfix using hties
  rw [eo] at sound
  have henf := S.batch string fine options (fun i => (links i).data)
    (fun i => (P.stack i).namedAt H (names i))
    (sealedAt P.prompts K.words.choose P.slots (K.maskLength options) H (Dig.ofBytes root))
    (fun i => oracleAt_holds _ _ _)
  obtain ⟨m, all⟩ := sound nb
    (enforces_and _ _ _ ((K.masks.choose_spec.choose_spec options).choose_spec.2 _ _ _) henf)
  refine ⟨secrets, options, fun i => ⟨y i, my i, uy i, hsec i⟩, m, fun slot lt e se => ?_⟩
  have := all secrets hfix slot lt
  rwa [se.eq] at this

/-- **Full `checkBatch` soundness in a good log `H`**, parameterized by any compatible family `Z`. -/
theorem batch_sound_in {h : Hash} {H : Log} (Z : Family P.Name)
    (goodZ : Game.Good Z.X H) (goodK : Game.Good K.places H)
    (bound : Z.bound = error.round)
    (of : Of (fn h) H) (fine : S.Good (stringAt (short (fn h)) P.randomString))
    (startBatch : ∀ st d L, Z.start (short (fn h)) ((firstInput P.label st, d) :: L) =
      K.batchSpot (stringAt (short (fn h)) P.randomString) ((firstInput P.label st, d) :: L) (firstInput P.label st))
    (startStack : ∀ i : Fin n, ∀ st d L,
      Z.start (short (fn h)) ((firstInput (P.stack i).label st, d) :: L) =
        (P.stack i).spot (stringAt (short (fn h)) P.randomString) (S.stackErrors i)
          (K.tied i (stringAt (short (fn h)) P.randomString))
          ((firstInput (P.stack i).label st, d) :: L) (firstInput (P.stack i).label st))
    (placesStack : ∀ i : Fin n, ∀ st,
      digAt (firstInput (P.stack i).label st) ((P.stack i).at + 2) ∈ Z.X (firstInput (P.stack i).label st) ∧
      digAt (firstInput (P.stack i).label st) ((P.stack i).at + 34) ∈ Z.X (firstInput (P.stack i).label st))
    (startSample : ∀ i : Fin n, ∀ st d L,
      Z.start (short (fn h)) ((firstInput (P.stack i).sampleLabel st, d) :: L) =
        (P.stack i).sampleSpot (stringAt (short (fn h)) P.randomString) (S.sampleError i) (S.stackErrors i)
          (K.tied i (stringAt (short (fn h)) P.randomString))
          ((firstInput (P.stack i).sampleLabel st, d) :: L) (firstInput (P.stack i).sampleLabel st))
    (placeSample : ∀ i : Fin n, ∀ st,
      digAt (firstInput (P.stack i).sampleLabel st) (P.stack i).pointAt ∈ Z.X (firstInput (P.stack i).sampleLabel st))
    {cs : Fin n → Commitment} {files : MultiStackFiles n} {root : Bytes} {outcome : P.Outcome} {qs : List Bytes}
    (run : Check.Does h (P.checkBatch cs files) (root, outcome) qs) (logged : Logged h H qs) :
    (qs.map (Z.weight (short (fn h)) H)).sum ≤ error.total ∧
    ((∀ τ, τ <:+ H → ¬ Z.Bad (short (fn h)) τ) → K.Shows H cs root outcome) := by
  unfold checkBatch at run
  rw [Check.lift_bind] at run
  obtain ⟨_, run, rfl⟩ := run
  rw [K.string_eq] at run
  rw [Check.does_bind] at run
  obtain ⟨links, qStacks, qBatch, rStacks, rBatch, rfl⟩ := run
  simp only [logged_append] at logged
  obtain ⟨-, lStacks, lBatch⟩ := logged
  obtain ⟨qS, hqS, hsumS⟩ := checkFin_does rStacks lStacks
  have hlinked : ∀ i : Fin n, Linked Z h H (P.stack i) (S.sampleError i) (S.stackErrors i)
      (K.tied i (stringAt (short (fn h)) P.randomString)) (cs i) (links i) (qS i) := fun i =>
    check_linked Z goodZ of (bound ▸ K.stackReg i) (bound ▸ K.sample i) (K.ties_stack i _ fine)
      (startStack i) (placesStack i) (startSample i) (placeSample i) (hqS i).1 (hqS i).2
  obtain ⟨⟨ob, costB⟩, sound⟩ := K.batch_rest_sound Z goodZ goodK bound startBatch of fine
    (fun i => (hlinked i).form) rBatch lBatch
  choose os hcostS using fun i => (hlinked i).cost
  refine ⟨le_trans ?_ (S.total os ob), sound⟩
  simp only [List.map_append, List.sum_append]
  rw [Z.weight_silent _ H (silent_string (P := P)), zero_add, hsumS]
  exact add_le_add (Finset.sum_le_sum fun i _ => hcostS i) costB

theorem batch_sound {h : Hash} {H : Log}
    (good : Game.Good K.places H) (of : Of (fn h) H)
    (fine : S.Good (stringAt (short (fn h)) P.randomString))
    {cs : Fin n → Commitment} {files : MultiStackFiles n} {root : Bytes} {outcome : P.Outcome} {qs : List Bytes}
    (run : Check.Does h (P.checkBatch cs files) (root, outcome) qs) (logged : Logged h H qs) :
    (qs.map (K.family.weight (short (fn h)) H)).sum ≤ error.total ∧
    ((∀ τ, τ <:+ H → ¬ K.family.Bad (short (fn h)) τ) → K.Shows H cs root outcome) :=
  K.batch_sound_in K.family good good rfl of fine
    (fun st _ _ => K.batch_spot _ _ st)
    (fun i st _ _ => K.stack_spot i _ _ st)
    (fun i st => K.stack_places i st)
    (fun i st _ _ => K.sample_spot i _ _ st)
    (fun i st => K.sample_place i st)
    run logged

end RoundByRound.Regular

/-! ## 8. Main ROM Soundness Theorem for an arbitrary `n`-stack protocol -/

/-- **Main Theorem (Multi-Stack Compiler ROM Soundness).**
For any `n : ℕ` committed stacks `stack : (i : Fin n) → Committed Name (Secret i)` with a regular
round-by-round sound `MultiStackProtocol`, any cheating committer (budget `cq`) and prover (budget `pq`)
produce an accepted proof whose `(prompt, output)` fails `claim` for the `n` simultaneously tree-extracted
secrets `(P.stack i).extractor (extract i) (cs i) log` with probability at most:
  `error.string + multiCollisionError (2 * n + 2) (cq + pq + V + 1) + (cq + pq) * error.round + error.total`. -/
theorem compile_sound {P : MultiStackProtocol n Secret}
    {extract : ∀ i : Fin n, Oracle → Option (Secret i)} {error : Errors}
    {claim : (∀ i : Fin n, Secret i) → List Token → List Token → Prop}
    {S : P.RoundByRound extract (P.replyGoal claim) error} (K : S.Regular)
    {V : ℕ} (hv : ∀ cs prompt output files, (P.verify cs prompt output files).asExperimentStep.QueryBound V) :
    ∀ (cq pq : ℕ) (State : Type)
      (committer : Alg ((Fin n → Commitment) × State))
      (prover : State → Alg (List Token × List Token × MultiStackFiles n)),
      committer.QueryBound cq → (∀ s, (prover s).QueryBound pq) →
      Prob (committer.withQueryLog.bind fun a => (prover a.1.2).bind fun v =>
          (P.verify a.1.1 v.1 v.2.1 v.2.2).asExperimentStep.bind fun accepted =>
            .done (fun i => (P.stack i).extractor (extract i) (a.1.1 i) a.2, v.1, v.2.1, accepted))
        {(extracted, prompt, output, accepted) |
          accepted = true ∧ ¬ ∃ secrets : (∀ i : Fin n, Secret i),
            (∀ i : Fin n, extracted i = some (secrets i)) ∧ claim secrets prompt output}
        ≤ error.string + (multiCollisionError (2 * n + 2) (cq + pq + V + 1) +
            (((cq + pq : ℕ) : ℝ≥0∞) * error.round + error.total)) := by
  intro cq pq State committer prover hc hp
  obtain ⟨Φ, Ψ, fair, bound, bad⟩ := K.family.fair (((cq + pq : ℕ) : ℝ≥0∞) * error.round + error.total)
  refine (gameN (fun cs : Fin n → Commitment => List.ofFn cs) (m := n) (fun _ => by simp)
    K.few K.zero_places fair bound {g | ¬ S.Good (stringAt g P.randomString)}
    (second := prover) (third := fun cs v => P.verify cs v.1 v.2.1 v.2.2)
    (res := fun cs log v accepted =>
      (fun i => (P.stack i).extractor (extract i) (cs i) log, v.1, v.2.1, accepted))
    (E := {(extracted, prompt, output, accepted) |
      accepted = true ∧ ¬ ∃ secrets : (∀ i : Fin n, Secret i),
        (∀ i : Fin n, extracted i = some (secrets i)) ∧ claim secrets prompt output})
    hc hp (fun c v => hv c v.1 v.2.1 v.2.2)
    fun h cs log v H good of logged acc ends fine ⟨yes, no⟩ => ?_).trans ?_
  · simp only [verify, evaluate_bind, evaluate_pure, asks_bind, asks_pure, List.append_nil] at yes logged acc ends ⊢
    obtain ⟨⟨⟩, yes⟩ := Option.isSome_iff_exists.1 yes
    have run := Check.does_of_at yes
    generalize asks h _ = qs at run logged acc ends ⊢
    unfold checkClient at run
    rw [Check.does_bind] at run
    obtain ⟨⟨root, outcome⟩, q1, q2, r1, r2, rfl⟩ := run
    obtain ⟨l1, l2⟩ := logged_append.1 logged
    obtain ⟨cost, sound⟩ := K.batch_sound good of (not_not.1 fine) r1 l1
    obtain ⟨quiet, lt, masks, mask, reply, verdict, holds, full, sealed⟩ := P.clientRest_sealed good r2 l2
    have hcost : ((q1 ++ q2).map (K.family.weight (short (fn h)) H)).sum ≤ error.total := by
      rwa [List.map_append, List.sum_append, K.family.weight_silent _ H quiet, add_zero]
    have spent := (acc _ _ _ (K.family.price_le _) (fun _ => K.family.price_silent _)
      fun _ => K.family.price_le_weight _).trans (add_le_add le_rfl hcost)
    by_contra nbad
    have nb : ∀ τ, τ <:+ H → ¬ K.family.Bad (short (fn h)) τ := fun τ s b => nbad (bad _ _ τ spent s b)
    obtain ⟨secrets, options, hunder, hm, all⟩ := sound nb
    have hextract : ∀ i : Fin n, (P.stack i).extractor (extract i) (cs i) log = some (secrets i) := fun i => by
      obtain ⟨y, my, uy, heq⟩ := hunder i
      have ended_i := ends (cs i) (List.mem_ofFn.2 ⟨i, rfl⟩)
      exact (ended_i.extractor (P.stack i) (extract i) (K.stackReg i).1 my (K.seven i y uy)).trans heq
    have hclaim := all _ lt _ (hm ▸ sealed (K.words_sealed holds)) _ rfl (full rfl ▸ holds)
    exact no ⟨secrets, hextract, hclaim⟩
  · have s := (lintegral_string K.pieces fun s => ¬ S.Good s).le.trans S.string
    exact add_le_add (le_trans (le_of_eq (by congr!)) s) le_rfl

/-- **Per-stack Commitment Binding (direct reuse of `Proof.commit_binds`).**
Every stack `i : Fin n` of a `MultiStackProtocol` is computationally binding in the ROM
at `collisionError (q + queries)` under its tree extractor `(P.stack i).extractor (extract i)`. -/
theorem stack_binds {P : MultiStackProtocol n Secret} {system : ArgumentSystem}
    {part_i : Committed P.Name system.Weights}
    {extract_i : Oracle → Option system.Weights} {queries : ℕ}
    (tape : system.CommitmentRandomness → part_i.Randomness)
    (commits : ∀ w t, system.commit w t = part_i.commit P.randomString w (tape t))
    (opens : part_i.Opens extract_i)
    (few : ∀ w t, (part_i.commit P.randomString w t).asExperimentStep.QueryBound queries) :
    BindsWith system (part_i.extractor extract_i) fun q => collisionError (q + queries) :=
  Proof.commit_binds tape commits opens few

/-- Monotonicity of `HashCore.Game.Good` in the extra-places function `X`:
enlarging `X` only makes `Good X H` stronger. -/
theorem places_subset_of_sub {X₁ X₂ : Bytes → List Dig} (hsub : ∀ x, X₁ x ⊆ X₂ x) (x : Bytes) :
    HashCore.Game.places X₁ x ⊆ HashCore.Game.places X₂ x := by
  intro d hd
  simp only [HashCore.Game.places, List.mem_cons, List.mem_append] at hd ⊢
  rcases hd with hd | hd
  · exact Or.inl hd
  · exact Or.inr (hsub x hd)

theorem seen_subset_of_sub {X₁ X₂ : Bytes → List Dig} (hsub : ∀ x, X₁ x ⊆ X₂ x) :
    ∀ L : Log, seen X₁ L ⊆ seen X₂ L
  | [] => Finset.Subset.refl _
  | e :: L => by
    intro d hd
    simp only [seen, Finset.mem_insert, Finset.mem_union, List.mem_toFinset] at hd ⊢
    rcases hd with rfl | hd | hd
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (places_subset_of_sub hsub e.1 hd))
    · exact Or.inr (Or.inr (seen_subset_of_sub hsub L hd))

theorem good_mono_X {X₁ X₂ : Bytes → List Dig} (hsub : ∀ x, X₁ x ⊆ X₂ x) :
    ∀ {L : Log}, Game.Good X₂ L → Game.Good X₁ L
  | [], _ => trivial
  | e :: L, ⟨hna, hns, hgl⟩ =>
    ⟨hna, fun hmem => hns (by
      simp only [Finset.mem_union, List.mem_toFinset] at hmem ⊢
      exact hmem.imp (fun h => places_subset_of_sub hsub e.1 h) (fun h => seen_subset_of_sub hsub L h)),
     good_mono_X hsub hgl⟩

end MultiStackProtocol
end KVSound

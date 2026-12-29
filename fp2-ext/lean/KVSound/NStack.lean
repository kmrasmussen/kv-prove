/- KVSound/NStack.lean: FlashProve 2's two-stack kernel (KL/Guard.lean's `Pair`, KL/GuardSound.lean's
`Guarded.batch_enforces`) generalised to a model and a list of `count` further committed stacks (the safeguard,
KV stacks, ...). Stack `k` has its own five reserved leaves `8 + 5k .. 12 + 5k` (stack 0 sits exactly at FP2's
safeguard leaves 8..12), its own one-time side, its own oracle, and its own weights; a batch's rules read all of them.

Nothing in FP2 is edited: `KL.enforce`, `KL.Good`, `KL.Sure`, `Programs.accepts` (hence `aheadTie`) are used as they
are. Differences from `Pair` (stated, not hidden): the public-data `Index` of `Pair` (carried claims, branch picks) is
left out, i.e. this is `Pair` at `index := {}` with the trivially true carry fact dropped, and `passes` is a `Prop`
structure rather than a decided `Bool`. -/
import KL.GuardSound
set_option linter.unusedSectionVars false
namespace KVSound.NStack
open KL
open Finset Function FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat

/-- The reserved leaves of committed stack `k`: its copy, answers, points, value and weights. -/
abbrev sWord (k : ℕ) : ℕ := 8 + 5 * k
abbrev sAns (k : ℕ) : ℕ := 9 + 5 * k
abbrev sZ (k : ℕ) : ℕ := 10 + 5 * k
abbrev sVal (k : ℕ) : ℕ := 11 + 5 * k
abbrev sWts (k : ℕ) : ℕ := 12 + 5 * k

/-- `omega` after unfolding the reserved leaf numbers. -/
macro "kv_omega" : tactic => `(tactic| ((try simp only [sWord, sAns, sZ, sVal, sWts, KL.given, KL.givenVal, KL.givenAns, KL.givenZ, KL.wts, KL.dom,
  KL.copy, KL.mask] at *) <;> omega))

theorem guard_leaves : sWord 0 = guardWord ∧ sAns 0 = guardAns ∧ sZ 0 = guardZ ∧ sVal 0 = guardVal ∧ sWts 0 = guardWts := by decide

/-- All reserved stack leaves, in order. -/
def stackIds (n : ℕ) : List ℕ := (List.range n).flatMap fun k => [sWord k, sAns k, sZ k, sVal k, sWts k]
theorem mem_stackIds {n i : ℕ} : i ∈ stackIds n ↔ 8 ≤ i ∧ i < 8 + 5 * n := by
  simp only [stackIds, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨k, hk, h⟩; kv_omega
  · intro h; exact ⟨(i - 8) / 5, by omega, by kv_omega⟩

theorem reid_wts (x : ℕ) : reidBy [(wts, x)] wts = x := by simp [reidBy]
theorem reid_ne {x i : ℕ} (h : i ≠ wts) : reidBy [(wts, x)] i = i := by simp [reidBy, List.lookup, beq_false_of_ne h]
theorem past_ids (P : Programs) (g : ℕ) : ids (P.past g).terms = [wts, g] := rfl
theorem past_reid_ids (P : Programs) (g : ℕ) (r : ℕ → ℕ) : ids ((P.past g).reid r).terms = [r wts, r g] := rfl

/-- The programs of the model and the batch, and those of `count` further committed stacks. -/
structure Stacks extends Programs where
  count : ℕ
  stack : ℕ → Programs
  /-- The number of verdicts, and the own leaf that holds one. -/
  (verdicts told : ℕ)
  /-- Own leaves that are 0 at all clients, and at all bit checks. -/
  mute : List ℕ × List ℕ := ([], [])

namespace Stacks
variable (S : Stacks)
/-- Stack k's one-time side, at the model's modulus and certificates. -/
def side (k : ℕ) : Programs := { S.stack k with modulus := S.modulus, certs := S.certs }.alone
def modelSide : Programs := S.toPrograms.alone
def other (k : ℕ) : Word := ⟨sWord k, sAns k, sZ k, (S.side k).rows, (S.side k).codeAt true⟩
def config : Config := { S.cfg true with unveils := S.slots * S.verdicts, mute := S.mute }
def stackFixed (k : ℕ) : List (ℕ × List ℕ) :=
  [(sWord k, [((S.side k).codeAt true).n - 1, (S.side k).rows - 1]), (sAns k, [1, (S.side k).rows - 1]), (sZ k, [1]),
   (sVal k, [(S.side k).code.len - 1, (S.side k).rows - 1]), (sWts k, (S.side k).shape)]
def begin : State := let z := S.start true
  { z with
    fixed := (List.range S.count).flatMap S.stackFixed ++ z.fixed
    shown := (List.range S.count).flatMap (fun k => [sAns k, sZ k]) ++ z.shown
    oracles := given :: (List.range S.count).map sWord
    known := z.known.add ⟨(List.range S.count).map fun k => ((S.side k).past (sVal k)).reid (reidBy [(wts, sWts k)]), []⟩
    sure := (List.range S.count).map (fun k => .isValue (sVal k) (S.other k)) ++ z.sure
    lucky := (List.range S.count).map (fun k => .outside (sWord k) (sZ k) (S.side k).rows ((S.side k).codeAt true)) ++ z.lucky }
def final (second : Bool) : State := (run S.config (S.online second) S.begin).getD S.begin
def draws (second : Bool) := tosses S.config (S.online second) S.begin
/-- Every goal holds the copy debts of the model and of every stack. -/
def goods : List Debt := .good S.word 0 S.rows :: (List.range S.count).map fun k => .good (S.other k) 0 (S.side k).rows
def met (z : State) : Bool := z.final S.config ∧ ∀ g ∈ z.goals, S.goods ⊆ g.debts ∧ ∃ R ∈ S.batch.rules, R.sub g
/-- **The kernel's yes**, for n stacks. -/
structure Passes : Prop where
  modelOk : S.modelSide.accepts
  sidesOk : ∀ k < S.count, (S.side k).accepts
  slots : S.slots < 2 ^ 32
  few : S.count < 268435456
  apart : S.begin.ids.Nodup
  nameless : ∀ R ∈ S.batch.rules, R.names = []
  runs : ∀ b, (run S.config (S.online b) S.begin).any S.met
  argues : ∀ b, Argues S.config (S.online b) S.begin

theorem begin_ids : S.begin.ids = stackIds S.count ++ [0, 1, 2, 3, 4, 5, 6, 7] ++ (S.batch.book.base ++ S.batch.own.map (·.1)) := by
  simp [State.ids, begin, stackFixed, stackIds, Programs.start, Programs.part, Part.book, List.map_flatMap]

variable {S} (yes : S.Passes)
include yes
theorem big {i} (h : i ∈ S.batch.book.base ++ S.batch.own.map (·.1)) : 8 + 5 * S.count ≤ i := by
  have := fun a => (List.nodup_append.1 (S.begin_ids ▸ yes.apart)).2.2 i a i h rfl
  by_contra lt
  by_cases e : 8 ≤ i
  · exact this (List.mem_append_left _ (mem_stackIds.2 ⟨e, by omega⟩))
  · exact this (List.mem_append_right _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))
theorem low {i} (h : i < 8 + 5 * S.count ∧ i ≠ 7) : i ∈ S.begin.ids ∧ i ∉ S.config.own := by
  refine ⟨?_, fun a => (List.mem_cons.1 a).elim h.2 fun a => absurd (big yes (List.mem_append_right _ a)) (by omega)⟩
  rw [begin_ids]
  by_cases e : 8 ≤ i
  · exact List.mem_append_left _ (List.mem_append_left _ (mem_stackIds.2 ⟨e, h.1⟩))
  · exact List.mem_append_left _ (List.mem_append_right _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))
theorem based : S.begin.clean S.config S.batch.book.base := fun i hi => ⟨by rw [begin_ids]; exact List.mem_append_right _ (List.mem_append_left _ hi),
  fun a => (List.mem_cons.1 a).elim (fun e => absurd (big yes (List.mem_append_left _ hi)) (by kv_omega))
  fun a => (List.nodup_append.1 (List.nodup_append.1 (S.begin_ids ▸ yes.apart)).2.1).2.2 i hi i a rfl⟩
theorem clean_low {is : List ℕ} (h : ∀ i ∈ is, i < 8 + 5 * S.count ∧ i ≠ 7) : S.begin.clean S.config is := fun i hi => low yes (h i hi)

theorem tidy : Tidy S.config S.begin := by
  have stk {k} (hk : k ∈ List.range S.count) : k < S.count := List.mem_range.1 hk
  refine ⟨yes.apart, fun i hi => ?_, List.forall_mem_append.2 ⟨clean_low yes (is := [dom, wts]) (fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; kv_omega), based yes⟩,
    List.forall_mem_append.2 ⟨List.forall_mem_flatMap.2 fun k hk => clean_low yes (fun i hi => by have := stk hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; kv_omega),
      List.forall_mem_append.2 ⟨clean_low yes (is := [dom, givenAns, givenZ] ++ []) (fun i hi => by simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hi; kv_omega), based yes⟩⟩,
    List.forall_mem_cons.2 ⟨(low yes ⟨by kv_omega, by decide⟩), List.forall_mem_map.2 fun k hk => low yes ⟨by have := stk hk; kv_omega, by kv_omega⟩⟩,
    ?_, nofun, ?_, List.forall_mem_map.2 fun _ _ => by simp [Props.ids]⟩
  · rcases List.mem_cons.1 hi with e | e
    · rw [e, begin_ids]; exact List.mem_append_left _ (List.mem_append_right _ (by decide))
    · rw [begin_ids]; exact List.mem_append_right _ (List.mem_append_right _ e)
  · show ∀ i ∈ S.begin.known.ids, _
    refine List.forall_mem_append.2 ⟨List.forall_mem_flatMap.2 (List.forall_mem_append.2 ⟨List.forall_mem_singleton.2 ?_, List.forall_mem_map.2 fun k hk => ?_⟩), nofun⟩
    · rw [past_ids]; exact clean_low yes (fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; kv_omega)
    · have := stk hk
      rw [past_reid_ids, reid_wts, reid_ne (by kv_omega)]
      exact clean_low yes (fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; kv_omega)
  · intro f hf
    simp only [begin, Programs.start, ite_true, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, or_assoc] at hf
    have fin (h : ∀ i ∈ f.ids, i < 8 + 5 * S.count ∧ i ≠ 7) (n : f.names = []) : S.begin.clean S.config f.ids ∧ ∀ k ∈ f.names, k.1 < S.begin.now :=
      ⟨clean_low yes h, by rw [n]; exact nofun⟩
    rcases hf with ⟨k, hk, rfl⟩ | rfl | ⟨k, hk, rfl⟩ | rfl | rfl
    all_goals refine fin (fun i hi => ?_) rfl
    all_goals simp only [Fact.ids, Word.ids, Stacks.other, Programs.word, sWord, sAns, sZ, sVal, sWts, List.mem_cons, List.not_mem_nil, or_false] at hi
    all_goals kv_omega

theorem ran (b) : run S.config (S.online b) S.begin = some (S.final b) ∧ (S.final b).final S.config ∧
    ∀ g ∈ (S.final b).goals, S.goods ⊆ g.debts ∧ ∃ R ∈ S.batch.rules, R.sub g := by
  obtain ⟨z, e, h⟩ := (Option.any_eq_true _ _).1 (yes.runs b)
  rw [final, e]; exact ⟨rfl, of_decide_eq_true h⟩
end Stacks

/-! ### FP2's `Pair` is the case of one stack

With `count := 1` and stack 0 the safeguard, the start state agrees with `Pair.begin` on every field the kernel
state carries except `lucky` (where `Pair` adds its index's carry fact and index facts) and `live` (the index's branch
picks); the configuration is the same. -/
def ofPair (S : Pair) : Stacks := { S.toPrograms with count := 1, stack := fun _ => S.guard, verdicts := S.verdicts, told := S.told, mute := S.mute }
theorem ofPair_config (S : Pair) : (ofPair S).config = S.config := rfl
theorem ofPair_fixed (S : Pair) : (ofPair S).begin.fixed = S.begin.fixed := rfl
theorem ofPair_shown (S : Pair) : (ofPair S).begin.shown = S.begin.shown := rfl
theorem ofPair_oracles (S : Pair) : (ofPair S).begin.oracles = S.begin.oracles := rfl
theorem ofPair_sure (S : Pair) : (ofPair S).begin.sure = S.begin.sure := rfl
theorem ofPair_known (S : Pair) : (ofPair S).begin.known = S.begin.known := rfl
theorem ofPair_sides (S : Pair) : (ofPair S).begin.sides = S.begin.sides := rfl

/-! ## Part 2. `Guarded` and `Guarded.batch_enforces` (KL/Guard.lean, KL/GuardSound.lean) for a model and
`count` further committed stacks. The batch's proof enforces, for every model weights and every stack's weights that the
copies fix, every client's claim and every bit check's verdict, both of which may now read all the stacks' weights.
The proof runs FP2's `KL.enforce` unchanged; only the start state and its invariant are new. -/

/-- A system with `count` committed stacks beside the model: their formats, one-time data and free bytes; a bit check's
own leaves; and what a client's reply and a verdict claim, of the model's weights and all stacks' weights. -/
structure Stacked (p : ℕ) [Big p] extends System p, Stacks where
  Shaped : ℕ → (List ℕ → ZMod p) → Prop
  stackData : ℕ → Leaves (ZMod p)
  unveil : Mode → (slot : ℕ) → Leaves (ZMod p)
  claimAll : Mode → (weights : List ℕ → ZMod p) → (Fin count → List ℕ → ZMod p) → (prompt output : List Token) → Prop
  IsRight : Mode → (weights : List ℕ → ZMod p) → (Fin count → List ℕ → ZMod p) → (prompt output : List Token) → ℕ → Prop
  stackFrame : ℕ → Bytes := fun _ => []

namespace Stacked
variable {p : ℕ} [Big p] (S : Stacked p)
theorem count_eq : S.toStacks.count = S.count := rfl
/-- `kv_omega`, after writing a stacked system's count one way. -/
macro "kv_omega2" : tactic => `(tactic| ((try simp only [KVSound.NStack.Stacked.count_eq] at *) <;> kv_omega))

def model : System p := ⟨S.modelSide, S.toGround, S.prime, Empty, nofun, S.onceData, nofun, nofun, nofun, S.frame⟩
def safe (k : ℕ) : System p := ⟨S.side k, { S.toGround with Format := S.Shaped k }, S.prime, Empty, nofun, S.stackData k, nofun, nofun, nofun, S.stackFrame k⟩
def reading (mode : S.Mode) (slot verdict : ℕ) : Leaves (ZMod p) := update (S.unveil mode slot) S.told fun _ => verdict
/-- The first debts, of the model and of every stack's one-time side. -/
def Settled : Prop := S.OneSetting ∧ ∀ k < S.count, (S.safe k).OneSetting
/-- The second debts: the one-time sides force formats; a branch's rules at a client's leaves force its claim, and with a
bit check's the verdict, at any weights of the model and of the stacks that have their formats. -/
def Forces : Prop := S.model.Forcing ∧ (∀ k < S.count, (S.safe k).Forcing) ∧
  (∀ mode slot prompt output mine (σ : Leaves (ZMod p)), slot < S.slots → S.input mode slot prompt output = some mine →
    (∀ i ∈ S.batch.book.base, σ i = S.batchData mode i) → (∀ q ∈ S.batch.own, σ q.1 = mine q.1) → S.Format (σ wts) →
    (∀ k : Fin S.count, S.Shaped k (σ (sWts k))) → (∃ R ∈ S.batch.rules, R.Holds S.toGround σ 0 0) →
    S.claimAll mode (σ wts) (fun k => σ (sWts k)) prompt output) ∧
  ∀ mode slot prompt output mine verdict (σ σ' : Leaves (ZMod p)), slot < S.slots → verdict < S.verdicts → S.input mode slot prompt output = some mine →
    (∀ i ∈ S.batch.book.base, σ i = S.batchData mode i) → (∀ i ∉ S.config.own, σ' i = σ i) →
    (∀ q ∈ S.batch.own, σ q.1 = mine q.1 ∧ σ' q.1 = S.reading mode slot verdict q.1) → S.Format (σ wts) → (∀ k : Fin S.count, S.Shaped k (σ (sWts k))) →
    (∃ R ∈ S.batch.rules, R.Holds S.toGround σ 0 0) → (∃ R ∈ S.batch.rules, R.Holds S.toGround σ' 0 0) →
    S.IsRight mode (σ wts) (fun k => σ (sWts k)) prompt output verdict
/-- The check matrices have their distance, and the own leaves named mute are 0. -/
def Grounded : Prop := Certified S.toGround S.certs ∧ (∀ i ∈ S.mute.1 ++ S.mute.2, i ∈ S.batch.own.map (·.1)) ∧
  (∀ mode slot prompt output, ∀ mine ∈ S.input mode slot prompt output, ∀ i ∈ S.mute.1, mine i = 0) ∧ ∀ mode slot verdict, ∀ i ∈ S.mute.2, S.reading mode slot verdict i = 0

/-- What the batch verifier holds at the start: the model's index, and each stack's answers and points. -/
def seenAll (mode : S.Mode) (index : Bytes) (idx : ℕ → Bytes) (i : ℕ) : List ℕ → ZMod p :=
  if 8 ≤ i ∧ i < 8 + 5 * S.count ∧ (i - 8) % 5 = 1 then readLeaf [1, (S.side ((i - 8) / 5)).rows - 1] ((idx ((i - 8) / 5)).drop 32)
  else if 8 ≤ i ∧ i < 8 + 5 * S.count ∧ (i - 8) % 5 = 2 then readLeaf [1] (idx ((i - 8) / 5))
  else S.seenBatch mode index i
/-- The checks that read own leaves pass. -/
def ownPass (outcome : System.Outcome p) (mine : Leaves (ZMod p)) (masks : Bytes) : Bool := ((S.final outcome.1).checks.filter (!·.shared S.config)).all
  (·.check (withOwn S.config outcome.2.1 (update mine mask (readLeaf S.maskShape masks))) outcome.2.2)
def client (mode : S.Mode) (outcome : System.Outcome p) (slot : ℕ) (masks : Bytes) (prompt output : List Token) : Bool :=
  S.wellFormed prompt output ∧ (S.input mode slot prompt output).any (S.ownPass outcome · masks)
/-- The first verdict under which the bit checks pass. -/
def read (mode : S.Mode) (outcome : System.Outcome p) (slot : ℕ) (masks : Bytes) : Option ℕ :=
  (List.range S.verdicts).find? fun verdict => S.ownPass outcome (S.reading mode slot verdict) masks
noncomputable def proofBatch (mode : S.Mode) (second : Bool) (index : Bytes) (idx : ℕ → Bytes) : Iop.Verifier ℕ (System.Outcome p) :=
  verifier S.config S.toGround (fun σ ρ => (second, σ, ρ)) (S.online second) S.begin (S.seenAll mode index idx) 0

/-- Stack k's copy, value and weights, as its oracle and index give them. -/
noncomputable def stackWord (idx : ℕ → Bytes) (words : ℕ → Oracle) (k : ℕ) : List ℕ → ZMod p := oracleLeaf ((S.side k).codeAt true).n (S.side k).rows (words k)
noncomputable def stackVal (idx : ℕ → Bytes) (words : ℕ → Oracle) (k : ℕ) : List ℕ → ZMod p :=
  valueF S.pt (S.stackWord idx words k) (readLeaf [1, (S.side k).rows - 1] ((idx k).drop 32)) (readLeaf [1] (idx k)) (S.side k).rows ((S.side k).codeAt true)
noncomputable def stackWts (idx : ℕ → Bytes) (words : ℕ → Oracle) (k : ℕ) : List ℕ → ZMod p :=
  (S.safe k).load (words k) (readLeaf [1, (S.side k).rows - 1] ((idx k).drop 32)) (readLeaf [1] (idx k))
/-- All leaves at the start: the unseen copies, values and weights, beside what the verifier sees. -/
noncomputable def start0 (mode : S.Mode) (index : Bytes) (idx : ℕ → Bytes) (word : Oracle) (words : ℕ → Oracle) (i : ℕ) : List ℕ → ZMod p :=
  if i = given then oracleLeaf (S.codeAt true).n S.rows word
  else if i = givenVal then valueF S.pt (oracleLeaf (S.codeAt true).n S.rows word) (readLeaf [1, S.rows - 1] (index.drop 32)) (readLeaf [1] index) S.rows (S.codeAt true)
  else if i = wts then S.model.load word (readLeaf [1, S.rows - 1] (index.drop 32)) (readLeaf [1] index)
  else if 8 ≤ i ∧ i < 8 + 5 * S.count ∧ (i - 8) % 5 = 0 then S.stackWord idx words ((i - 8) / 5)
  else if 8 ≤ i ∧ i < 8 + 5 * S.count ∧ (i - 8) % 5 = 3 then S.stackVal idx words ((i - 8) / 5)
  else if 8 ≤ i ∧ i < 8 + 5 * S.count ∧ (i - 8) % 5 = 4 then S.stackWts idx words ((i - 8) / 5)
  else S.seenAll mode index idx i

section leaves
variable {S} {mode : S.Mode} {index : Bytes} {idx : ℕ → Bytes} {word : Oracle} {words : ℕ → Oracle} {k : ℕ}
theorem seenAll_ans (hk : k < S.count) : S.seenAll mode index idx (sAns k) = readLeaf [1, (S.side k).rows - 1] ((idx k).drop 32) := by
  rw [seenAll, if_pos (by kv_omega2), show (sAns k - 8) / 5 = k by kv_omega2]
theorem seenAll_z (hk : k < S.count) : S.seenAll mode index idx (sZ k) = readLeaf [1] (idx k) := by
  rw [seenAll, if_neg (by kv_omega2), if_pos (by kv_omega2), show (sZ k - 8) / 5 = k by kv_omega2]
theorem seenAll_rest {i} (h : ¬ (8 ≤ i ∧ i < 8 + 5 * S.count ∧ ((i - 8) % 5 = 1 ∨ (i - 8) % 5 = 2))) : S.seenAll mode index idx i = S.seenBatch mode index i := by
  rw [seenAll, if_neg (by omega), if_neg (by omega)]
theorem start0_rest {i} (h1 : i ≠ given) (h2 : i ≠ givenVal) (h3 : i ≠ wts) (h : ¬ (8 ≤ i ∧ i < 8 + 5 * S.count ∧ ((i - 8) % 5 = 0 ∨ (i - 8) % 5 = 3 ∨ (i - 8) % 5 = 4))) :
    S.start0 mode index idx word words i = S.seenAll mode index idx i := by
  rw [start0, if_neg h1, if_neg h2, if_neg h3, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
theorem start0_low {i} (h1 : i ≠ given) (h2 : i ≠ givenVal) (h3 : i ≠ wts) (h : i < 8) : S.start0 mode index idx word words i = S.seenBatch mode index i :=
  (start0_rest h1 h2 h3 (by omega)).trans (seenAll_rest (by omega))
theorem start0_word (hk : k < S.count) : S.start0 mode index idx word words (sWord k) = S.stackWord idx words k := by
  rw [start0, if_neg (by kv_omega2), if_neg (by kv_omega2), if_neg (by kv_omega2), if_pos (by kv_omega2), show (sWord k - 8) / 5 = k by kv_omega2]
theorem start0_val (hk : k < S.count) : S.start0 mode index idx word words (sVal k) = S.stackVal idx words k := by
  rw [start0, if_neg (by kv_omega2), if_neg (by kv_omega2), if_neg (by kv_omega2), if_neg (by kv_omega2), if_pos (by kv_omega2), show (sVal k - 8) / 5 = k by kv_omega2]
theorem start0_wts (hk : k < S.count) : S.start0 mode index idx word words (sWts k) = S.stackWts idx words k := by
  rw [start0, if_neg (by kv_omega2), if_neg (by kv_omega2), if_neg (by kv_omega2), if_neg (by kv_omega2), if_neg (by kv_omega2), if_pos (by kv_omega2),
    show (sWts k - 8) / 5 = k by kv_omega2]
theorem start0_ans (hk : k < S.count) : S.start0 mode index idx word words (sAns k) = readLeaf [1, (S.side k).rows - 1] ((idx k).drop 32) :=
  (start0_rest (by kv_omega2) (by kv_omega2) (by kv_omega2) (by kv_omega2)).trans (seenAll_ans hk)
theorem start0_z (hk : k < S.count) : S.start0 mode index idx word words (sZ k) = readLeaf [1] (idx k) :=
  (start0_rest (by kv_omega2) (by kv_omega2) (by kv_omega2) (by kv_omega2)).trans (seenAll_z hk)
end leaves

theorem oracle_lookup {β : Type} (n : ℕ) (a : β) (f : ℕ → β) {k} (hk : k < n) :
    ((given, a) :: (List.range n).map fun j => (sWord j, f j)).lookup (sWord k) = some (f k) := by
  refine lookup_of_mem (q := (sWord k, f k)) ?_ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩))
  simp only [List.map_cons, List.map_map]
  refine List.nodup_cons.2 ⟨?_, List.Nodup.map (fun x y h => by simp only [Function.comp] at h; kv_omega2) List.nodup_range⟩
  simp only [List.mem_map, List.mem_range, Function.comp, not_exists, not_and]; intro x _; kv_omega2

variable {S} (yes : S.Passes) {mode : S.Mode} {index : Bytes} {idx : ℕ → Bytes} {σ : Leaves (ZMod p)}
include yes
theorem seen_base {i} (hi : i ∈ S.batch.book.base) : S.seenAll mode index idx i = S.batchData mode i := by
  have := Stacks.big yes (List.mem_append_left _ hi)
  rw [seenAll_rest (by kv_omega2), System.seenBatch, System.seen, if_neg (by kv_omega2), if_neg (by kv_omega2), if_neg (by kv_omega2)]
  exact if_pos hi

/-- The start, at leaves that extend what the verifier sees. -/
theorem begin_sure {ρ} (see : Sees S.begin.shown σ (S.seenAll mode index idx))
    (value : σ givenVal = valueF S.pt (σ given) (σ givenAns) (σ givenZ) S.rows (S.codeAt true)) (load : σ wts = S.model.payload (σ givenVal))
    (value' : ∀ k < S.count, σ (sVal k) = valueF S.pt (σ (sWord k)) (σ (sAns k)) (σ (sZ k)) (S.side k).rows ((S.side k).codeAt true))
    (load' : ∀ k < S.count, σ (sWts k) = (S.safe k).payload (σ (sVal k)))
    (words : ∀ i ∈ [given, copy], clip [(S.codeAt true).n - 1, S.rows - 1] (σ i) = σ i)
    (word : ∀ k < S.count, clip [((S.side k).codeAt true).n - 1, (S.side k).rows - 1] (σ (sWord k)) = σ (sWord k)) :
    Sure S.toGround S.config S.begin (S.batchData mode) σ ρ := by
  have at' (i) (hi : i ∈ S.begin.shown) : σ i = S.seenAll mode index idx i := (see i hi).symm
  have atM (i) (hi : i ∈ [dom, givenAns, givenZ]) : σ i = S.seenBatch mode index i :=
    have h8 : i < 8 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl <;> decide
    (at' i (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hi)))).trans (seenAll_rest (by omega))
  have atS (k) (hk : k < S.count) (i) (hi : i ∈ [sAns k, sZ k]) : σ i = S.seenAll mode index idx i :=
    at' i (List.mem_append_left _ (List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, hi⟩))
  have base i (hi : i ∈ S.batch.book.base) : σ i = S.batchData mode i :=
    (at' i (List.mem_append_right _ (List.mem_append_right _ hi))).trans (seen_base yes hi)
  refine ⟨Stacks.tidy yes, ⟨atM dom (by decide), base⟩,
    ⟨List.forall_mem_cons.2 ⟨(System.holds_past (S := S.model)).2 (by rw [load]; exact clip_clip _ _), List.forall_mem_map.2 fun k hk => (Claim.holds_reid _ _).2
      ((System.holds_past (S := S.safe k)).2 ?_)⟩, List.forall_mem_nil _⟩,
    List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun k hk => value' k (List.mem_range.1 hk), List.forall_mem_singleton.2 value⟩, ?_, S.prime, nofun⟩
  · have hk := List.mem_range.1 hk
    simp only [Function.comp_apply, reid_wts, reid_ne (show sVal k ≠ wts by kv_omega2)]
    rw [load' k hk]; exact clip_clip _ _
  refine List.forall_mem_append.2 ⟨List.forall_mem_flatMap.2 fun k hk => ?_, List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨?_, fun q hq a => absurd (List.mem_map_of_mem hq) a⟩,
    fun q hq _ a => absurd (List.mem_cons_of_mem _ (List.mem_map_of_mem hq)) a⟩⟩
  · have hk := List.mem_range.1 hk
    simp only [Stacks.stackFixed, List.forall_mem_cons]
    refine ⟨fun _ _ => word k hk, fun _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_, nofun⟩
    · rw [atS k hk (sAns k) List.mem_cons_self, seenAll_ans hk]; exact clip_clip _ _
    · rw [atS k hk (sZ k) (List.mem_cons_of_mem _ List.mem_cons_self), seenAll_z hk]; exact clip_clip _ _
    · rw [value' k hk]; exact clip_clip _ _
    · rw [load' k hk]; exact clip_clip _ _
  · simp only [Programs.lent_batch, List.append_nil, List.forall_mem_cons]
    rw [words given (by decide), words copy (by decide), load, value, atM givenAns (by decide), atM givenZ (by decide), atM dom (by decide)]
    exact ⟨fun _ _ => clip_clip _ _, fun _ _ => rfl, fun _ _ => clip_clip _ _, fun _ _ => clip_clip _ _, fun _ _ => clip_clip _ _, fun _ _ => clip_clip _ _, fun _ _ => rfl,
      fun _ a => absurd List.mem_cons_self a, nofun⟩

theorem start_sees (word : Oracle) (words : ℕ → Oracle) : Sees S.begin.shown (S.start0 mode index idx word words) (S.seenAll mode index idx) := by
  intro i hi
  simp only [Stacks.begin, Programs.start, Programs.lent_batch, List.map_nil, List.append_nil, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false, Programs.part, ite_true] at hi
  rcases hi with ⟨k, hk, h⟩ | h | h
  · rcases h with rfl | rfl
    · exact ((start0_ans hk).trans (seenAll_ans hk).symm).symm
    · exact ((start0_z hk).trans (seenAll_z hk).symm).symm
  · exact (start0_rest (by kv_omega2) (by kv_omega2) (by kv_omega2) (by kv_omega2)).symm
  · have := Stacks.big yes (List.mem_append_left _ h)
    exact (start0_rest (by kv_omega2) (by kv_omega2) (by kv_omega2) (by kv_omega2)).symm

theorem start_copy (word : Oracle) (words : ℕ → Oracle) : S.start0 mode index idx word words copy = 0 :=
  (start0_low (by decide) (by decide) (by decide) (by decide)).trans (if_neg fun h => absurd (Stacks.big yes (List.mem_append_left _ h)) (by kv_omega2))

/-- **The batch's proof gives every client's claim and every bit check's verdict, of the model's weights and the
weights of all stacks that the copies fix.** -/
theorem batch_enforces (far : S.Grounded) (one : S.Settled) (forcing : S.Forces) (mode : S.Mode) (second : Bool) (index : Bytes) (idx : ℕ → Bytes)
    (word : Oracle) (words : ℕ → Oracle) (entries : ℕ → Sealed) {claim : System.Outcome p → Prop}
    (h : ∀ outcome, (∀ (w : S.model.Weights) (s : ∀ k : Fin S.count, (S.safe k).Weights), S.model.Fixes index word w.1 →
      (∀ k : Fin S.count, (S.safe k).Fixes (idx k) (words k) (s k).1) → ∀ slot < S.slots,
      ∀ prompt : List Token, prompt.tail = (entries slot).prompt → S.client mode outcome slot (entries slot).masks prompt (entries slot).output →
        S.claimAll mode w.1 (fun k => (s k).1) prompt (entries slot).output ∧
        ∀ v ∈ S.read mode outcome slot (entries slot).verdictMasks, S.IsRight mode w.1 (fun k => (s k).1) prompt (entries slot).output v) → claim outcome) :
    (S.proofBatch mode second index idx).Enforces claim ((given, word) :: (List.range S.count).map fun k => (sWord k, words k))
      ((S.draws second).map (up ·.2)) := by
  by_cases some : ∃ (w : S.model.Weights) (s : ∀ k : Fin S.count, (S.safe k).Weights), S.model.Fixes index word w.1 ∧ ∀ k : Fin S.count, (S.safe k).Fixes (idx k) (words k) (s k).1
  swap; · exact enforces_always (fun _ => h _ fun w s a b => absurd ⟨w, s, a, b⟩ some) _ _ _
  obtain ⟨w₀, s₀, fixes, fixes'⟩ := some
  let client (q : ℕ × ℕ) : Leaves (ZMod p) :=
    update ((S.input mode q.1 (q.2 :: (entries q.1).prompt) (entries q.1).output).getD 0) mask (readLeaf S.maskShape (entries q.1).masks)
  let read (q : ℕ × ℕ) : Leaves (ZMod p) := update (S.reading mode q.1 q.2) mask (readLeaf S.maskShape (entries q.1).verdictMasks)
  have see := start_sees yes (mode := mode) (index := index) (idx := idx) word words
  have hush i (a : i ∈ S.mute.1 ∨ i ∈ S.mute.2) {mine : Leaves (ZMod p)} (e : mine i = 0) {x} : i ∈ S.config.own ∧ update mine mask x i = 0 :=
    have own := far.2.1 i (List.mem_append.2 a)
    ⟨List.mem_cons_of_mem _ own, (update_of_ne (by have := Stacks.big yes (List.mem_append_right _ own); kv_omega2) _ _).trans e⟩
  have base i (hi : i ∈ S.batch.book.base) := (see i (List.mem_append_right _ (List.mem_append_right _ hi))).symm.trans (seen_base yes hi)
  have rk {k : ℕ} (hk : k < S.count) : sWord k < 8 + 5 * S.count ∧ sWord k ≠ 7 ∧ sAns k < 8 + 5 * S.count ∧ sAns k ≠ 7 ∧ sZ k < 8 + 5 * S.count ∧ sZ k ≠ 7 ∧
      sVal k < 8 + 5 * S.count ∧ sVal k ≠ 7 ∧ sWts k < 8 + 5 * S.count ∧ sWts k ≠ 7 := by kv_omega2
  have sure := begin_sure (ρ := 0) yes see rfl rfl
    (fun k hk => by rw [start0_val hk, start0_word hk, start0_ans hk, start0_z hk]; rfl)
    (fun k hk => by rw [start0_wts hk, start0_val hk]; rfl)
    (List.forall_mem_cons.2 ⟨clip_clip _ _, List.forall_mem_singleton.2 (by
      rw [start_copy yes]; exact funext fun _ => ite_self _)⟩)
    (fun k hk => by rw [start0_word hk]; exact clip_clip _ _)
  obtain ⟨ran, -, met⟩ := Stacks.ran yes second
  rw [proofBatch]
  have all : Holders S.config ((List.range S.slots ×ˢ List.range S.classes).map client ++ (List.range S.slots ×ˢ List.range S.verdicts).map read) :=
    ⟨_, _, rfl, by simp [Stacks.config, Programs.cfg, List.length_product], by simp [Stacks.config, List.length_product],
      List.forall_mem_map.2 fun q _ i a => hush i (.inl a) (by cases e : S.input mode q.1 _ _; exacts [rfl, far.2.2.1 _ _ _ _ _ e i a]),
      List.forall_mem_map.2 fun q _ i a => hush i (.inr a) (far.2.2.2 _ _ _ i a)⟩
  refine KL.enforce (one.1.2 mode) S.prime far.1 all _ (yes.argues second p _ _ _ _ _ S.prime (one.1.2 mode) far.1 all)
    ⟨sure, nofun, List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun k hk => ?_, List.forall_mem_cons.2 ⟨fixes.1, List.forall_mem_singleton.2
      fun good => (congrArg S.Format (fixes.load yes.modelOk good)).mpr w₀.2.2⟩⟩,
      fun _ _ s m => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 m
        exact fun h => ⟨_, List.mem_singleton_self _, h⟩⟩ see
    (List.forall_mem_cons.2 ⟨⟨word, rfl, fun a c h => ?_⟩, List.forall_mem_map.2 fun k hk => ⟨words k, oracle_lookup _ _ _ (List.mem_range.1 hk), fun a c h => ?_⟩⟩)
    fun y σ τ ρ run final t see kept shared => h _ fun w s fixes fixes' slot hs prompt tail holds => ?_
  · -- each stack's copy is outside the code at its points
    have hk := List.mem_range.1 hk
    show outsideF _ _ _ _ _
    rw [start0_word hk, start0_z hk]; exact (fixes' ⟨k, hk⟩).1
  · have e := lookup_of_mem (Stacks.tidy yes).apart h
    have e' := lookup_of_mem (Stacks.tidy yes).apart (q := (given, [(S.codeAt true).n - 1, S.rows - 1]))
      (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
    obtain ⟨rfl, rfl⟩ : (S.codeAt true).n - 1 = a ∧ S.rows - 1 = c := by simpa using e'.symm.trans e
    rfl
  · have hk := List.mem_range.1 hk
    have e := lookup_of_mem (Stacks.tidy yes).apart h
    have e' := lookup_of_mem (Stacks.tidy yes).apart (q := (sWord k, [((S.side k).codeAt true).n - 1, (S.side k).rows - 1]))
      (List.mem_append_left _ (List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, List.mem_cons_self⟩))
    obtain ⟨rfl, rfl⟩ : ((S.side k).codeAt true).n - 1 = a ∧ (S.side k).rows - 1 = c := by simpa using e'.symm.trans e
    rw [start0_word hk, show width (sWord k) = 16 from if_pos (by have := yes.few; kv_omega2)]
    rfl
  obtain rfl : S.final second = y := Option.some.inj (ran.symm.trans run)
  have low i (hi : i < 8 + 5 * S.count ∧ i ≠ 7) mine : withOwn S.config σ mine i = S.start0 mode index idx word words i :=
    (if_neg (Stacks.low yes hi).2).trans (kept i (Stacks.low yes hi).1)
  have lowM i (hi : i < 8 ∧ i ≠ 7) mine : withOwn S.config σ mine i = S.start0 mode index idx word words i := low i ⟨by kv_omega2, hi.2⟩ mine
  have goal {mine masks} (hm : update mine mask (readLeaf S.maskShape masks) ∈ (List.range S.slots ×ˢ List.range S.classes).map client ++
      (List.range S.slots ×ˢ List.range S.verdicts).map read) (pass : S.ownPass (second, τ, ρ) mine masks) : let μ := withOwn S.config σ (update mine mask (readLeaf S.maskShape masks))
      μ wts = w.1 ∧ (∀ k : Fin S.count, μ (sWts k) = (s k).1) ∧ (∀ q ∈ S.batch.own, μ q.1 = mine q.1) ∧ ∃ R ∈ S.batch.rules, R.Holds S.toGround μ 0 0 := by
    obtain ⟨g, hg, k⟩ := t.goal final see hm shared fun c a b => List.all_eq_true.1 pass c (List.mem_filter.2 ⟨a, by simpa using b⟩)
    obtain ⟨a, R, b, c⟩ := met g hg
    have good := k.2 _ (a List.mem_cons_self)
    simp (disch := decide) only [Debt.Holds, Programs.word, lowM] at good
    refine ⟨(low wts ⟨by kv_omega2, by decide⟩ _).trans (fixes.load yes.modelOk good), fun j => ?_, fun q hq => ?_,
      R, b, (Props.holds_nameless (yes.nameless R b)).1 (k.sub c)⟩
    · have good := k.2 _ (a (List.mem_cons_of_mem _ (List.mem_map.2 ⟨j, List.mem_range.2 j.2, rfl⟩)))
      have r := rk j.2
      simp only [Debt.Holds, Stacks.other] at good
      rw [low _ ⟨r.1, r.2.1⟩, low _ ⟨r.2.2.1, r.2.2.2.1⟩, low _ ⟨r.2.2.2.2.1, r.2.2.2.2.2.1⟩, start0_word j.2, start0_ans j.2, start0_z j.2] at good
      rw [low _ ⟨r.2.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2.2⟩, start0_wts j.2]
      exact (fixes' j).load (yes.sidesOk j j.2) good
    have := Stacks.big yes (List.mem_append_right _ (List.mem_map_of_mem hq))
    exact (if_pos (List.mem_cons_of_mem _ (List.mem_map_of_mem hq))).trans (update_of_ne (by kv_omega2) _ _)
  obtain ⟨formed, pass⟩ := of_decide_eq_true holds
  obtain ⟨mine, input, passes⟩ := (Option.any_eq_true _ _).1 pass
  obtain ⟨ne, cls, -⟩ := of_decide_eq_true formed
  obtain ⟨k, rest, rfl⟩ := List.exists_cons_of_ne_nil ne
  obtain rfl : rest = _ := tail
  obtain ⟨hw, hs', own, rule⟩ := goal (List.mem_append_left _ (List.mem_map.2 ⟨(slot, k), List.pair_mem_product.2 ⟨List.mem_range.2 hs, List.mem_range.2 cls⟩,
    by simp only [client, input, Option.getD_some]⟩)) passes
  have base := fun m => (t.toSure.withOwn m).based.2
  have ws : (fun j : Fin S.count => withOwn S.config σ (update mine mask (readLeaf S.maskShape (entries slot).masks)) (sWts j)) = fun j => (s j).1 := funext hs'
  have shaped : ∀ j : Fin S.count, S.Shaped j (withOwn S.config σ (update mine mask (readLeaf S.maskShape (entries slot).masks)) (sWts j)) :=
    fun j => by rw [hs' j]; exact (s j).2.2
  refine ⟨?_, fun v hv => ?_⟩
  · have := forcing.2.2.1 mode slot _ _ mine _ hs input (base _) own (by rw [hw]; exact w.2.2) shaped rule
    rwa [hw, ws] at this
  have pass' := List.find?_some hv
  have lt := List.mem_of_find?_eq_some hv
  obtain ⟨-, hs'', own', rule'⟩ := goal (List.mem_append_right _ (List.mem_map_of_mem (a := (slot, v)) (List.pair_mem_product.2 ⟨List.mem_range.2 hs, lt⟩))) pass'
  have := forcing.2.2.2 mode slot _ _ mine _ _ _ hs (List.mem_range.1 lt) input (base _) (fun i hi => (if_neg hi).trans (if_neg hi).symm)
    (fun q hq => ⟨own q hq, own' q hq⟩) (by rw [hw]; exact w.2.2) shaped rule rule'
  rwa [hw, ws] at this

end Stacked
end KVSound.NStack

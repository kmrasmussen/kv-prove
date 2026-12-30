/- KVSound/KlvN.lean: FlashProve 2's texts (`KL.Klv.Papers`) with a list of committed stacks
instead of exactly a model and a safeguard, and the kernel's yes and count (`KL.Klv.prepared`)
for that list.

FlashProve 2's `Papers` has `(model guard : Half)`. Here `PapersN` has `model : Half` and
`others : List Half`: the safeguard first, then any number of KV stacks. Everything that only
needs the one-time side of a stack is done for every n. The batch's schedule is the one piece
FlashProve 2 has only for two words (`KL.Pair`, with the fixed leaves `guardWord`..`guardWts`),
so it enters as a `Kernel` interface; `pairKernel` instantiates it with FlashProve 2's `Pair`
and `preparedN_two` shows that, for one extra stack, `preparedN` is FlashProve 2's `prepared`. -/
import KL.Klv
namespace KVSound.KlvN
open KL KL.Klv KL.Run KL.File KL.Hash KL.Word KL.Act KL.Ends HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference
open scoped NNRat

/-! ## Texts with a list of stacks -/

/-- `KL.Klv.Papers` with `others : List Half` in place of `guard : Half`. -/
structure PapersN where
  model : Half
  /-- The committed words after the model: the safeguard first, then KV stacks. -/
  others : List Half
  (slots classes verdicts told : ℕ)
  maskShape : List ℕ
  part : KL.Part
  data : Data
  moves : Tries (List Move)
  cards : List ℕ
  certs : List Cert
  kinds : Kinds
  describe : Bytes
  terms : Terms
  spans : ℕ := 1
  lists : List (ℕ × Bool × Array ℕ) := []
  room : Array ℕ := #[]
  index : Index := {}
  (states indexFrame : Bytes := [])
  scores : ℕ := 2 ^ 42 - 1
  hottest : ℕ := 320

namespace PapersN
variable (T : PapersN)
/-- FlashProve 2's two-word texts with `g` as the second word. -/
def view (g : Half) : Papers :=
  { model := T.model, guard := g, slots := T.slots, classes := T.classes, verdicts := T.verdicts, told := T.told, maskShape := T.maskShape,
    part := T.part, data := T.data, moves := T.moves, cards := T.cards, certs := T.certs, kinds := T.kinds, describe := T.describe,
    terms := T.terms, spans := T.spans, lists := T.lists, room := T.room, index := T.index, states := T.states, indexFrame := T.indexFrame,
    scores := T.scores, hottest := T.hottest }
/-- The texts as FlashProve 2 has them: the first stack is the safeguard. -/
def two : Papers := T.view (T.others.headD T.model)
def halves : List Half := T.model :: T.others
/-- The program of a word does not depend on which word is second. -/
def programs (h : Half) : Programs := (T.view T.model).programs h
theorem programs_view (g h : Half) : (T.view g).programs h = T.programs h := rfl
/-- The one-time side of the model, and of a stack. -/
def side0 : Programs := (T.view T.model).pair.side false
def sideOf (h : Half) : Programs := (T.view h).pair.side true
theorem side0_view (g : Half) : (T.view g).pair.side false = T.side0 := rfl
def sides : List Programs := T.side0 :: T.others.map T.sideOf
/-- The texts without moves, which the one-time schedules are run on. -/
def light : PapersN := { T with moves := ([], none) }
end PapersN

/-- FlashProve 2's texts as texts with one stack. -/
def ofPapers (T : Papers) : PapersN :=
  { model := T.model, others := [T.guard], slots := T.slots, classes := T.classes, verdicts := T.verdicts, told := T.told, maskShape := T.maskShape,
    part := T.part, data := T.data, moves := T.moves, cards := T.cards, certs := T.certs, kinds := T.kinds, describe := T.describe,
    terms := T.terms, spans := T.spans, lists := T.lists, room := T.room, index := T.index, states := T.states, indexFrame := T.indexFrame,
    scores := T.scores, hottest := T.hottest }
theorem ofPapers_two (T : Papers) : (ofPapers T).two = T := rfl
theorem ofPapers_view (T : Papers) : (ofPapers T).view T.guard = T := rfl
theorem ofPapers_light (T : Papers) : (ofPapers T).light = ofPapers { T with moves := ([], none) } := rfl

/-! ## The kernel's yes and count for n stacks -/

/-- The schedules for the model, for each stack, and for the batch. -/
structure ReadyN where
  model : Bool → Ahead × Ahead
  others : List (Bool → Ahead × Ahead)
  batch : Ahead × Ahead
def ReadyN.ofReady (R : Ready) : ReadyN := ⟨R.model, [R.guard], R.batch⟩

/-- What the batch must give: its schedule, its own sanity, and the works and errors of its
tosses, which its schedule bounds. FlashProve 2 has this only for two words (`pairKernel`). -/
structure Kernel where
  ahead : Bool → Except ℕ Ahead
  /-- Whether there is a second attempt; with none, both attempts are the first. -/
  tries : Bool
  same : tries = false → ahead true = ahead false
  sane : Bool
  dues : Bool → List (ℕ × ℚ≥0)
  ahead_ok : ∀ b A, ahead b = .ok A → ∃ cfg ms z last, A.Of cfg ms z last (dues b)

/-- The schedules of all words, by linking and attempt, and of the batch. -/
def allOf (onces : List (Bool → Bool → Ahead)) (B : Bool → Ahead) : List (Bool → Ahead) := (onces.flatMap fun t => [t false, t true]) ++ [B]
/-- The largest of a list, 0 for none. -/
def maxs : List ℚ≥0 → ℚ≥0 | [] => 0 | [a] => a | a :: b :: l => max a (maxs (b :: l))

namespace PapersN
variable (T : PapersN)
/-- The largest sampling error of the words. -/
def sample : ℚ≥0 := maxs (T.halves.map fun h => errSample (T.programs h).rows (T.programs h).code)
/-- Each one-time side is sane and has a batch-free schedule, and the batch is sane. -/
def saneN (K : Kernel) : Bool := (∀ P ∈ T.sides, P.sane ∧ (P.aheadBatch false).toBool) ∧ K.sane
/-- **The count** for n words: the generalisation of `KL.Pair.counted`. -/
def countedN (onces : List (Bool → Bool → Ahead)) (B : Bool → Ahead) (round total : ℚ≥0) : Bool :=
  T.sample ≤ round ∧ (∀ A ∈ allOf onces B, ((larger A).1 : ℚ≥0) / 2 ^ 256 ≤ round) ∧
    2 * onces.length * T.sample + (((allOf onces B).map fun A => (larger A).2).sum : ℕ) / 2 ^ 256 ≤ total
end PapersN

/-- Some of each, or none. -/
def allSome {α : Type} : List (Option α) → Option (List α)
  | [] => some []
  | x :: l => x.bind fun a => (allSome l).map (a :: ·)

variable (T : PapersN) (round total : ℚ≥0)
/-- **The kernel's yes and count** for n words; `KL.Klv.prepared` with a safeguard is the case of one stack. -/
def preparedN (T : PapersN) (round total : ℚ≥0) (K : PapersN → Kernel) : Option ReadyN := let U := T.light
  let a := Task.spawn (prio := .dedicated) fun _ => told "one-time schedule" (ties U.side0 U.model)
  let bs := U.others.map fun h => Task.spawn (prio := .dedicated) fun _ => told "a stack's schedule" (ties (U.sideOf h) h)
  (told "batch's schedule" (both (K T).tries (K T).ahead)).bind fun c => a.get.bind fun a => (allSome (bs.map (·.get))).bind fun bs => told "sizes and count" <|
    if U.saneN (K U) ∧ U.countedN ((fun l => pick (a l)) :: bs.map fun b l => pick (b l)) (pick c) round total then some ⟨a, bs, c⟩ else none

/-! ## FlashProve 2's lemmas on schedules, verbatim from `KL/KlvOk.lean` (not in the olean cache) -/

theorem both_ok {α : Type} {t : Option α} {f q} (same : t = none → f true = f false) (h : both t.isSome f = some q) (b) : f b = .ok (pick q b) := by
  have ok {x : Except ℕ Ahead} {a} (h : x.toOption = some a) : x = .ok a := match x, h with | .ok _, h => congrArg _ (Option.some.inj h)
  cases t <;> simp only [both, Task.spawn, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.isSome, if_true, Bool.false_eq_true, if_false] at h
  · obtain ⟨a, h, rfl⟩ := h; cases b; exacts [ok h, (same rfl).trans (ok h)]
  · obtain ⟨a, h, c, h', rfl⟩ := h; cases b; exacts [ok h, ok h']
/-- `both_ok` with the flag as a Bool. -/
theorem both_ok' {two : Bool} {f q} (same : two = false → f true = f false) (h : both two f = some q) (b) : f b = .ok (pick q b) := by
  cases two
  · exact both_ok (t := (none : Option Unit)) (fun _ => same rfl) h b
  · exact both_ok (t := some ()) nofun h b
theorem at_same {α : Type} {t : Tries α} (e : t.2 = none) : t.at true = t.at false := by simp [Tries.at, e]
theorem linked_ok {S : Programs} (e : S.link = S.offline) {b A} (h : S.aheadTie false b = .ok A) (l) : S.aheadTie l b = .ok A := by
  cases l; exact h
  simp only [Programs.aheadTie, Programs.tie, e, ite_self, Swift.ahead, Swift.counted, if_true, Bool.false_eq_true, if_false] at h ⊢
  split at h <;> rename_i o
  · split at h <;> cases h
    rename_i k; obtain ⟨a, y, b, c, d, f⟩ := Door.ok k
    rw [if_pos o, if_pos (Door.more o ⟨a, y, b, c, fun g m => ⟨(d g m).1, nofun⟩, f⟩)]; rfl
  split at h; cases h
  rw [if_neg o, if_neg ‹_›]
  split at h; cases h
  split at h <;> cases h
  rename_i g
  refine congrArg (Except.map _) (if_pos ⟨g.1, ?_, g.2.2⟩)
  have := g.2.1
  simp only [Swift.meets, List.all_eq_true, Bool.and_eq_true] at this ⊢
  exact fun x hx => ⟨(this x hx).1, rfl⟩
theorem ties_ok {S : Programs} {h : Half} {A} (e : ∀ l, S.tie l = (h.tries l).at) (g : ties S h = some A) (l b) : S.aheadTie l b = .ok (pick (A l) b) := by
  simp only [ties, Option.bind_eq_some_iff, Option.map_eq_some_iff] at g
  obtain ⟨a, ha, c, hc, rfl⟩ := g
  have same (l) (n : (h.tries l).2 = none) : S.aheadTie l true = S.aheadTie l false := by simp only [Programs.aheadTie, e, at_same n]
  have x := both_ok (same false) ha b
  cases l; exact x
  split at hc <;> rename_i k
  · exact both_ok (same true) hc b
  · cases hc; exact linked_ok ((e true).trans (by rw [show S.offline = _ from e false]; simp [Half.tries, Option.not_isSome_iff_eq_none.1 k])) x true

/-! ## What a yes gives, for any number of stacks -/

theorem allSome_eq {α : Type} : ∀ {l : List (Option α)} {r}, allSome l = some r → List.Forall₂ (fun x a => x = some a) l r
  | [], r, h => by obtain rfl := Option.some.inj h; exact .nil
  | x :: l, r, h => by
    simp only [allSome, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, r', hr, rfl⟩ := h
    exact .cons ha (allSome_eq hr)

theorem forall₂_mem {α β : Type} {R : α → β → Prop} : ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ {a}, a ∈ l₁ → ∃ b ∈ l₂, R a b
  | [], _, .nil, _, m => by cases m
  | _ :: _, _ :: _, .cons h t, _, m => by
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨_, List.mem_cons_self .., h⟩
    · obtain ⟨b, hb, r⟩ := forall₂_mem t m; exact ⟨b, List.mem_cons_of_mem _ hb, r⟩
theorem allSome_one {α : Type} {x : Option α} {a : α} (h : x = some a) : allSome [x] = some [a] := by rw [allSome, h]; rfl

variable {T round total} {K : PapersN → Kernel} {R : ReadyN}
/-- **A yes of `preparedN`**: the schedule of the model's and of every stack's one-time program,
the batch's schedule, the sanity of all and the count. -/
theorem preparedN_ok (h : preparedN T round total K = some R) :
    (∀ l b, T.light.side0.aheadTie l b = .ok (pick (R.model l) b)) ∧
    List.Forall₂ (fun g r => ∀ l b, (T.light.sideOf g).aheadTie l b = .ok (pick (r l) b)) T.others R.others ∧
    (∀ b, (K T).ahead b = .ok (pick R.batch b)) ∧ T.light.saneN (K T.light) ∧
    T.light.countedN ((fun l => pick (R.model l)) :: R.others.map fun r l => pick (r l)) (pick R.batch) round total := by
  simp only [preparedN, told_eq, Task.spawn, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, List.map_map] at h
  obtain ⟨c, hc, a, ha, bs, hbs, g, ⟨⟩⟩ := h
  refine ⟨ties_ok (fun l => by cases l <;> rfl) ha, ?_, both_ok' (K T).same hc, g.1, g.2⟩
  have := allSome_eq hbs
  rw [List.forall₂_map_left_iff] at this
  exact this.imp fun x r e => ties_ok (fun l => by cases l <;> rfl) e

/-- A one-time side alone is accepted by its schedules (as in `KL.Pair.passes_of`). -/
theorem alone_accepts {Q : Programs} {A : Bool → Bool → Ahead} (sane : Q.alone.sane ∧ (Q.alone.aheadBatch false).toBool) (once : ∀ l b, Q.alone.aheadTie l b = .ok (A l b)) : Q.alone.accepts := by
  have := sane.2
  cases e : Q.alone.aheadBatch false with
  | error => simp [e, Except.toBool] at this
  | ok B => exact Programs.accepts_of (B := fun _ => B) sane.1 once fun _ => e
/-- **Every word's one-time program is accepted**, for any number of stacks. -/
theorem preparedN_accepts (h : preparedN T round total K = some R) : T.light.side0.accepts ∧ ∀ g ∈ T.others, (T.light.sideOf g).accepts := by
  obtain ⟨m, s, -, sane, -⟩ := preparedN_ok h
  have all := (of_decide_eq_true sane).1
  refine ⟨alone_accepts (all _ (List.mem_cons_self ..)) m, fun g hg => ?_⟩
  obtain ⟨r, -, hr⟩ := forall₂_mem s hg
  exact alone_accepts (all _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hg))) hr

/-! ## The count, for any number of stacks -/

/-- The credited errors of each word's one-time proof and link, at the attempts chosen. -/
def credits : List (Programs × Bool × Bool) → List ℚ≥0
  | [] => []
  | (P, a, a') :: l => P.credited false (P.tie false a).moves ++ P.credited false (P.tie true a').moves ++ credits l
/-- **The count holds** for n words: `KL.Pair.bounded` with a list of one-time sides. -/
def PapersN.BoundedN (T : PapersN) (K : Kernel) (round total : ℚ≥0) : Prop := ∀ (secs : List (Bool × Bool)), secs.length = T.sides.length → ∀ c : Bool,
  let all := credits (T.sides.zip secs) ++ (K.dues c).map fun q => q.2 / 2 ^ q.1
  (∀ e ∈ T.sample :: all, e ≤ round) ∧ 2 * T.sides.length * T.sample + all.sum ≤ total

theorem credits_le {round : ℚ≥0} : ∀ {P : List Programs} {O : List (Bool → Bool → Ahead)} (secs : List (Bool × Bool)),
    List.Forall₂ (fun P t => ∀ l b, P.aheadTie l b = .ok (t l b)) P O → secs.length = P.length →
    (∀ A ∈ O.flatMap (fun t => [t false, t true]), ((larger A).1 : ℚ≥0) / 2 ^ 256 ≤ round) →
    (∀ e ∈ credits (P.zip secs), e ≤ round) ∧ (credits (P.zip secs)).sum ≤ (((O.flatMap fun t => [t false, t true]).map fun A => (larger A).2).sum : ℕ) / 2 ^ 256
  | [], [], [], .nil, _, _ => by simp [credits]
  | [], [], _ :: _, .nil, len, _ => by simp at len
  | _ :: _, _ :: _, [], .cons .., len, _ => by simp at len
  | P :: Ps, t :: O, (a, a') :: secs, .cons once rest, len, r => by
    have r1 := r (t false) (by rw [List.flatMap_cons]; exact List.mem_append_left _ (List.mem_cons_self ..))
    have r2 := r (t true) (by rw [List.flatMap_cons]; exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
    have r3 : ∀ A ∈ O.flatMap (fun t => [t false, t true]), ((larger A).1 : ℚ≥0) / 2 ^ 256 ≤ round := fun A h => r A (by rw [List.flatMap_cons]; exact List.mem_append_right _ h)
    have x := (Programs.aheadTie_ok (once false a)).2.larger r1
    have y := (Programs.aheadTie_ok (once true a')).2.larger r2
    have z := credits_le secs rest (Nat.succ.inj len) r3
    simp only [List.zip_cons_cons, credits, List.forall_mem_append, List.sum_append, List.flatMap_cons, List.map_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, Nat.cast_add, add_div]
    exact ⟨⟨⟨x.1, y.1⟩, z.1⟩, add_le_add (add_le_add x.2 y.2) z.2⟩

/-- **The count of a yes holds**, for any number of stacks. -/
theorem preparedN_bounded (h : preparedN T round total K = some R) : T.light.BoundedN (K T) round total := by
  obtain ⟨m, s, b, -, cnt⟩ := preparedN_ok h
  intro secs len c
  have cnt := of_decide_eq_true cnt
  have F : List.Forall₂ (fun P t => ∀ l b, P.aheadTie l b = .ok (t l b)) T.light.sides ((fun l => pick (R.model l)) :: R.others.map fun r l => pick (r l)) :=
    .cons m ((List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 s)))
  obtain ⟨c1, c2⟩ := credits_le secs F len fun A hA => cnt.2.1 A (List.mem_append_left _ hA)
  obtain ⟨cfg, ms, z, last, o⟩ := (K T).ahead_ok c _ (b c)
  have w := o.larger (cnt.2.1 _ (List.mem_append_right _ (List.mem_singleton_self _)))
  refine ⟨List.forall_mem_cons.2 ⟨cnt.1, List.forall_mem_append.2 ⟨c1, w.1⟩⟩, le_trans ?_ cnt.2.2⟩
  rw [F.length_eq]
  simp only [allOf, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_add, add_div]
  exact add_le_add le_rfl (add_le_add c2 w.2)

/-! ## FlashProve 2's two words are the case of one stack -/

/-- The batch's part of `KL.Pair.sane`. -/
def pairRest (S : Pair) : Bool := S.slots < 2 ^ 32 ∧ apart S.begin.ids ∧ (∀ R ∈ S.batch.rules, R.names = []) ∧ S.indexed
/-- FlashProve 2's batch kernel for two words, with the first stack as the safeguard. -/
def pairKernel (T : PapersN) : Kernel where
  ahead := T.two.pair.ahead
  tries := T.moves.2.isSome
  same e := by
    have n : T.two.moves.2 = none := Option.not_isSome_iff_eq_none.1 (by simpa [PapersN.two, PapersN.view] using e)
    simp [Pair.ahead, Pair.path, Papers.programs, Papers.pair, at_same n]
  sane := pairRest T.two.pair
  dues := T.two.pair.dues
  ahead_ok _ _ h := ⟨_, _, _, _, (Pair.ahead_ok h).1⟩

theorem saneN_two (T : Papers) : (ofPapers T).saneN (pairKernel (ofPapers T)) = T.pair.sane := by
  refine decide_eq_decide.2 ⟨fun ⟨h, k⟩ => ⟨fun g => ?_, of_decide_eq_true k⟩, fun ⟨h, k⟩ => ⟨fun P m => ?_, decide_eq_true k⟩⟩
  · cases g
    · exact h _ (List.mem_cons_self ..)
    · exact h _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  · rcases List.mem_cons.1 m with rfl | m
    · exact h false
    · obtain ⟨g, gm, rfl⟩ := List.mem_map.1 m
      obtain rfl : g = T.guard := List.mem_singleton.1 gm
      exact h true
theorem countedN_two (T : Papers) (a b : Bool → Ahead × Ahead) (c : Ahead × Ahead) :
    (ofPapers T).countedN [fun l => pick (a l), fun l => pick (b l)] (pick c) round total = T.pair.counted (fun g l => pick ((if g then b else a) l)) (pick c) round total := by
  refine decide_eq_decide.2 (and_congr .rfl (and_congr .rfl (iff_of_eq (congrArg (· ≤ total) ?_))))
  have e : (ofPapers T).sample = T.pair.sample := rfl
  simp only [e, allOf, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil,
    List.length_cons, List.length_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, if_true, if_false]
  push_cast; ring
theorem preparedN_two_of {T : Papers} {R : Ready} (h : prepared T true round total = some R) : preparedN (ofPapers T) round total pairKernel = some (ReadyN.ofReady R) := by
  simp only [prepared, told_eq, Task.spawn, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, if_true] at h
  obtain ⟨c, hc, a, ha, b, hb, g, ⟨⟩⟩ := h
  simp only [preparedN, told_eq, Task.spawn, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, List.map_map]
  exact ⟨c, hc, a, ha, [b], allSome_one hb, ⟨(saneN_two { T with moves := ([], none) }).trans g.1, (countedN_two { T with moves := ([], none) } a b c).trans g.2⟩, rfl⟩
theorem preparedN_two_some {T : Papers} {R : ReadyN} (h : preparedN (ofPapers T) round total pairKernel = some R) : ∃ R', prepared T true round total = some R' ∧ R = ReadyN.ofReady R' := by
  simp only [preparedN, told_eq, Task.spawn, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, List.map_map] at h
  obtain ⟨c, hc, a, ha, bs, hbs, g, ⟨⟩⟩ := h
  have f := allSome_eq hbs
  change List.Forall₂ _ [_] bs at f
  rw [List.forall₂_cons_left_iff] at f
  obtain ⟨b, r, hb, hr, rfl⟩ := f
  rw [List.forall₂_nil_left_iff] at hr
  subst hr
  refine ⟨⟨a, b, c⟩, ?_, rfl⟩
  simp only [prepared, told_eq, Task.spawn, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, if_true]
  exact ⟨c, hc, a, ha, b, hb, ⟨(saneN_two { T with moves := ([], none) }).symm.trans g.1, (countedN_two { T with moves := ([], none) } a b c).symm.trans g.2⟩, rfl⟩
/-- **For one stack, `preparedN` is FlashProve 2's `prepared` with a safeguard.** -/
theorem preparedN_two (T : Papers) : preparedN (ofPapers T) round total pairKernel = (prepared T true round total).map ReadyN.ofReady := by
  apply Option.ext; intro R
  simp only [Option.map_eq_some_iff]
  constructor
  · intro h; obtain ⟨R', e, rfl⟩ := preparedN_two_some h; exact ⟨R', e, rfl⟩
  · rintro ⟨R', e, rfl⟩; exact preparedN_two_of e

/-! ## The checks ahead of all proofs (`KL.Klv.ready`, `KL.Klv.ahead`) -/

/-- `KL.Klv.ready` for n stacks: the same for texts without an index. -/
def readyN (T : PapersN) (round total : ℚ≥0) (K : PapersN → Kernel) : Option ReadyN := if T.index = {} then preparedN T round total K else none
theorem readyN_bare {T : PapersN} {round total K R} (h : readyN T round total K = some R) : T.index = {} ∧ preparedN T round total K = some R := Option.ite_none_right_eq_some.1 h
/-- `KL.Klv.ahead` (KlvTop.lean) for n stacks. The check of the matrices, `Kinds.certified` in
KindTop.lean, is not in the olean cache, so it enters as `cert`; nothing in it reads the stacks. -/
def aheadN (T : PapersN) (round total : ℚ≥0) (K : PapersN → Kernel) (cert rest : Unit → Bool) : Option ReadyN :=
  let a := Task.spawn cert; let b := Task.spawn rest
  told "the function" ((told "check matrices" ((readyN T round total K).filter fun _ => a.get)).filter fun _ => b.get)
theorem aheadN_ready {T : PapersN} {round total K cert rest R} (h : aheadN T round total K cert rest = some R) : readyN T round total K = some R ∧ cert () ∧ rest () := by
  simp only [aheadN, told_eq, Task.spawn] at h
  revert h; cases readyN T round total K <;> cases cert () <;> cases rest () <;> simp [Option.filter]
theorem readyN_two (T : Papers) {round total : ℚ≥0} : readyN (ofPapers T) round total pairKernel = (KL.Klv.ready T true round total).map ReadyN.ofReady := by
  show (if T.index = {} then preparedN (ofPapers T) round total pairKernel else none) = Option.map ReadyN.ofReady (if T.index = {} then KL.Klv.prepared T true round total else none)
  by_cases h : T.index = {}
  · rw [if_pos h, if_pos h]; exact preparedN_two T
  · rw [if_neg h, if_neg h]; rfl
end KVSound.KlvN

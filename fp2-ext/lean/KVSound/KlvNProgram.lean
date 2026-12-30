/- KVSound/KlvNProgram.lean: the per-proof program of `KL.Klv` (`checked`, `online`, `Desk.batch`)
for a list of committed stacks, and its agreement with FlashProve 2's for one stack.

What changes with n stacks: each stack's one-time proof is linked to its own commitment under
its own labels and copy leaf (FlashProve 2 fixes "safeguard"/"sample2"/`guardWord` for the
second word); the batch's statement and roots take each stack's in order; the batch's run
reads each stack's index at its own two leaves (FlashProve 2 fixes `guardZ`/`guardAns`). -/
import KVSound.KlvN
namespace KVSound.KlvN
open KL KL.Klv KL.Run KL.File KL.Hash KL.Word KL.Act KL.Ends HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
open scoped NNRat

/-! ## The batch with a list of links -/
section
variable {V : Type} (H : ByteArray → ByteArray) (C : ByteArray → ℕ → Drawn)
/-- `KL.File.batch` with the model's link and a list of stacks' links. -/
def batchN (configuration : Bytes) (model : Link ℕ) (others : List (Link ℕ)) (rounds : Bytes → Bytes → List Bytes → Q ℕ (Tests V)) (f : ByteArray) : Option (Bytes × Tests V) := whole f do
  let options ← takeL f 2
  let slotsRoot ← takeL f 32
  let free ← takeL f 32
  pure (slotsRoot, ← (rounds options model.data.1 (others.map (·.data.1))).start H C f "batch"
    (configuration ++ [] ++ model.statement ++ options ++ slotsRoot ++ free ++ others.flatMap (·.statement)) (model.roots ++ others.flatMap (·.roots)))
theorem batchN_one (configuration : Bytes) (model guard : Link ℕ) (rounds : Bytes → Bytes → List Bytes → Q ℕ (Tests V)) (rounds' : Bytes → Bytes → Bytes → Q ℕ (Tests V))
    (e : ∀ o d d', rounds o d [d'] = rounds' o d d') (f : ByteArray) : batchN H C configuration model [guard] rounds f = batch H C configuration model guard rounds' f := by
  simp only [batchN, batch, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil, e]
end

/-! ## Each stack's commitment under its own names -/

/-- The labels of a stack's one-time proof, its sample's label, and the batch leaf of its copy. -/
structure Names where
  (label sampleLabel : String)
  copy : ℕ
/-- FlashProve 2's names for the second word. -/
def guardNames : Names := ⟨"safeguard", "sample2", guardWord⟩
/-- `KL.Klv.Half.committed` with a stack's names. -/
def committedN (h : Half) (n : Names) : Committed ℕ Unit :=
  { h.committed true with label := n.label, sampleLabel := n.sampleLabel, copy := (n.copy, (h.committed true).copy.2) }
theorem committedN_guard (h : Half) : committedN h guardNames = h.committed true := rfl

/-! ## The batch's run with every stack's index -/

/-- Each stack's points and answers, at its two leaves. -/
def putAll : List ((ℕ × ℕ) × Half × Bytes) → Held → Held
  | [], s => s
  | ((z, ans), h, d) :: l, s => putAll l ((s.set z (bytesRep [1] d)).set ans (bytesRep [1, h.rows - 1] (d.drop 32)))
variable (T : PapersN) (log : Bool)
/-- `KL.Klv.online` with a safeguard, for a list of stacks whose indices sit at `places`. -/
def onlineN (places : List (ℕ × ℕ)) (A : Ahead × Ahead) (options index : Bytes) (indices : List Bytes) : Q ℕ (Tests ℕ) :=
  let A := pick A (Iop.isSecond options); let mine := bodies (A.checks.filter (!·.shared ((T.programs T.model).cfg true))); let q := trim (Need.all {} mine) A.ops
  let s := start T.kinds T.index q.2 T.part T.data T.model.rows index (index.drop 32)
  rounds log (maker T.kinds) A.works.toArray (fun i => treeOf ((cardsAt T.cards (Iop.isSecond options)).getD i 0)) (tests T.two log mine) q.1
    (putAll (places.zip (T.others.zip indices)) s) 0 0
theorem onlineN_one (T : Papers) (A options index index') :
    onlineN (ofPapers T) log [(guardZ, guardAns)] A options index [index'] = online T true log A options index index' := rfl

/-- The files that all clients of a batch share: the model's, each stack's, and the batch's. -/
structure SharedN where
  (weights names batch : ByteArray)
  others : List (ByteArray × ByteArray)
variable (rule : Bool) (R : ReadyN)
/-- **`KL.Klv.checked` with a safeguard, for a list of stacks**: the model's one-time proof, each
stack's under its names and index, and the batch. -/
def checkedN (names : List Names) (indices : List Index) (places : List (ℕ × ℕ)) (c : Commitment) (cs : List Commitment) (f : SharedN) : Option (Bytes × Tests ℕ) :=
  (told "one-time proof" (link (blake rule) (Hash.drawn rule) (T.model.committed false) (once T.two log {} T.model (R.model false)) c f.weights f.names)).bind fun a =>
    (allSome ((((((T.others.zip R.others).zip names).zip indices).zip cs).zip f.others).map fun ((((⟨h, r⟩, n), I), c'), w) =>
      told "a stack's proof" (link (blake rule) (Hash.drawn rule) (committedN h n) (once T.two log I h (r false)) c' w.1 w.2))).bind fun bs =>
      told "batch" <| batchN (blake rule) (Hash.drawn rule) T.describe a bs (fun o d ds => onlineN T log places R.batch o d ds) f.batch
/-- **For one stack, `checkedN` is FlashProve 2's `checked` with a safeguard.** -/
theorem checkedN_one (T : Papers) (R : Ready) (c c' : Commitment) (f : Shared) :
    checkedN (ofPapers T) log rule (ReadyN.ofReady R) [guardNames] [T.index] [(guardZ, guardAns)] c [c'] ⟨f.weights, f.names, f.batch, [(f.guardWeights, f.guardNames)]⟩
      = checked T true log rule R c c' f := by
  unfold checkedN checked
  refine congrArg _ (funext fun a => ?_)
  change (allSome [link (blake rule) (Hash.drawn rule) (T.guard.committed true) (once T log T.index T.guard (R.guard false)) c' f.guardWeights f.guardNames]).bind
      (fun bs => batchN (blake rule) (Hash.drawn rule) T.describe a bs (fun o d ds => onlineN (ofPapers T) log [(guardZ, guardAns)] R.batch o d ds) f.batch)
    = (link (blake rule) (Hash.drawn rule) (T.guard.committed true) (once T log T.index T.guard (R.guard false)) c' f.guardWeights f.guardNames).bind
      fun b => batch (blake rule) (Hash.drawn rule) T.describe a b (online T true log R.batch) f.batch
  cases link (blake rule) (Hash.drawn rule) (T.guard.committed true) (once T log T.index T.guard (R.guard false)) c' f.guardWeights f.guardNames with
  | none => rfl
  | some b =>
    show batchN (blake rule) (Hash.drawn rule) T.describe a [b] (fun o d ds => onlineN (ofPapers T) log [(guardZ, guardAns)] R.batch o d ds) f.batch = batch (blake rule) (Hash.drawn rule) T.describe a b (online T true log R.batch) f.batch
    exact batchN_one (blake rule) (Hash.drawn rule) T.describe a b (fun o d ds => onlineN (ofPapers T) log [(guardZ, guardAns)] R.batch o d ds) (online T true log R.batch) (fun o d d' => onlineN_one log T R.batch o d d') f.batch

/-- **`KL.Klv.checkedLinked` for a list of stacks**, each with its link's label and its later file. -/
def checkedLinkedN (names : List Names) (links : List String) (indices : List Index) (places : List (ℕ × ℕ)) (c : Commitment) (cs : List Commitment) (f : SharedN)
    (later : Option ByteArray × List (Option ByteArray)) : Option (Bytes × Tests ℕ) :=
  (told "one-time proof and link" (linked (blake rule) (Hash.drawn rule) (T.model.committed false) "link" (once T.two log {} T.model (R.model false)) (tied T.two log {} T.model true (R.model true)) c f.weights later.1 f.names)).bind fun a =>
    (allSome (((((((T.others.zip R.others).zip (names.zip links)).zip indices).zip cs).zip f.others).zip later.2).map fun ((((((h, r), n, k), I), c'), w), l) =>
      told "a stack's" (linked (blake rule) (Hash.drawn rule) (committedN h n) k (once T.two log I h (r false)) (tied T.two log I h true (r true)) c' w.1 l w.2))).bind fun bs =>
      told "batch" <| batchN (blake rule) (Hash.drawn rule) T.describe a bs (fun o d ds => onlineN T log places R.batch o d ds) f.batch
theorem checkedLinkedN_one (T : Papers) (R : Ready) (c c' : Commitment) (f : Shared) (later : Option ByteArray × Option ByteArray) :
    checkedLinkedN (ofPapers T) log rule (ReadyN.ofReady R) [guardNames] ["link2"] [T.index] [(guardZ, guardAns)] c [c'] ⟨f.weights, f.names, f.batch, [(f.guardWeights, f.guardNames)]⟩
      (later.1, [later.2]) = checkedLinked T log rule R c c' f later := by
  unfold checkedLinkedN checkedLinked
  refine congrArg _ (funext fun a => ?_)
  change (allSome [linked (blake rule) (Hash.drawn rule) (T.guard.committed true) "link2" (once T log T.index T.guard (R.guard false)) (tied T log T.index T.guard true (R.guard true)) c' f.guardWeights later.2 f.guardNames]).bind
      (fun bs => batchN (blake rule) (Hash.drawn rule) T.describe a bs (fun o d ds => onlineN (ofPapers T) log [(guardZ, guardAns)] R.batch o d ds) f.batch)
    = (linked (blake rule) (Hash.drawn rule) (T.guard.committed true) "link2" (once T log T.index T.guard (R.guard false)) (tied T log T.index T.guard true (R.guard true)) c' f.guardWeights later.2 f.guardNames).bind
      fun b => batch (blake rule) (Hash.drawn rule) T.describe a b (online T true log R.batch) f.batch
  cases linked (blake rule) (Hash.drawn rule) (T.guard.committed true) "link2" (once T log T.index T.guard (R.guard false)) (tied T log T.index T.guard true (R.guard true)) c' f.guardWeights later.2 f.guardNames with
  | none => rfl
  | some b =>
    show batchN (blake rule) (Hash.drawn rule) T.describe a [b] (fun o d ds => onlineN (ofPapers T) log [(guardZ, guardAns)] R.batch o d ds) f.batch = batch (blake rule) (Hash.drawn rule) T.describe a b (online T true log R.batch) f.batch
    exact batchN_one (blake rule) (Hash.drawn rule) T.describe a b (fun o d ds => onlineN (ofPapers T) log [(guardZ, guardAns)] R.batch o d ds) (online T true log R.batch) (fun o d d' => onlineN_one log T R.batch o d d') f.batch

/-! ## The program (`KL.Klv.program`, KlvTop.lean) for n stacks -/

/-- `KL.Klv.Papers.thin` and `light`: the texts without their moves. -/
def PapersN.thin (T : PapersN) : PapersN := { T with model := T.model.light, others := T.others.map Half.light, moves := ([], none) }
def PapersN.lightAll (T : PapersN) : PapersN := { T.thin with spans := 1, room := #[] }
theorem thin_one (T : Papers) : (ofPapers T).thin = ofPapers T.thin := rfl
theorem lightAll_one (T : Papers) : (ofPapers T).lightAll = ofPapers T.light := rfl
/-- **The program** for n stacks: an answer for each client, and the verdicts. -/
def programN (T : PapersN) (round total : ℚ≥0) (K : PapersN → Kernel) (cert rest : Unit → Bool) (log : Bool) (names : List Names) (indices : List Index) (places : List (ℕ × ℕ))
    (c : Commitment) (cs : List Commitment) (f : SharedN) (all : List Client) (evidence : List ByteArray) : List Bool × Option (List (ℕ × ℕ)) :=
  let S := T.lightAll; let found := (aheadN T round total K cert rest).bind fun R => checkedN S log true R names indices places c cs f
  (clients S.two true found all, readings S.two true found evidence)
end KVSound.KlvN

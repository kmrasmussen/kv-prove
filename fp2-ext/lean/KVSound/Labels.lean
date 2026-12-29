/-
KVSound/Labels.lean: chain labels for a session with many kv stacks.

FlashProve 2 chains every proof part under a label taken from a fixed list
(`innerLabels ++ ["batch", "link", "link2", "weights", "safeguard", "sample", "sample2"]`,
with "sample3" kept apart for the index). KV-Prove gives each kv stack `NAME` the labels
`NAME`, `NAME-link` and `NAME-sample`, and each turn's batch the label `batch-NAME₁-…-NAMEₖ`
(the kv stacks it reads, in their order). This module defines a predicate `KVLabel` that admits
both, and proves for it the facts FlashProve 2 asks of its fixed list:

* every admitted label is short (`ShortLabel`, the same condition as `Ride.Fit`);
* no admitted label is "sample3";
* a kv stack label is never a batch label, and no FlashProve 2 label other than "batch" is;
* two batch labels are equal only when they read the same stacks;
* under the chain input's label coding, admitted labels can be told apart.

Finally `sessionLabels_nodup` shows the label scheme makes the session's label list free of
repeats once the stack names are distinct: the `allSessionLabelsNodup` field of `KVSession`.

FlashProve 2's files are not edited. The few definitions copied from modules that are not built
here are marked as copies.
-/
import FaceProof.RoundFamily
import Hide.Twin2.Tags

set_option autoImplicit false

/-- Closes small facts about literal characters and strings. -/
macro "kv_letters" : tactic => `(tactic| first | (simp; done) | decide | (set_option maxRecDepth 100000 in decide))

namespace KVSound.Labels
open FlashProve.Compiler

/-! ## FlashProve 2's fixed labels -/

/-- Copy of `innerLabels` (KL/RidePlays.lean). -/
def fp2Inner : List String := ["m", "root", "drawn", "open", "c"]
/-- The first-step labels of KL/AheadShy.lean (`Shy.first`) and KL/Ahead.lean (`chains`). -/
def fp2First : List String := ["batch", "link", "link2", "weights", "safeguard", "sample", "sample2"]
/-- FlashProve 2's whitelist in the separation proof of KL/Ahead.lean. -/
def fp2Labels : List String := fp2Inner ++ fp2First

/-! ## Stack names and kv labels -/

/-- The ten decimal digits. -/
def decimal : List Char := ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9']

/-- A kv stack's name: "kv" and up to twelve decimal digits. The session names turn `t`'s stack
"kv" followed by exactly twelve digits of a hash of the nonce and `t`. -/
def StackName (n : String) : Prop :=
  ∃ ds : List Char, n.toList = 'k' :: 'v' :: ds ∧ ds.length ≤ 12 ∧ ∀ c ∈ ds, c ∈ decimal

/-- The suffixes of a kv stack's three labels: one-time proof, link, sample. -/
def stackSuffixes : List String := ["", "-link", "-sample"]

/-- A kv stack's one-time label. -/
def kvLabel (n : String) : String := n
/-- A kv stack's link label. -/
def kvLinkLabel (n : String) : String := n ++ "-link"
/-- A kv stack's sample label. -/
def kvSampleLabel (n : String) : String := n ++ "-sample"
/-- A batch's label: "batch", then "-" and each kv stack's name, in the batch's order. -/
def batchLabel (ns : List String) : String := ns.foldl (fun label n => label ++ "-" ++ n) "batch"

example : batchLabel [] = "batch" := rfl
example : batchLabel ["kv415287904923"] = "batch-kv415287904923" := by decide
example : batchLabel ["kv116318045624", "kv415287904923"] = "batch-kv116318045624-kv415287904923" := by decide
example : kvSampleLabel "kv000000000001" = "kv000000000001-sample" := by decide

/-- The labels the kv-aware separation proof admits. -/
inductive KVLabel : String → Prop
  | fp2 {l : String} : l ∈ fp2Labels → KVLabel l
  | stack {n : String} : StackName n → KVLabel (kvLabel n)
  | link {n : String} : StackName n → KVLabel (kvLinkLabel n)
  | sample {n : String} : StackName n → KVLabel (kvSampleLabel n)
  | batch {ns : List String} : (∀ n ∈ ns, StackName n) → ns.length < 2 ^ 20 → KVLabel (batchLabel ns)

/-- A kv stack's labels, of any of the three kinds. -/
def StackLabel (l : String) : Prop := ∃ n, StackName n ∧ ∃ s ∈ stackSuffixes, l = n ++ s

theorem fp2_kvLabel {l : String} (m : l ∈ fp2Labels) : KVLabel l := .fp2 m

/-! ## Characters -/

theorem toList_kvLabel (n : String) : (kvLabel n).toList = n.toList := rfl
theorem toList_kvLinkLabel (n : String) : (kvLinkLabel n).toList = n.toList ++ ['-', 'l', 'i', 'n', 'k'] := by
  simp [kvLinkLabel]
theorem toList_kvSampleLabel (n : String) :
    (kvSampleLabel n).toList = n.toList ++ ['-', 's', 'a', 'm', 'p', 'l', 'e'] := by
  simp [kvSampleLabel]

/-- The letters after "batch". -/
def dashJoin (ns : List (List Char)) : List Char := ns.flatMap fun n => '-' :: n

theorem toList_foldl (ns : List String) (start : String) :
    (ns.foldl (fun label n => label ++ "-" ++ n) start).toList = start.toList ++ dashJoin (ns.map String.toList) := by
  induction ns generalizing start with
  | nil => simp [dashJoin]
  | cons n ns ih => simp [ih, dashJoin, String.toList_append]

theorem toList_batchLabel (ns : List String) :
    (batchLabel ns).toList = 'b' :: 'a' :: 't' :: 'c' :: 'h' :: dashJoin (ns.map String.toList) := by
  rw [batchLabel, toList_foldl]; rfl

theorem decimal_facts : ∀ c ∈ decimal, c.toNat < 256 ∧ c ≠ '-' := by
  intro c m
  simp only [decimal, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by kv_letters, by kv_letters⟩

theorem link_letters : ∀ c ∈ ['-', 'l', 'i', 'n', 'k'], c.toNat < 256 := by
  intro c m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl <;> kv_letters

theorem sample_letters : ∀ c ∈ ['-', 's', 'a', 'm', 'p', 'l', 'e'], c.toNat < 256 := by
  intro c m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> kv_letters

theorem fp2_short : ∀ l ∈ fp2Labels, ShortLabel l := by
  simp [ShortLabel, fp2Labels, fp2Inner, fp2First]
  all_goals kv_letters

theorem StackName.no_dash {n : String} (h : StackName n) : '-' ∉ n.toList := by
  obtain ⟨ds, e, -, d⟩ := h
  rw [e]
  intro m
  simp only [List.mem_cons] at m
  rcases m with m | m | m
  · exact absurd m (by decide)
  · exact absurd m (by decide)
  · exact (decimal_facts _ (d _ m)).2 rfl

theorem StackName.letters {n : String} (h : StackName n) : ∀ c ∈ n.toList, c.toNat < 256 := by
  obtain ⟨ds, e, -, d⟩ := h
  rw [e]
  intro c m
  simp only [List.mem_cons] at m
  rcases m with rfl | rfl | m
  · decide
  · decide
  · exact (decimal_facts _ (d _ m)).1

theorem StackName.length_le {n : String} (h : StackName n) : n.toList.length ≤ 14 := by
  obtain ⟨ds, e, l, -⟩ := h
  rw [e]; simp; omega

theorem StackName.head {n : String} (h : StackName n) (s : List Char) : (n.toList ++ s).head? = some 'k' := by
  obtain ⟨ds, e, -, -⟩ := h
  rw [e]; rfl

/-! ## Cutting at a dash -/

/-- A tail that is empty or starts with a dash. -/
def Cut (x : List Char) : Prop := x.head? = none ∨ x.head? = some '-'

theorem cut_dashJoin (ns : List (List Char)) : Cut (dashJoin ns) := by
  cases ns with
  | nil => left; rfl
  | cons n ns => right; rfl

/-- Two dash-free words followed by tails that are empty or start with a dash: equal words, equal tails. -/
theorem split_dash : ∀ {a b x y : List Char}, '-' ∉ a → '-' ∉ b → Cut x → Cut y → a ++ x = b ++ y → a = b ∧ x = y
  | [], [], _, _, _, _, _, _, e => ⟨rfl, by simpa using e⟩
  | [], c :: b, x, y, _, hb, hx, _, e => by
    simp only [List.nil_append, List.cons_append] at e
    subst e
    rcases hx with hx | hx <;> simp at hx
    exact absurd (hx ▸ List.mem_cons_self) hb
  | c :: a, [], x, y, ha, _, _, hy, e => by
    simp only [List.nil_append, List.cons_append] at e
    subst e
    rcases hy with hy | hy <;> simp at hy
    exact absurd (hy ▸ List.mem_cons_self) ha
  | c :: a, d :: b, x, y, ha, hb, hx, hy, e => by
    simp only [List.cons_append, List.cons.injEq] at e
    obtain ⟨rfl, e⟩ := e
    obtain ⟨h1, h2⟩ := split_dash (fun m => ha (List.mem_cons_of_mem _ m)) (fun m => hb (List.mem_cons_of_mem _ m)) hx hy e
    exact ⟨by rw [h1], h2⟩

theorem dashJoin_inj : ∀ {ns ms : List (List Char)}, (∀ n ∈ ns, '-' ∉ n) → (∀ m ∈ ms, '-' ∉ m) →
    dashJoin ns = dashJoin ms → ns = ms
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, e => by simp [dashJoin] at e
  | _ :: _, [], _, _, e => by simp [dashJoin] at e
  | n :: ns, m :: ms, hn, hm, e => by
    simp only [dashJoin, List.flatMap_cons, List.cons_append, List.cons.injEq, true_and] at e
    obtain ⟨h1, h2⟩ := split_dash (hn n List.mem_cons_self) (hm m List.mem_cons_self) (cut_dashJoin ns) (cut_dashJoin ms) e
    rw [h1, dashJoin_inj (fun k mk => hn k (List.mem_cons_of_mem _ mk)) (fun k mk => hm k (List.mem_cons_of_mem _ mk)) h2]

theorem length_dashJoin (ns : List (List Char)) (b : ℕ) (all : ∀ n ∈ ns, n.length ≤ b) :
    (dashJoin ns).length ≤ ns.length * (b + 1) := by
  induction ns with
  | nil => simp [dashJoin]
  | cons n ns ih =>
    simp only [dashJoin, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    have := all n List.mem_cons_self
    have := ih fun k mk => all k (List.mem_cons_of_mem _ mk)
    rw [Nat.succ_mul]; omega

/-! ## Batch labels -/

/-- Batch labels read their stacks back: equal batch labels, equal stack lists. -/
theorem batchLabel_inj {ns ms : List String} (hn : ∀ n ∈ ns, StackName n) (hm : ∀ m ∈ ms, StackName m)
    (e : batchLabel ns = batchLabel ms) : ns = ms := by
  have e := congrArg String.toList e
  simp only [toList_batchLabel, List.cons.injEq, true_and] at e
  have := dashJoin_inj (by simpa using fun n mn => (hn n mn).no_dash) (by simpa using fun m mm => (hm m mm).no_dash) e
  exact List.map_injective_iff.2 (fun a b h => String.toList_inj.1 h) this

theorem batchLabel_head (ns : List String) : (batchLabel ns).toList.head? = some 'b' := by
  rw [toList_batchLabel]; rfl

/-! ## Kv stack labels -/

theorem StackLabel.head {l : String} (h : StackLabel l) : l.toList.head? = some 'k' := by
  obtain ⟨n, hn, s, -, rfl⟩ := h
  rw [String.toList_append]; exact hn.head _

theorem stackSuffix_cut : ∀ s ∈ stackSuffixes, Cut s.toList := by
  intro s m; simp [stackSuffixes] at m; rcases m with rfl | rfl | rfl <;> simp [Cut]

/-- A kv stack's label gives back the stack and the kind of label. -/
theorem stackLabel_inj {n n' s s' : String} (hn : StackName n) (hn' : StackName n') (hs : s ∈ stackSuffixes)
    (hs' : s' ∈ stackSuffixes) (e : n ++ s = n' ++ s') : n = n' ∧ s = s' := by
  have e := congrArg String.toList e
  rw [String.toList_append, String.toList_append] at e
  obtain ⟨a, b⟩ := split_dash hn.no_dash hn'.no_dash (stackSuffix_cut s hs) (stackSuffix_cut s' hs') e
  exact ⟨String.toList_inj.1 a, String.toList_inj.1 b⟩

theorem stackLabel_of_kv {n : String} (h : StackName n) :
    StackLabel (kvLabel n) ∧ StackLabel (kvLinkLabel n) ∧ StackLabel (kvSampleLabel n) :=
  ⟨⟨n, h, "", by simp [stackSuffixes], by simp [kvLabel]⟩, ⟨n, h, "-link", by simp [stackSuffixes], rfl⟩,
    ⟨n, h, "-sample", by simp [stackSuffixes], rfl⟩⟩

theorem fp2_heads : ∀ l ∈ fp2Labels, l.toList.head? ≠ some 'k' ∧ (l ≠ "batch" → l.toList.head? ≠ some 'b') := by
  decide

/-- **Kv stack labels are never batch labels.** -/
theorem StackLabel.ne_batch {l : String} (h : StackLabel l) (ns : List String) : l ≠ batchLabel ns := fun e => by
  have := h.head; rw [e, batchLabel_head] at this; simp at this

/-- **Kv stack labels are not FlashProve 2's labels.** -/
theorem StackLabel.not_fp2 {l : String} (h : StackLabel l) : l ∉ fp2Labels := fun m =>
  (fp2_heads l m).1 h.head

/-- **The only FlashProve 2 label that is a batch label is "batch".** -/
theorem batchLabel_mem_fp2 {ns : List String} (m : batchLabel ns ∈ fp2Labels) : batchLabel ns = "batch" := by
  by_contra c; exact (fp2_heads _ m).2 c (batchLabel_head ns)

/-! ## What FlashProve 2 asks of its labels -/

/-- **Every admitted label is short** (`ShortLabel`, the condition of `Ride.Fit`). -/
theorem KVLabel.short {l : String} : KVLabel l → ShortLabel l
  | .fp2 m => fp2_short _ m
  | .stack h => ⟨by rw [← String.length_toList]; have := h.length_le; rw [toList_kvLabel]; omega, h.letters⟩
  | .link h => by
    refine ⟨?_, ?_⟩
    · rw [← String.length_toList, toList_kvLinkLabel]; have := h.length_le; simp; omega
    · rw [toList_kvLinkLabel]; intro c m; simp only [List.mem_append] at m
      rcases m with m | m
      · exact h.letters c m
      · exact link_letters c m
  | .sample h => by
    refine ⟨?_, ?_⟩
    · rw [← String.length_toList, toList_kvSampleLabel]; have := h.length_le; simp; omega
    · rw [toList_kvSampleLabel]; intro c m; simp only [List.mem_append] at m
      rcases m with m | m
      · exact h.letters c m
      · exact sample_letters c m
  | .batch (ns := ns) all few => by
    refine ⟨?_, ?_⟩
    · rw [← String.length_toList, toList_batchLabel]
      have := length_dashJoin (ns.map String.toList) 14 (by simpa using fun n mn => (all n mn).length_le)
      simp only [List.length_cons, List.length_map] at this ⊢
      omega
    · rw [toList_batchLabel]; intro c m
      simp only [List.mem_cons] at m
      rcases m with rfl | rfl | rfl | rfl | rfl | m
      any_goals decide
      simp only [dashJoin, List.mem_flatMap, List.mem_map, List.mem_cons] at m
      obtain ⟨_, ⟨n, mn, rfl⟩, rfl | m⟩ := m
      · decide
      · exact (all n mn).letters c m

/-- **No admitted label is "sample3"**, the label FlashProve 2 keeps for the index's sample. -/
theorem KVLabel.ne_sample3 {l : String} : KVLabel l → l ≠ "sample3"
  | .fp2 m => by rintro rfl; simp [fp2Labels, fp2Inner, fp2First] at m
  | .stack h => fun e => by have := (stackLabel_of_kv h).1.head; rw [e] at this; simp at this
  | .link h => fun e => by have := (stackLabel_of_kv h).2.1.head; rw [e] at this; simp at this
  | .sample h => fun e => by have := (stackLabel_of_kv h).2.2.head; rw [e] at this; simp at this
  | .batch (ns := ns) _ _ => fun e => by have := batchLabel_head ns; rw [e] at this; simp at this

/-- "sample3" is short too: FlashProve 2's separation proof uses that alongside the whitelist. -/
theorem short_sample3 : ShortLabel "sample3" := by simp [ShortLabel]; decide

/-- **Admitted labels are told apart where FlashProve 2's family reads them** (`Starts`). -/
theorem KVLabel.eq_of_starts {a b : String} {st : Bytes} (ha : KVLabel a) (hb : KVLabel b)
    (s : Starts a (firstInput b st)) : a = b :=
  FlashProve.Compiler.eq_of_starts ha.short hb.short s

/-- **Admitted labels clash only with themselves at a chain's first step**: equal first inputs
(`firstInput`, the zero-state chain input of FlashProve 2's `chainInput zeros`) have equal labels and
equal data. This is what FlashProve 2's `clash` and `no` lemmas ask of the fixed list. -/
theorem KVLabel.first_clash {a b : String} {u v : Bytes} (ha : KVLabel a) (hb : KVLabel b)
    (e : firstInput a u = firstInput b v) : a = b ∧ u = v := by
  have ab : a = b := ha.eq_of_starts hb (e ▸ starts_first a u)
  subst ab
  refine ⟨rfl, ?_⟩
  have := (HashCore.Hide.Twin2.tagged_use (by norm_num) (by norm_num) e).2
  simp only [List.append_assoc] at this
  exact List.append_cancel_left (List.append_cancel_left (List.append_cancel_left this))

/-- Labels that play no batch's part: kv stack labels, and FlashProve 2's labels other than "batch". -/
def NotBatch (l : String) : Prop := StackLabel l ∨ (l ∈ fp2Labels ∧ l ≠ "batch")

theorem NotBatch.ne {l : String} (h : NotBatch l) (ns : List String) : l ≠ batchLabel ns := by
  rcases h with h | ⟨m, nb⟩
  · exact h.ne_batch ns
  · intro e; exact nb (e.trans (batchLabel_mem_fp2 (e ▸ m)))

theorem NotBatch.admitted {l : String} (h : NotBatch l) : KVLabel l := by
  rcases h with ⟨n, hn, s, hs, rfl⟩ | ⟨m, -⟩
  · simp only [stackSuffixes, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · simpa [kvLabel] using KVLabel.stack hn
    · exact .link hn
    · exact .sample hn
  · exact .fp2 m

/-- **A batch's first step is apart from every other part's first step**: the kv form of the `no`
lemmas FlashProve 2 proves at each use of its fixed list (e.g. KL/FinalJoint.lean, and
lean-spec/Proofs/JointSource/Seats.lean upstream). -/
theorem batch_first_apart {ns : List String} {l : String} {u v : Bytes} (hns : ∀ n ∈ ns, StackName n)
    (few : ns.length < 2 ^ 20) (hl : NotBatch l) : firstInput (batchLabel ns) u ≠ firstInput l v := fun e =>
  hl.ne ns (KVLabel.first_clash (.batch hns few) hl.admitted e).1.symm

/-! ## The session's labels -/

/-- The label list of `KVSession.allSessionLabelsNodup`, written the same way. -/
def sessionLabels {T : ℕ} (modelLabel modelSample : String) (kv kvSample batch : Fin T → String) : List String :=
  modelLabel :: modelSample ::
      ((List.finRange T).flatMap fun j => [kv j, kvSample j]) ++
      (List.finRange T).map fun t => batch t

/-- The prover's label scheme for a `T`-turn session: turn `j` exports kv stack `name j`; the model
is chained under "weights" (or "link" under a link) with sample "sample"; kv stack `name j` under
`name j` (or `name j-link`) with sample `name j-sample`; turn `t`'s batch reads the stacks of turns
`0, …, t`, in some order, and is chained under their batch label. -/
structure Scheme (T : ℕ) where
  name : Fin T → String
  names : ∀ j, StackName (name j)
  modelLabel : String
  modelLabel_mem : modelLabel ∈ ["weights", "link"]
  kv : Fin T → String
  kv_eq : ∀ j, kv j = kvLabel (name j) ∨ kv j = kvLinkLabel (name j)
  reads : Fin T → List String
  reads_perm : ∀ t : Fin T,
    (reads t).Perm (List.ofFn fun i : Fin (t.val + 1) => name ⟨i.val, Nat.lt_of_lt_of_le i.isLt t.isLt⟩)

namespace Scheme
variable {T : ℕ} (P : Scheme T)

/-- The session's labels under the scheme, in the order of `allSessionLabelsNodup`. -/
def labels : List String :=
  sessionLabels P.modelLabel "sample" P.kv (fun j => kvSampleLabel (P.name j)) fun t => batchLabel (P.reads t)

theorem reads_names (t : Fin T) : ∀ n ∈ P.reads t, StackName n := fun n m => by
  obtain ⟨i, hi⟩ := List.mem_ofFn.1 ((P.reads_perm t).subset m)
  rw [← hi]; exact P.names _

theorem length_reads (t : Fin T) : (P.reads t).length = t.val + 1 := by
  rw [(P.reads_perm t).length_eq, List.length_ofFn]

theorem kv_form (j : Fin T) : ∃ s ∈ ["", "-link"], P.kv j = P.name j ++ s := by
  rcases P.kv_eq j with e | e
  · exact ⟨"", by simp, by simp [e, kvLabel]⟩
  · exact ⟨"-link", by simp, e⟩

theorem sub_suffixes : ∀ s ∈ ["", "-link"], s ∈ stackSuffixes := by simp [stackSuffixes]

theorem stack_part : ∀ x ∈ (List.finRange T).flatMap (fun j => [P.kv j, kvSampleLabel (P.name j)]),
    ∃ j, ∃ s ∈ stackSuffixes, x = P.name j ++ s := by
  intro x m
  rw [List.mem_flatMap] at m
  obtain ⟨j, -, m⟩ := m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl
  · obtain ⟨s, hs, e⟩ := P.kv_form j; exact ⟨j, s, sub_suffixes s hs, e⟩
  · exact ⟨j, "-sample", by simp [stackSuffixes], rfl⟩

theorem stack_part_label : ∀ x ∈ (List.finRange T).flatMap (fun j => [P.kv j, kvSampleLabel (P.name j)]),
    StackLabel x := fun x m => by
  obtain ⟨j, s, hs, e⟩ := P.stack_part x m
  exact ⟨P.name j, P.names j, s, hs, e⟩

/-- **Every label the scheme uses is admitted** by `KVLabel` (for fewer than 2^20 turns). -/
theorem admitted (few : T < 2 ^ 20) : ∀ l ∈ P.labels, KVLabel l := by
  intro l m
  rw [labels, sessionLabels, List.mem_append] at m
  rcases m with m | m
  · rw [List.mem_cons, List.mem_cons] at m
    rcases m with rfl | rfl | m
    · have := P.modelLabel_mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with e | e <;> rw [e] <;> exact .fp2 (by simp [fp2Labels, fp2Inner, fp2First])
    · exact .fp2 (by simp [fp2Labels, fp2Inner, fp2First])
    · rw [List.mem_flatMap] at m
      obtain ⟨j, -, m⟩ := m
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl
      · rcases P.kv_eq j with e | e <;> rw [e]
        exacts [.stack (P.names j), .link (P.names j)]
      · exact .sample (P.names j)
  · rw [List.mem_map] at m
    obtain ⟨t, -, rfl⟩ := m
    exact .batch (P.reads_names t) (by rw [P.length_reads]; omega)

/-- **The scheme's labels have no repeats once the stack names are distinct**: the
`allSessionLabelsNodup` field of `KVSession`. -/
theorem nodup (distinct : (List.ofFn P.name).Nodup) : P.labels.Nodup := by
  have inj := List.nodup_ofFn.1 distinct
  have mlHead : P.modelLabel.toList.head? ≠ some 'k' ∧ P.modelLabel.toList.head? ≠ some 'b' := by
    have := P.modelLabel_mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with e | e <;> rw [e] <;> decide
  have msHead : "sample".toList.head? ≠ some 'k' ∧ "sample".toList.head? ≠ some 'b' := by decide
  have mlms : P.modelLabel ≠ "sample" := by
    have := P.modelLabel_mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with e | e <;> rw [e] <;> decide
  rw [labels, sessionLabels, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, ?_⟩⟩
    · intro m
      rw [List.mem_cons] at m
      rcases m with m | m
      · exact mlms m
      · exact mlHead.1 (P.stack_part_label _ m).head
    · intro m; exact msHead.1 (P.stack_part_label _ m).head
    · rw [List.nodup_flatMap]
      refine ⟨fun j _ => ?_, (List.nodup_finRange T).pairwise_of_forall_ne fun i _ j _ ne => ?_⟩
      · refine List.nodup_cons.2 ⟨?_, List.nodup_singleton _⟩
        rw [List.mem_singleton]
        intro e
        obtain ⟨s, hs, ek⟩ := P.kv_form j
        rw [ek, kvSampleLabel] at e
        have := (stackLabel_inj (P.names j) (P.names j) (sub_suffixes s hs) (by simp [stackSuffixes]) e).2
        subst this; simp at hs
      · intro x mi mj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mi mj
        have key : ∀ k, x = P.kv k ∨ x = kvSampleLabel (P.name k) → ∃ s ∈ stackSuffixes, x = P.name k ++ s := by
          intro k h
          rcases h with h | h
          · obtain ⟨s, hs, e⟩ := P.kv_form k; exact ⟨s, sub_suffixes s hs, h.trans e⟩
          · exact ⟨"-sample", by simp [stackSuffixes], h⟩
        obtain ⟨s, hs, ei⟩ := key i mi
        obtain ⟨s', hs', ej⟩ := key j mj
        exact ne (inj (stackLabel_inj (P.names i) (P.names j) hs hs' (ei.symm.trans ej)).1)
  · refine (List.nodup_finRange T).map fun s t e => Fin.ext ?_
    have := congrArg List.length (batchLabel_inj (P.reads_names s) (P.reads_names t) e)
    rw [P.length_reads, P.length_reads] at this
    omega
  · intro a ma b mb e
    rw [List.mem_map] at mb
    obtain ⟨t, -, rfl⟩ := mb
    have hb := batchLabel_head (P.reads t)
    rw [List.mem_cons, List.mem_cons] at ma
    rcases ma with h | h | ma
    · rw [h] at e; exact mlHead.2 (by rw [e]; exact hb)
    · rw [h] at e; exact msHead.2 (by rw [e]; exact hb)
    · exact (P.stack_part_label a ma).ne_batch _ e

end Scheme

end KVSound.Labels

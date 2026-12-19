# F1: what it costs to extend FlashProve 2's Lean statements to KV read from earlier proofs

- **Node:** F1 of `PLAN-FP2-DAG.md` ("size the Lean extension").
- **Source read:** `flashprove-v2-upstream` at `c0b9013` (`VERSION` 0.20.0). Paths below are relative to that tree.
- **Method:** reading and grep only. No `lake build`, no single-file check. Every claim rests on the statements, docstrings and file heads that were read. I did not read the proofs.
- **Inputs:** F0 §7 (`docs/design/flashprove-reuse-route.md` on `wt-F0`) and R2 (`docs/design/flashprove2-port.md` on `wt-R2`).

## 0. The short answer

**The question.** A KV-Prove turn on FlashProve 2 has attention read k, v rows from a stack committed in an earlier proof. Could such a turn be one more description that the validity checker accepts? Then per-turn binding, soundness, completeness and hiding would come from the general theorems for free.

**Verdict on "KV stacks as committed weights".** The analogy is **half right**, and the half that is wrong is the expensive half.

- **Right at the bottom.** FlashProve 2 already has a KV row that is a weight. At position 0, attention takes k and v from weight vectors `firstK`, `firstV`, "which act as a secret prefix" (`lean/KL/EvalTransformer.lean:140-142,167,176`; `functions/ints/FUNCTION.md:35,163`). The commitment machinery is generic in the secret (`Encoding (Secret : Type)`, `lean-spec/Statements/Iop.lean:41`). Tensor extractors are indexed by digest alone, independent of model class, protocol and key (`lean-spec/Statements/Core.lean:34`). So a KV stack that is "just another committed digest" would be extracted the same way in every proof that reads it.
- **Wrong at the statement layer.** Weights and KV differ in four ways that the theorems depend on.
  1. **There are exactly two secrets.** The theorems are hard-wired to two committed objects: weights and safeguard (constraints). See §1.
  2. **Weights are free; KV is determined.** A weight only has to be a *member* of the class, which is a format and range check (`IsModel s := Eval.IsMember …`, `Specs.lean:55`). Soundness then says "*some* member weights make the reply valid". KV must equal `kvOf(W, history)`. That is a property of earlier forward passes, not of membership.
  3. **Weights are committed before any proof; KV is produced by a proof.** Nothing in `PreprocessingArgument` lets a proof *export* a commitment. Commitments come only from the provider's `commitModel` and `commitConstraints` (`Notion.lean:72-76`).
  4. **There is one weights object per model and one KV object per session.** Folding KV into the weights commitment would mean recommitting the whole model for each turn. Twins cannot rescue that, because a twin proves *equality* of all rows with a root (`GLOSSARY.md:47`), not "these rows plus new ones".
- **The cheapest version that keeps the theorem types fixed** is not "KV as weights". It is **"KV as part of the constraints secret, committed per session"** (§2.3). `ConstraintValues` is a record that `specRelation.IsValid` already reads (`Specs.lean:41-61`), and the constraints secret is committed *after* the model, from the model's state (`Notion.lean:75`). That route leaves `IndexedRelation`, `SecretKind` and the headline theorem statements unchanged. It moves the cost into `lean/KL`: the eval semantics, the keep, and the IOP that reads a constraint stack inside attention.
- **Either way, two things stay new theory:** the *export* (turn t binds its new K, V to the stack that turn t+1 reads) and the *session composition*. Those are L2 and L3, not L1.

**Per-item effort** (S ≤ 1 week, M 1–3 weeks, L 1–2 months, XL more than 2 months, for one strong Lean engineer who knows this tree):

| Item | Third-secret route | Constraints-piggyback route | Main evidence |
|-|-|-|-|
| (1) `specRelation` and the description layer | **XL** | statement **S**, `lean/KL` semantics and keep **L** | `Specs.lean:41-61`; `Notion.lean:12-16,51`; two-secret shape in 46/94/342 files (§1.2) |
| (2) KV as committed weights | rejected as posed; becomes the third secret | not needed | §2 |
| (3) links, twins, shared commitments for KV | links **M**, twin-like extension **L**, sharing not needed | links **S** (they already exist per encoding), extension **L** | `Renewals.lean:10`; `Iop.lean:38-41`; `Theorems/Surface/Twins.lean` |
| (4) validity checker per new description or shape | compute: 0.5–5 h and 30–300 GiB a call, per shape | same | `lean/RUNS.md:143-149,192`; `lean-spec/README.md` |
| (5) Aeneas Rust verifier | **M** | **S–M** | `proved/src/verifier.rs:7-9`; `src/batch.rs:23-67`; `FV/Top.lean:66-95` |
| new: export and extension proof (L2's object, needed by both routes) | **L** | **L** | R2 §1.3; `spec/PROTOCOL.md:56,77` |

**Bottom line for L1:** a few weeks of statement work is enough only on the piggyback route, and only if `lean/KL`'s eval and keep can be extended to "attention reads n rows from the constraint stack". That part is L, not S, and it is the real cost of L1. The third-secret route is XL and should not be chosen unless the piggyback route fails a spike.

## 1. How `specRelation` is defined, and what a new statement touches

### 1.1 The definition

- **`IndexedRelation`** (`lean-spec/Statements/Notion.lean:12-16`) has four types (`Spec Model Constraints Request`) and three predicates: `IsModel`, `AreConstraints`, and `IsValid : Spec → Model → Constraints → Request → Prop`. `Holds` is the conjunction of the three (`Notion.lean:19-21`).
- **`specRelation`** (`lean-spec/Statements/Specs.lean:49-61`):
  - `Model := Eval.LanguageModel`, with `IsModel s := Eval.IsMember s.resolvedText`;
  - `Constraints := ConstraintValues`, which is `{ set : Eval.ConstraintSet, judges : Eval.JudgeModels }` (`Specs.lean:41-43`);
  - `Request := Request`, which is `Eval.Request` plus safeguard bits (`Specs.lean:37-38`);
  - `IsValid s M values r := Eval.IsValidWithJudgeModels (resolve …) s.judgeModel M values.set values.judges r.toRequest r.bits`.
  So the relation is **one request against one model and one constraint set**. There is no history, no earlier proof and no third committed object. This matches F0 §7.
- **The tensor form** that the soundness theorem actually uses is `SpecOnTensors` (`lean-spec/Statements/SpecOnTensors.lean:41-66`). Tensor readers map *weights* tensors W to a model and *safeguard* tensors G to a constraint set (`:25-28`). `Holds := IsModel W ∧ AreConstraints G ∧ IsValid W G r` (`:66`).

### 1.2 Where "exactly two secrets" is hard-wired

Adding "previously committed KV stacks" *beside* the weights commitment means a third secret. These are the places that fix the number at two.

- **Argument:** `PreprocessingArgument.verify : VerifierKey → (cm cm' : Commitment) → Request → Proof → …` (`Notion.lean:51`). `KeySet` has one commit key for the model and one for the constraints (`Notion.lean:24-29`). `Published` is a pair (`:59-60`).
- **Provider:** `commitModel`, then `commitConstraints` from `ModelState` (`Notion.lean:72-76`).
- **IOP:** `ClaimInterface` commits `Weights` and `Safeguard` (`Iop.lean:16-20`). `HolographicProtocol` has `weights : Encoding Weights` and `safeguard : Encoding Safeguard` (`Iop.lean:66-69`). `Secrets := ForBoth Weights Safeguard` (`:96-104`). `KeyedIOP` has `commitKey … (ofSafeguard : Bool)` and two tensor maps (`Compiled.lean:51-57`).
- **Checker:** `commitPart : VerifierDescription → SecretKind → CommitPart`, with `inductive SecretKind | model | constraints` (`DescriptionTools.lean:27`; `Specs.lean:70`).
- **Headline soundness:** `BindsAndIsSound` takes two extractors E, E' and calls `BindsOpenings` once for `·.iop.weights` and once for `·.iop.safeguard` (`Statements/Code/Fixing.lean:16-24`).
- **The Lean verifier in `lean/KL`:** `commitments : Commitment × Commitment` (`lean/KL/FinalTop.lean:57,65,78`).
- **Counts (grep, statements and proofs together):**
  - `ForBoth`: 84 hits in 46 `lean-spec` files;
  - `ofSafeguard`: 373 hits in 94 `lean-spec` files, 14 in `lean/`;
  - `.safeguard`: 1,021 hits in 342 `lean-spec` files, 1,268 in 358 `lean/KL`+`Library` files.

  Not every hit would change, but the shape is pervasive. The general theorems are "proved from lemmas of ../lean" (`lean-spec/README.md`), so a third encoding must go through `lean/KL`'s binding, soundness and hiding proofs per encoding. **That is the XL.**

### 1.3 What the change to `specRelation` itself would be

- **Third-secret route.** Extend `IndexedRelation` with `History : Type`, `IsHistory`, and `IsValid : Spec → Model → Constraints → History → Request → Prop`. Instantiate `History` as the committed KV rows with their token count. Then thread the third commitment through everything in §1.2. **The statement text is S. The proofs behind it are XL.**
- **Piggyback route (§2.3).** Add a field `history` to `ConstraintValues` and make `IsValidWithJudgeModels` read it, so that the eval of the reply starts from those rows. `AreConstraints` stays a format check on the new field. **The `lean-spec` statement change is S** (about `Specs.lean:41-61`, plus `TensorReaders.constraints`, `SpecOnTensors.lean:25-28,55-56`). Nothing in §1.2 changes type.
- **In both routes the eval semantics must change.** This lives in `lean/KL`, not `lean-spec`. Attention would read n explicit (k, v) rows before the request's own rows. The precedent is the one-row prefix: `Attention.key` and `Attention.value` use `W.firstK n` and `W.firstV n` at t = 0 (`lean/KL/EvalTransformer.lean:162-176`). That one row already touches 10 `lean/KL` files (Eval, bounds, ranges, member and keep rules; `grep -l firstK`). An n-row prefix taken from a separate tensor has the same shape of change, but generalises a constant to a table, plus RoPE positions and chunk offsets (`Attention.mix`, `:178-191`). **Estimate L.** L4 (incremental ≡ full-prefix against `eval`) then ties it back to the plain semantics.

## 2. Weights as a commitment from before: does the analogy carry?

### 2.1 What the theorems assume about weights

- **The weights are committed before any proof**, by the provider (`commitModel`, `Notion.lean:72-73`), with an offline commit IOP that "is meant to show that the codeword encodes a secret" (`Iop.lean:38`). Batches open a renewable *working copy*, and a link IOP renews it (`Iop.lean:36-39`).
- **Soundness is existential over weights.** `AnyProof.MeetsScore` asks for "some weights of the IOP have tensors W such that E(C, Q) = W and r meets its score" (`Fixing.lean:26-35`). `SoundForAnyProofs … SpecOnTensors.Holds` requires that the extracted W is a *member*. Membership is static and format-only.
- **Extractors are per digest.** `TensorExtractor := Commitment → Trace → Option Tensors`, and it "depends on no model class, protocol or key" (`Core.lean:34`). With `IsStable` (`Fixing.lean:23`) and `errorForManyCommitments` (`Core.lean:39-43`), all proofs that read one digest see the same extracted tensors. This is the strongest point *for* the analogy: cross-proof consistency of what a KV digest *contains* comes almost for free.

### 2.2 Why "KV as additional committed weights" fails as posed

- **(a) Folded into the weights commitment.** If `Weights := W × KV_prefix`, every session and every turn needs a new weights commitment. That is a full recommit of a 400B model, with its commit proof. The weights side has no partial-row or append notion. Twins prove that "a commitment's weights equal the rows of a further one, the root" (`GLOSSARY.md:47`; `lean-spec/Theorems/Surface/Twins.lean:12-58`), which is equality of the whole, not "W's rows plus a KV block". **Reject.**
- **(b) As a KL weight tensor of a per-session model class** (an n-row `firstKv`). Same problem as (a): weights of a class are one encoding. Also, membership cannot say "KV = kvOf(W, history)". Soundness would only give "the reply is right for *some* in-range KV rows". That is no guarantee at all, since the provider picks the rows.
- **(c) As a third weights-like encoding.** This is the structurally right object (§1.3, third-secret route). It is not "weights" in the theorems' sense, and every two-secret site of §1.2 must learn about it.
- **(d) The export has no analogue.** Weights are never *produced* by a batch. KV for turn t+1 is produced by turn t: its prescribed K, V tables are syndrome-bound and die with the batch (R2 §1.3; `spec/PROTOCOL.md:10,27`). Turn t must additionally commit the new rows to a stack and prove them equal to its prescribed tables at the queried places. FlashProve 2 has the in-proof pattern ("copies … against their sources' words at the queried places", `spec/PROTOCOL.md:56,77`), but no statement in which a proof's *output* is a commitment that a later proof reads. That is L2's "export binding", and it is new in both routes.

### 2.3 The version that might keep the general theorems: piggyback on the constraints secret

- **Shape.** `ConstraintValues` gains `history`. The constraints commitment becomes **per session**: the safeguard plus the KV rows so far. Weights stay one shared commitment. `IsValid` already takes `values`, so `specRelation`'s type, `SecretKind`, `PreprocessingArgument` and the headline statements (`Theorems/Headline.lean:17-50`) are unchanged.
- **What it buys.** Per-turn binding and soundness ("the reply is valid for the extracted model *and the extracted KV rows*"), completeness and hiding all come from the general theorems, *if* the validity checker accepts the turn's description. Links already exist per encoding, so the safeguard encoding's link IOP renews the KV stack's working copy (`Iop.lean:36-39`; `Renewals.lean:10`, "for each commitment").
- **What it costs or breaks.**
  - The KL eval, the keep, and the IOP must let *attention* read rows of the constraint stack. Today the safeguard stack feeds safeguards, classifiers and judges, not the model's attention: `Eval.eval s.resolvedText M` takes no constraints (`Specs.lean:66`). This is the L of §1.3, plus planner and prover work (B1, B2).
  - "One safeguard commitment serves all keys of one model text" (`spec/LIMITS.md:62`) becomes one per session. Each session pays a commit proof (verify adds 0.03–0.3 s, `proved/README.md`) and its own copy count (R2 §1.2, row "Count of encoding randomness").
  - The KV must be re-committed with the safeguard each turn, or the safeguard part must be tied by a twin-like proof. If the safeguard is small, recommitting is cheap; the KV block grows Θ(c) a turn.
  - **The soundness meaning is still only per turn**: "some history rows make this reply right". That those rows are the previous turns' K, V is L2's export binding plus L3's composition.
- **Risk.** A per-session constraints commitment may conflict with operational assumptions (sites, groups and shares are counted per commitment, `spec/LIMITS.md:62-65,71`). These are counts and run policies, not theorem shapes, but the hiding theorems' errors depend on them (`Theorems/Batches.lean:39-56`: `renewalError` over t proving steps).

**Recommendation:** spike the piggyback route first (part of H-design). Write the `ConstraintValues.history` statement and the n-row eval in a toy, then check whether keep can be extended without touching `ForBoth` and `ofSafeguard`. Fall back to the third-secret route only if attention cannot read the constraint stack inside the existing IOP.

## 3. Links, twins and shared commitments as theorems

- **Links** renew a working copy. They are part of each `Encoding`: "The weights and the safeguard each have an encoding, with a commit and a link IOP" (`Iop.lean:57`, docstring of `HolographicProtocol`). `ChosenProofBound` counts "link proofs for each commitment" (`Renewals.lean:10-12`). Hiding with renewals is `batchProversHideOthers`, with error `renewalError t + 5t²/2^183` (`Theorems/Batches.lean:39-56`). **They apply to the safeguard encoding too, so to a KV stack on the piggyback route (S).** On the third-secret route they must be re-proved for the new encoding (M), with renewal errors summed over a third copy count.
- **Twins (same-weights proofs)** are stated for weights only: `publishedSameWeightsArgumentsAreKnowledgeSound` and `…AreCompleteAndZeroKnowledge` (`Theorems/Surface/Twins.lean:12-58`), and the linked provers of `Statements/Surface/Linked.lean:20-46`. They prove row *equality* with a reference commitment. A KV session needs **"stack t+1 = stack t followed by new rows"** (append), and LSM merges need **"merged = f(left, right)"** (R2 §1.4). Neither is equality. The twin IOP ("draws row weights, commits a folded row … tests them against both trees", R2 §1.4 citing `spec/PROTOCOL.md:161`) is the right template, but the statement and its soundness and hiding are new. **L.**
- **Shared commitments** (`sharedBatchProversAreCompleteAndHide`, `Theorems/SharedBatches.lean:14-40`; `checkShared` "on one commitment to weights", `DescriptionTools.lean:22,34`) are several descriptions on *one weights commitment*. That stays exactly as is (every session shares the model's weights). **KV does not need it.** The relevant part is the *opposite*: many per-session secrets beside one shared weights commitment. On the piggyback route that is "many constraints commitments on one weights commitment", which `checkShared` and the joint-prover theorems do not cover today. Their statements quantify over a shared *weights* label (`SharedBatches.lean:22-27`) and say nothing about how many safeguard commitments there are. Whether the hiding error is per commitment or must be summed across sessions needs reading the proofs. **M to check, possibly L.**

## 4. The validity checker: run, not theorem, and its cost per description

- **It is a run.** "That a description passes the validity checks is shown by runs, not by a theorem" (`lean-spec/README.md`, State). The program is `spec-check` (`lean-spec/DescriptionCheck.lean:1-10`); `extra-check` covers section 8. The checks are proved equal to `flashProveChecker`'s, and reading and printing are not proved (`DescriptionCheck.lean:9`).
- **Cost per call.** On listed keys:
  - fastest, verifier and prover in one call: 32 min, 27 GiB; fastest-8K: 33 min, 80 GiB (`lean/RUNS.md:143-149`);
  - across sets: 19–274 min and 32–282 GiB a call, and "shared" up to 599 GiB (`lean/RUNS.md:167,192`);
  - before it, `klv keep` per key: about 500–1,700 s and 10–36 GiB (`lean/RUNS.md:50-76`);
  - "one check can take hours and several hundred GiB of memory" (`lean-spec/README.md`).
- **Per new description or shape.** Each length variant is a key with its own schedules, and the check runs per key or per set. A KV turn's shape depends on prefix length and LSM block population (R2 §0). With padding to a few shape buckets, each bucket is one more `klv keep` plus a `spec-check` run. That is hours and up to hundreds of GiB per bucket, and every rerun follows a change in planner, schedules or prover plans. With R2's ~70 GB index per shape, **the number of shapes is the cost driver, not Lean effort.** Engineering effort is **S** per shape once the pipeline exists. Machine time is substantial; it needs a box with ≥ 300 GiB RAM, or ~600 GiB if "shared" runs over many shapes together.
- **What it does not give.** The checker only decides "this description computes the spec's eval". Coverage of a KV turn requires the spec language (`KL.Dsl`, `KL.Eval`) to *express* "attention reads the constraint stack's rows" (§1.3). Until then no description of a KV turn can pass, whatever the planner emits.

## 5. The Aeneas-proved Rust verifier

- **What is proved.** `verify_sound` (`proved/FV/Top.lean:66-74`): if `klv keep` and `klv seal` accepted the files and `lower` made three programs from them (`programs.weights`, `programs.safeguard`, `programs.batch`), then whatever `fv` accepts, the Lean verifier accepts. `klv_agrees` (`:88-95`) and `commit_agrees` (`:98-102`) are the same for `klv pair` and commit proofs. The Rust crate is a **generic interpreter of lowered programs**: `src/verifier.rs:7-9` checks both one-time proofs, then the batch; `src/batch.rs:23-67` hashes both heads into the first state and feeds them to `machine::run`.
- **If the statement changes on the piggyback route.** The Rust code does not change: the safeguard head is just per session. New attention reads live in the lowered programs, which the interpreter already runs, provided they are written in the machine language (`spec/MACHINE.md`, F0 §7). The chain `lower` → `Guarantee.sound` (`FV/Sound`, 4.7k lines; `FV/Lower`, 3.5k) is re-checked against the new `lean/KL` verifier. That is mostly rebuilding, with proof repair wherever `lean/KL`'s verifier signature moved. **S–M.**
- **On the third-secret route.** `verify`, `first_state`, `inputs` and `shared` take a third `Committed` (about 20 Rust lines). `lower` emits four programs, Charon and Aeneas regenerate `FV/Gen` (21.5k lines, mechanical), and `FV/Sound` and `FV/Lower` are repaired: 131 `safeguard` mentions in 16 non-Gen FV files. The theorem statements in `FV/Top.lean` change. **M.**
- **Both routes:** the export or extension proof (§2.2 d, §3) is a new proof kind beside the batch. The template is the twin: `src/twin.rs` (13 lines) and `FV/TopTwin.lean` (75 lines) on top of the shared interpreter. **M**, after L2 has fixed its Lean verifier.
- **Trust note.** The Rust theorem covers only programs lowered from keys that `klv` kept (`proved/README.md`, "Listed programs"). New KV keys must go through keep, not `emit`, or the theorem does not cover them.

## 6. What was not checked

- **No proofs were read.** All shapes come from statements and docstrings. In particular I did not check whether `lean/KL`'s hiding proof for the safeguard encoding has per-commitment budgets that compose over many per-session commitments (§3, last item).
- **Whether `IsValidWithJudgeModels` can take a history field without touching the judge-model proofs** (`Proofs/Pair/Judged*`). Judges also read constraints.
- **Whether the IOP can let attention read rows of the safeguard stack at all.** The safeguard stack is opened by sum-checks like any stack (`spec/PROTOCOL.md:47`), so in principle yes, but the planner (`plan/`) and keep would have to allow it. That is the first thing for the H-design spike.
- **No single-file `lake env lean` was run.** The task allowed it, but no claim here hinges on elaboration.

# F0: can a KV-Prove turn reuse FlashProve's compiler?

- **Node:** F0 of `PLAN-REVIEW1-DAG.md` (decides the T-track strategy).
- **Date:** 2026-12-19.
- **Base read:** this repository at `origin/main` `b967d56c` (FlashProve **0.16.0**, `VERSION`). Section 7 adds FlashProve **0.20.0** (`~/zk-inference/flashprove-v2-upstream`).
- **Method:** reading and grep only. No `lake build`, no single-file checks. Every Lean claim below rests on statements and file heads that were read, not on a build. All paths are relative to the repository root unless they name 0.20.

## 0. Verdict in one paragraph

**Route R as posed does not work on 0.16. Confidence: about 85%.** Route R as posed means writing one KV-Prove turn as a `Description`, handing it to `compile`, and getting per-turn ROM soundness and ZK by discharging the per-description premises.

- **What is generic.** FlashProve's compiler really is generic in one sense. `zeroKnowledgeOfCompile_holds` and `completeOfCompile_holds` are proved at *every* `Description`, and the soundness compiler theorem is proved at every `InnerCompilerInput`.
- **Why that does not help a KV turn.**
  - The statement that `compile` produces has no slot for state carried between proofs.
  - `Description` is pinned to FlashProve's public files, scope gate and integer model.
  - The compiler's binding analysis knows three files: key, copy and one proof. A table committed in one proof and opened in a later one has no place in it.
  - At `flashProveDescription` the per-description premises were discharged by roughly 3 million lines of Lean that are specific to FlashProve's full-size layout. None of it is a lemma we could re-instantiate.

**Route S as posed is also the wrong target.** Route S means proving the standalone `KVProve.verifyTurn*`.

- That Lean verifier models neither the C++ we ship nor the redesign the lead now plans. It has its own weight commitment and its own transcript.
- The C++ `KVPRV002` is a patch on FlashProve's `cp_verify`.

**Recommendation: route C, "components, plus a composition layer of our own."**

- Build the new turn protocol, in Lean, from FlashProve's *generic* IOR library: `Cb/Ld` (LINK, FOLDEQ, BAT, LIN, the ZK-sumcheck hiding polynomial), `Blocks/` and `Ior/`.
- Reuse the compiler's binding theorem one proof at a time.
- Write the session game (cross-proof KV tables, merges, budgets) ourselves.
- **Version.** If node R2 picks FlashProve 0.20 as the base, the per-request part gets much cheaper. 0.20's theorems quantify over any description that passes a validity check, and its Rust verifier is proved against the Lean one. The session layer is still ours either way (section 7).

## 1. What `compile` is, and why a turn does not fit it

### 1.1 The compiler is generic, but only up to a fixed statement shape

**What compile builds.** `compile : Compilable → ArgumentSystem` (`lean/Johnson/Face/Compiler.lean:382`) wraps `systemOf` (`:321`).

- The verifier it builds has type `Commitment → List Token → List Token → Form → DeterministicAlgorithm Bool` (`compiledVerifier`, `:337`).
- In words, it gets a 256-bit weight commitment, a prompt, an output and a proof. **Nothing else.**
- **The KV turn needs more.** A KV-Prove turn verifier must also hold the previous turn's KV roots and session state: `SessionStateM47a`, `kv-prove/KVProve/Verifier.lean:1065`, with `lsmState` and `transcriptSeal`.

**The three ways to carry that state all fail:**

1. **In the prompt tokens, or in the prover's "further tokens"** (the `List Token` in `TypedProof`, `lean/Ladder.lean:340`). The root is then chosen by the prover in this proof. Per-turn soundness would then say nothing about the past.
2. **In the commitment.** `Commitment` is the hash of the weight key (SOUNDNESS-PROOF-MAP step 5). The extractor reads it off the *committer's* queries (`Description.extractor`, `Ladder.lean:368`) and returns `ModelWeights`. A KV root is made by the prover, turn after turn.
3. **Re-prove the prefix every turn.** Use prompt = whole history and no KV reuse. That is FlashProve, and it removes the reason for KV-Prove.

### 1.2 A `Description` is FlashProve-shaped

`Description` (`lean/Ladder.lean:347`) is generic in its protocol fields: `C`, `F`, `P`, `More`, `readMore`, `T`. But `ofDescription` (`Compiler.lean:417`) fixes three things.

- **`model := integerModel s`**, so the relation is `ModelOutput s w p o`: the output is the integer model's continuation of the prompt (`CompilerAtVerifyProofs.lean:75`).
- **`filesInScope := InScope Z`.** `InScope` (`Ladder.lean:307`) requires `Z.lay = storedPublicFiles.lay`. So a description with any other layout is rejected wholesale by `verify`.
  - `PublicPremises.inScope` asks this to be `true` (`VerifiableInference/Final/CompilerTheoremsAtVerify.lean:59`).
  - A KV variant would have to change `InScope`. That is a definition the FlashProve top theorems share.
- **Weights and settings are typed by `IntegerTransformer.Settings` and `ModelWeights s`.**

The byte-level layer `DescriptionData → descriptionOfDataOnBytes` (`lean/Johnson/Goal/Tie/DescriptionOfData.lean:62,247`) is narrower still. Its claims live at `frS.toDecR frZ 402653181`, a fixed full-size record.

### 1.3 Soundness: three files, one proof

**The generic theorem.** The soundness compiler theorem is generic: `innerCompiledVerifier_sound` at every `InnerCompilerInput` (`lean/Johnson/Top/InnerCompiledVerifier.lean:299`). It rests on `cmsRA_binding_at` (`Johnson/TypedOracleCompiler/RecCompile/FrontRootAns.lean:75`).

**What it asks.** It asks `CompilerSoundnessConditions` (`:239`): three round-by-round conditions plus twelve side conditions, and a sixteenth on what the relation means. The three:

- `keySound` (`:157`): the key file's table decodes, or has a collision.
- `entrySound` (`:163`): the copy decodes to the same index. This is LINK.
- `proofSound` (`:170`): the request's relation holds at the copy's index.

**Why cross-proof tables don't fit.** The proof's invariant `BcsAtA` (`CmsAns.lean:206`) fixes one Bad event over one trace. Outside it, "the word under a root no longer changes once the root is announced", and the three conditions fall like dominoes (SOUNDNESS-PROOF-MAP §4).

- A past KV table is none of these three: not the index, not a copy of it, and not an oracle of *this* proof file.
- Its root was announced in an earlier proof, so no clause of the domino argument reaches it.
- FlashProve says so itself:
  - **LIMITS L4** (`lean/LIMITS.md:1182`): one commitment, one proof.
  - **L19** (`:1566`): several proofs only by a union bound, sent all at once; nothing for proofs checked one after another.
  - **L42** (`:2373`): no hiding statement for more than one commitment.

### 1.4 Zero knowledge: generic theorem, FlashProve-specific premises

**The generic theorem.** `zeroKnowledgeOfCompile_holds` (`VerifiableInference/Final/CompilerAtVerifyProofs.lean:70`, about 30 lines) is proved at every description. Its premises are the five structures of `CompilerTheoremsAtVerify.lean:51-139`:

- HVZK of the provers as IOPs;
- `PublicPremises` (10 fields);
- `SettingsPremises` (3 fields);
- `ModelTie` (3 fields);
- `ProversMeetTheFormat` (2 fields);
- plus an `indexPrivacyError` bound.

**At FlashProve.** These are bundled as `RoadPremises` (`VerifiableInference/Compilation/FinalRoad.lean:70`, 17 fields). The budget is hard-wired into `RoadLetters.budget = ⟨44040191, 62, 62, 62, 64, …⟩` (`:67`): one weight table, its column budget, one copy, 688,127 sessions.

- KV tables would each need their own column budget.
- The merge re-encodes tables.
- Neither has a field here.

## 2. The premises a new description would have to discharge, and their size at FlashProve

These are the obligations a KV-turn description would inherit, with the Lean that discharges each one for `flashProveDescription`.

**How to read the sizes.** Sizes are whole-directory `wc -l`. They are upper bounds on what is consumed, since not every file in a directory feeds the theorem. They do show the order of magnitude.

| Premise (where stated) | Discharged for FlashProve by | Size there | For a KV turn |
|---|---|---|---|
| `zeroKnowledgeOfCompile_holds` / `completeOfCompile_holds` themselves | `CompilerAtVerifyProofs.lean` | 137 lines | **Free.** Generic. |
| Soundness compiler theorem (`innerCompiledVerifier_sound`, `cmsRA_binding_at`, `BcsAtA`) | `Johnson/Top/InnerCompiledVerifier.lean`, `Johnson/TypedOracleCompiler/` | 311 + 18.6k lines | **Free per proof.** Generic over `InnerCompilerInput`. Does not cover cross-proof roots. |
| `PublicPremises` (10 fields: no coin, asks, once, spare, reads, total, inScope, firstBlockFits, forIndexPrivacy, forCompleteness) | `flash_publicPremises` (`Johnson/CompletenessAndZeroKnowledge/PublicAtFlash.lean:85`, 109 lines) over `E2E/PremisesAtFiles.lean` (512) and `E2E/` | 109 + 512 lines; `E2E/` is 167k lines | **New.** `inScope` requires changing `InScope`. The 15-of-20 index-privacy conditions (LIMITS L63) are counted at the full-size column budget. |
| `SettingsPremises` (fit, coinRange, withinBudget) | `theSettings_fit`, `plug_zeroKnowledge` (`AtFullSide/CompletenessAndZeroKnowledge/HonestProversAndSettingsOf.lean:110-146`) | `AtFullSide/` 127k lines | New, mostly mechanical once the layout exists. |
| `ModelTie` (range, servedInRange, tie) | `TieOn flashProveDescription …` inside `RoadPremises` | in `Johnson/Goal/Meaning`, `Johnson/Goal` (77k) | New: the relation changes ("output given the committed past KV"). |
| `ProversMeetTheFormat` (runValues, parserUpTo) | `left.parserUpTo`, `z.runValues` (same file) | `AtFullSide/` | New parser and writer for the new proof bytes. |
| HVZK of the three provers as IOPs (the "five conditions that read provers": LIMITS L63/L64) | `Seam.road_zeroKnowledge`; the link prover's simulator `homeExactAt` (`Johnson/LinkSim/AtHome/HomeExactAll.lean:123`); `Hiop/Seeded`; the side library | `AtFullSide/` 127k + `ShapeLines/` 1.03M + `Johnson/LinkSim/` 15.7k + `Hiop/Seeded/` 4.6k | **New, and the hard part.** Everything here is proved at full size. |
| `keySound` | `keySound_at_live_holds` (`Johnson/Goal/Conditions/KeyOpenHolds.lean:95`) | 106 lines on top of `Cb/` (276k) | **Reusable unchanged** if the key file is FlashProve's (it is today). |
| `entrySound` (the copy, LINK) | `hole_entrySound` (`Johnson/Goal/Conditions/EntrySits.lean:47`) → `entrySoundOfFullD_written_paid` → `Desc.K15` at `frP` | `Johnson/Desc/K15/` 4k + `OnBytes/Slice` link files | Reusable unchanged for the weight copy. |
| `proofSound` (the request's chain: 358 places on the first chain, the shared chain, the last chain) | `kindsLaws_at_head` (`Johnson/Goal/Skeleton/KindsLawsAtHead.lean:66`), with one law per kind K1–K13 plus frame | `Johnson/Desc/` **1.99M lines in 11.5k files**; `Johnson/P5J/` 51k; `Johnson/Road/` 236k; `OnBytes/` 619k | **New.** See below. |
| The relation's meaning and the extractor (step 17) | `OnBytes.Road.L5.sound_ledger` and others | in `Johnson/Road/` | New: the relation changes. |
| Twelve compiler side conditions and nine wrapper conditions | `compilerSoundnessConditions_layoutsByPublicReading` (`Johnson/Flat/Told/Dec/LayoutsAtDescriptionDataAtFiles.lean:115`), `publicReadingFitAtDescriptionOfFields` | `Johnson/Flat/` 30k | New instantiation. Mostly decidable facts on the new layout. |

### Why `proofSound` cannot be "re-instantiated"

**The laws are stated at a head.** Each kind law is stated at a *head*:

```
h : AtMgA OnBytes.secondHashFunction Z (dpZ Z) (theProofRun (asDescriptionFiles Z)) Zp Np cF x
```

(`KindsLawsAtHead.lean:66`). The head is FlashProve's concrete proof run at the full-size layout.

- The file heads say so directly, for example `Johnson/Desc/ProofFile/Honest/K4/Law/W/WsFactsHead.lean`: "h STANDS AT THE LIBRARY's FULL-SIZE STRUCTURE … THE STATEMENT HOLDS THERE ALONE."
- 1,091 files under `Johnson/Desc` use `decide +kernel` or `native_decide` on that data.

**The set of kinds is closed.** `KindName` is the closed list K1–K15 plus `frame` (`Johnson/Goal/Skeleton/SoundOfKindsTop.lean:85`).

**What a KV turn adds:**

- a changed attention kind (K5, `attentionKind`, `Johnson/Desc/First/Att/`), because rectangular c×(P+c) attention reads a prefix;
- new kinds for KV commits, KV reads and merges.

That is a new head, new kinds and new places. Some per-kind lemma *bodies* may survive by re-running the kernel on new data. **Not checked:** how much of the 2M lines would survive. My prior is little, because the place lists change.

## 3. The C++ side: how FlashProve ties Lean to `cp_verify`, and what KV-Prove changed

**No theorem ties FlashProve's Lean verifier to `cp_verify`** (`verifier/src/cp_verify.cpp`).

- LIMITS **L1** (`lean/LIMITS.md:1663`): no theorem is about the C++ and CUDA programs.
- LIMITS **L22** (`:2214`): no theorem ties `verify-on-bytes` to `cp_verify`.

**What ties them is differential testing of verdicts.** Proof bytes are not compared.

- **Inside Lean (proved):** the executable form equals `verify` (`PV.Ride.verdictThe_eq`, `Johnson/PVR/RideEveryHash.lean:116`; `verdictThe_is_theDescription`, `Johnson/PVR/RideThe.lean:133`).
- **`tools/lean-verify`:** runs that form on the C++ prover's files, cut by a C++-derived parser.
- **Reference run** (THEOREM.md:563-600): 47/47 honest proofs accepted, 0/57 lying proofs accepted, and "`cp_verify` agreed wherever both gave a verdict". THEOREM.md:624: "This is testing, not proof."
- **Known disagreement:** at 3 of 4 altered-digest places (THEOREM.md:650-660).
- **`verify-on-bytes`** (`lean/OnBytes/`) is a hand translation of `cp_verify`. It matched on 2,377 side-by-side calls (`lean/OnBytes/LIMITS.md:429-445`).

**KV-Prove's C++ is a patch on FlashProve's binary.** It uses the same key file and the same main proof file, plus side files:

- **New headers:** `blocks/frame/kv_checkpoint.h`, `kv_blinded_commit.h` (1,062 lines) and `kv_lsm_reblind.h` (699 lines).
- **`cp_verify.cpp`:** new flags `-pos-offset`, `-kv-in`, `-kv-proof` and `-kv-blinded` (`:3382-3393`), and the checks `kv_verify_out_algebraic_binding` and `kv_lsm_verify_and_reblind` (`:1974-1994`).
- **`vf_attention_check.h`:** the prefix opening (`:822-831`).
- **`prover/prover/layer_prove.cuh`:** `k_kv_rect_attn` (`:523-563`).

**Correction to PLAN-REVIEW1 §0, M3 fact 4.** `dc8c1057` (KVPRV002) **is an ancestor of `origin/main`**, as checked with `git merge-base --is-ancestor`. KVPRV002 is on `main`.

**KV-Prove's Lean has no test against `cp_verify`.**

- `kv-prove/KVProve/DiffTest.lean` checks arithmetic and hash primitive vectors from a CUDA run: field ops, an MLE eval, one sumcheck round, BLAKE2b and Merkle. These are kernel-`decide` theorems.
- It compares no proofs and no verdicts.

**The Lean verifier is not the C++ protocol.** `KVProve.verifyTurnM47a` (`Verifier.lean:1127`) uses its own `ZKRSWeightCommitment` (`ZKRS.lean:603`), a Merkle root over per-matrix ZK-RS row commitments, and its own transcript (`"KVProve.FullTurn.M47a.v1"`). It does not use FlashProve's key, copy and proof files. So it is a different protocol from what the binary runs.

**Consequence for any route.** A FlashProve-grade Lean↔C++ story for KV-Prove means:

1. a Lean description of the protocol the C++ runs, written in FlashProve's terms;
2. lean-verify-style verdict cross-runs on real files.

Route R would have given (1) for free. Route C must write it, but only for the new blocks. Route S never gives it.

## 4. The lead's question: FOLDEQ, LIN, LINK and BAT as components; LINK on a row-half

### 4.1 Which Lean is the counterpart of which C++ block

| C++ (`blocks/iop/`) | Generic Lean (any code, any shape) | Full-size instance used by `verify` |
|---|---|---|
| `foldeq.h` (FOLDEQ: a table folded at γ, sent as a fresh oracle; decoding commutes with the fold) | `Cb/Ld/LdFoldEq.lean` (`ldFe_cnt`, `ldFe_none`): "plain mathematics on tables of words", beyond unique decoding, with a record | the folds inside K1/K2/K12 and LINK |
| `link.h` (LINK: a further table, same rows, fresh randomness; the claim `<eq(φ,·) before the cut, fold_first(r) − fold_further(r)> = 0`, `link.h:197-205`) | `Cb/Ld/LdLink.lean`: an IOR for "two oracles, each a table of words (one linear code for both), decode to messages that agree on a **fixed set of coordinates**", with the conditions `on0`/`on1` and `P.FoldErr` as parameters; `OnBytes/Slice/CorePeelRec.lean` `core_peelR` ("at any pair of records") | `Desc.K15` at `frP` (`Johnson/Desc/K15/TypedP.lean:37`, typed constants copied from a print of the full-size planner record); `hole_entrySound`; HVZK `homeExactAt`, at full size |
| `lin.h` (LIN: deferred linear claims) | `Cb/Ld/LdBldLin*`, `Blocks/MergeBlock.lean` (`rename` defers "LIN(end form − scalar)"); K14/K15 kinds | `Johnson/Desc/K14/` |
| `bat.h`/`batt.h` (BAT: one element combines a group's open claims) | `Cb/Ld/LdBat*`, `LdBatt*`, `Blocks/Batch/` | K9 (sampling the batching coefficients), K12 (the proximity test's `Parts.bat`) |
| `mask.h` (one-time mask rules) | `Cb/Ld/LdHide.lean` (the ZK-sumcheck hiding polynomial: `Spec.hide_pass`, `hide_law`); `Blocks/HvzkKit_rs.lean`; `Ior/Masked*.lean`, `Ior/KnowCollRulesMask*.lean` | the full-size masked-row theorems (`tables_own`, `E2E/TablesAtOwnObject.lean:190`, budget 44,040,191, tight by `not_hidE_own`) |

**Correction to the lead's mapping.** `lean/Ior/LinkVMasked*.lean` is **not** the Lean of C++ LINK.

- In `Ior/`, a "link" is one step of a chain of interactive oracle reductions. `LinkVMasked` is honest-verifier ZK for *sequential composition* of batch IORs whose masks are sent ahead.
- That is still useful: it is the composition rule a new turn protocol would use to glue masked blocks.
- But LINK's own Lean is `Cb/Ld/LdLink.lean` (generic), and `Desc/K15` with `Johnson/LinkSim` (full size).

### 4.2 Are they usable as components by a new protocol, and do the proofs compose?

**Soundness: yes at the IOR level, about 75% confidence.** `Cb/Ld` (536 files, 106k lines) states LINK, FOLDEQ, BAT and LIN as IORs over any linear code and record. `Blocks/` (119 files, 29k lines) packages blocks with `Block.Clean` (soundness), `Hon.AccOn` (completeness) and `Hon.Masked` (masked form).

- Examples in `Blocks/`: `MergeBlock.lean`, `SumCheckBlock`, `LookupBlock`, `LevelSound`.
- `Ior/` (98 files, 23k lines) has the chain rules: `KnowB`, `Chain`, `BatchSeq`, `LinkVSeq`.
- A new turn IOP built from these gets round-by-round soundness by composition. It needs no head and no `decide` on full-size data.
- **Caveat.** `LdLink` leaves `P.FoldErr` and the decoding conditions as parameters. They must be discharged at our codes and radii by the `Cb/` code bounds. The bounds are generic (`Cb.BCHKS46At`, `Cb/Gen/CodeListRSAt.lean:88`), but the instantiation is ours.

**Zero knowledge: only partly generic, about 50% confidence.**

- The generic pieces exist:
  - the ZK-sumcheck polynomial (`LdHide`);
  - exact-simulation helpers (`HvzkKit_rs`);
  - masked sequential composition (`Ior/LinkVMasked`, `BatchSeqZk`).
- LINK's own HVZK (`homeExactAt`) and the masked-table theorem (`tables_own`) are proved **at full size**. Each has a simulator given the two tables' OOD answers and opened columns.
- For KV tables we need the single-table column-budget statement at our shapes. Whether a generic version exists beneath `tables_own` was not checked. If none exists, it is about 2–4 weeks of new Lean.

**Through the compiler: per proof yes, across proofs no.** The blocks compose into an `InnerCompilerInput` for *one* proof. The compiler's binding theorem then applies to that proof (section 1.3). Cross-proof use of a KV table is outside it.

### 4.3 Can LINK be restricted to a row-half to express a merge?

**Yes in the math, and it is a small extension, about 80% confidence.** As written, LINK compares two tables of the **same shape**: `link_same_table_shape` (`link.h:176`) checks `code`, `v`, `answers` and `salt_bytes`.

A merge has one table M with 2^v rows and two inputs L and R with 2^(v−1) rows each.

**The identity.** Fold M at r = (r_top, r'). If M's rows are L's rows followed by R's (the top row-index bit selects the half), then:

```
fold_M(r_top, r') = (1 − r_top)·fold_L(r') + r_top·fold_R(r')
```

Two equivalent protocols follow from it.

1. **Half-LINK (two runs).** Fix r_top = b and draw r' at random. FOLDEQ is correct at any public point, so FOLDEQ on M at (b, r') proves the fold of M's half b. LINK's equality claim then compares it with the fold of L (b = 0) or R (b = 1).
   - **Soundness.** The half of M is a *projection* of M's oracle: a column of the half is half of M's column. So "M decodes within radius e" implies "each half decodes within e". Column distance can only shrink under projection.
   - **Record.** The half's record is the sub-list of M's per-row OOD answers. `IndexRecord` holds answers per row (`link.h` comments). Confirm this against `LdLink`'s record type.
   - **Bad points.** `FoldErr` for the half is `LdFoldEq` applied to the sub-table at r'.
   - **New Lean:** an "oracle projection" adapter for `LdLink`'s statement plus the restriction lemma. My estimate is S–M, 1–2 weeks.
2. **LINK3 (one run).** Draw (r_top, r') at random. Claim `<eq(φ,·) before the cut, fold_M(r) − (1−r_top)·fold_L(r') − r_top·fold_R(r')> = 0`. That is LINK against the virtual table L‖R, which is a join of two oracles. It saves a run and one folded row. The Lean is about the same as (1) plus a join adapter.

**If positions are not rows.** Suppose the KV layout puts positions in *columns*, not rows. Then the merge is a column-half condition. `LdLink`'s relation already takes "a fixed set of coordinates", so it needs **no** extension. The C++ `cut()` is only a prefix and would need a general coordinate mask.

**ZK of a merge.** This is exactly LINK's purpose: a further table with the same entries before the cut, and pads and tails that are fresh randomness.

- The simulator needs only the opened columns and OOD answers of M, L and R. They are uniform within each table's column budget.
- The merge therefore costs L's and R's budgets for the columns the merge opens. M starts a fresh budget.
- **The obligation is the per-table budget lemma at KV shapes (section 4.2), not anything specific to the merge.**
- This is exactly the fix that M3 (the review's merge leak) needs: no masks sent in the clear, and binding through the fold, not through μ.

## 5. What needs new proof on any route

1. **The session game.**
   - Several proofs under one random oracle, checked one after another.
   - Each turn's proof commits KV tables (roots announced in turn t) that later turns open, merge and re-blind.
   - **Soundness:** extend the compiler's Bad-event invariant (`BcsAtA`) across a sequence of proofs. Each table is extracted when its root is first announced, and each later opening is held to that word. FlashProve has only union bounds over proofs sent at once (L19), so none of this exists.
   - **Hiding:** a joint simulator across turns. Per-table column budgets are summed over the LSM schedule. This is Z3b's budget theorem made concrete.
2. **The relation.** "The output is the model's continuation of the whole history, given that past KV tables decode to the model's K and V on the earlier tokens." Its tie to `runTurns_eq_model` (`kv-prove/KVProve/Equivalence.lean:991`, already unconditional) is new.
3. **Rectangular prefix attention.** A new block, derived from `SumCheckBlock` and `LookupBlock`, whose reads go into the past-KV tables through FOLDEQ/LIN index claims on *several* committed tables. FlashProve's merge of claims (`MergeBlock`, kind K11) is about one committed matrix. With several tables, the claims must be merged per table, or batched by BAT in one proximity group (LINK already sends two folded rows in one group).
4. **The per-table hiding lemma at KV shapes** (section 4.2).
5. **The Lean↔C++ tie** for the new blocks: verdict cross-runs in the style of `lean-verify`. FlashProve has no proof here either.

## 6. Staged tasks replacing T2, T3 and T4 (route C)

The DAG's T2 (probabilistic primitive soundness of `KVProve.verify*`), T3 (a ROM layer for KV-Prove transcripts) and T4 (`simTurn` for the current KVProve protocol) all target the standalone KVProve verifier. **Retire them.** Route C replaces them with the following tasks.

| ID | Size | Deps | What |
|---|---|---|---|
| **C-T0** | S | Z0 | Write the redesigned turn as a list of `Cb/Ld` and `Blocks/` blocks: KV commit = committed table + record; KV read = FOLDEQ + LIN index claims; merge = half-LINK or LINK3; BAT groups. One page that maps blocks to Lean names. Gate: Z0r agrees. |
| **C-T1** | S–M | C-T0 | `LdLink` projection and join adapters (half-LINK and LINK3) with soundness, via `LdFoldEq` on the sub-table. In `Cb/Ld/` style; at most single-file checks until the build slot frees. |
| **C-T2** | L | C-T0 | The turn IOP as an `Ior` chain. `Block.Clean` for each new block, including rectangular prefix attention, and round-by-round soundness of the whole turn by the chain rules. Parameters are symbolic; no full-size `decide`. |
| **C-T3** | M | C-T2 | Per-proof compilation. Build the turn's `InnerCompilerInput` and get index binding per proof from `cmsRA_binding_at` / `innerCompiledVerifier_sound`. Discharge the twelve side conditions at symbolic parameters. If the key file stays FlashProve's, reuse `keySound` and `entrySound`. |
| **C-T4** | L | C-T0 | HVZK of the turn before hashing: `Hon.Masked` for each block, `Ior/LinkVMasked` and `BatchSeqZk` for composition, `LdHide` for sumchecks, and the per-table column-budget lemma at KV shapes (new if none is generic). |
| **C-T5** | XL | C-T3, C-T4, Z3b | **The session layer (the real new theory).** A multi-proof ROM game with cross-proof table extraction (extend `BcsAtA`), session soundness, and a joint simulator with summed budgets. Replaces the old T3 and the cross-turn part of T5. |
| **C-T6** | M | C-T2, C1 | Lean↔C++ tie for the new blocks: a `lean-verify`-style verdict cross-run on honest and lying files, written into the paper as testing. |

**The paper claim to aim for.** "Per-turn soundness and HVZK before hashing are proved by composition of FlashProve's generic IOR blocks. Per-proof ROM binding comes from FlashProve's compiler theorem. Session soundness and ZK are proved in a new multi-proof game. The C++ is tied by differential testing."

**What the paper must not claim.** It must not claim FlashProve-grade "unconditional at the shipped full-size files". FlashProve paid about 3M lines for that.

**Compared with route S,** route C is probably no shorter in calendar time. Its advantage is that every theorem is about the protocol the binary will run after the redesign, and it reuses mature soundness lemmas rather than restating sumcheck and LogUp from scratch.

## 7. FlashProve 0.20.0: is route R better there?

**0.20 has a real generic description layer.** Its Lean comes in two packages: `lean/` (`KL/` 334k lines, `Library/` 118k) and `lean-spec/` (142k).

- **The headline theorems** are stated over any description that a `Translator` and `ValidityChecker` accept (`lean-spec/Statements/Code/DescriptionTools.lean:25,42`):
  - `flashProveBindsAndIsSound` (`lean-spec/Theorems/Headline.lean:17`);
  - `flashProveIsComplete`;
  - the ZK statements `batchProversHideOthers` and `batchProversHideAtAnyQueries`.
- **The claim, in its own words.** `lean-spec/CLAIMS.md`, row "From spec and parameters: any generator of files, then one check (KL/Derive)": built, "just where the check passes".
- **A new description costs no new Lean proof,** provided:
  - its programs pass the check (shown by runs, not by theorem: `lean-spec/README.md`);
  - its relation is the fixed `specRelation`.
- **The Rust verifier is proved to accept only what `klv` accepts,** via Aeneas (`FV.verify_sound`, `FV.klv_agrees`; CLAIMS row on "The GPU and CPU provers, the Rust verifiers"). That is a much stronger code↔Lean story than 0.16's differential testing.

**Links, twins and reuse of commitments exist as theorems, but only for weights.**

- **Linked copies of a commitment:** `batchProversHideOthers`, "2^-132.3 with links over 2^22 turns".
- **Twins (one root over several sites, `klo`):** binding and soundness built.
- **Several sets on one commitment, and shared commitments:** built.
- In every case the reused object is the committed model or safeguard tensors. "Turns" here count requests served from a copy, not conversation turns.

**There is no cross-proof session state.**

- **Chats.** `lean-spec/CLAIMS.md` has the row **"Nested chats: none | none | none"**. `spec/ENDS.md` §7 ("Chats") is toy-only, and "neither run/ nor Lean knows it". Even there it is a nested layout *inside one batch slot*, not KV carried between proofs.
- **Long requests.** `spec/LONG.md` "held tables" and "turns" are all within one program run.
- **LIMITS.** `spec/LIMITS.md:32`: theorems cover the variants "without chats".

**Verdict on 0.20.** Route R *as posed* also fails on 0.20: `specRelation` is a one-request relation, and nothing carries a committed table from one proof to the next. But 0.20 is the **better base for route C**:

- **The per-turn part shrinks.** If a KV turn is expressed as a 0.20 description whose relation is extended by "attention may read tables committed earlier", then per-proof binding, soundness, completeness and hiding come from the generic theorems once the validity check passes. No per-kind laws are needed.
- **Hard caveat.** Extending `specRelation` and the translator is a change to `lean-spec`'s statements and proofs. I did not size it. It is the first thing for R2 or a follow-up to measure.
- **Machinery to reuse:** links, twins and "clients that show their files later" (`TwoParty.*`) are the closest existing analogues of commitments that live across requests, worth studying for C-T5.
- **Code↔Lean:** the Aeneas-proved Rust verifier would carry over to the new blocks only if they are written in 0.20's machine language (`spec/MACHINE.md`). The KVPRV002 C++ patch would not carry over.

**Recommendation to R2:**

- If KV-Prove is rebuilt anyway (the lead's plan), **rebuild on 0.20** and run route C there, with C-T2/C-T3/C-T4 becoming "a 0.20 description plus an extension of `specRelation`".
- If it stays on 0.16, run route C on `Cb/Ld` + `Blocks/` + `Ior/` as in section 6.
- **Both ways, C-T5 (the session layer) is new theory.**
- **Confidence:** about 65% that 0.20 is the better base. I read 0.20's docs and headline statements, not its proofs.

## 8. What was not checked

- **No build of any kind.** All Lean claims come from statements, file heads and docstrings.
- **How many of the 2M lines of `Johnson/Desc` would survive a changed proof run.** The prior is little.
- **Whether a generic (non-full-size) single-table column-budget lemma exists** beneath `tables_own` / `Hiop/Seeded`.
- **`IndexRecord`'s per-row structure in `LdLink`,** as it matters for the half-LINK record (section 4.3).
- **Whether `KVPRV002` changed the main proof-file layout for P > 0** (the C++ survey could not tell).
- **0.20's internals.** In particular:
  - how its compiler and IOP layer (`lean/KL`, `lean/Library`) are organised;
  - whether round-by-round soundness is generic there (`lean-spec/CLAIMS.md`: "The oracle proof's soundness round by round and the compiler have no statement" on the page; they live in `../lean`);
  - the cost of extending `specRelation`.
- **The Rust differential tests in `crates/kv-prove-verify`:** whether they run the C++ binary or stored vectors.

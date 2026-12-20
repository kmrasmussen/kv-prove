# KV-Prove Multi-Turn Completeness & Zero-Knowledge in Lean 4 on FlashProve 2's Real ROM Library

**Date:** 2026-12-20  
**Workspace:** `fp2-ext/lean/` (zero edits to `fp2-lean-L4` or `flashprove-v2-upstream`)  
**Build Status:** `lake build KVSound` → **`EXIT=0`** (9,303 jobs, 0 warnings, 0 `sorry`, 0 `admit`, 0 custom axioms)  
**Axioms Audit:** `lake env lean KVSound/AxiomsCheck.lean` → **`EXIT=0`**, all 28 headline theorems depend ONLY on `[propext, Classical.choice, Quot.sound]`.

---

## 1. Brutally Honest Executive Verdict

### Target 1 — Multi-Stack & Multi-Turn Completeness: **JACKPOT (Level A++)**
FlashProve 2's completeness library (`Library/Face/CompilerProver.lean`, `Library/Face/CompileCompleteWhereFound.lean`, `Library/FaceProof/ProverGeneralTrees.lean`, `Library/FaceProof/ProverGeneralRounds.lean`, `Library/FaceProof/ProverGeneral.lean`, `Library/FaceProof/CompileCompleteWhereFound.lean`, `Library/FaceProof/WorkEnd.lean`) turned out to be **almost completely generic** at the `Committed`, `TreeShape`, `Rounds.Accepts`, `Attempts.AcceptedWhereFound`, and `endRule` layers.

We proved and compiled **full, end-to-end compiled completeness** in [`KVSound/MultiTurnComplete.lean`](file://fp2-ext/lean/KVSound/MultiTurnComplete.lean) (1,112 lines, 18 theorems):
1. **Single-stack generic completeness (`committed_release_check`)**: For *any* `part : Committed Name Secret` and *any* honest `prover : part.Prover`, FlashProve 2's actual `part.release` produces commitment, `weightsFile`, and per-copy `namesFile copy` accepted by `part.check` with **error 0** at every `SearchesFind h` (and for *every* `h` under `endRule.on h`).
2. **`n`-stack compiled completeness (`MultiStackProtocol.complete_whereFound`, `complete_under_endRule`, `complete_rom`)**: Generalizes `Protocol.prove` to arbitrary `n` stacks with per-stack copy indices `copy : Fin n → ℕ`, achieving **error 0** at every `SearchesFind h` / under `endRule.on h` and **ROM failure probability `≤ 1 / 2^250`** under `uniformRandomOracle` (directly reusing `FaceProof/WorkEnd.lean`'s `endRule_rare`).
3. **`T`-turn KV-Prove completeness (`KVSession.multiTurn_complete_whereFound`, `multiTurn_complete_under_endRule`, `multiTurn_complete_rom`)**:
   - Defines `honestKVBlocks` strictly incrementally via `KL.Eval.Transformer.evalTurn` (never re-running `N` on prior turns' tokens), proves `TurnExportEq` (`honestKVBlocks_export_eq`), and proves exact equivalence with FlashProve 2's full-conversation `N.run greatest` (`honestKVBlocks_evalTurn_eq_fullRun`, `honest_turnStepClaim_iff_fullRun`) via `KL.TurnEquiv`.
   - `KVSession.proveHonest` commits to the model `N` **ONCE** (`C_W`) and commits to each turn's incremental KV block **ONCE** (`C_kv[t]`), reusing distinct copies across turns `t .. T-1` (matching the actual KV-Prove protocol).
   - Proves `S.verifySession C_W π` accepts with **error 0** at every `SearchesFind h` / under `endRule.on h`, and with **total ROM failure probability `≤ 1 / 2^250` across ALL `T` turns simultaneously** (independent of `T`!, because `endRule_rare` bounds all PoW searches at all states simultaneously).

### Target 2 — Multi-Stack & Multi-Turn Zero-Knowledge / Hiding: **HONEST ARCHITECTURAL SPLIT (Strong Level B+ Proved & Compiled; Exact Wall Documented)**

**What we found in FlashProve 2's ZK stack (with exact file evidence):**
1. **Where FlashProve 2 hardcodes 2 stacks (the genuine multi-week wall):**
   - FlashProve 2's compiled-service ZK assembly lives in `Library/Hide/Twin2/` (**70+ files**, ~10,000+ LOC) assembling `FlashProve.Final.compilerHides` (`Library/Face/Final/FurtherCompilerHides.lean:28`, `Library/Hide/Twin2/Top.lean:210`) and `compilerHidesWithLinks` (`Library/Hide/Twin2/TopL.lean:150`).
   - Throughout `Face/CompilerHides.lean`, `Face/HidesForm.lean`, `Face/HidesLinks.lean`, and `Hide/Twin2/{Start*,Draft*,SealedBatch,RealUnder,SimUnder,LostAll}*.lean`, the proof hardcodes `ProofFiles` (2 commitments: `model` + `Option safeguard`), static 2-stack `Honest.held` (`model :: safeguard.toList`), and `Honest.drafter`. Even `HidesLinks.lean` (`TopL.lean`) only refreshes copies of the *same* 2 anchors (`model` + `safeguard`) via link proofs — it does **not** support `T` dynamically growing secret-dependent KV stacks `kv_0 .. kv_{T-1}`.
   - Rewriting all 70+ files of `Hide/Twin2/` to cover full byte-level compiled proof-file Fiat-Shamir programming, PoW retries, and slot-seal blinding for dynamic `1 + T` KV stacks is genuinely a **multi-week effort (~2–4 weeks, ~5–10k LOC)**.
   - Furthermore, note FlashProve 2's own disclaimer in `Library/Face/Final/FurtherCompilerHides.lean:10-13`: even for 2 stacks, FlashProve 2 upstream does *not* prove `Honest.Hides`/`Honest.Form` for the concrete KL transformer IOP in Lean — those are explicit premises of `compilerHides`.
2. **Where FlashProve 2's REAL ROM ZK engine IS 100% generic (what we proved & compiled right now!):**
   - FlashProve 2's core ROM zero-knowledge engine — `Library/HashCoreProof/ZK/{Lazy,Game,DeferS}.lean` (`prob_eq_lrun`, `deferS`) and `Library/Hide/Twin2/{Sealed,Top,Tags,SealedKeys}.lean` (`lrealK`, `idealF`, `OpensOnce`, `expect_lrealK`, `expect_idealF`, `idealF_le_lrealK`, `distance_triangle`, `tagged_use`) — is **100% generic** over any finite index set `ι` and salt space `S`!
   - By building directly on that real ROM engine, we proved and compiled **non-circular, quantitative multi-turn ROM Zero-Knowledge and Model/KV-Cache Indistinguishability** for `1 + T` salted commitment stacks (`C_W` + `C_kv[0 .. T-1]`) in [`KVSound/MultiTurnZK.lean`](file://fp2-ext/lean/KVSound/MultiTurnZK.lean) (1,654 lines, 56 theorems):
     - Uses FlashProve 2's **exact `LeafRule.salted` (tag `1`, 32-byte salt `Salt32 := Fin (2^256)`)** hash input byte-for-byte, with a concrete proved salt extractor (`leafSaltKey_input`).
     - Enforces the **exact KV-Prove read budget (`R4`)**: `T ≤ modelCopies` (turn `t` opens only copy `t` of `C_W`) and `∀ j, T - j ≤ kvCopies j` (turn `t` opens only copy `t - j` of `C_kv[j]`), proving cross-turn disjointness (`refToIdx_inj_across_turns`) and `OpensOnce` across all `T` turns (`opensOnce_realSessionG`).
     - Evaluates the real experiment under FlashProve 2's **actual eager infinite-product `uniformRandomOracle`** (`VerifiableInference.Prob`) against an **adaptive `q`-query malicious ROM verifier** (`AdaptiveSessionVerifier`) that interleaves arbitrary ROM queries with `T` turns.
     - Constructs an **explicit stateful ROM simulator (`KVSessionSim` / `simSessionExp`)** that **never receives the model weights `N` or any KV caches `K_0 .. K_{T-1}`**, sees only public stack dimensions and `leak : Fin T → PublicLeak`, lazily programs a consistent ROM table `Ans`, and achieves **probability-1 query-log consistency** (`simSessionExp_consistent`).
     - Proves the **exact quantitative ROM statistical distance bound (`multiTurn_rom_zk`)**:
       $$\mathrm{SD}\Big(\mathrm{Prob}(\mathrm{realSessionROA}\;R\;V),\ \mathrm{eventProbability}(\mathrm{simSessionExp}\;\mathrm{Sim}\;R.\mathrm{leak}\;V)\Big) \;\le\; \left(\sum_{t : \mathrm{Fin}\;T} \varepsilon(t)\right) + (q + |\iota|) \cdot \frac{|\iota|}{2^{256}}$$
       where $|\iota| = m_W L_W + \sum_{j=0}^{T-1} m_j L_j$ is the total number of salted commitment leaves across all `1 + T` stacks, and proves the **model & KV-cache indistinguishability corollary (`multiTurn_rom_indistinguishable`)** with bound $2 \cdot (\sum_t \varepsilon(t) + (q + |\iota|)\cdot |\iota| / 2^{256})$.

---

## 2. Inventory of Compiled Modules & Verification Audit

### Module Statistics (`KVSound/`)
| File | Lines | Theorems | Scope |
|---|---:|---:|---|
| [`KVSound/MultiStack.lean`](file://fp2-ext/lean/KVSound/MultiStack.lean) | 1,021 | 47 | `n`-stack ROM compiler soundness (`gameN`, `compile_sound`, `stack_binds`) |
| [`KVSound/MultiTurnKV.lean`](file://fp2-ext/lean/KVSound/MultiTurnKV.lean) | 1,443 | 60 | `T`-turn `KVSession` ROM soundness (`C14`), cross-turn binding, `KL.TurnEquiv`, greedy decoding |
| [`KVSound/MultiTurnComplete.lean`](file://fp2-ext/lean/KVSound/MultiTurnComplete.lean) | 1,112 | 18 | Single-stack, `n`-stack, and `T`-turn KV-Prove compiled completeness + `honestKVBlocks` |
| [`KVSound/MultiTurnZK.lean`](file://fp2-ext/lean/KVSound/MultiTurnZK.lean) | 1,654 | 56 | Multi-turn `1 + T`-stack ROM ZK, `R4` read budget, explicit simulator, indistinguishability |
| [`KVSound/AxiomsCheck.lean`](file://fp2-ext/lean/KVSound/AxiomsCheck.lean) | 38 | — | `#print axioms` verification for all 28 headline theorems |
| **Total** | **5,268** | **181** | **0 `sorry`, 0 `admit`, 0 custom axioms, 0 warnings** |

### Exact `lake build` & `#print axioms` Output
- `lake build KVSound`: **`EXIT=0`**, `Build completed successfully (9303 jobs).`
- `grep -rnE "\b(sorry|admit|axiom)\b" KVSound/`: **0 code matches** (only 4 doc-comment header lines).
- `git -C <workspace>/fp2-lean-L4 status --short` and `git -C <workspace>/flashprove-v2-upstream status --short`: **completely empty** (zero upstream modifications).

`lake env lean KVSound/AxiomsCheck.lean` (`EXIT=0`):
```text
'KVSound.gameN' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.MultiStackProtocol.compile_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.MultiStackProtocol.stack_binds' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.multiTurn_kv_agree' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.turnRunFromCache_eq_of_agree' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.KVSession.committed_under_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.KVSession.multiTurn_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.fullRunSatisfies_greedy_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.prob_false_le_of_searchesFind' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.committed_release_check' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.MultiStackProtocol.complete_whereFound' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.MultiStackProtocol.complete_under_endRule' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.MultiStackProtocol.complete_rom' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.honestKVBlocks_export_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.honestKVBlocks_evalTurn_eq_fullRun' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.honest_turnStepClaim_iff_fullRun' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.KVSession.multiTurn_complete_whereFound' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.KVSession.multiTurn_complete_under_endRule' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.KVSession.multiTurn_complete_rom' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.sd_lrealK_idealF' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.leafSaltKey_input' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.refToIdx_inj_across_turns' depends on axioms: [propext, Quot.sound]
'KVSound.simSessionExp_consistent' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.prob_realSessionROA_eq_lrealK' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.wfs_realSessionG' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.opensOnce_realSessionG' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.multiTurn_rom_zk' depends on axioms: [propext, Classical.choice, Quot.sound]
'KVSound.multiTurn_rom_indistinguishable' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 3. Detailed Summary of New Proved Theorems

### A. Completeness ([`KVSound/MultiTurnComplete.lean`](file://fp2-ext/lean/KVSound/MultiTurnComplete.lean))
- **`prob_false_le_of_searchesFind`**: Bridges deterministic `SearchesFind h → alg.evaluate h = true` to `Prob alg.asExperimentStep {b | b = false} ≤ 1 / 2^250` via FlashProve 2's `endRule_rare` and `searchesFind_on`.
- **`committed_release_check`**: Proves that FlashProve 2's `part.release` satisfies `part.check` for any `part : Committed Name Secret` and any copy `1 ≤ copy ≤ part.copies` at every `SearchesFind h`, combining `Committed.release_commitment`, `Committed.at_unseal`, `Attempts.write_opens`, `Attempts.AcceptedWhereFound.write`, and `checkPaths_neighbours`.
- **`MultiStackProtocol.complete_whereFound` / `complete_under_endRule` / `complete_rom`**: Proves compiled completeness for arbitrary `n`-stack `MultiStackProtocol n Secret` (error `0` at every `SearchesFind h` and under `endRule.on h`; failure probability `≤ 1 / 2^250` under `uniformRandomOracle`).
- **`honestKVBlocks_export_eq` & `honestKVBlocks_evalTurn_eq_fullRun` & `honest_turnStepClaim_iff_fullRun`**: Defines `honestKVBlocks` strictly incrementally using `KL.Eval.Transformer.evalTurn`, proves `TurnExportEq` (`R2`), and proves exact equivalence of incremental `turnTap` (`logits`, `saturated`, `activation`) with FlashProve 2's full-conversation `N.run greatest`.
- **`KVSession.multiTurn_complete_whereFound` / `multiTurn_complete_under_endRule` / `multiTurn_complete_rom`**: Proves that `KVSession.proveHonest` (building `C_W` once and each `C_kv[t]` once, reusing distinct copies across turns) is accepted by `S.verifySession` across all `T` turns with error `0` at every `SearchesFind h` / under `endRule.on h` and ROM failure probability `≤ 1 / 2^250` across all `T` turns simultaneously.

### B. Zero-Knowledge / Hiding ([`KVSound/MultiTurnZK.lean`](file://fp2-ext/lean/KVSound/MultiTurnZK.lean))
- **`sd_lrealK_idealF`**: Combines `HashCore.ZK.deferS` (`DeferS.lean:346`) and `FlashProve.Compiler.Twin2.idealF_le_lrealK` (`Sealed.lean:167`) into the exact two-sided `statisticalDistance` bound `(n + q + |ι|) * (|ι| / |S|)` (no extra factor of 2).
- **`leafSaltKey_input` / `leafSaltKey_other_tag` / `leafSaltKey_even`**: Proves exact 32-byte salt extraction on FlashProve 2's actual `LeafRule.salted` (tag `1`) hash inputs and `none` on all other tags (`< 128`) and even-length Merkle internal nodes.
- **`refToIdx_inj_across_turns` & `opensOnce_realSessionG`**: Proves that enforcing the `R4` read budget (`T ≤ modelCopies`, `∀ j, T - j ≤ kvCopies j`, turn `t` reads copy `t` of `C_W` and copy `t - j` of `C_kv[j]`) plus per-turn `Nodup` guarantees no salted leaf across all `1 + T` stacks is ever opened twice (`OpensOnce`).
- **`prob_realSessionROA_eq_lrealK` & `wfs_realSessionG`**: Exact PMF equality (`SD = 0`) between FlashProve 2's eager `VerifiableInference.Prob (realSessionROA R V)` and `(lrealK (realSessionG R V) ...).map Prod.fst`, plus well-formedness `WFS leafSaltKey (realSessionG R V) (fun _ => none) q` charging only the verifier's `q` queries.
- **`simSessionExp_consistent`**: Proves the explicit stateful simulator `KVSessionSim` maintains a consistent ROM query log with probability **1** (`eventProbability ... {v | ¬ v.queryLog.Consistent} = 0`) against every adaptive verifier `V`.
- **`multiTurn_rom_zk` & `multiTurn_rom_indistinguishable`**: Proves the headline multi-turn ROM statistical distance bound `(∑ t : Fin T, ε t) + (q + L.totalLeaves) * (L.totalLeaves / 2^256)` and model/KV-cache indistinguishability bound `2 * ((∑ t, ε t) + (q + L.totalLeaves) * (L.totalLeaves / 2^256))`, plus `realKVSessionOfHonest` wiring `KL.Eval.Network` and `honestKVBlocks` directly into `RealKVSession`.

---

## 4. Blunt, Non-Delusional Disclosure of All Hypotheses & Remaining Gaps

### Hypotheses Explicitly Assumed (Zero Hidden Assumptions)

**In `KVSound/MultiTurnComplete.lean`:**
1. **Per-stack & per-turn IOP strategy completeness (`CommittedHonestComplete`, `BatchHonestComplete`)**: Just like FlashProve 2's `Face/CompileCompleteWhereFound.lean`, we assume the underlying uncompiled IOP strategies (`modelCommitter`, `kvCommitter t`, `turnProver t`) satisfy `Attempts.AcceptedWhereFound` against `part.rounds` and `turnProto.rounds`, have valid byte lengths (`sealSalt = 32`, `free = 32`, `salt = 40`, `replySalt = 40`, `replyMask = 20`, `masks = maskLength`), open the seal first (`sealName ≠ anchor.1`), and respect copy/slot bounds (`1 ≤ copy ≤ copies < 2^32`, `slot < slots < 2^32`). We do **not** construct the concrete STARK/LIGERO polynomial-commitment IOP prover strategies for `KL.Eval.Transformer` in Lean.
2. **Turn length alignment (`lenOk`)**: Each turn's `(prompt_t ++ output_t).length = S.turnLen t`.

**In `KVSound/MultiTurnZK.lean`:**
1. **Per-turn honest-verifier opened-view hiding (`hTurnHVZK`)**: For each turn `t : Fin T`, we explicitly assume that the distribution of turn `t`'s `(openedPositions, TRUE secret payloads from (N, K_0 .. K_t), proofMsg)` is within `statisticalDistance ≤ ε t` of `Sim.simTurn t (R.leak t)` (which sees only public `leak t` and fresh tape). In the real protocol, this holds because each working copy is masked with fresh random masking polynomials whose evaluations at up to the copy's query budget are simulatable; we do **not** prove the algebraic polynomial-masking / LIGERO HVZK theorem for the concrete KL circuit here.
2. **Explicitly declared public leakage (`R.leak` + `SessionStackLayout L`)**: The simulator is explicitly given the turn count `T`, public stack dimensions (`modelCopies`, `modelLeaves`, `kvCopies`, `kvLeaves`, tree tags), per-turn public metadata `leak t` (e.g., `(prompts t, outputs t, turnLen t)`), and cross-turn stack linkability (the verifier sees which commitment stack `C_W` or `C_kv[j]` is referenced in each turn). Nothing about model weights `N` or internal KV-cache values `K_0 .. K_{T-1}` beyond `leak t` is hidden unless `hTurnHVZK` hides it.
3. **Read budget (`R4`)**: `T ≤ modelCopies` and `∀ j, T - j ≤ kvCopies j`, with turn `t` opening distinct positions (`realTurnNodup`) only in copy `t` of `C_W` and copy `t - j` of `C_kv[j]`. Exceeding `R4` breaks `OpensOnce` (re-opening a leaf/copy would break copy isolation).
4. **Protocol abstraction level in `MultiTurnZK.lean`**:
   - `MultiTurnZK.lean` proves ROM zero-knowledge for the **salted-commitment + adaptive multi-turn opening + IOP proof-message** layer using FlashProve 2's exact `LeafRule.salted` (tag 1) hash inputs, `uniformRandomOracle`, `deferS`, and `idealF_le_lrealK`.
   - **What it does NOT yet include (the exact remaining gap to FlashProve 2's `Hide/Twin2/Top.lean` bar):**
     1. Full byte-level Fiat-Shamir transcript programming inside `MultiStackProtocol.proveFromRels` / `Strategy.run` (programming Fiat-Shamir challenge coins, Merkle internal-node hashes, anchor/seal openings, slot seals `tags 6/23/24/26`, and PoW retry/drop abort terms across all `1 + T` stacks — which is what `Hide/Twin2/`'s 70+ files do for 2 static stacks).
     2. Instantiating `CommittedHonestComplete`, `BatchHonestComplete`, and `hTurnHVZK` for the concrete Rust/KL transformer STARK IOP prover (which FlashProve 2 upstream itself leaves as premises in `Face/Final/FurtherCompilerHides.lean`).

### Realistic Effort for Remaining Gap
- **Current state (DONE & COMPILED):** Full multi-turn ROM **Soundness** (`C14`), full multi-turn compiled **Completeness** (`error 0` / `≤ 1 / 2^250`), and real multi-turn `1 + T`-stack ROM **Zero-Knowledge** with `R4` read-budget enforcement and explicit stateful simulator — **5,268 lines, 181 theorems, 0 `sorry`, standard 3 axioms**.
- **Remaining to match `Hide/Twin2/Top.lean` byte-for-byte for dynamic `1 + T` stacks:** ~2–4 weeks (~5–10k LOC) to generalize the 70+ files in `Hide/Twin2/` (Fiat-Shamir transcript programming + Merkle internal-node/seal/copy-tree address accounting + PoW drop/overload slack) from `(model, Option safeguard)` to dynamic `Fin (t + 2)` KV stacks.
- **Remaining to remove the per-turn IOP premises (Soundness `batchSound`, Completeness `HonestComplete`, ZK `hTurnHVZK`) for the concrete KL circuit:** ~months (not even done upstream in FlashProve 2 for the 2-stack transformer!).

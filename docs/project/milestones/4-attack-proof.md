# Milestone: Attack-Proof (AP)

**Status:** full-precision draft, 2026-12-19. Not dispatchable until the owner and the lead have reviewed this file and answered §13. Agents are dispatched to one sub-milestone ID (AP-0 … AP-11).

**Pinned code.** Every "current behavior" reference is to the spike tree `~/zk-inference/fp2-spike`, commit **`5adf39da`** ("S1: pause snapshot for spec refinement"), unless it says "upstream". Upstream is FlashProve 2 at **`c0b9013`**, read-only copy `~/zk-inference/flashprove-v2-upstream`. The spike did not change `tests/suite/` (`git diff --stat c0b90132 5adf39da -- plan/audit tests/suite` lists only `plan/audit/{commitments,messages,values}.py`), so every upstream `tests/suite/…` reference holds in the spike too. Line numbers were read by the spec author on 2026-12-19. AP runs on top of RK and CC, which move these lines: an agent that finds a line moved says so in its report and re-targets visibly, never silently.

**Global rules.** `../RULES.md` applies in full: real keys only (rule 1); every prover call and heavy build as `flock /tmp/kvprove-prove.lock nice -n 10 …` (rule 3); the client receives only public files (rule 2); the byte scan of rule 6. Every evidence file states: `toy spec (examples/toy.par, toy = true); real PRF keys (no --test-keys); toy security (~12 bits, planner audit UNCERTIFIED); not the fastest spec`.

---

## 1. Goal

Show, through the Clean Client and under real keys, that **every way of proving a turn against the wrong history is rejected by verification**, that byte changes to every proof and tie are rejected, and that **no KV value or mask leaks** by FlashProve 2's layers 2 (audit and scans) and 3 (blind test). Layer 1 (Lean zero knowledge) is SI-4's; AP states its dependency and does not claim it.

## 2. Claim this milestone earns

**Forgeries fail and nothing leaks**, at toy scale on the CPU route, under real keys: (i) each tamper in the registry (§6.1) produces a real proof or uses a real one, is handed over as a complete file set, and the client rejects it at the expected stage with the expected reason, while the honest control and the tamper's own control are accepted in the same run; (ii) audit, scans and byte scan find no KV value or mask in any client-visible file, and each finds its planted positive control; (iii) a blind scorer cannot tell two histories, or two weight sets, apart (AUC with confidence interval against pre-filed marks), while it does tell apart planted leaks.

What AP does **not** claim: Lean zero knowledge (SI-4); anything about merges (no merge code exists; §11 OI-3); anything about 128-bit security (the toy has ~12 bits); anything at full size or on the GPU (BI); timing.

## 3. Guards

| NONREGRESSION row | Requirement | AP items that evidence it |
|---|---|---|
| **1** | No KV value or mask evaluation ever appears in a proof in the clear | AP-6 (byte map, planner audit), AP-7 (audit by PRF key, kv lines), AP-8 (replay checks, scans, byte scan), AP-9/AP-10 (blind test). Layer 1 is SI-4. |
| **2** | Tampering with KV, the export, the merge, the chain or the order is rejected | AP-1 (KV, export), AP-2 (chain: other session), AP-3 (shared batch), AP-4 (order, truncation), AP-5 (bytes). **Merge: not testable in AP** (OI-3). |
| **3** | The export rule constrains every row of C_t in the real verifier path | AP-1 F1–F7: every row class (text k, text v, vacant slot, question rows, row 0, all rows) and **export rule removed** with the client's own program; F7's control shows a provider-made verifier key would have accepted. |
| 15 (touched) | Fresh, unique randomness per KV table and copy | AP-8 replay check across turns and sessions (no masked value or salt twice). |
| 16 (touched) | The client derives its own verifier data | AP-1 F7, AP-2 O2, AP-4 T1/T2/T4/T7: each would pass with the provider's program and fails with the client's. |
| 17 (touched) | One session learns nothing about another | AP-2, AP-3; AP-10's history population. |

## 4. Depends on

- **RK** (`1-real-keys.md`): RK-3 (generations, `turn.json`, `keys_audit.py`, `commands.log`), RK-4 (`scan_ids.py`), RK-5 (`--stop-after` witness), RK-7 (`init`, a 3-turn real-key session), RK-8 (two live sessions), RK-9 (`ledger.py`, the budget refusal).
- **CC** (`2-clean-client.md`): CC has no sub-milestone IDs yet. AP needs from CC one deliverable, called **CC-CLIENT** here until CC names it: the client binary or script that checks a turn from its own state and inbox only, with the verdict contract of §6.3. The lead replaces "CC-CLIENT" with the CC ID.
- **EX** (`5-extendable.md`, no IDs yet): AP-3 only needs EX's batch smoke test, called **EX-BATCH** here.
- **SI-4**: leak layer 1. AP does not wait for it.

## Owner decisions (Q&A round 6, 2026-12-19)

**Principle:** match FlashProve 2's guarantees exactly. Nothing beyond them; only what is new because proofs are incremental.

**Attacks.** FlashProve 2 proves each request on its own. Our turn proofs rely on a history carried by KV commitments from earlier proofs. The one new attack class is therefore **proving a turn against the wrong history**:
- **Forged history:** KV that doesn't match what earlier turns computed (flipped entries, a non-zero padding row, row 0 exported, the export rule removed or a wrong C_t).
- **Another session's history:** commitments from a different session, including relabelled commitments in a shared batch.
- **Truncated or reordered history:** a turn proved using only an earlier prefix of this session's commitments, or commitments out of order. The reply would be correct for a shorter or different conversation.

Everything else (cheating provider in general, curious or colluding clients, weight privacy) is FlashProve 2's guarantee. We inherit it and must not weaken it.

**Leak testing: the same layers as FlashProve 2** (its `guide/weight-hiding.md`):
1. **Proof:** zero knowledge in Lean. For us this is SI-4, the remaining assumption, stated or proved.
2. **Audit and scans:** FlashProve 2's audit of every value in a proof's bytes (masked or accounted for), extended to KV commitments and openings. Scans of runs for out-of-place values, plus our byte scan of every client-visible file for exported k,v values and mask evaluations, with a positive control.
3. **Blind test:** in FlashProve 2's style, can a classifier distinguish proofs from two sessions with different histories (and two different weight sets, as FlashProve 2 does)? Report AUC with confidence intervals; about 0.5 is the target.

## 5. How AP reads the owner decisions (lead's reading; the owner may override)

- "Match FlashProve 2's guarantees exactly": the tamper suite tests only the new class (wrong history). General proof tampering is covered the way FlashProve 2 covers it: by byte changes per kind of bytes (AP-5, after upstream `tests/suite/klv.py`), not by new attacks.
- "FlashProve 2's audit of every value in a proof's bytes": upstream's **audit by PRF key is not in the tree**. `guide/weight-hiding.md:47` says it "runs on a test copy of the prover, which isn't included"; `tests/suite/README.md:32` lists "Audits by PRF key and blind tests" under "Not included". What is included, and what AP reuses: the planner's audit (`plan/audit/`, `python3 -m plan.audit PROGRAM...`, `plan/audit/__main__.py:3-10`), the byte walker (`tests/suite/walk.py:1-4`: "names the kind of each byte"), the replay test (`tests/suite/replay.py:1-10`) and the change test (`tests/suite/klv.py:1-9`). AP builds the kv part of the audit by PRF key itself (AP-7), with the method of `guide/weight-hiding.md:47-48`.
- "Blind test in FlashProve 2's style": the scorer is not in the tree either. The method is documented and AP follows it: "code and bars fixed ahead", "time, texts, scores and bits set aside", planted leaks counted as "kinds of strong planted leak … seen", several copies per population and scoring across copies, AUC with an upper bound (`HISTORY.md:107`; `guide/weight-hiding.md:50`). FlashProve 2's reported numbers: AUC 0.45 (at most 0.58) on 96 batches a model at 1K; 0.50 (at most 0.53) on 1,200 a model at 8K, 57 of 59 planted kinds seen (`guide/weight-hiding.md:50`); IV: 0.46, 0.49, 0.49, at most 0.54–0.56, all but one of 59–69 planted kinds seen (`HISTORY.md:107`).

---

## 6. Interfaces and data formats

Everything here is the **target** after AP. Code lives in a new directory `spike/ap/` of the spike tree; AP changes `spike/session.py` only where a sub-milestone says so (EQ owns `prompt`, `text`, `request`, `description`, `session_record`, `write_kv` and `Provider.turn`'s row counts: `3-exact-equality.md`, "File ownership"). AP's hooks into `Provider.turn` are keyword arguments that default to the honest path.

### 6.1 The tamper registry

`spike/ap/tampers.py` holds one `Tamper` record per kind; `python3 spike/ap/run.py list` prints them as JSON lines (and `--family F` filters). Fields:

```json
{"kind": "flip-k", "family": "forged|other-session|shared-batch|order|bytes",
 "turn": 1, "build": "content|record|past|handover|client-state",
 "what": "<one line: what the cheating provider does>",
 "prover_check": false,
 "expected": {"stage": "batch", "exit": 1,
              "reason": "^NO: line (?P<line>\\d+) \\(check\\): the check fails at entry \\d+ on card 0$",
              "line": "L_chk"},
 "control": {"what": "<one line>", "expected": "ACCEPT"},
 "rows": [2, 3]}
```

- `build` (how the tampered turn is made; §6.2).
- `prover_check`: whether the tamper's batch is proved with `--check`. `false` only for `content` tampers, whose rows break the export rule by construction; the CPU prover skips "v" lines without `--check` (`cpu/main.cpp:290`: `who == "pv" || who == "p" || (who == "v" && options.count("--check"))`), so it still writes a proof. Every other build proves **with** `--check` and must exit 0: the proof is a valid proof of the statement the provider chose.
- `expected.line`: one of the per-turn line numbers frozen by AP-0 in `spike/ap/lines.json` (§6.4): `L_w0` (the client program's first `work` line), `L_chk` (the batch's rule check, the line at which honest content tampers fail), `L_wh:<stack>` (the first `work` line after the line that absorbs `<stack>`'s statement).
- `rows`: the NONREGRESSION rows the tamper evidences.

### 6.2 How each tampered turn is produced

All tampers run **in the honest session's `OUT`**, each in its **own process** (`python3 spike/ap/run.py tamper OUT KIND`), with plan directory `OUT/provider/<sid>/t<T>.<kind>/` and inbox `OUT/<client>/inbox/tamper.<kind>/`. Rules (review H1, H2, `docs/design/review-real-keys.md:44-45`, and its fix list item 1, `:73`):
- **Keys.** Every stack the cheating provider commits is set up and tied under **scratch keys** made for this tamper (`Provider.scratch_keys`, `spike/session.py:234-237`: `keys/<sid>/scratch/<8 hex>/`), and the batch map names those same scratch files for that stack (one key per stack for the whole turn). Honest past stacks that the tamper's batch reads are mapped to their **real** key files (a cheater must open the committed stacks under their own keys or the prover stops at `these are not the committed rows`, `cpu/commit.cpp:482`). Never copy a key file; never write a key file outside `scratch/`.
- **State.** A tamper never saves provider state (`Provider.turn` returns before `self.save`, `session.py:404-406`) and calls the client with `accept=False` (`Client.turn`, `session.py:534`). It allocates no generation (RK-3): it uses the name `name(nonce, T, g)` of the honest turn T's accepted generation, or `g = 0` if turn T has none.
- **Budget.** Tamper batches book `t` on the real ledgers of the past stacks they open and on `weights.key`. RK-9's driver refusal applies unchanged.
- **Builds:**
  - `content`: the provider's witness is honest; `write_kv(plan, name, change)` (`session.py:609-630`; `change` is applied after the R2/R3 mask, `:620-621`) changes the exported rows; the stack is committed under scratch keys; the tie is proved **without** `--check` and the batch **without** `--check` (as `session.py:400-402` does today).
  - `record`: the provider plans its own batch from a **modified session record** (§6.2.1), runs the witness and the batch on that program, commits the exported stack under scratch keys, proves **with** `--check`. The client plans from the honest record (RK §6.2) and so checks a different program.
  - `past`: the honest record, but one past stack's rows are replaced and re-committed under the **same name and frame** with scratch keys before the witness pass, so the turn's computation is honest over the substituted stack; proved **with** `--check`.
  - `handover`: no new proof. Real files (another turn's or another session's) are copied into the tamper inbox **under the file names the client expects** (`<name>.proof`, `public/<name>.names`) and with a `turn.json` that names the client's expected stack. A rejection for a missing or misnamed file is a test failure (§6.3 stage `files`).
  - `client-state`: no new proof; the client checks the honest inbox with a changed view of its own accepted heads (a test of the verifier's binding, not a provider attack).
- **Hook in `spike/session.py`** (the only change there besides RK's): `Provider.turn(nonce, t, tamper=None, change=None, past=None, record=None)`, where `record(kv) -> kv` returns the modified planner record (§6.2.1). `record` is applied in `Provider.turn` between `session_record(...)` (`:390`) and `self.plan(...)` (`:392`).

#### 6.2.1 Modified session records (the `record` build)

The planner's record is `{"offset", "position", "real", "past": [[name, spans, frame], ...], "export", "rows", "description"}` (`functions/ints/session.py:8-11`). The planner requires `sum(32·spans over past) == offset` (`functions/ints/session.py:44-45`), so a truncated history must also shorten `offset`. `C = 64`, `TEXT = 60`, `C // 32 = 2` spans per turn (`spike/session.py:52-54`, `:149`).

| Kind | `past` | `offset` | `position` | `export`, `description` |
|---|---|---|---|---|
| honest turn 3 | `[C1, C2]` | 128 | 120 | name(3), frame(3) |
| T1 drop-last | `[C1]` | 64 | 60 | name(3), frame(3) |
| T2 drop-first | `[C2]` | 64 | 60 | name(3), frame(3) |
| T4 reorder | `[C2, C1]` | 128 | 120 | name(3), frame(3) |
| T7 stale-position | `[C1, C2]` | 128 | 60 | name(3), frame(3) |
| O2 other-stack (turn 2) | `[B.C1]` (B's name and frame) | 64 | 60 | A.name(2), A.frame(2) |
| F7 export-rule-removed (turn 1) | `[]` | 0 | 0 | honest; the cheater's planner keeps the rule with a zero mask (`exported - 0·writes`, i.e. rows = 0) |

`"fault": "ap:no-export-rule"` makes `rules.py`'s project step skip the export rule (`functions/ints/rules.py:906-908`, `F.rule(self.exported[...] - self.export_mask * writes[name])`), and is accepted only when the environment has `KVP_AP_FAULTS=1`; otherwise the planner raises `ValueError("faults are for AP tests")`. (EQ defines `"fault"` for its own names gated by `KVP_EQ_FAULTS=1`, `3-exact-equality.md` §I; AP's names start with `ap:` so the two never collide. The gate is in `functions/ints/session.py` `checked`, which EQ owns: coordinate through the lead.) Under F7 the cheater commits **zeros** as `C_1`'s rows (any rows would do: nothing binds them).

### 6.3 The client verdict contract (a requirement on CC-CLIENT)

AP judges only what the client says. CC-CLIENT must provide (AP-0 writes `spike/ap/verdict.py`, an adapter, if CC's own output differs):

- **Call:** `<client> check --state DIR --inbox DIR --turn T [--no-accept]` (the spike's equivalent today: `Client.turn(t, inbox, accept=False)`, `session.py:507-542`).
- **Last stdout line, exactly one of:**
  - `ACCEPT turn T stack <name>: <the verifier's YES line>`, exit 0;
  - `REJECT turn T stage <stage>: <reason>`, exit 1;
  - `ERROR turn T: <text>`, exit ≥ 2 (no verdict: a crash, a panic, `NO VERDICT`).
- **Stages, in the order the client checks:** `files` (an expected inbox file is missing, or an unexpected one is present; the list is RK §6.8), `turn.json` (RK-3's `turn.json names another stack`), `frame` (the client's own tie program lacks the frame, `session.py:516-517`; or its batch program reads an earlier stack under another frame, `:519-521`), `index`, `weights`, `safeguard` (the one-time proofs, `session.py:487-496`), `tie` (the exported stack's tie under the client's tie program, `:524-526`), `batch` (the batch proof with the client's accepted heads, `:527-532`).
- **Index seals** (lead, 2026-12-19, after AP finding F-1): the client commits each index of its own programs itself and passes only its own seals to the verifier; a handed seal is never passed (the verifier treats the seal as the caller's own file and `assert!`s on it, `verifier/src/stacks.rs` `seal`). Whether the handed seals equal the client's own is recorded.
- **Reason** for `index`/`weights`/`safeguard`/`tie`/`batch`: the verifier's refusal line verbatim. The Rust verifier prints `NO: <place>: <why>` with exit 1 for a refusal, and `NO VERDICT: …` with exit 3 when the caller's own program is at fault (`verifier/src/main.rs:107-112`); `<place>` reads `line N (op[, tag])` (examples: S1-results §2.3, `docs/spike/S1-results.md:98-103`). A `NO VERDICT` is stage-less: the client must report it as `ERROR`, never as `REJECT`.
- **`verdict.json`** written beside the inbox: `{"turn": T, "stack": "<name>", "verdict": "ACCEPT|REJECT|ERROR", "stage": "…", "reason": "…", "verifier_exit": n, "verifier_line": "…", "seconds": s}`.
- **Counted as a valid rejection** only: `verdict == "REJECT"`, exit 1, `stage` equal to the tamper's `expected.stage`, `reason` matching `expected.reason`, and the matched `line` equal to the frozen line (§6.4). A `REJECT` at another stage or with another reason is **not** a pass: stop and report (it means the tamper is caught by something other than what the spec claims, or not at all). `files` is a valid stage for no tamper.

### 6.4 Frozen line numbers: `spike/ap/lines.json`

Made once by AP-0 from the **client's** programs of the honest session (`OUT/<client>/programs/t<T>/plan/proof.jsonl` or `.thin`, `session.py:503`, and `programs/t<T>/plan/0/<name>.jsonl`):
```json
{"t1": {"batch": {"L_w0": n, "L_chk": n, "L_wh": {"<stack>": n}}, "tie": {"L_w0": n}}, "t2": {...}, "t3": {...},
 "how": "<the exact rule used to find each number>", "commit": "<spike commit>"}
```
How each number is found is **UNKNOWN** until AP-0 step 1 (the program's op names for a proof-of-work toss and for the rule check are not read yet): AP-0 finds them by grepping the program and confirms each by one honest refusal, as stated in AP-0 (c).

### 6.5 Tamper result record and suite summary

Each tamper process writes `OUT/ap/results/<kind>.json` and appends one line to `OUT/ap/results.jsonl`:
```json
{"kind": "...", "commit": "<spike commit>", "started": "<utc>", "ended": "<utc>",
 "prover": {"exit": 0, "check": true, "proof": "<path>", "bytes": n, "sha256": "...", "honest_sha256": "...", "written_after_start": true},
 "handed": {"files": ["batch.proof", "..."], "same_set_as_honest": true},
 "honest_control": {"verdict": "ACCEPT", "line": "..."},
 "tamper": {"verdict": "REJECT", "stage": "batch", "reason": "...", "line": n, "expected_line": n, "matches": true},
 "control": {"what": "...", "verdict": "ACCEPT", "line": "..."},
 "scratch_keys": ["keys/<sid>/scratch/<8hex>/<name>.copy.key", "..."],
 "commands": ["<every prover and verifier command line, as run>"]}
```
"Produced an actual proof" means, for builds `content`, `record`, `past`: `prover.exit == 0`, the proof file exists, `bytes` within ±10% of the honest turn's proof, `sha256 != honest_sha256`, and `written_after_start`. For `handover` and `client-state`, `prover` is `null` and the record names the real proof files used and their sha256.

`python3 spike/ap/run.py summary OUT` prints one row per kind and, last, exactly:
`TAMPER SUITE: <k> kinds, <k> rejected as expected, 0 accepted, 0 trivial, 0 errors, <c>/<c> controls as expected, <k>/<k> honest controls accepted` and exits 0 only if every number is as shown; otherwise it prints the failing kinds and exits 1.

### 6.6 The byte map (AP-6)

`python3 spike/ap/bytemap.py OUT CLIENT T` writes `OUT/ap/bytemap/t<T>.<file>.tsv`, one row per walked step: `start  end  kind  line  op`. `kind` is `tests/suite/walk.py`'s name for the bytes (the second field of `Walk.steps`, `walk.py:28`, `:54-55`); `line op` comes from the prover's `--trace` file, whose "LINE OP @ N" lines give the proof's length after each instruction (`cpu/TRACE.md:28`). Summary per file: `BYTE MAP <file>: <bytes> bytes, <steps> steps, <k> kinds, 100.00% assigned` (anything below 100% is a failure).

### 6.7 Leak scan: input, coverage, report (AP-8)

`python3 spike/ap/leak.py OUT [--client NAME ...] [--plant] [--include PATH ...] [--list]` replaces `spike/leak.py` (which is stale: §AP-8 (a)).
- **Scanned set:** every regular file under `OUT/<client>/inbox/` (all runs: honest `t<T>` and every `tamper.<kind>`), `OUT/<client>/accepted/`, `OUT/<client>/programs/`, for every client in `OUT` (default: all directories of `OUT` that have a `session.json`). Not scanned: `session.json` (the client's private state). `--list` prints the set with sizes.
- **Needles** (all computed from provider-private files, which the scanner may read):
  - **N1, clear values:** every non-zero k and v entry of every stack the scanned turns export or read, from `OUT/provider/<sid>/t<T>/plan/0/weights/<name>/layer<i>/<k|v>` (2-digit balanced encoding, `write_kv`, `session.py:622-630`), in three encodings: 16-byte little-endian field element `v mod p` with `p = 2^128 − 9·2^32 + 1` (`cpu/calls.py:41`), int16 little-endian, and the file's own two-digit byte pair. Single values only for `|v| ≥ 256` (as `spike/leak.py:37`); every value in runs of 4 consecutive entries of a row (as `spike/leak.py:39-43`).
  - **N2, mask values:** every tail entry and every pad sample of every kv stack's copy and first table, as 16-byte field elements, recomputed from the stack's key files with a Python twin of the CPU prover's keyed stream (`cpu/hash.h:45-48`; key-file layout RK §6.3). The twin is checked first against the prover the way upstream `tests/keyed.py:1-3` checks its block function; if it disagrees, the scan stops (`MASK TWIN DISAGREES`, exit 2). Salts of opened leaves are **not** needles: Merkle openings send them by design (`tests/suite/replay.py:37`, kind `salt`).
  - **N3, position 0:** `first_k`/`first_v` of every layer (the weights' values at the session's position 0, `functions/ints/rules.py:842`), which R3 forbids exporting.
- **Report:** one line per file: `<relpath> <bytes> N1 <hits>/<decoy> N2 <hits> N3 <hits>`; decoy = the same N1 values negated and shuffled (as `spike/leak.py:71-72`), so chance hits of short values can be set against it. Last line on success: `NO CLEAR KV IN <n> FILES (<bytes> B; <a> values, <r> runs, <m> mask values, <z> position-0 values)`, exit 0. A leak is any N1 run hit, any N2 or N3 hit, or N1 single hits above `3·decoy + 20` (`spike/leak.py:80`): `LEAK FOUND`, exit 1.
- **`--plant`:** copies the scanned set to `OUT/scan-plant-<pid>/`, plants one needle of each class (N1 single, N1 run, N2, N3, each in each encoding) at random offsets of random files, scans the copy, deletes it, and prints `POSITIVE CONTROL OK <found>/<planted>` (exit 0) only if every planted needle is found; else `POSITIVE CONTROL FAILED`, exit 2.

### 6.8 Blind test: dataset, features, scorer, metric (AP-9, AP-10)

- **Populations.** A **batch** of the test is one 2-turn session; what is scored is its turn-2 files. Three populations, each a set of sessions on its own fresh nonces and keys:
  - **HA-W1:** turn-1 prompt `prompt_A`, weights W1;
  - **HB-W1:** turn-1 prompt `prompt_B`, weights W1;
  - **HA-W2:** turn-1 prompt `prompt_A`, weights W2.
  Turn 2's prompt is the same in all (`prompt(2)`, `session.py:112-115`). The **history test** is HA-W1 vs HB-W1; the **weights test** is HA-W1 vs HA-W2 (as FlashProve 2 compares two models).
- **History texts.** `prompt_A = prompt(1)` (seed 1001, `session.py:114`); `prompt_B` = the same construction with seed 2001. AP does not edit `prompt` (EQ owns it): `spike/ap/blind.py` overrides `session.prompt` for turn 1 inside its own process and records both token lists in the manifest.
- **Weights.** W1 = the toy weights (`row.toy_weights`, `tests/row.py:397-440`). W2 = same **public** settings, other secret values: `ints.random = default_rng(0)`; `settings = ints.made_up_settings(...)` (`tests/row.py:434`; `tests/ints.py:53`, `:71-85` draws the scales from `ints.random`); then `ints.random = default_rng(<seed>)` before `ints.write_weights` and the safeguard's draw (`tests/row.py:435-437`). Precondition: `settings.json` of W1 and W2 are byte-identical and the client's planned programs for both are byte-identical (else the weights test would compare public settings, which fastest reveals by design, `guide/weight-hiding.md:9`). The session uses W2 via `SPIKE_WEIGHTS` (EQ-1's override of `Provider.weights`, `3-exact-equality.md` EQ-1 negative control 2), or AP adds that one-line override if EQ-1 has not landed (coordinate through the lead).
- **Copies.** A provider directory (`OUT`) is one model commitment ("copy"). Default (owner question Q1): 96 sessions per population, on 4 copies per weight set, 24 sessions of each population per copy; W1's copies host HA-W1 and HB-W1 interleaved (A, B, A, B, …); W2's 4 copies host HA-W2. A toy weights copy allows roughly 177 batches (RK-9: `⌊4,080/23⌋`, weights `t` UNKNOWN), so a W1 copy's 48 two-turn sessions (96 batches) fit.
- **Scorer input.** Per session: turn 2's `batch.proof`, `C_2`'s tie (`<name>.proof`) and `C_1`'s tie (the commitment to the history). **Set aside, as FlashProve 2 does** ("time, texts, scores and bits set aside", `guide/weight-hiding.md:50`): times, file dates, prompts and replies, `receipts` and `openings` (they carry scores and revealed bits), `layout`, the model's one-time proofs and `public/*.names` (equal per copy; the copy split below handles them). Turn 1's batch proof is not scored (other clients' texts are FlashProve 2's guarantee, `guide/weight-hiding.md:26`); AP-10 reports one look at it with no bar.
- **Features** (`spike/ap/features.py`): for each walk kind (§6.6) of each scored file, (i) the 256-bin byte histogram over that kind's bytes, (ii) the frequency of each of the 8 bit positions over that kind's bytes, (iii) for kinds made of 16-byte elements, the frequency of each of the top 16 bits of the element. Plus, separately and not given to the scorer, file sizes.
- **Scorer** (fixed before any dataset proof exists, §AP-9): L2-regularized logistic regression on standardized features (C = 1.0), and gradient-boosted trees (`max_depth = 3`, 200 rounds, learning rate 0.05). The reported AUC is the **first** scorer's; the second is reported as a look. Implemented in numpy/scipy (the host's `~/spike-env/shell.nix` has numpy, scipy and torch; scikit-learn is **UNKNOWN**: if absent, implement both in numpy/torch, or add it to a new `spike/ap/shell.nix` and record its version).
- **Split.** By copy, as FlashProve 2 "trained on half of the machines" (`guide/weight-hiding.md:49`): train on copies {1, 2}, score {3, 4}; then the reverse; pool the scores of both folds. For the weights test, W1's copy i is paired with W2's copy i.
- **Metric.** AUC of the pooled scores, 95% confidence interval by DeLong; a permutation p-value with labels shuffled **by copy-paired blocks** (1,000 shuffles). Report format, `OUT/ap/blind/<test>.json`:
  ```json
  {"test": "history|weights", "n": {"pop0": 96, "pop1": 96}, "copies": 4, "scorer": "logreg-v1",
   "auc": 0.0, "ci95": [0.0, 0.0], "p_perm": 0.0, "folds": [{"train": [1,2], "test": [3,4], "auc": 0.0}],
   "sizes": {"batch.proof": {"mean0": 0, "mean1": 0, "p_mwu": 0.0}},
   "planted": [{"kind": "P1", "auc": 0.0, "ci95": [0, 0], "seen": true}],
   "looks_after": ["<every look not filed in marks.txt, labelled after the look>"],
   "marks_sha256": "<sha256 of marks.txt>"}
  ```
- **Planted leaks** (`spike/ap/plants.py`; FlashProve 2 planted "strong" leaks in mock files, `HISTORY.md:107`, `:110`): copies of population-1 files (and, for symmetric kinds, both populations') with: **P1** one exported kv value of the session written as a field element at a fixed offset inside a masked kind; **P2** the same at a random offset of that kind; **P3** the lowest bit of the first opened kv answer set to a bit of `C_1`'s row 1; **P4** 32 bytes replaced by `blake2b(C_1 rows)`; **P5** the file lengthened by a history-dependent 1–16 bytes; **P6** a history bit XORed into bit 0 of every 64th byte of one kind; **P7** one tail value (N2) in the clear; **P8** for the weights test, one weight entry of layer 0 in the clear. A kind is **seen** if its AUC's 95% CI lower bound exceeds 0.75.
- **Marks filed ahead** (`docs/spike/evidence/AP-9/marks.txt`): the scorer's code hash, features, split, n, copies, and the pass marks of AP-10 (c), committed **before** the first dataset proof; its sha256 is in every report. Any look not in it is labelled "after the look" (FlashProve 2's practice, `guide/weight-hiding.md:44`).

---

## 7. Sub-milestones

Branch **`ap/attack-proof`** in `~/zk-inference/fp2-spike`, created from the commit that closes CC (UNKNOWN until CC closes; the lead names it). Never pushed (CONTEXT §5). Each sub-milestone ends in commits with the trailers of CONTEXT §5; its evidence names the commit it ran on.

**Deploying and running on the x86 proving host:** exactly RK §7's preamble (`git archive` of a clean commit to `~/kvprove-ap/$C`, never `cp -a`; `ENV` = `nix-shell ~/spike-env/shell.nix --run`; the host is named only by `$PROVING_HOST` from `~/zk-inference/MACHINES.local.md`). Every prover call goes through `spike/prove.sh` (`flock /tmp/kvprove-prove.lock … nice -n 10 cpu/prove`, `spike/prove.sh:5`). Verification-only steps (AP-5, AP-8) take no lock but run `nice -n 10`.

**Evidence:** `~/zk-inference/fp2-spike/docs/spike/evidence/AP-<n>/`, each with `provenance.txt` as RK §7 (commit, `uname -m`, `nproc`, `free -g | head -2`, `uptime` before and after, sha256 of `cpu/prove`, the verifier, the CC client, `spike/prove.sh`, `spike/session.py`, `spike/ap/*.py`, and the toy-spec line of this file's header). Nothing under `evidence/` may hold a nonce, key, host name or provider path that would be copied into the public KV-Prove repo (RK OI-5).

---

### AP-0 Harness, verdict contract, honest baseline

**(a) Current behavior.**
- `tamper(out, kind)` (`spike/session.py:651-712`) runs one kind per call (`__main__`, `:792-793`, reads only `rest[0]`). Kinds: `flip-k`, `row0`, `export-removed`, `pad` (`:659-667`), `wrong-c1` (`:668-680`), `other-session` (`:681-693`), `out-of-order` (`:694-697`), `byte-batch-T`/`byte-tie-T` (`:698-707`). Its verdict is `client.turn`'s `(ok, said)` with `said` = the first verifier line containing `NO` (`:541`); `note(...)` records `rejected` and `said[:400]` (`:711`).
- **Trivial-rejection hazard:** `hand_over` copies only files that exist (`:442-444`). If the tamper's prover stops, no `batch.proof` is written, nothing says so, and the client rejects a missing file (review H2, `review-real-keys.md:45`). `Provider.turn` only logs `the prover stopped: …` (`:405`).
- `spike/bench.sh:9` passes 13 kinds to one `tamper` call and uses the stale names `swapped` and `other-chain`; AP does not use it (RK OI-5).
- No record of which proof each verdict is about, no honest control per process, no frozen expected lines.

**(b) Required change.**
- New `spike/ap/run.py` with subcommands `list`, `lines OUT`, `tamper OUT KIND`, `summary OUT`, and `spike/ap/tampers.py` (§6.1), `spike/ap/verdict.py` (§6.3 adapter around CC-CLIENT). `tamper` does, in order: (1) the honest control: check `inbox/t<T>` of the tamper's turn with `--no-accept`, require `ACCEPT`; (2) build the tamper (§6.2); (3) assert the "actual proof" predicate of §6.5, else write the record with `"trivial": true` and exit 3 **before** any client call; (4) assert the inbox file set equals the honest one (RK §6.8), else `"trivial": true`, exit 3; (5) the client verdict; (6) the tamper's control (§AP-1…AP-4); (7) the record (§6.5). Exit 0 iff the tamper's verdict and control are as expected.
- Retire `tamper()` in `spike/session.py` (`:642-712`) and the `tamper` branch of `__main__` (`:792-793`); `spike/bench.sh` is deleted from the branch (its host user and name are a leak risk, RK OI-5).
- Baseline: `python3 spike/session.py init OUT clientB` (RK-7's `init` takes a client name, RK-8) so `OUT` holds two clients.

**(c) Tests** (on the host, in `~/kvprove-ap/$C`):
```sh
export SPIKE_KV_RUNNING=second      # RK lead decision Q3
ENV 'python3 spike/session.py init out/ap && python3 spike/session.py init out/ap clientB'
for t in 1 2 3; do ENV "python3 spike/session.py turn out/ap $t" 2>&1 | tee -a ap0.log; done
for t in 1 2;   do ENV "python3 spike/session.py turn out/ap $t clientB" 2>&1 | tee -a ap0.log; done
ENV 'python3 spike/keys_audit.py out/ap'                 # KEYS AUDIT OK …, exit 0 (RK-3)
grep -c -- '--test-keys' out/ap/commands.log            # 0
ENV 'python3 spike/ap/run.py lines out/ap'              # writes spike/ap/lines.json; prints it
```
Expected: five `… ACCEPTS …` lines (client: t1–t3; clientB: t1–t2), each `exit=0`.
1. **Frozen lines.** `lines` finds, per turn, `L_w0`, `L_chk` and `L_wh:<stack>` in the client's programs (§6.4) and prints the program line's JSON for each. Each is confirmed by a refusal whose place it must equal: `L_w0` by the verifier run on the honest turn-2 `batch.proof` with the client's **turn-3** program (expect `NO: line L_w0 (work…): the proof of work fails`); `L_chk` by AP-1's F1 (its line becomes the frozen `L_chk`; `lines.json` holds it as `UNKNOWN` until then); `L_wh:<stack>` by AP-4's T6 for C1. A number that no refusal confirms stays `UNKNOWN`, and every tamper that uses it reports the line it got.
2. **Verdict contract.** On the honest `inbox/t2`: `ACCEPT turn 2 stack kv<18 digits>: YES TOY …`, exit 0. **Negative controls** of the contract itself: (i) a scratch copy of `inbox/t2` without `batch.proof` → `REJECT turn 2 stage files: …`, exit 1 (shows a missing file is labelled trivial, never `batch`); (ii) the same with `layout` changed to an empty file → a `REJECT` whose stage is not `files`; (iii) a client call with a non-existent `--state` → `ERROR …`, exit ≥ 2.
3. **The "actual proof" guard.** A dry tamper kind `ap-selftest-noproof` (registered only when `KVP_AP_SELFTEST=1`) whose build deletes `batch.cpu.proof` after proving: `run.py tamper` exits 3 with `"trivial": true` and **no client call** in its `commands`.

**(d) Evidence** `AP-0/`: `provenance.txt`; `ap0.log`; `lines.json` and `lines.txt` (with each confirming refusal: command, stdout, exit); `contract.txt` (test 2: each call, last line, exit); `selftest.txt`; `inbox-listing.txt` (`find out/ap/*/inbox -type f | sort | xargs ls -l`); `keys-audit.txt`; `commands.log` (copy).

**(e)** Depends on RK-3, RK-5, RK-7, RK-8, RK-9, CC-CLIENT. Unknowns: CC-CLIENT's output format (adapter); the op names that give `L_w0`, `L_chk` (step 1). Stop and report if: an honest turn is rejected; a negative control of the contract fails. Effort: 1.5 days; ~35 min of proving (5 turns).

---

### AP-1 Forged history: flipped entries, non-zero pad rows, row 0 exported, export rule removed, wrong C_t

**(a) Current behavior.** `flip-k`, `row0`, `pad`, `export-removed` exist (`session.py:659-667`), all at turn 1 as `content` builds; `wrong-c1` (`:668-680`) is a `past` build with a control (`:679-680`). Gaps: (i) under test keys only, the s2 run rejected flip-k, pad (`NO: line 3445 (check): the check fails at entry 0 on card 0`) and wrong-c1 (`NO: line 43 (work): the proof of work fails`, control YES) (`docs/spike/S1-results.md:98-103`); `row0` and `export-removed` never ran (review H1: the first failure ended the list, `review-real-keys.md:44`); (ii) **no tamper removes the export rule**: `export-removed` (`:663`) zeroes the rows under the honest program, which is a content tamper, not v1 failure #3 (NONREGRESSION row 3: "there is no 'export removed / wrong C_t' tamper"); (iii) no tamper of the question rows (R2 names "pad, vacant, safeguard-question and end rows", `docs/design/kv-layer-fp2.md` §9 R2); (iv) no tamper hands over a wrong C_t for an honest batch; (v) the content kinds index rows by `256·row + entry` (`:657`, `:664`), assuming K = 256 entries a row (as `spike/leak.py:35`) — unchecked.

**(b) Required change.** Register these kinds (`spike/ap/tampers.py`). Positions are `(card, slot, row, entry)` in `write_kv`'s array before flattening, `x.reshape(CARDS, 2, C, -1)` (`session.py:615`); the builder asserts `x.shape[-1] == 256` and stops otherwise. Toy: 4 layers (`tests/row.py:434-435` doubles 2 made-up layers); text rows 1–60, question rows 61–63, slot 1 vacant (`SESSION_ROWS = [[0, 0]]`, `:57`; mask `:616-619`).

| Kind | T | Build | What the cheating provider does | Expected stage and reason (§6.3) | Control (must be as stated) |
|---|---|---|---|---|---|
| F1 `flip-k` | 1 | content | C1 `layer0/k` at (0, 0, 5, 7) +1 | `batch`: `^NO: line L_chk \(check[^)]*\): the check fails at entry \d+ on card 0$` (the verifier prints `(check, )`; lead, 2026-12-19) | the tie of C1′ alone: verifier YES (the rejection is the batch's binding, not the tie); the provider's own `--check` re-run of the same batch fails (record its stderr line) |
| F2 `flip-v` | 1 | content | C1 `layer3/v` at (0, 0, 30, 100) +1 | same as F1 | same |
| F3 `pad-vacant` | 1 | content | C1 `layer1/v` at (0, 1, 0, 0) +1 (vacant slot; today's `pad`) | same as F1 | same |
| F4 `pad-question` | 1 | content | C1 `layer0/k` at (0, 0, 61, 5) +1 (first question row) | same as F1 | same |
| F5 `row0` | 1 | content | C1 `layer2/v` at (0, 0, 0, 3) +1 (R3) | same as F1 | same |
| F6 `export-zeroed` | 1 | content | every C1 entry 0 (today's `export-removed`, renamed) | same as F1 | same |
| F7 `export-rule-removed` | 1 | record | plans with the export rule's mask zeroed (rows = 0, no longer tied to the turn's k, v: the closest plannable form of "export rule removed", since the planner refuses a stack that no rule reads; lead, 2026-12-19; `spike/ap/cheat.py`), commits zeros as C1, proves **with** `--check` (its own program has no export rule) | `batch`: `^NO: line L_w0 \(work[^)]*\): the proof of work fails$` (the client's program differs from the prover's, and the program's digest is absorbed ahead of everything, `tests/suite/walk.py:37-39`) | the raw verifier with the **provider's** batch program and heads: `YES …` (the v1 #3 shape: a provider-made key accepts) |
| F8 `wrong-c1` | 2 | past | C1′ = C1 with `layer2/k` digit at byte `256·2·3+11` +1 mod 128 (as `:670-672`), set up and tied under scratch keys with C1's name and frame; turn 2's witness and batch run over C1′; proved **with** `--check` | `batch`: `^NO: line L_wh:C1 \(work[^)]*\): the proof of work fails$` | the client's own program and the same proof, with C1′'s tie and names as the head of C1: `YES …` (as `:679-680`) |
| F9 `wrong-ct-names` | 1 | handover | (after F8) the honest turn-1 files, but `public/<C1>.names` replaced by F8's C1′ names (another root, same name) | `batch`: `^NO: line \d+ \([^)]*\): the names of kv\d{18} do not fit its head$` (`verifier/src/stacks.rs:149`) | the honest names: `ACCEPT` |
| F10 `wrong-ct` | 1 | handover | the honest turn-1 batch proof (which exported C1), but the tie and names of F8's C1′ | `tie` passes (C1′'s tie is a valid tie under the same frame); `batch`: `^NO: line L_wh:C1 \(work[^)]*\): the proof of work fails$` | the honest tie and names: `ACCEPT` |

F1–F6 must all fail at the **same** line `L_chk` (S1's flip-k and pad both failed at one line, `S1-results.md:100-101`); if they fail at different check lines, record which and why, and stop if any fails at a non-check line. F7 is the test of NONREGRESSION row 3 and, with its control, of row 16.

**(c) Tests.**
```sh
for k in flip-k flip-v pad-vacant pad-question row0 export-zeroed export-rule-removed wrong-c1 wrong-ct-names wrong-ct; do
  KVP_AP_FAULTS=1 ENV "python3 spike/ap/run.py tamper out/ap $k" > ap1-$k.log 2>&1; echo "$k exit=$?"
done
ENV 'python3 spike/ap/run.py summary out/ap --family forged'
ENV 'python3 spike/keys_audit.py out/ap'
```
Expected: every `exit=0`; the summary's last line `TAMPER SUITE: 10 kinds, 10 rejected as expected, 0 accepted, 0 trivial, 0 errors, 10/10 controls as expected, 10/10 honest controls accepted`; `KEYS AUDIT OK` (scratch keys live only under `scratch/`, the real keys of C1 untouched except for their booked counts).
**Negative controls.**
1. **The rule is what rejects (F7 inverse).** F7's proof, checked by the raw verifier with the provider's program: YES (its control). And F7 without the fault (`KVP_AP_FAULTS` unset): the planner raises `faults are for AP tests`, exit ≠ 0, so the fault cannot leak into an honest run.
2. **The client is not vacuous on content.** For F1, re-run the client on the tamper inbox after replacing `batch.proof` and the tie by the honest turn-1 ones (a `handover` sanity case): `ACCEPT`. So F1's rejection follows the tampered proof, not something else in the inbox.
3. **Keys reach the stream (H2).** For F8, `lines`-style evidence that the batch map named C1′ → scratch files and C2 → scratch files, and that a run of F8 with C1′ mapped to C1's **real** key files stops in the prover with `these are not the committed rows` (`cpu/commit.cpp:482`), exit ≠ 0, recorded as the expected prover failure (not a tamper result).

**(d) Evidence** `AP-1/`: `provenance.txt`; `ap1-<kind>.log` and `results/<kind>.json` for each kind; `summary.txt`; `negative.txt`; `keys-audit.txt`; `maps.txt` (every `keys.*.map` the tampers wrote, with the paths' role: real or scratch).

**(e)** Depends on AP-0. Unknowns: K = 256 (asserted); whether F7's zero rows and missing rule change the batch's length (the "actual proof" predicate allows ±10%; if outside, record and continue only with the lead's OK); the exact stderr of the prover's `--check` failure (recorded). Stop and report if: any tamper is accepted (a soundness finding; with ~12 bits of toy security, a chance pass has probability about 2^-12, so re-run once and report both); a control does not come out as stated; F1–F6 fail at different lines without explanation. Effort: 1.5 days; ~1.5 h of proving (8 batches, 9 setups).

---

### AP-2 Another session's history (one session per batch)

**(a) Current behavior.** `other-session` (`session.py:681-693`) checks clientB's accepted C1 tie against this session's turn-1 tie program, and only if that passes, offers it as a head in this session's **honest** turn-2 batch. No proof is ever made over another session's KV. The s2 run of the older `other-chain` was pending when NONREGRESSION was written (row 2: "it only checks the foreign tie against this session's turn-1 program, not a full turn that reads it"). RK-8's negative control (i) checks client A on B's whole `inbox/t2` (`1-real-keys.md`, RK-8), stopping at `turn.json names another stack`.

**(b) Required change.** Register:

| Kind | T | Build | What the cheating provider does | Expected stage and reason | Control |
|---|---|---|---|---|---|
| O1 `other-t1-inbox` | 1 | handover | clientB's honest `inbox/t1`, renamed to A's expected names, `turn.json` naming A's stack | `tie`: `^NO: line L_once \(once[^)]*\): the first table's sample is not that of its root$` (the frame binding; lead, 2026-12-19) | clientB accepts the same files under B's names: `ACCEPT` |
| O2 `other-stack` | 2 | record | A's turn 2 planned with `past = [B.C1]` (B's name and frame, §6.2.1), B's C1 opened under **B's real keys**, A's C2 exported under scratch keys; proved with `--check` | `batch`: `^NO: line L_w0 \(work[^)]*\): the proof of work fails$` | the raw verifier with the provider's program and B's accepted C1 head: `YES` |
| O3 `other-rows-relabelled` | 2 | past | B's C1 **rows** set up and tied as A's C1 (A's name and frame) under scratch keys; A's turn 2 runs over them; proved with `--check` | `batch`: `^NO: line L_wh:C1 \(work[^)]*\): the proof of work fails$` | A's own program and proof with the relabelled head: `YES` |
| O4 `other-t2-inbox` | 2 | handover | clientB's honest `inbox/t2` renamed to A's names, `turn.json` naming A's turn-2 stack | `tie`: `^NO: line L_once \(once[^)]*\): the first table's sample is not that of its root$` (the frame binding; lead, 2026-12-19) | clientB: `ACCEPT` |

O3 is the strongest member of the family: the client's program and the prover's are identical, so only the binding of the head to the client's accepted C1 rejects it. O2 is the "foreign stack in the header" form; it also guards row 17 in one direction (A's proof names B's stack, which A's client never accepted).

**(c) Tests.**
```sh
for k in other-t1-inbox other-stack other-rows-relabelled other-t2-inbox; do
  ENV "python3 spike/ap/run.py tamper out/ap $k" > ap2-$k.log 2>&1; echo "$k exit=$?"; done
ENV 'python3 spike/ap/run.py summary out/ap --family other-session'
ENV 'python3 spike/scan_ids.py out/ap client --others clientB'     # RK-4: NO SESSION ID …, exit 0
```
Expected: four `exit=0`; `TAMPER SUITE: 4 kinds, 4 rejected as expected, …, 4/4 controls as expected, 4/4 honest controls accepted`; the scan as in RK-4. **Negative controls:** (i) O1 without renaming (B's files under B's names): `REJECT … stage files`, which the harness must classify as trivial and refuse to count (shows the renaming is what makes O1 non-trivial); (ii) O2 with B's C1 mapped to **A's** C1 key files: prover stops with `these are not the committed rows` (B's stack really is opened under B's key).

**(d) Evidence** `AP-2/`: `provenance.txt`; `ap2-<kind>.log`, `results/<kind>.json`; `summary.txt`; `negative.txt`; `scan-ids.txt`.

**(e)** Depends on AP-0 (clientB's turns 1–2). Unknowns: whether the planner accepts a past stack whose name is not of this nonce (it checks only the `kv` prefix, `functions/ints/session.py:46-48`: expected yes). Stop and report if any is accepted, or if O2 cannot be built (a planner refusal is then the finding, with the exact error). Effort: 1 day; ~25 min of proving.

---

### AP-3 Another session's history in a shared batch (relabelled commitments)

**(a) Current behavior.** No cross-session batch exists at `5adf39da`. The B4 prototype (`spike/multi.py`, outside `5adf39da`'s tree, NONREGRESSION row 17: "the other sessions' stacks it takes from the provider", `spike/multi.py:257`) names every session's stack and frame in one batch header. EX's batch smoke (EX-BATCH) rebuilds it under real keys.

**(b) Required change.** Two kinds on EX-BATCH's 2-session batch (sessions A and B, one slot each, both at turn 2):

| Kind | Build | What the cheating provider does | Expected | Control |
|---|---|---|---|---|
| S1 `shared-relabel` | past | in the shared batch, the stack read as A's C1 holds B's C1 rows, committed under A's C1 name and frame with scratch keys | A's client: `batch`, `proof of work fails` at A's `L_wh:C1`; B's client: `ACCEPT` is **not** required (the shared proof is one proof; record B's verdict) | A's program with the relabelled head: `YES` |
| S2 `shared-slot-swap` | record | A's request is laid in B's slot and B's in A's, with the stacks' past lists left in place, so A's reply is computed over B's history | A's client: `batch`, `proof of work fails` at `L_w0` | the raw verifier with the provider's program: `YES` |

The exact batch format (how the shared header lists sessions, which slot reads which stacks) is **UNKNOWN** until EX-BATCH is specified; this sub-milestone is re-written against it before dispatch.

**(c) Tests.** As AP-2, `spike/ap/run.py tamper OUT_EX shared-relabel` and `shared-slot-swap`, on EX-BATCH's `OUT`. **Negative control:** EX-BATCH's honest shared batch: both clients `ACCEPT` in the same run.

**(d) Evidence** `AP-3/`: as AP-2.

**(e)** Depends on EX-BATCH (owner question Q2: AP waits, or the two kinds move into EX). Effort: 1 day after EX-BATCH; ~20 min of proving.

---

### AP-4 Truncated or reordered history

**(a) Current behavior.** Only `out-of-order` (`session.py:694-697`): the client checks the **honest** turn-3 inbox with its accepted heads of C1 and C2 given in each other's place (a `client-state` build; test keys: `NO: line 47 (work): the proof of work fails`, `S1-results.md:103`). No proof was ever made over a shorter or reordered history, which is the owner's attack ("a turn proved using only an earlier prefix of this session's commitments, or commitments out of order").

**(b) Required change.** Register (turn 3 of session A; records per §6.2.1):

| Kind | Build | What the cheating provider does | Expected | Control |
|---|---|---|---|---|
| T1 `drop-last` | record | turn 3 over `[C1]` only, offset 64, position 60: the reply is right for the conversation turn 1 + turn 3 | `batch`: `proof of work fails` at `L_w0` | raw verifier, provider's program, head C1: `YES` |
| T2 `drop-first` | record | turn 3 over `[C2]` only, offset 64, position 60 | same | same, head C2 |
| T3 `replay-earlier` | handover | the honest `inbox/t2` (turn 2's batch proof and C2's tie) handed as turn 3: files renamed to `name(3)`, `turn.json` naming turn 3's stack | `tie`: `^NO: line L_once \(once[^)]*\): the first table's sample is not that of its root$` (the frame binding; lead, 2026-12-19) | the same files as turn 2: `ACCEPT` |
| T4 `reorder` | record | turn 3 over `[C2, C1]`, offset 128, position 120 | `batch`: `proof of work fails` at `L_w0` | raw verifier, provider's program, heads swapped accordingly: `YES` |
| T6 `heads-swapped` | client-state | today's `out-of-order`: honest `inbox/t3`, client heads of C1 and C2 exchanged (proof and names together) | `batch`: `proof of work fails` at `L_wh:C1` | unswapped heads: `ACCEPT` |
| T7 `stale-position` | record | turn 3 over `[C1, C2]`, offset 128, but position 60 (RoPE as if turn 2) | `batch`: `proof of work fails` at `L_w0` | raw verifier, provider's program: `YES` |

(A `T5` duplicate history `[C1, C1]` is not registered: the record's past names become one dict key in the planner, `functions/ints/rules.py:378`, so it is not plannable as is. Open issue OI-6.)

**(c) Tests.**
```sh
for k in drop-last drop-first replay-earlier reorder heads-swapped stale-position; do
  ENV "python3 spike/ap/run.py tamper out/ap $k" > ap4-$k.log 2>&1; echo "$k exit=$?"; done
ENV 'python3 spike/ap/run.py summary out/ap --family order'
```
Expected: six `exit=0`; `TAMPER SUITE: 6 kinds, 6 rejected as expected, …, 6/6 controls as expected, 6/6 honest controls accepted`. **Negative controls:** (i) T1's batch proof checked by the client as **turn 2** with C1 as the only head and the record of T1 planned by the client itself: still `REJECT` (its export name is turn 3's, not turn 2's: `turn.json` or `frame` stage), recorded; this shows the truncated proof cannot be passed off as a real earlier turn either; (ii) the provider's `--check` exits 0 for T1, T2, T4, T7 (the proofs are valid for the statements the provider chose).

**(d) Evidence** `AP-4/`: as AP-2.

**(e)** Depends on AP-0 (turns 1–3). Unknowns: whether RK-5's witness pass handles a record with fewer past stacks (expected yes: it reads the provider's own program). Stop and report if any is accepted or a control differs. Effort: 1 day; ~30 min of proving (4 batches).

---

### AP-5 Byte changes to every proof and tie (FlashProve 2's change test)

**(a) Current behavior.** Spike: `byte-batch-T` / `byte-tie-T` flip bit 0 of the middle byte (`session.py:698-707`), one case each; upstream `tests/flip.py:1-13` does the same for any file. Upstream's real change test is `tests/suite/klv.py`: it walks a proof along its verifier program (`tests/suite/walk.py`), groups the bytes by kind, and for each kind changes the first and last step and `EACH` (default 2) random ones at a random byte and bit (`klv.py:114-120`; `EACH`, `klv.py:32`); nonces are changed by redoing the work ("another nonce" must be refused, "another last nonce, which leaves the proof true" must be accepted, `klv.py:40`, `:116`, `:136`); four cuts: empty, one byte short, 16 bytes long, half (`klv.py:139`); for names files the copy's number and root (`klv.py:210`); for other files the first 5 bytes and a sample (`klv.py:249`). Upstream ran ~28,000 such changes on listed programs, all refused (`tests/suite/README.md:35`). `klv.py` drives Lean's verifier (`KL`), which the spike's client does not use.

**(b) Required change.** `spike/ap/changes.py OUT CLIENT T [--each 2] [--seed 0]`: for turn T's inbox, build every case below in a scratch copy of the inbox and run the client (`--no-accept`), 4 at a time, `nice -n 10`:
- **Walked proofs:** `batch.proof` (client program `programs/t<T>/plan/proof.jsonl[.thin]`, heads = the client's accepted heads plus the turn's tie, layout = `inbox/layout`), the turn's tie (`programs/t<T>/plan/0/<name>.jsonl`), `weights.proof`, `safeguard.proof` (`row.one_time`, as `Client.check`, `session.py:489-496`). Cases exactly as `klv.py:114-120` and `:139` (import `Walk` from `tests/suite/walk.py`; do not copy it).
- **Other files:** `public/<name>.names`, `public/weights.names`, `public/safeguard.names` (bytes 0 and 20, as `klv.py:210`); `index.seal`, `ranges.index.seal`, `guard.index.seal`, `receipts`, `openings`, `layout` (bytes 0–4 and each further byte with probability `EACH/16`, as `klv.py:249`); `turn.json` (`turn` ±1, `generation` +1, `stack` with one digit changed).
- Expected per case: `REJECT` (any stage but `files`) for every case except kind "another last nonce", which must be `ACCEPT`. Output `OUT/ap/changes/t<T>.tsv` (`file kind step byte bit verdict stage reason`) and a last line `changes t<T>: true <a> accepted, <b> not; changed <r> refused, <x> accepted, <y> without a verdict; last nonces <l> accepted of <l>` (after `klv.py:291`).

**(c) Tests.**
```sh
for t in 1 2 3; do ENV "nice -n 10 python3 spike/ap/changes.py out/ap client $t" | tee ap5-t$t.log; done
```
Expected, each turn: `true 1 accepted, 0 not; changed <r> refused, 0 accepted, 0 without a verdict; last nonces <l> accepted of <l>`, with `r` ≥ 4 × (number of kinds) per walked proof. **Negative controls:** (i) the "another last nonce" cases are the built-in positive control: they must be accepted, which shows the walker rewrites proofs in a way the client can still accept; (ii) one case per file with the change undone (the honest bytes written back through the same code path): `ACCEPT`; (iii) step 0 below.
**Step 0 (UNKNOWN resolved first):** `Walk(program, proof, heads, layout)` on the honest t2 batch must reach the end (`walk.py:49` asserts all bytes are read). If it fails on the kv heads, report the error; the fallback (only with the lead's OK) is 512 random bit positions plus the first and last 64 bytes per proof, recorded as "kinds unavailable".

**(d) Evidence** `AP-5/`: `provenance.txt`; `step0.txt`; `ap5-t<T>.log`; `changes/t<T>.tsv`; a per-kind table (kind, bytes, cases, refused, reason histogram).

**(e)** Depends on AP-0. Unknowns: walk.py on kv heads (step 0). Stop and report on any accepted change other than a last nonce (with the case re-run; toy work bits make a chance pass possible but unlikely), or any case without a verdict (upstream's "8 gave no file", `tests/suite/README.md:30`, are counted apart; AP has none expected). Effort: 1 day; no proving (~2,000 client calls at ~0.3–1 s, `S1-results`: verify 0.3 s).

---

### AP-6 Leak layer 2a: every byte accounted for by kind and instruction; the planner's audit over kv lines

**(a) Current behavior.** Nothing maps proof bytes to instructions. The planner's audit (`plan/audit`) was extended by the spike to accept a kv stack's own key slot for tails (`plan/audit/commitments.py:138-139`: `… or tree.keep.removeprefix("master/").startswith("kv") and self.random.get(...) == f"{'session-master' if self.once else 'session'}:…"`, else `"the tails aren't random"`, `:140`) and pads (`plan/audit/values.py:352`, `"a copy's pads aren't its own"`). Upstream describes it as reading "the programs of a verifier key", testing "that masks are fresh, used once and committed unchanged, and that no line reads what none wrote" (`guide/weight-hiding.md:45`). On the toy it always reports the soundness line `AUDIT FAILS: … together only … bits … UNCERTIFIED` (RK-6 (c) 2; `S1-results.md` §0.1), and `python3 -m plan.audit` exits 1 whenever "FAILS" is in the report (`plan/audit/__main__.py:9-10`).

**(b) Required change.**
- `spike/ap/bytemap.py` (§6.6). The baseline session's batches are re-proved once for the map with `--trace PLAN/0/batch.trace` in a scratch plan `t<T>.trace` (honest record, scratch keys for the exported stack, real keys for past stacks; the trace file is provider-private and never handed over). The map aligns walk steps with trace boundaries and requires: every byte in exactly one step; every step inside one instruction's byte range.
- `spike/ap/audit_kv.py OUT CLIENT`: runs `python3 -m plan.audit` on every client program of the session (batch t1–t3, each tie) and `python3 -m plan.audit <all of them>` (`together`, `plan/audit/report.py:216`); a report counts as passing iff every line containing `FAILS` matches `together only .* bits` (the toy soundness note). Then it lists every program line that names a kv stack or buffer (`kv\d+/…`, or `open`/`given` lines on `kv…` keeps) with its op, its walk kind and its bytes in the map, and checks: **no line with a `send` of a raw kv buffer** (kv values reach the proof only through openings of the kept stack and through masked sum-check messages, design §3.2, `docs/design/kv-layer-fp2.md:55`).

**(c) Tests.**
```sh
for t in 1 2 3; do ENV "python3 spike/ap/bytemap.py out/ap client $t"; done      # BYTE MAP …: 100.00% assigned
ENV 'python3 spike/ap/audit_kv.py out/ap client'                                  # AUDIT KV OK: …
```
Expected: `BYTE MAP` 100.00% for `batch.proof` and the tie of each turn; `AUDIT KV OK: <p> programs, <l> kv lines, 0 raw kv sends, only the toy soundness note failed`, exit 0.
**Positive controls (planted program faults; each must be found):**
1. A copy of t2's client batch program with the C1 stack's `tail` stream renamed from `session:<C1>` to `weights` → the audit reports `the tails aren't random` (`commitments.py:140`).
2. A copy of the C2 tie program with the pad's stream renamed to `proof` → `a copy's pads aren't its own` (`values.py:352`).
3. A copy of t2's batch program with one added line that sends `C1/layer0/k` bare → `audit_kv.py` reports `RAW KV SEND line <n>`, exit 1.
4. A `batch.proof` with 16 bytes appended → `bytemap.py` fails (walk: "bytes are left", `walk.py:49`).

**(d) Evidence** `AP-6/`: `provenance.txt`; `bytemap-t<T>.txt` (summary and per-kind table); `audit-kv.txt` (full audit reports); `kv-lines.tsv`; `plants.txt` (each planted fault, the command, the finding, exit code).

**(e)** Depends on AP-0. Unknowns: whether `--trace` works under `--session-keys` (it is a separate option, `cpu/TRACE.md:6-8`; expected yes); whether the trace's byte offsets and walk's agree on the CPU proof (the trace's `@ N` is "the proof's length so far", `cpu/TRACE.md:28`). Stop and report on any raw kv send, any audit finding other than the toy note, or any unassigned byte. Effort: 1 day; ~15 min of proving.

---

### AP-7 Leak layer 2b: the audit by PRF key, extended to kv commitments and openings

**(a) Current behavior.** None in the spike. Upstream's audit by PRF key "recomputes what a proof shows from the provider's secrets … shows that the masks are there, not that they suffice. It compares about half of a batch's bytes … answers, columns, rounds and salts by value" (`guide/weight-hiding.md:47`); found "no value off" at 46–56% of a batch's bytes per spec (`:48`); it is not in the tree (`tests/suite/README.md:32`). The CPU prover can dump every buffer an instruction writes (`--dump LINE`, `--dump last`, `cpu/TRACE.md:32`) and traces which instruction wrote which proof bytes (`:28`). Masks enter messages in the prover's code, e.g. a sum-check message `send(eps * h[e] + get(masks, 27 * a + e) + …)` (`cpu/binary.cpp:361`); every proof byte is appended by `Transcript::send` (`cpu/hash.h:111`).

**(b) Required change.** `spike/ap/bykey.py OUT CLIENT T`, for one scratch re-proof of turn T made with `--trace` and `--dump last` (provider-private, never handed over), covering **every line of the batch program that reads a kv stack, and the kv tie**:
- **Salts and tails by key:** recompute each kv stack's salts (`salt()`, `cpu/commit.cpp:215`), tails and pad samples (keyed stream, `cpu/hash.h:45-48`, label `named_label(name)`, `plan/commitments.py:167-174`) from its key files (Python twin of AP-8's N2, validated the same way), and compare them with the dumped buffers.
- **Shown values by key:** for each kv `open` and each sum-check round whose message involves a kv term, recompute the bytes the proof shows from the dumped unmasked buffers and the recomputed masks, and compare them **byte for byte** with the proof at the byte map's range (§6.6). Equal = "equal by PRF key".
- Output `OUT/ap/bykey/t<T>.tsv` (`line op kind bytes compared equal`), and a last line `BY KEY t<T>: kv lines <c>/<n> compared, <b> of <B> kv bytes equal by key (100.00%); batch bytes compared <x>% (FlashProve 2: 46–56%)`.

**(c) Tests.** `ENV 'python3 spike/ap/bykey.py out/ap client 2'` and `… 3`: expected `kv lines n/n compared`, 100.00% of kv bytes equal by key, exit 0.
**Positive controls:**
1. **A leaky prover build** `cpu/prove.leaky`, compiled with `-DKVP_AP_LEAKY_KV_TAILS`, which makes the `random` op on `session:` keys (`INSTRUCTION(random)`, `cpu/arithmetic.cpp:226-228`, key from `session_key`) return zeros; a scratch turn 2 proved with it (with `--check`; it is a valid proof with zero randomness). `bykey.py` on it must report every kv tail as `MASK IS ZERO line <n>` and exit 1; AP-8's byte scan on its inbox must also hit (N1 or N2), or the record says which layer missed it. The binary is built in its own directory `~/kvprove-ap/$C-leaky`, its proofs go to `out/ap-leaky/`, and nothing from it is ever handed to an honest client.
2. **A planted value:** a copy of the honest proof with one opened kv column replaced by its unmasked rows → `NOT EQUAL BY KEY line <n>`, exit 1.

**(d) Evidence** `AP-7/`: `provenance.txt`; `step0.txt` (below); `bykey-t2.txt`, `bykey-t3.txt` and `.tsv`; `leaky-build.txt` (the diff, the build log, the run, both tools' outputs); `planted.txt`.

**(e)** Depends on AP-6 (byte map). **Step 0 (2 days at most):** for each op kind that touches kv (list from AP-6), write down from the CPU source how its shown bytes follow from buffers and masks; if any op's bytes cannot be recomputed from `--dump` buffers and key files, list it as "not read by key" (FlashProve 2 also lists what it never read, `guide/weight-hiding.md:48`) and stop for the lead. Unknowns: the toy weights' share of the batch (reported, no bar); which ops `--dump last` covers. Stop and report on any kv byte not equal by key in an honest proof. Effort: 3–5 days; ~30 min of proving.

---

### AP-8 Leak layer 2c: replay checks, scans of runs, our byte scan

**(a) Current behavior.** `spike/leak.py` (90 lines) is stale: it reads the provider's rows from `out/provider/t<T>/plan/0` (`:62`), but the provider's plans are under `provider/<sid>/t<T>/plan/0` since per-session folders (`Provider.plan`, `session.py:263`); it names stacks `kv1 … kvT` (`:63`), but names are opaque (`stack_name`, `session.py:131-132`; 18 digits after RK-3); it scans only `client/inbox/t<T>` and `client/accepted` (`:74-75`) of a client named `client`; it searches for clear k,v values only, not mask values (RULES rule 6 asks for both); its positive control searches a synthetic buffer, not a real file (`:83-84`). Upstream's replay test checks "each nonce must be the least that passes, each element be reduced, and no salt, seal or masked value be small or come twice … across all proofs" (`tests/suite/replay.py:7-8`), with `--changed` as its own positive control (`:9`); it reads folders "as for check.py" (`:6`). Upstream's scans "of runs … found nothing out of place" and compared files of paired sites for equal bytes (`guide/weight-hiding.md:49`; `HISTORY.md:106`); no scan tool is in the tree.

**(b) Required change.**
- `spike/ap/leak.py` per §6.7; `spike/leak.py` is deleted.
- `spike/ap/replay_adapter.py OUT DIR`: lays each turn's client-visible files (both clients) in the folder layout that `check.py` expects (**UNKNOWN**: read `check.py` and `tests/suite/toys.py`, which "lays them", `replay.py:6`), then runs `python3 tests/suite/replay.py DIR VK FOLDER…` over all batches of both sessions, and once with `--changed`.
- `spike/ap/scan_runs.py OUT`: over every client-visible file of every AP run: (i) `scan_ids.py` (RK-4) for every client against all others; (ii) every key file's 32 bytes (RK-3 I-K1, here only over the client-visible set); (iii) the bytes of `OUT/provider`'s absolute path; (iv) **equal bytes where they must be equal:** across clients, the client-planned programs of the same turn and parameters, the seals, `weights.proof`, `safeguard.proof`, `public/weights.names`, `public/safeguard.names` (one provider: one model commitment) must be byte-identical; (v) **sizes:** `batch.proof` and tie sizes per turn for both clients; (vi) printable ASCII runs of ≥ 6 bytes in proofs, compared with the count due by chance (upstream looked for "names of models … in random bytes", `guide/weight-hiding.md:44`). Last line `SCANS OK: …` or `SCAN FINDS: …`.

**(c) Tests.**
```sh
ENV 'python3 spike/ap/leak.py out/ap --list > ap8-scanned.txt; python3 spike/ap/leak.py out/ap'   # NO CLEAR KV IN …, exit 0
ENV 'python3 spike/ap/leak.py out/ap --plant'                                                     # POSITIVE CONTROL OK k/k, exit 0
ENV 'python3 spike/ap/leak.py out/ap --include out/ap/provider/<sid>/t1/plan/0/weights/<C1>/layer0/k'  # LEAK FOUND, exit 1
ENV 'python3 spike/ap/replay_adapter.py out/ap /tmp/ap8-replay'          # replay.py's pass line (UNKNOWN text), exit 0
ENV 'python3 spike/ap/replay_adapter.py out/ap /tmp/ap8-replay --changed' # replay.py reports the careless values, exit ≠ 0
ENV 'python3 spike/ap/scan_runs.py out/ap'                               # SCANS OK …, exit 0
ENV 'python3 spike/ap/leak.py out/ap-leaky'                              # on AP-7's leaky build: expected LEAK FOUND (N2), or recorded as missed
```
The third line is the **real-file negative control**: a provider file that holds C1's rows in the clear must be found (as RK-4's `--include` control). **Positive control for scans:** a copy of `inbox/t2/batch.proof` with clientB's `sid` planted and a key's 32 bytes planted → `SCAN FINDS` with both, exit 1. **Positive control for the replay test:** the `--changed` run. Every scanned file list is printed (`--list`), so coverage is evidence.

**(d) Evidence** `AP-8/`: `provenance.txt`; `ap8-scanned.txt`; `leak.txt`, `leak-plant.txt`, `leak-include.txt`, `leak-leaky.txt`; `replay.txt`, `replay-changed.txt`; `scans.txt`, `scans-plant.txt`; `sizes.tsv`.

**(e)** Depends on AP-0 (honest runs), AP-1…AP-5 (their inboxes are scanned too), AP-7 (leaky build, for the last line). Unknowns: the replay folder layout; replay.py's needs for VK (the client's verifier key folder: the CC client's programs). Stop and report on any hit in an honest file (a row 1 finding, not something to filter), or any positive control not found. Effort: 1.5 days; no proving.

---

### AP-9 Leak layer 3a: blind-test tooling, marks filed ahead, pilot

**(a) Current behavior.** None in the spike. Upstream's method is in §5.1; its scorer is not in the tree (`tests/suite/README.md:32`).

**(b) Required change.** `spike/ap/blind.py make OUT_ROOT --population HA-W1|HB-W1|HA-W2 --copy i --sessions n` (makes 2-turn sessions on copy `OUT_ROOT/<weights>-copy<i>`, interleaving populations on W1 copies; each session a fresh `init` client; turn 1's prompt per §6.8), `spike/ap/blind.py manifest OUT_ROOT` (one line per session: population, copy, client, files, sha256, start and end UTC), `spike/ap/features.py`, `spike/ap/plants.py`, `spike/ap/score.py MANIFEST --test history|weights` (§6.8). Before the pilot's first proof: write `docs/spike/evidence/AP-9/marks.txt` with the scorer's and features' sha256, the split, n, copies, AP-10's marks (c), and commit it.

**(c) Tests.**
1. **Weights precondition:** make W1 and W2 (§6.8); `cmp` their `settings.json` (identical) and their client-planned turn-2 batch programs (identical); the weight files differ. Expected: two `cmp` silences and one difference.
2. **Scorer self-tests (no proving):** on synthetic "proofs" (random bytes, two labels): AUC CI contains 0.5; on synthetic files with a 1-byte label leak at a fixed offset: AUC > 0.95.
3. **Pilot:** 16 sessions per population on 2 copies per weight set (48 sessions, about 9 h of proving by S1's per-turn times: witness 165–176 s, batch 160–172 s, setup and tie 5.7 s; NONREGRESSION row 9). Score both tests and all planted kinds. Expected: every planted kind **seen** (CI lower bound > 0.75); the pilot's own AUCs are recorded **as a pilot, not a result**, and the per-session proving time projects AP-10's.
**Negative control:** the planted-kind table: a scorer that sees no planted kind is not discriminating, and AP-10 may not start.

**(d) Evidence** `AP-9/`: `provenance.txt`; `marks.txt` (+ the commit hash that added it); `weights-precondition.txt`; `selftest.txt`; `pilot-manifest.tsv`; `pilot-history.json`, `pilot-weights.json`; `projection.txt` (measured per-session time × planned sessions, labelled **projection**).

**(e)** Depends on AP-0, RK-8 (many sessions on one provider), EQ-1's `SPIKE_WEIGHTS` or AP's own override. Unknowns: scikit-learn on the host; whether W2 keeps the programs identical (test 1; if not, stop: the weights test then needs an owner decision). Effort: 3 days; ~9 h of proving.

---

### AP-10 Leak layer 3b: the blind test

**(a) Current behavior.** None.

**(b) Required change.** None beyond AP-9, unless the pilot forced one (then re-file `marks.txt` before any AP-10 proof).

**(c) Tests.**
```sh
for i in 1 2 3 4; do ENV "python3 spike/ap/blind.py make out/blind --population HA-W1 --population HB-W1 --copy $i --sessions 24"; done
for i in 1 2 3 4; do ENV "python3 spike/ap/blind.py make out/blind --population HA-W2 --copy $i --sessions 24"; done
ENV 'python3 spike/ap/blind.py manifest out/blind > manifest.tsv'
ENV 'python3 spike/ap/score.py manifest.tsv --test history > history.json; python3 spike/ap/score.py manifest.tsv --test weights > weights.json'
```
**Pass marks (filed in `marks.txt` before the first proof; owner question Q3 sets the numbers; default shown):**
- M1, history and weights each: AUC in [0.42, 0.58] **and** its 95% CI contains 0.5. (FlashProve 2's comparable runs: 0.45, at most 0.58, on 96 a model; `guide/weight-hiding.md:50`. With 96 a population the CI half-width is about 0.08, so a true AUC up to about 0.58 is not excluded, as there.)
- M2: every planted kind P1–P8 seen (CI lower bound > 0.75) on this dataset.
- M3: sizes of `batch.proof` and of each tie: two-sided Mann–Whitney p ≥ 0.01 per test.
- Looks without a mark (largest single bit, the gradient-boosted scorer, turn 1's proofs) are reported, labelled "after the look", and are findings to explain, not bars.
**Negative control:** M2 (planted leaks seen on the real dataset), and the AP-7 leaky build's turn-2 files scored against honest ones (16 a side): reported, no mark.

**(d) Evidence** `AP-10/`: `provenance.txt`; `manifest.tsv`; `history.json`, `weights.json` (§6.8 format); `marks.txt` sha256 check; `looks.txt`; `commands.log` (copies, `--test-keys` count 0); `keys-audit.txt` and `ledger-report.txt` for every copy (RK-3, RK-9).

**(e)** Depends on AP-9 and owner questions Q1, Q3. Unknowns: total proving time (about 288 sessions × ~11.5 min ≈ 55 h by S1's times, labelled **projection**; AP-9 measures it). Stop and report if: M2 fails (the test is not discriminating); M1 or M3 fails (a row 1 finding, reported as such, never re-run under new marks to pass). Effort: 1 day of work plus the proving time Q1 approves.

---

### AP-11 Closing: mapping to NONREGRESSION, auditor hand-off

**(a)/(b)** Write `docs/spike/evidence/AP-11/rows.txt`: for rows 1, 2, 3 (and 15, 16, 17 as touched), the evidence files of §8 that bear on each, and the residual gaps: row 1 layer 1 (SI-4); row 2 merges (OI-3); row 2/17 shared batches (AP-3, if not done). The independent auditor (not an agent that did AP-0…AP-10) re-runs from the final commit: `run.py summary out/ap`, `leak.py out/ap --plant`, `audit_kv.py out/ap client`, `score.py manifest.tsv --test history` (scores only; no proving), and marks rows **1** and **3** verified or not, and row **2** "verified, without merges" or not.

**(c) Test / negative control.** The auditor plants one N1 value into a copy of an inbox and sees `leak.py` find it; and picks one tamper at random and re-runs it end to end (proving included).

**(d) Evidence** `AP-11/`: `rows.txt`, `audit.txt`.

**(e)** Depends on AP-0…AP-10 (AP-3 per Q2). Effort: 0.5 day; one tamper's proving.

---

## 8. Evidence index

All under `~/zk-inference/fp2-spike/docs/spike/evidence/` on branch `ap/attack-proof`; every directory has `provenance.txt`.

| Dir | Files | Shows | Rows |
|---|---|---|---|
| AP-0 | `ap0.log`, `lines.json`, `lines.txt`, `contract.txt`, `selftest.txt`, `inbox-listing.txt`, `keys-audit.txt`, `commands.log` | honest baseline accepted; verdict contract; trivial rejections caught | — |
| AP-1 | `ap1-<kind>.log`, `results/<kind>.json`, `summary.txt`, `negative.txt`, `keys-audit.txt`, `maps.txt` | forged history rejected, export rule binding in the client's path | 2, 3, 16 |
| AP-2 | as AP-1, `scan-ids.txt` | another session's history rejected | 2, 17 |
| AP-3 | as AP-2 | relabelled commitments in a shared batch rejected | 2, 17 |
| AP-4 | as AP-1 | truncated and reordered history rejected | 2, 16 |
| AP-5 | `step0.txt`, `ap5-t<T>.log`, `changes/t<T>.tsv`, per-kind table | byte changes to every proof and tie rejected | 2 |
| AP-6 | `bytemap-t<T>.txt`, `audit-kv.txt`, `kv-lines.tsv`, `plants.txt` | every byte accounted for; kv lines masked per the planner's audit | 1 |
| AP-7 | `step0.txt`, `bykey-t<T>.txt/.tsv`, `leaky-build.txt`, `planted.txt` | kv bytes equal by PRF key; a zero mask is caught | 1 |
| AP-8 | `ap8-scanned.txt`, `leak*.txt`, `replay*.txt`, `scans*.txt`, `sizes.tsv` | no clear KV or mask in any client file; no repeated masks; scans clean | 1, 15, 17 |
| AP-9 | `marks.txt`, `weights-precondition.txt`, `selftest.txt`, pilot files, `projection.txt` | blind-test tooling discriminates planted leaks | 1 |
| AP-10 | `manifest.tsv`, `history.json`, `weights.json`, `looks.txt`, `commands.log`, audits | two histories and two weight sets not told apart | 1, 17 |
| AP-11 | `rows.txt`, `audit.txt` | the auditor's verdict | 1, 2, 3 |

## 9. Mapping: owner decisions → AP items

| Owner decision | AP item |
|---|---|
| Forged history: flipped entries | AP-1 F1, F2, F8 |
| non-zero padding row | AP-1 F3 (vacant slot), F4 (question rows) |
| row 0 exported | AP-1 F5 |
| export rule removed / wrong C_t | AP-1 F7 (removed), F6, F9, F10 (wrong C_t) |
| Another session's history | AP-2 O1–O4 |
| relabelled commitments in a shared batch | AP-3 S1, S2 |
| Truncated history (earlier prefix) | AP-4 T1, T2, T3, T7 |
| Reordered history | AP-4 T4, T6 |
| Byte flips per proof and tie | AP-5 |
| Leak layer 1 (Lean ZK) | SI-4 (not AP) |
| Leak layer 2: audit of every value | AP-6 (by kind and instruction, planner's audit), AP-7 (by PRF key, kv lines) |
| Leak layer 2: scans of runs | AP-8 `scan_runs.py`, replay checks |
| Leak layer 2: our byte scan with a positive control | AP-8 `leak.py` (`--plant`, `--include`, leaky build) |
| Leak layer 3: blind test, AUC with CIs | AP-9, AP-10 |

## 10. Out of scope

Cheating provider in general, curious or colluding clients, weight privacy beyond the blind test: FlashProve 2's guarantees, inherited (owner decision). Merge tampering (OI-3). Full size, GPU (BI). Timing (no AP number is a benchmark).

## 11. Open issues

- **OI-1 (CC).** CC has no sub-milestone IDs. §6.3 is AP's requirement on CC-CLIENT; if CC adopts another output, AP-0's adapter absorbs it, but the stages and the `files`/`ERROR` distinction are required.
- **OI-2 (EX).** AP-3 needs EX-BATCH; the shared batch format is UNKNOWN. See Q2.
- **OI-3 (row 2, merges).** Row 2 names "the merge". No merge code has run (B5 "code written, not run", PROJECT.md). AP can mark row 2 only "verified, without merges"; merge tampers (a merged stack over wrong inputs, a merge that drops or reorders a block) belong to Flat Tax's merge sub-milestone.
- **OI-4 (FlashProve 2 tooling).** Its audit by PRF key and its blind-test scorer are not in the tree, so AP matches FlashProve 2 by method, not by tool. AP-7's coverage is reported against FlashProve 2's 46–56%.
- **OI-5 (walker).** Whether `tests/suite/walk.py` reads proofs with kv heads (AP-5 step 0).
- **OI-6 (duplicate history).** `[C1, C1]` is not plannable (`functions/ints/rules.py:378` keys frames by name). A hand-edited program could still name a stack twice; whether the verifier accepts duplicate header keys is UNKNOWN. Not registered; the lead decides whether a hand-made program tamper is worth adding.
- **OI-7 (file ownership).** AP's hooks touch EQ-owned code: the `"fault"` gate in `functions/ints/session.py` (`ap:` names) and `SPIKE_WEIGHTS` in `Provider.weights`. The lead sequences them.
- **OI-8 (toy security).** The toy has about 12 bits (RK §2). A false accept of one tamper or byte change has probability of order 2^-12; AP re-runs any accept once and reports both runs, and never counts a re-run as a pass.

### All UNKNOWNs and how each is resolved

| Unknown | Resolved by |
|---|---|
| CC-CLIENT's command and output | CC spec; AP-0 adapter |
| Branch base commit | the lead, when CC closes |
| Op names behind `L_w0`, `L_chk`, `L_wh` | AP-0 (c) 1 |
| K = 256 entries a row | AP-1 builder's assertion |
| Prover's `--check` failure text for content tampers | AP-1 (recorded) |
| Whether `walk.py` reads kv heads | AP-5 step 0 |
| Whether `--trace` and walk agree on byte ranges | AP-6 |
| Which kv ops can be recomputed from `--dump` | AP-7 step 0 |
| `replay.py`'s folder layout and pass line | AP-8 (read `check.py`, `tests/suite/toys.py`) |
| scikit-learn on the host | AP-9 |
| Whether W2 keeps the programs identical | AP-9 test 1 |
| Shared batch format | EX-BATCH, then AP-3 is rewritten |
| Toy weights' `t` per batch (copy budget) | RK-9 test 1 |
| Proving time of the blind test | AP-9 projection |

## 12. Done when

AP-0, AP-1, AP-2, AP-4 … AP-10 each have the evidence of §8 with every expected output and every negative control as stated, on commits of `ap/attack-proof`; AP-3 is done or moved per Q2; and in AP-11 the independent auditor marks NONREGRESSION row **1** (layers 2 and 3; layer 1 pending SI-4) and row **3** verified, and row **2** verified without merges. "Not done" or "unknown" is an acceptable report for any item; an unchecked claim is not.

## 13. Decisions still open (for the owner)

- **Q1 Blind-test size.** FlashProve 2 used 96 batches a model at its smallest (1K) and 1,200 at 8K. At 96 per population, three populations cost about 288 two-turn sessions, about 55 h of the shared proving host under the lock (projection from S1's per-turn times), during which nothing else proves there. Options: (A) 96 per population, as FlashProve 2's 1K test; (B) the pilot (16 per population, ~9 h) first, then decide; (C) 96 for the history test, 48 for the weights test (~46 h). Default in this file: B, then A.
- **Q2 Shared-batch tampers.** They need cross-session batches, which only EX builds, while AP comes before EX. Options: (A) AP closes without AP-3, and the two kinds become a required test of EX's batch smoke; (B) AP stays open until EX-BATCH exists. Default: A.
- **Q3 Blind-test pass marks.** FlashProve 2 publishes its results but not its numeric bars. The default marks of AP-10 (AUC in [0.42, 0.58] with the CI containing 0.5; every planted kind seen; sizes p ≥ 0.01) match its reported 1K outcome (0.45, at most 0.58). Options: (A) these; (B) tighter (CI within [0.45, 0.55], which needs about 400 sessions a population and ~4× Q1's time); (C) other numbers you name. They must be fixed before AP-9's pilot starts.

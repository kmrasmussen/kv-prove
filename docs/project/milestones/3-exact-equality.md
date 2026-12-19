# Milestone: Exact Equality (EQ)

**Status:** spec written at full precision, 2026-12-19; awaiting owner and lead review. Not dispatchable until reviewed. Agents are dispatched to one EQ-n ID.

**Pinned code.** Every file:line below is at one of these unless stated otherwise:
- **spike:** `~/zk-inference/fp2-spike`, local branch `spike/S1`, commit **`5adf39da`** ("S1: pause snapshot"; its C++ part is not built or run yet, per its commit message);
- **upstream:** `~/zk-inference/flashprove-v2-upstream`, commit **`c0b9013`** (FlashProve 2, 0.20.0), read-only;
- **Lean:** `~/zk-inference/fp2-lean-L4/KL/TurnEquiv.lean` (not a git repo, NONREGRESSION row 6), and `~/zk-inference/wt-L1/fp2-ext/lean/KL/TurnRun.lean`.

Where an upstream file is unchanged in the spike, both trees have the same line numbers. Where the spike changed it, both numbers are given as `spike:L / upstream:L`.

## Goal

For **every turn** of a session, every per-layer tensor that the incremental turn computes at every row of the turn is **bit-equal** to the tensor that naive re-proving computes at the same session position. Naive re-proving is plain FlashProve 2 on the joined conversation, proved by the same build on the same host. "Every per-layer tensor" is the list in [Interfaces, §I-3](#i-3-the-tensors). The edge cases (uneven, short, many-turn, chunk-crossing and merged-read sessions) are each a separate test with fixed turn lengths. The models are the toy with random non-zero weights (head included) on the CPU prover now, and the real small model on the H100 later.

## Claim this milestone earns

> **Incremental computes exactly what naive re-proving computes.** For each tested session S and each turn t of S: the proved and client-accepted incremental turn t has, for every row i of turn t that carries a session position, and for every tensor in §I-3, exactly the integers of the proved and client-accepted plain FlashProve 2 run on the joined text of turns 1..t, at that session position.

Scope and limits of the claim:
- It is a **measured** claim about the running prototype, at the pinned commits, on the named sessions. It complements the Lean theorems, which are about FlashProve 2's eval and not about the prototype's programs:
  - `evalTurn_eq` (TurnEquiv.lean:258): a turn evaluated on `kvOf N pre i` gives the joined text's streams and cache;
  - `run_eq_turn` (:287): logits, saturation bit and activations of every text that ends in the turn are read off the turn eval;
  - `blockKV_zero` (:301): k, v at position 0 don't depend on the text;
  - `relative_key_zero` (:313): request-relative turns are wrong at their first position;
  - `turnRun_eq` (TurnRun.lean:67).
- **Safeguard bits are not part of the claim until EQ-9 is accepted** (owner: lower priority). Until then the report lists them separately and doesn't count them.
- Rule 7 of `RULES.md` defines "bit-equality" as per-layer tensors at every turn position. Logits alone don't count. This claim meets that definition and goes further (all norms, row 0, question rows).

## Guards

- **NONREGRESSION row 14** ("Incremental ≡ full prefix (bit for bit)"). EQ-11 restates the row's requirement on per-layer tensors and asks the auditor to mark it verified.
- **Feeds rows 5 and 13:** the paper's "matches bit for bit" sentence and its artifact table must cite the EQ evidence and the commit.

## Depends on

- **Real keys (RULES.md rule 1).** Rule 1 says: "No run counts unless it uses real keys, i.e. no `--test-keys`." It has no exemption for equality runs, so **EQ evidence must be produced under real keys.** Every evidence run of EQ-0, EQ-3, EQ-5, EQ-6 and EQ-9c therefore depends on **RK-7**: the Real Keys sub-milestone that delivers a proved, client-accepted session of at least 3 turns with no `--test-keys` anywhere (the former HT-4). `1-real-keys.md` has no IDs yet; the lead replaces "RK-7" with the RK ID once it exists.
  - **Development dry runs under test keys are allowed** before RK-7 lands. They must be labelled `keys=test` in `times.jsonl` and in every report, and `spike/eq.py compare` must refuse to label them as evidence (§I-5). The model's tensors don't depend on the PRF keys, so a test-key dry run predicts the real-key result. EQ-0 checks that prediction explicitly: the same turn under both key kinds must compare ALL BIT-EQUAL.
  - At 5adf39da, `spike/session.py` has no test-key path (`Provider.options`, session.py:247-252, always passes `--weights-key`/`--master-key`). EQ-0 adds a switch (§EQ-0 b) only if RK-7 isn't there yet.
- **File ownership with RK (runs in parallel).** RK owns key handling in `spike/session.py` (`Provider.__init__`, `stack_keys`, `scratch_keys`, `key_map`, `options`, `commit_kv`) and `cpu/*`. EQ owns `spike/eq.py` (new) and `spike/turns/` (new). In `spike/session.py`, EQ owns only `prompt`, `text`, `request`, `description`, `session_record`, `Provider.plan` (its `positions` argument), `Provider.turn` (row counts, `--fault`, `--replay-only`), `Provider.plain`, `Client.turn`/`Client.plain` (`positions` only), `write_kv`, `compare` and the `__main__` argument parsing. EQ also owns `functions/ints/session.py`, and the session-masking lines of `functions/ints/model.py` and `functions/ints/rules.py` listed in EQ-3 and EQ-5. A change outside these is a stop-and-report.
- **EQ-7** depends on Flat Tax merging (merge code exists from B5 but has never run). **EQ-8** depends on its own feasibility step EQ-8a and on an owner decision (Q2). **EQ-10** depends on Big Iron BI-3/BI-4.

## Owner decisions (Q&A round 4, 2026-12-19)

- **Equal means** bit-equal on **every per-layer tensor** at every position of the turn: q, k, v, attention outputs, residual streams, all norms (inner and outer), logits. Comparison is against naive re-proving on the joined conversation.
- **Edge cases, all required:** uneven turn lengths (not aligned to 32; 1–3-token turns; long turns); crossing FlashProve 2's 8K-position chunk boundaries; sessions of 10+ turns; turns that read merged KV commitments (once merging exists).
- **Test models:** the toy with random non-zero weights, the head included (the stock toy's zero head makes logits meaningless), on the CPU prover now; and the real small model on the H100 in Big Iron.
- **Safeguards must match the whole conversation** (lower priority). Working hypothesis, to verify by reading FlashProve 2's `spec/ENDS.md` (request end, question, patterns) before any design:
  - **probe and question bits:** computed by a question appended after the reply. In incremental proving the question attends over the full conversation through committed KV, so these should equal the joined result if the question is placed identically. The spike's observed safeguard-logit differences must be explained under this hypothesis.
  - **saturated:** an OR over positions, so the whole-conversation bit is the OR of the per-turn bits.
  - **patterns:** an automaton over the prompt. Its state must be carried across turns as session state.

## Conventions (all sub-milestones)

- **Host.** Every run is on **the x86 proving host** (address only in the owner's local machine notes). `$SPIKE` is the spike working copy there; `spike/evidence.sh` at 5adf39da uses `~/fp2-s1`. `$ENV` is the nix shell, `~/spike-env/shell.nix` (S1-results.md:3,10). All commands below run as `cd $SPIKE && nix-shell $ENV --run "…"`. That prefix is omitted below for brevity.
- **Lock.** Every prover call goes through `spike/prove.sh`, which runs `flock /tmp/kvprove-prove.lock … nice -n 10 cpu/prove` (prove.sh:5). Never wrap `spike/session.py` itself in `flock`: its child `prove.sh` would wait forever for the lock its own parent holds. Drivers run under `nice -n 10`. Builds take the lock directly: `flock /tmp/kvprove-prove.lock nice -n 10 make -C cpu prove` (cpu/Makefile:8 target `prove`) and `flock /tmp/kvprove-prove.lock nice -n 10 ./build.sh verifier` (build.sh:5-6 usage).
- **Branch.** Local branch `eq/EQ-n` off `spike/S1` at the commit the lead names (default: the RK-7 head, else 5adf39da). Never pushed (CONTEXT §5). Every evidence file records `git -C $SPIKE rev-parse HEAD` and `git status --porcelain`; a dirty tree voids the evidence.
- **Evidence.** `$SPIKE/docs/spike/evidence/EQ-n/`. Each has a `RUN.md` with: each exact command, start/end time, `uptime` before and after, exit code, the commit and the host-and-files block of `spike/evidence.sh`. Raw logs sit beside it. No timing claims are made in EQ, so RULES rule 3's n ≥ 3 doesn't apply, but the lock does.
- **Notation** (one session, toy question length q = 3, `examples/toy.constraints:5`; start token 5, `:3`):
  - c_t is turn t's text tokens: its prompt text plus its reply. n_t = 1 + c_t is the request's tokens; token 0 of the request is the start token at row 0 (R3).
  - R_t = 32·⌈(n_t + q)/32⌉ is turn t's rows. A slot of R rows holds at most R − q tokens (`functions/ends/shape.py:65`, `most = rows … − extra …`; S1-results §2.2).
  - P_t = Σ_{s<t} c_s, and O_t = Σ_{s<t} R_s is the row offset (a multiple of 32).
  - **Row map:** row 0 of turn t is session position 0. Row i, 1 ≤ i ≤ c_t + q, is session position P_t + i. Rows c_t + q + 1 .. R_t − 1 are padding, with no session position.
  - plain_t is one request of 1 + P_t + c_t tokens in a key of length L_t = 32·⌈(1 + P_t + c_t + q)/32⌉. Its row j is session position j, and its question sits at rows P_t + c_t + 1 .. P_t + c_t + q, so the row map covers the question rows too.
  - At 5adf39da: c_t = 60, R_t = 64, P_t = 60(t − 1) (session.py:151 `"position": TEXT * (t - 1)`), O_t = 64(t − 1). **Inconsistency:** the stack description says `P {1 + TEXT * (t - 1)}` (session.py:139), and S1-results.md:49 says `P 61(T−1)`. EQ-3 makes all three P_t.

## Interfaces and data formats

### I-1 Turn tables (new): `spike/turns/<NAME>.json`

```json
{"name": "U", "seed": 2000, "question": 3,
 "turns": [{"prompt": 56, "reply": 4}, {"prompt": 13, "reply": 4}]}
```

- Turn t's tokens use `rng = numpy.random.default_rng(seed + t)`: first `prompt_text = rng.integers(10, 1000, prompt)`, then `reply = rng.integers(10, 1000, reply)`.
  - Tokens are in 10..999, so never 0 (the pad token, ENDS.md:78), 5 (start) or 3, 7, 9 (special embedding rows, tests/ints.py:263-264).
  - **Replies are not zeros.** At 5adf39da the reply is `[0] * REPLY` (session.py:121, :125). A zero reply next to zero padding can hide a one-row shift.
- c_t = prompt + reply, with reply ≥ 1 (a text without a reply becomes a piece, ENDS.md:157).
- The turn's request is `{"prompt": [5, *prompt_text], "reply": reply, "seed": "11"*32, "temperature": 0}`, as session.py:124-125 does today with the new reply.
- plain_t's request is `{"prompt": [5, *text_1, …, *text_{t−1}, *prompt_text_t], "reply": reply_t, …}`, where text_s = prompt_text_s + reply_s.
- `legacy.json` = 3 turns of {56, 4} with seed 1000 reproduces 5adf39da's prompts (`default_rng(1000 + t)`, session.py:114), but with non-zero replies.
- The first `turn` call copies the table to `OUT/turns.json`. Later calls refuse a table whose sha256 differs (exit 2, `turn table changed`).

### I-2 Session record v2 (`FP2_KV`, `functions/ints/session.py`)

The record keeps v1's keys (session.py:8-11 docstring). Each past entry gains a fourth field: the stack's text rows as sorted, disjoint, half-open ranges.

```json
{"offset": O_t, "position": P_t, "real": n_t,
 "past": [["kv…", spans_s, "kv frame …", [[1, n_s]]], …],
 "export": "kv…", "rows": [[0, 0]], "description": "kv frame …"}
```

- An unmerged stack has `[[1, n_s]]`. A merged stack (EQ-7) lists one range per turn it holds, offset by that turn's row offset inside the stack.
- `checked()` (session.py:34-49) rejects:
  - a 3-field past entry (no silent default);
  - a range that includes row 0, overlaps another, or exceeds 32·spans;
  - Σ 32·spans ≠ offset (exists at :44-45);
  - offset % 32 or positions % 32 (exists at :39-40);
  - offset + positions > 8191 (exists at :41-42);
  - `real` > positions − q.
- `"fault"`: optional, one of the EQ-5 fault names. It is accepted only when the environment has `KVP_EQ_FAULTS=1`, else `ValueError("faults are for EQ tests")`. It is never set by a client.

### I-3 The tensors

**Source.** Under `cpu/prove … --model functions/ints/model.py --replay DIR`, every call line writes each role in its `"writes"` to `DIR/<LINE>.<ROLE>` (cpu/TRACE.md:43-49; cpu/calls.cpp:112-122). It also writes every role it reads or writes to `DIR/<LINE>.<ROLE>.in` before the call (calls.cpp:114-116).
- LINE is the 1-based line number in the batch program (`members.own(plan, plan/"0", "proof")`, session.py:582-583).
- A file decodes with `cpu/calls.py decode(buf, bytes)` (calls.py:16-31), where `buf` is the program's `{"op": "buf"}` line for that role. Kinds: `int` (balanced base-256 digits, digit-major); `field`/`g127` (two u64 limbs); `raw` (u8); else u32. Layout is `[copies, n]`, with copies = cards if `buf["each"]`, else 1.

**Key of a tensor.** `(tag, call, role, occ)`. `tag` is the program line's `"tag"`: `F.tag` nesting, e.g. `layer{i}` from small.py:127 plus `pass/<name>` from rules.py:563. `occ` is the 0-based index among call lines with the same (tag, call) in program order. This replaces session.py:598-600's count per (tag, role).
- **Exception, assembled tensors:** a call that splits one tensor across several lines by slot or row range is assembled into one `[card, slot, row, …]` array before comparing, with key `(tag, call, role, "*")`. This applies to `ends_logits`/`ends_wide_logits`/`ends_noise` in `functions/ends/rules.py:376-401`, with args `first`, `rows`, `parts`, `skip` from `head_args`. Its line count differs between a 64-row turn and a 64t-row plain run (`parts = self.rows // rows`, :377). The exact assembly rule is **UNKNOWN**. EQ-2 derives it from `head_args` and ends/rules.py:340-401, writes it in eq.py's docstring, and proves it with the 1-ulp control on head logits.

**Mandatory set.** Every key in this set must exist in both runs and be equal. Exact tag strings come from `spike/eq.py list` (EQ-2) and are frozen in `spike/eq-expected.txt`. For each layer i ∈ {0, 1, 2, 3} (the toy has 4: tests/row.py:435 doubles 2 made-up layers):

| call (rules.py, spike line) | roles | meaning |
|-|-|-|
| `ints_project` (`self.call("project", …)`, :914) | `q`, `k`, `v`, and every `*_sum` it writes (`q_sum`, `k_sum`, `v_sum`; model.py:225, :229) | q, k, v and their pre-rounding sums |
| `ints_attend` (:1111-1116) | `mix`, `o` | attention output before and after scaling |
| `ints_output` (:1139-1144) | `out` | V1 = carry·x + o·Wo (residual after attention, `middle`) |
| `ints_norm`, occ 0 in tag `layer{i}` (inner norm, :797) | every per-token role it writes | inner norm |
| `ints_inner_table` (:806), if it writes per-token roles | every per-token role | router and inner table inputs |
| `ints_neurons` (:1233) | `out` and every per-token role | V2 (residual after neurons, `end`) |
| `ints_norm`, occ 1 in tag `layer{i}` (outer norm, :731, called from small.py:146) | every per-token role (`x`, `features`, `code`, `length`, `scale`, …) | stream into layer i + 1; for i = 3 the **final norm** feeding the head |
| `ints_norm` outside layer tags (embedding norm, small.py:121) | every per-token role | first stream |
| `ints_head_input` (:469), only if `fine_head` | `out` | head input |
| `ends_logits` or `ends_wide_logits` under tag `head` (not `head/safeguard`) | `logits`, assembled | token logits (random head: they depend on the input) |

- **Safeguard class:** every key under tag `head/safeguard` or `probe` (ends/rules.py:193, :204, :215; safeguard.py:291). It is compared and reported, but not counted toward the result until EQ-9 is accepted.
- **Other class:** every other per-token key (e.g. `ends_noise`, score words, `queries`/`keys` tables). It is compared and reported. A difference must be listed under "declared differences" with a cause traced to code, or the run fails.
- **Tiled class:** attention tables laid per (slot, tile, query, head, key): `scores`, `coarse`, `fine`, `P`, `at_top`, `codes`, `heads` (model.py:269-270). Incremental adds past tiles after the own ones (model.py:258-268), so the shapes differ. They are listed as "not compared: tiled" (owner question Q5).
- **Per-token or not** is decided by an explicit table in `spike/eq.py` of (call, role) → layout (`token`, `tiled`, `request`, `other`), checked against the buf line's size: n per copy must equal slots·rows·k for an integer k. Any (call, role) that isn't in the table makes `compare` exit 2 (`unclassified`). Today's `ValueError`-based skip (session.py:731-736) is removed.

The 902c03fa comparison had 39 keys: 9 per layer × 4, plus the embedding norm's `x` and `features`, plus head logits. It took the first call per (tag, role), so occ-1 norms (the outer norms, including the final norm) were missed. EQ-2 must show the outer norms are now in the set.

### I-4 Row map file

`spike/eq.py map --turns spike/turns/U.json --t T > map.json` writes:

```json
{"card": 0, "slot": 0, "rows_inc": R_t, "rows_plain": L_t,
 "pairs": [[0, 0], [1, P_t+1], …, [c_t+q, P_t+c_t+q]],
 "excluded_inc": [c_t+q+1, R_t], "excluded_plain": "all rows not in pairs"}
```

The (card, slot) is `SESSION_ROWS` (session.py:57). `--against-final T'` instead maps turn t's rows 0..c_t (text only) to plain_{T'} rows 0, P_t+1 .. P_t+c_t. That is an extra check; plain_t stays the reference.

### I-5 Comparator CLI: `spike/eq.py` (new, EQ-2)

```
python3 spike/eq.py list PLAN                       # TSV: line, call, tag, role, occ, kind, digits, each, n, class, file-exists
python3 spike/eq.py map --turns FILE --t T [--against-final T2]
python3 spike/eq.py compare --out OUT --t T [--map MAP] [--dev] [--report DIR]
python3 spike/eq.py compare --inc PLAN --plain PLAN --map MAP [--dev] [--report DIR]   # explicit plans
python3 spike/eq.py inject REPLAY_COPY --line L --role R --copy C --index I --delta D
python3 spike/eq.py weights DIR                     # sha256 of each weight file, head statistics
python3 spike/eq.py make-weights DIR [--zero-head]  # row.toy_weights("ten", DIR) in this fresh process
python3 spike/eq.py rope --inc PLAN --plain PLAN --map MAP   # cos/sin table rows of the two programs' configs
python3 spike/eq.py selftest-layout                 # unit checks of I-2 masks (EQ-3)
```

**Preconditions `compare` checks** (else exit 2, with the reason on the last line):
1. The two plan paths have different realpaths.
2. Both replay dirs exist, and every mandatory key's file exists on both sides.
3. sha256 of every file under both `plan/0/weights/`, excluding `kv*` folders, is equal.
4. Without `--dev`: `OUT/times.jsonl` has `{"what":"verify","t":T,"ok":true}` and `{"what":"plain verify","t":T,"ok":true}`, written by session.py:564 and :574, and both runs' rows say `"keys":"real"` (:412, :425).
5. Head logits are not degenerate: on every compared row, the logits are not all equal. This guards against a zero head (CONTEXT §5).

**Exit codes:** 0 = ALL BIT-EQUAL (mandatory and other classes); 1 = DIFFERENT; 2 = INCOMPLETE or a precondition failed.

**Output** in `--report DIR` (default `OUT/eq/t<T>/`):
- `report.json`:
  ```json
  {"schema": "kvprove-eq-report/1", "session": "U", "t": 3, "dev": false,
   "commit": "<sha>", "dirty": false, "weights_sha256": "<sha of sorted list>",
   "inc":   {"plan": "...", "run": "t3", "proof_sha256": "...", "client": "ACCEPTS", "keys": "real"},
   "plain": {"plan": "...", "run": "plain3", "proof_sha256": "...", "client": "ACCEPTS", "keys": "real"},
   "map": {"pairs": 67, "rows_inc": [0, 66], "excluded_inc": [67, 96]},
   "tensors": [{"key": "layer0/pass/project|ints_project|k|0", "class": "mandatory",
                "line_inc": 1234, "line_plain": 2345, "shape": [67, 256], "equal": true, "differing": 0,
                "first_diff": null}],
   "not_compared": [{"key": "...", "reason": "tiled"}],
   "declared_differences": [],
   "summary": {"mandatory": 0, "mandatory_equal": 0, "other": 0, "other_equal": 0,
               "safeguard": 0, "safeguard_equal": 0, "result": "ALL BIT-EQUAL"}}
  ```
  `first_diff` is `{"row_inc": i, "row_plain": j, "col": c, "inc": a, "plain": b}`. Integers are decoded values, and raw logits are decoded to their signed width (4 or 8 bytes, ends/rules.py:401).
- `report.txt`: one line per key, `EQUAL <key> <shape>` or `DIFFERENT <key> <shape> n=<count> first row_inc=<i> row_plain=<j> col=<c> <a>≠<b>`. Then the `not_compared` lines. Then the **last line**, exactly:
  `EQ RESULT session=<S> t=<T> keys=<real|test>: <ALL BIT-EQUAL|DIFFERENT|INCOMPLETE> (<m>/<M> mandatory, <o>/<O> other equal; rows 0..<c_t+q>; safeguard <s>/<S'> equal, not counted)`.
- `spike/session.py compare OUT T` becomes a thin wrapper that calls `spike/eq.py compare --out OUT --t T` and returns its exit code. The old body (session.py:718-749) is deleted.

### I-6 Session driver CLI changes (`spike/session.py`)

```
python3 spike/session.py turn OUT T [CLIENT] [--turns FILE] [--fault NAME] [--replay-only]
python3 spike/session.py plain OUT T [--turns FILE]
python3 spike/session.py compare OUT T
```

- `--fault NAME` sets `"fault"` in the **provider's** record only, with `KVP_EQ_FAULTS=1`. The client plans from its honest record (session.py:511), so the client is expected to REJECT; both outcomes are logged. The run name is `t<T>.fault-<NAME>`; it never enters the provider's session state, as for tamper runs (session.py:404-406).
- `--replay-only`: plan, model setup, witness and stack commit as usual. Then run the batch prover without `--check` until every mandatory key's replay file exists, and kill it, as `witness()` does (session.py:355-366). This is used only for negative controls whose proof is not needed.

## Sub-milestones

Priority order: **EQ-0 → EQ-1 → EQ-2 → EQ-3 → EQ-4 → EQ-5 → EQ-6** are the core. **EQ-9** (safeguards) is lower priority. **EQ-7, EQ-8 and EQ-10** are blocked on other milestones. **EQ-11** is the audit.

---

### EQ-0 Baseline at the pinned commit

**(a) Current behaviour.**
- `compare()` (session.py:718-749):
  - compares the calls named at :723 and the roles at :724, keyed by (tag, role, k-th call) (`written(…, every=True)`, :586-606);
  - takes only the **intersection** of the two key sets (:727), so a tensor missing on one side is silently skipped;
  - compares rows 1..C−1 only (:732-733), skipping row 0;
  - assumes C = 64 rows and TEXT = 60 for every turn (:52-54);
  - excludes `head/safeguard` from the count (:738-740);
  - prints `compared N tensors over rows 1 .. 63 (text and question): ALL BIT-EQUAL|NOT EQUAL` (:746).
- This code has **never run**. The last comparison that ran was at 902c03fa (first call per (tag, role); zero head; turn 2 only): `compared 39 tensors: ALL BIT-EQUAL` (NONREGRESSION row 14). Turn 3 was never compared.
- At 5adf39da the head is the toy's random one (`Provider.weights`, session.py:254-260, via `row.toy_weights`; S1-results.md:27). At 902c03fa it was zeroed (902c03fa:spike/session.py:125-126).

**(b) Required change.**
- None to semantics. If RK-7 hasn't landed, add a dev switch in `Provider.options` (session.py:247-252): with `SPIKE_TEST_KEYS=1`, return `["--test-keys"]` and pass no `--session-keys`, and record `"keys": "test"` in every `note()` row (:65-67, :412, :425). Whether `cpu/prove` at 5adf39da accepts `--test-keys` with kv stacks is **UNKNOWN**; find out by running it. If it doesn't, stop and report (don't patch `cpu/`, RK owns it).
- Build and record the binaries' sha256.

**(c) Commands** (x86 proving host):
```
flock /tmp/kvprove-prove.lock nice -n 10 make -C cpu prove
flock /tmp/kvprove-prove.lock nice -n 10 ./build.sh verifier
nice -n 10 python3 spike/session.py turn out/eq0 1      # then 2, then 3
nice -n 10 python3 spike/session.py plain out/eq0 2     # then 3
python3 spike/session.py compare out/eq0 2; echo exit=$?
python3 spike/session.py compare out/eq0 3; echo exit=$?
```
- Expected: each `turn` prints `turn T: client ACCEPTS (YES) …` and exits 0 (session.py:565, :785). Each `plain` prints `plain T: client ACCEPTS …`. Each `compare` prints `… ALL BIT-EQUAL` and exits 0.
- **This is an expectation, not a known fact.** A NOT EQUAL is a finding: stop, save the report, and report it. Don't fix it in EQ-0.
- If RK-7 is present, run the same under real keys as evidence. Also rerun turn 2 under `SPIKE_TEST_KEYS=1` into `out/eq0-test`, and compare its replay to the real-key turn 2 with the old `written()` keys (a 20-line ad hoc script saved in the evidence). Expected: identical. That proves the dev path predicts the real one.
- **Negative control:** `python3 spike/session.py compare out/eq0 4` (no turn 4 or plain4 exists) must exit ≠ 0 and must not print ALL BIT-EQUAL. This shows compare doesn't pass on missing data.

**(d) Evidence** in `EQ-0/`:
- `RUN.md`;
- `compare2.txt`, `compare3.txt`;
- `binaries.sha256`;
- `times.jsonl`;
- `keys.txt` (the actual prover command lines, grepped from the log, showing `--test-keys` present or absent);
- `inventory.txt`: the compared names, the count, and whether `layer3 … norm #1` (final norm) is in the list;
- if present, the `head/safeguard` lines with their differing rows (input to EQ-9a).

**(e) Dependencies:** none for the dev run; RK-7 for the evidence run. **Stop:** the build fails; `--test-keys` is unusable; any compare is NOT EQUAL (report, don't debug). **Effort:** about 0.5 agent-day; host about 1.5 h (3 turns at about 340 s each plus 2 plains at about 200 s each, from S1-results §2.1; real keys **UNKNOWN**).

---

### EQ-1 The random-weights toy, deterministic, head non-zero

**(a) Current behaviour.**
- `row.toy_weights("ten", folder)` (tests/row.py:397-446) calls:
  - `ints.made_up_settings(SIZES["small"][0], 2)` (:434);
  - `ints.write_weights(folder, settings | {"layers": settings["layers"] * 2}, 4, 60)` (:435): 4 layers;
  - `ints.safeguard.write(…)` (:437-445): question `[3, 1, 4]`, random probe in −99..99.
- All draws come from one module-level `random = np.random.default_rng(0)` (tests/ints.py:53), consumed in that fixed order. The weights are therefore deterministic only if nothing else draws from `ints.random` first in the same process.
- The head is `made_up_weights(key, (1248, features·width))` (tests/ints.py:268-270), padded with 32 zero rows. `key` is `"head"` for a fine head, else `"q"`.
- `examples/toy.py:56-58` zeroes the head; the spike doesn't (session.py:259 comment).
- S1-results.md:86 still says "The toy's head is zero". That was true for s2 at 902c03fa and is stale for 5adf39da.

**(b) Required change.**
- `spike/eq.py make-weights DIR [--zero-head]`: in a fresh process, `row.toy_weights("ten", DIR)`; with `--zero-head`, overwrite `head/lines` with zeros exactly as toy.py:56-58.
- `spike/eq.py weights DIR` prints:
  - `sha256 <relpath>` for every file, sorted;
  - `head lines: total 1280, non-zero <k>, zero <z>`;
  - `head: NON-ZERO` (exit 0) if every line 0..1247 has a non-zero entry, else `head: ALL ZERO` or `head: PARTLY ZERO <list>` (exit 1).
- Also print `first_k`/`first_v` non-zero counts per layer (tests/ints.py:247-259; shapes settings.py:563-564).
- Correct S1-results.md:86 (note the 902c03fa/5adf39da difference). No change to tests/ (upstream file).

**(c) Commands:**
```
python3 spike/eq.py make-weights /tmp/eqw-a && python3 spike/eq.py weights /tmp/eqw-a > a.txt; echo $?
python3 spike/eq.py make-weights /tmp/eqw-b && python3 spike/eq.py weights /tmp/eqw-b > b.txt; echo $?
diff a.txt b.txt && echo DETERMINISTIC
python3 spike/eq.py weights out/eq0/provider/base/weights | diff - a.txt && echo SESSION-USES-THIS-TOY
```
- Expected: exit 0 twice; `head: NON-ZERO`; `DETERMINISTIC`; `SESSION-USES-THIS-TOY`. If the session's base weights differ, the session was made in a process that drew from `ints.random` first: stop and report.
- **Negative control 1:** `python3 spike/eq.py make-weights /tmp/eqw-z --zero-head && python3 spike/eq.py weights /tmp/eqw-z; echo $?`. Expected: `head: ALL ZERO`, exit 1.
- **Negative control 2** (after EQ-2 exists): a 1-turn dev session with the zero-head weights (`SPIKE_WEIGHTS=/tmp/eqw-z`, a dev-only override in `Provider.weights`) and plain1. `spike/eq.py compare --dev` must exit 2 with `degenerate head logits`.

**(d) Evidence** in `EQ-1/`: `a.txt`, `b.txt`, the diff output, `zero-head.txt`, `RUN.md`.

**(e)** Depends on nothing. **Stop:** non-determinism. **Effort:** about 2 agent-hours; host minutes.

---

### EQ-2 The comparator: every call occurrence, every tensor, controls

**(a) Current behaviour.** See EQ-0 (a). Further gaps:
- The role whitelist (:724) misses norm roles other than `x`/`features` and every `*_sum`.
- A tensor whose reshape fails is "skipped" (:734-736).
- Raw logits are compared as bytes, and the head calls' line split differs between a 64-row and a 64t-row program (ends/rules.py:376-389).
- There is no precondition on weights, verification or keys.

**(b) Required change.**
- Write `spike/eq.py` per §I-3 to §I-5, with the (call, role) → layout table in the file and its docstring stating the head-call assembly rule.
- Freeze `spike/eq-expected.txt`: the sorted mandatory keys of a 3-turn legacy session. Later runs exit 2 if the mandatory set differs, unless the file is updated in the same commit with a reason line.
- Replace the body of `compare()` (session.py:718-749) with the wrapper from §I-5.

**Invariants:**
- No silent skips: every key in either program appears in `tensors` or `not_compared` with a reason.
- Mandatory keys must be in both programs.
- Row 0 and the question rows are compared.

**(c) Commands** (on EQ-0's `out/eq0` or, if RK-7 is present, a real-key 3-turn legacy session `out/eq2`):
```
python3 spike/eq.py list out/eq2/provider/<sid>/t3/plan > list-t3.tsv
python3 spike/eq.py list out/eq2/provider/<sid>/plain3/plan > list-plain3.tsv
python3 spike/eq.py compare --out out/eq2 --t 2; echo exit=$?
python3 spike/eq.py compare --out out/eq2 --t 3; echo exit=$?
```
- Expected: exit 0, and the last line `EQ RESULT session=legacy t=3 keys=real: ALL BIT-EQUAL (…)`.
- `list` shows `ints_norm` occ 0 and occ 1 in every `layer{i}` tag.
- The mandatory count is printed and frozen. It is at least 39 + 4 (the 4 outer norms × their roles; exact number **UNKNOWN** until `list` runs).

**Negative controls.** Each control is on a fresh copy of the incremental plan dir; the original is never edited:

```
cp -r <t3 plan> /tmp/eqn/t3 && python3 spike/eq.py inject /tmp/eqn/t3/0/replay --line L --role R --copy 0 --index I --delta 1
python3 spike/eq.py compare --inc /tmp/eqn/t3 --plain <plain3 plan> --map map3.json --dev; echo exit=$?
```

| # | injected 1-ulp change (+1 in the decoded value; for `field`, +1 mod p) | expected report |
|-|-|-|
| N1 | `layer0 ints_project k`, row 1, column 0 | exit 1; exactly 1 DIFFERENT key (that one), n=1, `row_inc=1 row_plain=P_3+1 col=0` |
| N2 | `layer3 ints_norm` occ 1 `x` (final norm), row c_3 (last text row) | exit 1; exactly that key, n=1, at that row |
| N3 | head logits, a reply row, the first token of the vocabulary | exit 1; exactly the assembled head-logits key, n=1 (this proves the assembly rule) |
| N4 | `layer2 ints_project v`, **row 0** | exit 1; exactly that key at `row_inc=0 row_plain=0` |
| N5 | `layer1 ints_attend mix`, a question row (c_3 + 2) | exit 1; exactly that key at `row_inc=c_3+2 row_plain=P_3+c_3+2` |
| N6 | `layer0 ints_project k`, a **padding** row (c_3+q+1) | exit 0 (padding is excluded and listed in `map.excluded_inc`) |
| N7 | delete the replay file of `layer1 ints_output out` | exit 2, `missing … layer1 … ints_output|out` |
| N8 | `--inc` and `--plain` the same path | exit 2, `same run on both sides` |
| N9 | the map shifted by one row (`pairs[i][1] += 1` for i ≥ 1) | exit 1; the first DIFFERENT key is the embedding norm at row_inc=1 |
| N10 | plain3 of **another** session (`out/eq2b`, another table seed) | exit 1; every mandatory key differs on rows ≥ 1; **row 0 equal in every key** (same start token, position 0) |

The injection mutates the decoded integer and re-encodes it with `cpu/calls.py encode` (calls.py:34-…), so the digit layout stays valid.

**(d) Evidence** in `EQ-2/`:
- `list-t3.tsv`, `list-plain3.tsv`;
- `eq-expected.txt`;
- `report-t2/`, `report-t3/`;
- `controls/N1..N10/` (each with the inject command, `report.txt`, exit code);
- `RUN.md`.

**(e)** Depends on EQ-0 (runs) and EQ-1. **Unknown:** the head-call assembly rule; whether `buf` lines carry axes (then the layout table can be checked against them). **Stop:** a mandatory key exists on only one side for a reason that isn't a layout bug (report it; it may be a semantic difference); any control fails. **Effort:** about 1 agent-day; host 0 (reuses EQ-0's runs).

---

### EQ-3 Turn layout: uneven lengths, per-stack text rows, one P

**(a) Current behaviour.**
- Constants `C`, `REAL = C - 3`, `TEXT = REAL - 1` are the same for every turn (session.py:52-54; `SPIKE_C` changes C for all turns).
- `real` is one number applied to **every** past stack:
  - `past_hidden(spans, past, real)` (functions/ints/session.py:65-67), called at rules.py:393;
  - model.py:249-250 `gaps = … (np.arange(32 * x[1]) >= real) …` for every x in past.
- With uneven turns, a past turn's text rows beyond the current turn's `real` would be hidden, and a past turn's question rows inside it shown. Both break equality.
- `description()` uses P = 1 + 60(t−1) (:139); the record uses 60(t−1) (:151).
- Plain uses `C * t` rows (:419, :545). `write_kv` masks rows 1..REAL−1 and reshapes by C (:615-619).

**(b) Required change.**
- `spike/session.py`:
  - load the turn table (§I-1); `prompt(t)` and `text(t)` from it;
  - `request()` takes the reply;
  - `description()` uses P_t;
  - `session_record()` builds record v2 (§I-2) with O_t, P_t, `real = n_t`, and past entries `[name, R_s/32, frame, [[1, n_s]]]`;
  - `Provider.turn` and `Client.turn` plan with `positions = R_t` (:392, :513);
  - `Provider.plain` and `Client.plain` with `L_t` (:419, :545);
  - `write_kv` reshapes `(CARDS, 2, R_t, -1)` and masks rows 1..n_t−1;
  - delete C/REAL/TEXT.
- `functions/ints/session.py`: `checked()` per §I-2. `past_hidden(spans, past)` hides keys outside each stack's own ranges and row 0. `export_mask` is unchanged (rows 1..real−1).
- `functions/ints/model.py:249-250`: `gaps` from each stack's ranges.
- `functions/ints/rules.py:393`: `session.past_hidden(spans, kv["past"])`.
- **Invariants:**
  - Σ R_s = O_t;
  - each past stack hides row 0 and every row outside its ranges;
  - the export mask is 1 exactly on rows 1..c_t of the session's (card, slot);
  - planner and model derive their masks from the same function.

**(c) Commands:**
```
python3 spike/eq.py selftest-layout; echo exit=$?
```
Expected: exit 0, printing these checks:
- (i) for `legacy.json`, v2 `past_hidden` and model `gaps` equal v1's arrays at t = 2, 3;
- (ii) for `U.json` (EQ-6), each turn's export row count = c_t, and hidden rows = complement of `[[1, n_s]]` per stack;
- (iii) `checked()` raises on each bad record: 3-field entry, range including row 0, overlapping ranges, Σ spans ≠ offset, real > positions − q, offset + positions = 8192 — each with its message.

Then a 2-turn smoke session with table `U2.json` = turns {13, 4}, {25, 4} (c = 17, 29; R = 32, 64; P_2 = 17):
```
nice -n 10 python3 spike/session.py turn out/eq3 1 --turns spike/turns/U2.json   # then 2
nice -n 10 python3 spike/session.py plain out/eq3 2 --turns spike/turns/U2.json
python3 spike/eq.py compare --out out/eq3 --t 2; echo exit=$?
```
Expected: both turns ACCEPTS; exit 0 and ALL BIT-EQUAL.

**Negative control:** the same turn 2 with the v1 single-`real` behaviour (`--fault one-real`: past ranges := `[[1, n_t]]` of the current turn, i.e. [[1, 30]] for a 17-text stack) and `--replay-only`. Expected: compare exit 1. The first DIFFERENT key is `layer0 … ints_attend mix` at a row ≥ 1; every layer-0 `ints_project` key is equal.

**(d) Evidence** in `EQ-3/`: `selftest.txt`, `RUN.md`, `report-t2/`, `fault-one-real/report.txt`, and the diff of the four files.

**(e)** Depends on EQ-2. **Unknown:** whether planning per turn length changes anything beyond config (check: the program header differs only in `config`; record a `diff` of two headers). **Stop:** any self-test fails; the smoke turn's client rejects. **Effort:** about 1 agent-day; host about 30 min.

---

### EQ-4 Position 0 and the start token

**(a) Current behaviour.**
- R3 layout: row 0 of every turn is session position 0. Its k, v are replaced by `first_k`/`first_v`:
  - model: spike model.py:210-212 / upstream :211;
  - rules: spike rules.py:854 `sums[name] = self.not_first * sums[name] + scale * self.first * firsts[name]` / upstream :792;
  - masks `first`/`not_first`: spike :360-361 / upstream :354-355.
- Its RoPE row is index 0 (spike rules.py:220 `take([0, *range(offset + 1, offset + positions)])`).
- Each turn's request starts with token 5 (session.py:112-115). Plain starts with 5 (:418).
- The start check is per request on its token 0:
  - verifier/src/requests.rs:240 `ensure!(line.or("start", x(0)) == x(0), "request {} starts with a wrong token", …)`;
  - spec ENDS.md:27 (`x_0 = start if that is given`);
  - start comes from rules.py:460 `{"start": START} | … | words`, the toy's `start_token = 5` (toy.constraints:3) via settings words.
- Past stacks hide their row 0 (functions/ints/session.py:67 `… or 32 * r + key == 0`; model.py:250).
- **Consequence:** under R3, the per-request check at token 0 *is* a check at absolute position 0, because every turn's row 0 is position 0. The brief's "workaround" (token 5 at the head of every turn's prompt) is what R3 requires, not a hack. R5's "start-token check only at absolute position 0" was written for a layout in which turn rows begin with text. The Lean side agrees: `blockKV_zero` (TurnEquiv.lean:301) is why row 0's k, v may come from the weights in every turn.
- The only cost is one extra row per turn, and recomputing row 0's tensors.

**(b) Required change** depends on owner question **Q1**:
- **Option A (recommended: FlashProve 2's own nested chats also begin every turn's request at the slot's position 0 with the start token, ENDS.md:146-152, and keep the verifier's per-request check unchanged):**
  - No semantic change. Rename the "workaround" in docstrings (session.py:5-7, :112-121; functions/ints/session.py:13-16) to "row 0 is the session's position 0 (R3), whose token is the start token".
  - Correct R5's text in `docs/design/kv-layer-fp2.md` §9 R5 with a dated note (lead edits it, EQ proposes the wording).
  - Tests below.
- **Option B (rows begin at text for t ≥ 2):**
  - `first` masks all-zero for t ≥ 2 (rules.py:360-361; model.py:210-212 guarded by the record);
  - position 0's k, v become one extra key column from `first_k`/`first_v` in `weigh` (rules.py:989-…) and `attend` (model.py:233-…);
  - RoPE rows P_t+1.. from row 0;
  - the verifier's check at requests.rs:240 and ENDS.md:27 take a public per-request "continues" flag that skips `x_0 = start`. That is a change to FlashProve 2's verifier, spec and kernel-verifier counterpart, so CC and AP must re-review it.
  - Under B, EQ-4 becomes its own spec round; it isn't specified further here.

**(c) Commands (Option A):**
- **P0-1, row 0 is compared and equal:** part of every EQ-2/EQ-6 report. Check `report.json` for `row_inc=0` coverage: `jq '.map.pairs[0]' == [0,0]`, and N4 of EQ-2 shows a row-0 difference is caught.
- **P0-2, the start check rejects a wrong row-0 token.** `python3 spike/session.py turn out/eq4 1 --fault start-6` (the provider's request for turn 1 has prompt `[6, …]`; the client's record has 5). Expected: the provider's run or the client reports `request 0 starts with a wrong token` (requests.rs:240), and the client says REJECTS. Record which side stops first. This is a negative control: the run must not be accepted.
- **P0-3, row 0 is the same in every turn.** For every turn t of EQ-6's session L, every mandatory key at row 0 of turn t equals plain_t's row 0 and turn 1's row 0. `spike/eq.py compare --row0-across OUT` compares row 0 of turns 1..T pairwise; expected exit 0.

**(d) Evidence** in `EQ-4/`: `RUN.md`, `p0-2.log`, `p0-3/report.txt`, and the docstring diff.

**(e)** Depends on EQ-2, EQ-3, and Q1. **Stop:** P0-2 is accepted (the check doesn't hold at row 0); P0-3 differs. **Effort (A):** about 0.5 agent-day; host about 15 min.

---

### EQ-5 Prefix-relative semantics: one targeted test each

Each semantic rule of R5 (design §9 R5) gets (i) a static check that the program's public tables are the plain run's at mapped positions, (ii) an end-to-end fault run whose report must show the expected first difference, and (iii) the honest equality from EQ-6.

Faults are set through record v2's `"fault"` key (§I-2). The planner (rules.py) and the model (model.py) both read the record, so a faulty provider still proves under `--check`. That shows a valid proof doesn't by itself mean equality. The client, planning from the honest record, should REJECT; that outcome is recorded too.

| rule | where at 5adf39da | static check | fault (provider side) | expected report |
|-|-|-|-|-|
| **RoPE offset** P_t | rules.py:215, :220 (spike) / upstream :214 | `spike/eq.py rope --inc … --plain … --map …`: rows of config `cos`/`sin` equal at every pair, exit 0 | `rope+1`: `position := P_t + 1` | exit 1. The first DIFFERENT key is `q` (or `q_sum` after rotation) of the first layer with `settings.layers[i].rotary` true (**UNKNOWN which**; the report prints the flags from `settings.json`), at rows ≥ 1. Row 0 is equal. Non-rotary layers' projections are equal until the first rotary layer's output reaches them. |
| **first-token mask** at absolute position 0 only | rules.py:360-361, :854; model.py:210-212 | `first` public tensor in the program equals `[1, 0, …]` per slot (read the const line); exit 0 | `no-first`: `first := 0`, `not_first := 1` | exit 1. `k` and `v` of layer 0 differ at row 0 only; `mix` of layer 0 differs at every row ≥ 0 |
| **past rows hidden** (R2: row 0, question, padding of earlier turns) | functions/ints/session.py:65-67; rules.py:391-394; model.py:249-251 | `selftest-layout` (EQ-3) | `show-question`: each past range becomes `[[1, n_s + q]]` | exit 1. Layer 0 `ints_project` keys are equal; the first DIFFERENT key is layer 0 `mix` at every row of turn t ≥ 2. Turn 1 is equal (no past). |
| **stack order** | `past` order (session.py:149) | the client checks frames in order (session.py:519-521) | `swap-past` at t = 3: past = [kv2, kv1], positions unchanged | **Expected outcome UNKNOWN.** Attention is a sum over the key set in exact integers, and each key carries its own RoPE, so the tensors may be **equal**. If so, that is recorded as the finding "order is enforced by the chain (AP), not by the semantics". If DIFFERENT, record where. Informative, not a control. |
| **8,191-position cap / RoPE wrap** | functions/ints/session.py:41-42; rules.py:220 `take(…, mode="wrap")`; MOST_POSITIONS = 8191 (rules.py:164) | `selftest-layout` case offset + positions = 8192 → `ValueError("a session has at most 8,191 positions")` | n/a | the refusal message, exit ≠ 0, before any table is built (so the wrap can't act) |
| **chunk, warmth, segment indices** | refused: rules.py:216-217 `ValueError("a session's turns are for models without chunks")`; warmth only with `self.LONG` (rules.py:875-876) | a record plus settings with `chunk` → that ValueError | n/a | the refusal. The real tests are EQ-8. |

**Commands** (session `out/eq5` = table `legacy.json`, 3 turns, real keys, honest, plus fault runs of turn 2 or 3):
```
nice -n 10 python3 spike/session.py turn out/eq5 1 --turns spike/turns/legacy.json   # 2, 3; plain 2, 3
KVP_EQ_FAULTS=1 nice -n 10 python3 spike/session.py turn out/eq5 2 --fault rope+1        # full prove, client verdict logged
KVP_EQ_FAULTS=1 nice -n 10 python3 spike/session.py turn out/eq5 2 --fault no-first --replay-only
KVP_EQ_FAULTS=1 nice -n 10 python3 spike/session.py turn out/eq5 3 --fault show-question --replay-only
KVP_EQ_FAULTS=1 nice -n 10 python3 spike/session.py turn out/eq5 3 --fault swap-past --replay-only
python3 spike/eq.py compare --inc <t2.fault-rope+1 plan> --plain <plain2 plan> --map map2.json --dev; echo exit=$?
… (one compare per fault)
```
- Expected: as in the table. For `rope+1` with a full prove, also: the prover finishes (exit 0, `--check` passes) and the client REJECTS. If the client ACCEPTS, **stop**: the client doesn't pin RoPE, which is a soundness finding (report to the lead and to AP).
- Fault runs never touch `OUT/provider/sessions/*.json` and never create a key under the session's real key folder (scratch keys only, as `tamper` does, session.py:399).

**(d) Evidence** in `EQ-5/`: per rule, `static.txt`, `fault-<name>/report.txt`, `fault-<name>/client.txt`, the exact record JSON used (`FP2_KV` as passed), and `RUN.md`.

**(e)** Depends on EQ-3. **Unknown:** which toy layers are rotary; the swap-past outcome. **Stop:** any fault yields exit 0 except swap-past (the comparator or the semantics is blind there); `rope+1` is accepted by the client. **Effort:** about 1 agent-day; host about 1.5 h (1 full prove plus 3 replay-only runs plus the 3-turn honest session).

---

### EQ-6 Edge-case sessions, each its own test, every turn compared

Three tables, each its own test and evidence folder. For **every** t of each session, the steps are:
1. turn t proved, client ACCEPTS;
2. plain_t proved, client ACCEPTS;
3. `spike/eq.py compare --out OUT --t t` exits 0 with ALL BIT-EQUAL;
4. `spike/eq.py compare … --against-final T` exits 0 (text rows of turn t against the last plain).

| table | turns (prompt text, reply) → c_t | R_t | P_t | L_t (plain_t key) | what it exercises |
|-|-|-|-|-|-|
| **U** (`U.json`, seed 2000) | (56,4)→60, (13,4)→17, (24,4)→28, (25,4)→29, (41,4)→45, (89,4)→93 | 64, 32, 32, 64, 64, 128 | 0, 60, 77, 105, 134, 179 | 64, 96, 128, 160, 192, 288 | non-32-aligned c; c = 28 fills 32 rows exactly (1 + 28 + 3 = 32); c = 29 spills into a second span; a 128-row turn |
| **S** (`S.json`, seed 3000) | (2,1)→3, (0,1)→1, (56,4)→60, (1,1)→2, (0,1)→1, (2,1)→3 | 32, 32, 64, 32, 32, 32 | 0, 3, 4, 64, 66, 67 | 32, 32, 96, 96, 96, 96 | 1-, 2- and 3-token turns, a short first turn, short after long; a turn whose prompt is the start token alone |
| **L** (`L.json`, seed 4000) | (56,4)→60, (9,4)→13, (27,4)→31, (1,1)→2, (73,4)→77, (24,4)→28, (25,4)→29, (1,4)→5, (56,4)→60, (0,1)→1, (36,4)→40, (91,4)→95 | 64, 32, 64, 32, 96, 32, 64, 32, 64, 32, 64, 128 | 0, 60, 73, 104, 106, 183, 211, 240, 245, 305, 306, 346 | 64, 96, 128, 128, 192, 224, 256, 256, 320, 320, 352, 448 | 12 turns; turn 12 reads 11 stacks (offset 576 rows) |

**Commands (U; S and L alike):**
```
for t in 1 2 3 4 5 6; do
  nice -n 10 python3 spike/session.py turn  out/eq6-U $t --turns spike/turns/U.json || break
  nice -n 10 python3 spike/session.py plain out/eq6-U $t --turns spike/turns/U.json || break
  python3 spike/eq.py compare --out out/eq6-U --t $t; echo "t=$t exit=$?"
  python3 spike/eq.py compare --out out/eq6-U --t $t --against-final 6 --report out/eq6-U/eq/final-t$t   # after plain6 exists
done
```
- Expected per t: `turn t: client ACCEPTS`, `plain t: client ACCEPTS`, and `EQ RESULT session=U t=<t> keys=real: ALL BIT-EQUAL (…)`, exit 0.
- **Negative control per session** (`--replay-only`, `rope+1`):
  - U at t = 4 (first turn after the exact 32-row fill);
  - S at t = 2 (c = 1);
  - L at t = 12 (11 past stacks).
  - Each: compare exit 1 with the first DIFFERENT key as in EQ-5's `rope+1` row.
- **Determinism control (L only):** prove turn 3 of L a second time into `out/eq6-L-again` (same table, new client nonce). `spike/eq.py compare --inc <L t3> --plain <L-again t3> --map identity` exits 0. Stack names and keys differ; tensors may not.

**Stop conditions:**
- If `cpu/batches.py` or the verifier refuses a turn of S with prompt text 0 (request prompt `[5]`, reply 1 token), record the exact refusal line. Replace that turn with (1,1) → c = 2, state it in the report, and add it to owner question Q6. Don't relax the verifier.
- Any NOT EQUAL: stop the session, keep everything, report the first DIFFERENT key. Don't continue to later turns.
- A turn the client rejects: stop.

**(d) Evidence** in `EQ-6/U/`, `EQ-6/S/`, `EQ-6/L/`: `RUN.md`, `times.jsonl`, `eq/t<t>/report.{json,txt}` and `eq/final-t<t>/report.txt` for every t, `control/report.txt`, `determinism/report.txt` (L), and `client-session.json`.

**(e)** Depends on EQ-3, EQ-4 (Option A) and EQ-5, and RK-7 for evidence.
- **Unknown:** prove and plain times at 128 to 448 rows and 11 past stacks. Basis: S1 turn ≈ witness 165–176 s + prove 160–172 s at 64 rows, ≤ 1 past stack, test keys; plain2 196.8 s.
- Estimate (projection): U about 2 h, S about 1.5 h, L about 4–6 h of host time.
- **Effort:** about 0.5 agent-day plus host time, run in the background, one prover at a time under the lock.

---

### EQ-7 Reads of merged commitments (blocked: Flat Tax merging)

**(a) Current behaviour:** no merge code on `spike/S1`. B5's merge code exists in another tree and has never run (PROJECT.md "Paused"; HT-10b).

**(b) Required change** (once FT delivers a merge of stacks C_a ‖ C_b → C_m with a proof):
- A merged past entry in record v2 is `[name_m, spans_a + spans_b, frame_m, ranges_a ++ (ranges_b shifted by 32·spans_a)]`. Nothing else in EQ's code changes.
- Merges sit before and after the turns at which a 2-level Bentley–Saxe policy merges. The exact schedule comes from FT's spec.

**(c) Commands:** table `LM.json` = L.json; merges after turns 2, 4 and 8 per the FT policy. For every t: as EQ-6, plus `spike/eq.py compare --inc <LM t> --plain <L t (EQ-6)> --map identity` exits 0 (merged vs unmerged incremental, same text: identical tensors).
- **Negative control:** merged ranges shifted by one row (`--fault merged-shift`, replay-only). Expected exit 1, first difference layer 0 `mix`, rows ≥ 1 of the next turn.

**(d) Evidence** in `EQ-7/`. **(e)** Depends on FT's merge sub-milestone and EQ-6 L. **Effort:** about 1 agent-day after FT; host about 5 h.

---

### EQ-8 Crossing chunk boundaries (blocked: EQ-8a feasibility, owner Q2)

**(a) Current behaviour and FlashProve 2's rules.**
- Sessions refuse chunked settings and the long function (rules.py:216-217) and anything past 8,191 positions (functions/ints/session.py:41-42).
- FlashProve 2's rules past a chunk (FUNCTION.md:71-81), for a chunk of 8,192 positions cut into segments of `keys` positions:
  - a rotary layer "sees its own chunk, and counts positions from the chunk's start. Only the request's first token has k and v of its own";
  - a global layer scales late queries by `warmth[(position + 1) div chunk]`;
  - each segment a query sees gets a weight from its best key's distance to the row's top (`e`, `G = weights[e]`);
  - "the rows of the request's first chunk take all their keys as one segment".
- The short function shuts row S = chunk − 1 (ENDS.md:131), so crossing needs the long function. The long function is "F for requests past 8,191 tokens … A request lies on all cards" (functions/planes/WHOLE.md:3-5; `whole.py` has its rules, exact class **UNKNOWN**).
- FlashProve 2 has toy-scale chunked tests:
  - `tests/long/whole.py` (`write(…, chunk=512, …)`, :35);
  - `tests/long/long_rooms.py:53-54` (chunk 384, lengths straddling it);
  - `tests/long/long_row.py:28-29` (chunk = the toy's positions);
  - `examples/toy.py --long` (toy.py:3-8).

**EQ-8a (feasibility and design, no code).** Write `docs/spike/eq-chunks.md` stating, for a turn at absolute positions P_t+1..P_t+c_t+q:
- (i) the chunk index of each row and key = ⌊position / chunk⌋;
- (ii) the rotary angle index = position mod chunk;
- (iii) the warmth index = (position + 1) div chunk;
- (iv) segment membership of each past key by absolute position, and the "first chunk is one segment" rule;
- (v) first_k/first_v only at absolute 0 (not at chunk starts, FUNCTION.md:76);
- (vi) the shut row;
- (vii) whether the long function's "a request lies on all cards" layout (WHOLE.md:7-10) can host a turn with past stacks, and which of `make_axes`/`session_axes`/`weigh` equivalents in whole.py must change, with file:line;
- (viii) memory and time on the 30 GB host for the smallest two-chunk toy (measure FlashProve 2's own `examples/toy.py --long` once, under the lock).
- Deliverable: the doc, plus a go/no-go recommendation for EQ-8b with an effort estimate.

**EQ-8b (if go).** Implement on the long function at toy scale with chunk K (Q2: K = 512 recommended, as `tests/long/whole.py`'s default; or K = 8,192 on Big Iron only). Session **C** (K = 512):

| turn | c_t (prompt, reply) | text positions | question positions | crosses |
|-|-|-|-|-|
| 1 | 508 (504, 4) | 1..508 | 509..511 | question ends at the chunk's last position 511 |
| 2 | 4 (3, 1) | 509..512 | 513..515 | text straddles 511/512 |
| 3 | 1 (0, 1) | 513 | 514..516 | a 1-token turn just past the boundary |
| 4 | 510 (506, 4) | 514..1023 | 1024..1026 | the question straddles into chunk 2 |
| 5 | 3 (2, 1) | 1024..1026 | 1027..1029 | a turn starting at chunk 2's start |

- Tests per t: as EQ-6.
- Fault controls:
  - `chunk-rel` (chunk index from turn-relative positions) → expected first difference at the first rotary layer's q/k for rows past the boundary;
  - `warmth-rel` → global layers' q at rows past the boundary;
  - `segment-rel` (segments counted from the turn's start) → `mix` of global layers.
- Static checks: `eq.py rope` and a `warmth` analogue on the program's public tables.

**(d) Evidence** in `EQ-8/`. **(e)** Depends on EQ-6 and Q2; for K = 8,192, Big Iron. **Effort:** EQ-8a about 1–2 agent-days; EQ-8b **UNKNOWN** until EQ-8a.

---

### EQ-9 Safeguards match the whole conversation (lower priority)

#### EQ-9a Read, write down, explain (no code)

Read `spec/ENDS.md` §6 (:101-141), §7 Chats (:143-154), §10 (:183-207), `guide/safeguards.md` (:12-22), and `functions/ends/safeguard.py`. Write `docs/spike/eq-safeguards.md` with, **for one request**, the exact computation of each bit, with file:line, using these facts as the starting skeleton (verify each):

- **Question:** the q question tokens follow the reply in the same pass, at rows n .. n+q−1, "so it moves no earlier row" (ENDS.md:108). Marks: `text + asks[0] = back(text) + (1 at a start)`, `asks[i] = back(asks[i−1])`; the client puts the question q + 1 rows after its last judged row (:123-127). Toy: `Question(length = 3, expect = 9)` (toy.constraints:5), tokens `[3, 1, 4]` (tests/row.py:442 via `[3, 1, 4][: guard["question"]]`).
- **Probes:**
  - level = Σ over all layers and the head of the normed input × the probe's line;
  - a row is a hit if the levels in the window ending there reach the threshold;
  - "windows stop at the request's start" (:108);
  - pools `any`/`last`/`mean`/`question` (:112-113);
  - default `window = 1`, `pools = ("question",)` (safeguard.py:38-41);
  - toy: `pool = after_question` (toy.constraints:4).
- **unclear (bit J):** the all-clear word isn't the first largest logit at row n + q − 1 (:114, :133).
- **saturated (bit J+1):** a row under n + q (under n with `unasked`, :206) met a listed cap or a counting clamp (:115, :119-121). Clamps count "on another row than that of start" (:121).
- **Patterns:**
  - an automaton of 64 states, step = next state + 64 if a match ends within the token, − 128 if one ends should the text end behind it, counted "at the last row of the prompt and of the reply" (:106);
  - prompt and reply bits (:116);
  - "The state is back(the step's low six bits), but 0 at the reply's first row" (:129).
- **piece:** from the seed (:117).
- **FlashProve 2's own chats** (nested layout, toys only, :143-154): "A safeguard's back() goes on through the ancestors … windows and pools count them. Only the judged marks start afresh … Each pattern runs a second time without a restart, for the prompt. Scores and bits are those that the request would get alone." **This is FlashProve 2's definition of whole-conversation bits, and EQ-9 adopts it as the target** (guarantees principle: match FlashProve 2).
- **Explain the s2 observation.** In s2 (902c03fa, zero head) `head/safeguard logits` differed at rows 2, 31, 34, 63 (S1-results.md:86). Reproduce on EQ-0/EQ-2's run, using the I-3 assembly, not session.py:732's reshape. Then trace the cause to code. Candidates, each to be confirmed or ruled out with evidence:
  - (1) the head calls' slot grouping (`at_once`/`few`, ends/rules.py:376-389) made the old reshape compare different rows;
  - (2) probe windows stopping at the request's start;
  - (3) a request-relative row index (the noise uses `u32 t`, the row in the request, ENDS.md:37, but temperature is 0 here, so noise × 0 = 0).
  - If none explains it: **UNKNOWN**, with the differing values saved.

**Expected corrections to the owner's working hypothesis** (EQ-9a confirms or refutes each):
- **probe and unclear:** equal without carried state *if* the probe's window ≤ the turn's own rows and its pool is `question`/`last`. The question rows sit at the same session positions (§Notation) and attend over the full conversation through the committed KV. Pools `any`/`mean` and longer windows need carried state (hit count; sum and count of levels; the last window − 1 levels of text rows).
- **saturated:** the OR of the per-turn bits **over-approximates**. Turn s < t's own bit includes turn s's question rows, which don't exist in plain_t. The whole-conversation bit at turn t is OR_{s<t} sat_text(s) ∨ sat_all(t), where sat_text(s) is over turn s's text rows only (rows 1..c_s; row 0 is the start row, excluded by :121). Each turn must therefore also produce sat_text(s) as carried state.
- **patterns:**
  - plain_t's **prompt** bit = a match anywhere in turns 1..t−1's prompts **and replies** plus turn t's prompt. Earlier replies are prompt text in the joined request.
  - This needs the automaton state after turn s's last text row plus a "matched so far" bit. The "− 128 if one ends should the text end behind it" adjustment must be counted only at the end of the whole prompt, not at intermediate turn ends.
  - plain_t's **reply** bit restarts at the reply's first row (:129), so it equals turn t's own reply bit with no carry.

**Deliverable:** the document, the s2 explanation or UNKNOWN, and a per-bit table for the toy (`examples/toy.constraints:4-10`): equal-as-is / needs-carry (what state, how many bits) / impossible-without-design-change.

**Commands:**
```
python3 spike/eq.py compare --out out/eq2 --t 2 --classes safeguard --report out/eq9a/t2
```
- Plus the verifier's printed bits of each turn and plain run. The verifier prints them beside its YES (ENDS.md:41); grep them from the client logs.
- Expected: a table of bits per turn vs plain. Differences are explained in the doc.
- **Negative control:** none needed for a reading deliverable, but the s2-reproduction must also be run with an injected 1-ulp change on one safeguard key (EQ-2 style), to show the safeguard class is compared.

**(d) Evidence** in `EQ-9a/`. **(e)** Depends on EQ-2. **Stop:** none; it's reading. **Effort:** about 1 agent-day.

#### EQ-9b Design of carried safeguard state (design note, lead review)

For each bit marked needs-carry, specify:
- the state;
- its encoding;
- where it is committed (owner question Q3);
- how the next turn opens it inside its batch (as past KV is opened, design §3.2), so the state isn't in the clear and is bound to the chain;
- the per-turn verifier change (the bit the client checks at turn t is the whole-conversation bit);
- how it interacts with R2 (non-token rows of C_t are 0).

The design must match FlashProve 2's nested-chat semantics (ENDS.md:152) and say where it can't. **Effort:** about 1 agent-day plus review.

#### EQ-9c Implement and test (after the EQ-9b review)

- Tests: sessions U and L, every t, compare the verifier's revealed bits of turn t with plain_t's. Expected: equal for every bit.
- Crafted cases (dev only, using the toy's known pattern tables and embedding rows):
  - (i) a pattern match that straddles a turn boundary (prompt bit set at turn t in both);
  - (ii) a saturating text row in turn 1 (saturated set at every later turn in both);
  - (iii) a saturating **question** row in turn 1 only (saturated set at turn 1, **not** at turn 2, in both).
- Negative control: carry disabled (`--fault no-sg-carry`) → case (i) and (ii) bits differ from plain.
- **Effort UNKNOWN** until EQ-9b.

---

### EQ-10 The real small model on the H100 (Big Iron dependency)

**(a) Current behaviour:** no GPU session exists. BI-1 (GPU attention reading past KV, bit-equal to the CPU reference) is in progress. cpu/TRACE.md:49 says the replay files "stay, so the GPU prover can replay them under the test keys". Whether the GPU prover can **dump** the tensors it computes itself is **UNKNOWN**: find out from `build/prove`'s options and BI-1's kernel interface.

**(b) The exact comparison:**
- Model and host: the real small model chosen in BI-4 (PROJECT.md decisions: the smallest FlashProve 2-supported model that fits one H100, MoE preferred), on BI-3's single-H100 route, under real keys.
- Sessions: `legacy`-shaped (3 turns) and **S**, with token ids drawn from the model's vocabulary in place of 10..999 (same seeds; the range becomes 10..vocab−1 minus the control tokens). For every t: the incremental turn and plain_t (naive re-proving on the GPU, same build).
- Compare with `spike/eq.py compare` on the GPU dumps, with the §I-3 tensor classes for that model's layers (count from `list`). Expected: exit 0 at every t.
- Cross-check, if feasible: the CPU model's replay (`functions/ints/model.py`) of turn 1 vs the GPU dump of turn 1 (exit 0). That ties the GPU tensors to F.
- Negative control: one injected 1-ulp change in a GPU dump (EQ-2 N1 style).

**(d) Evidence** in `EQ-10/` (plus BI's). **(e)** Depends on BI-1, BI-3, BI-4 and EQ-2. **Effort:** belongs to BI's budget.

---

### EQ-11 Audit and NONREGRESSION row 14

- The independent auditor reruns `spike/eq.py compare` on every EQ-6 evidence folder from the saved plans (read-only), checks commits, keys and client verdicts, and marks row 14 **verified** for the toy sessions U, S and L.
- The auditor rewrites row 14's requirement to "per-layer tensors (§I-3 mandatory set), every row of every turn, against plain_t".
- Safeguard bits, merged reads, chunk crossing and the real model stay listed as **open** until EQ-9c, EQ-7, EQ-8 and EQ-10.
- S1-results.md §2.2 is corrected (stale "zero head"; "final-layer stream" mislabel per row 14).

## Evidence index

All paths are under `$SPIKE/docs/spike/evidence/`.

| ID | folder | must contain |
|-|-|-|
| EQ-0 | `EQ-0/` | RUN.md, compare2/3.txt, binaries.sha256, times.jsonl, keys.txt, inventory.txt |
| EQ-1 | `EQ-1/` | a.txt, b.txt, diff, zero-head.txt, RUN.md |
| EQ-2 | `EQ-2/` | list-t3.tsv, list-plain3.tsv, eq-expected.txt, report-t2/, report-t3/, controls/N1..N10/, RUN.md |
| EQ-3 | `EQ-3/` | selftest.txt, report-t2/, fault-one-real/, RUN.md |
| EQ-4 | `EQ-4/` | p0-2.log, p0-3/, docstring diff, RUN.md |
| EQ-5 | `EQ-5/<rule>/` | static.txt, fault-<name>/report.txt, client.txt, record JSON, RUN.md |
| EQ-6 | `EQ-6/{U,S,L}/` | eq/t<t>/report.{json,txt} for every t, eq/final-t<t>/, control/, determinism/ (L), times.jsonl, RUN.md |
| EQ-7 | `EQ-7/` | as EQ-6, plus merged-vs-unmerged reports |
| EQ-8 | `EQ-8/` | eq-chunks.md (8a), then as EQ-6 for session C |
| EQ-9 | `EQ-9a/`, `EQ-9c/` | eq-safeguards.md, bit tables, s2 explanation; then per-bit reports |
| EQ-10 | `EQ-10/` | GPU dumps' reports, cross-check |
| EQ-11 | `EQ-11/` | auditor's rerun log, NONREGRESSION diff |

## Open issues and UNKNOWNs

1. **The head-call assembly rule** (ends/rules.py:376-401). *Find out:* EQ-2 reads `head_args` and checks it with control N3.
2. **Exact tag strings and the mandatory count.** *Find out:* `spike/eq.py list` (EQ-2).
3. **Which toy layers are rotary.** *Find out:* `settings.json` `layers[i].rotary` (EQ-5 prints it).
4. **Whether `cpu/prove` at 5adf39da accepts `--test-keys` with kv stacks.** *Find out:* EQ-0's dev run.
5. **Whether a 1-token prompt (`[5]`) plus a 1-token reply is a valid request.** *Find out:* EQ-6 S turn 2. Fallback rule stated there.
6. **Prove and plain times at 128–448 rows and 11 past stacks.** *Find out:* EQ-6. The estimates here are projections.
7. **The swap-past outcome** (EQ-5). It may be equal by permutation invariance.
8. **The cause of s2's safeguard differences.** *Find out:* EQ-9a.
9. **Whether the long function can host a turn with past stacks, and its memory on the 30 GB host.** *Find out:* EQ-8a.
10. **Whether the GPU prover can dump its own tensors.** *Find out:* EQ-10 (a).
11. **The toy safeguard's probe window.** The default is 1 (safeguard.py:38), but the toy's private settings may differ. *Find out:* EQ-9a, from the safeguard stack's settings.
12. **`buf` lines may not carry axes.** Then the per-token table in eq.py is the only classifier. *Find out:* EQ-2 `list`.
13. **Not compared by design:** the tiled attention tables (`scores`, `P`, …). See Q5.

## Decisions the owner must make

- **Q1. Position 0 and the start token** (EQ-4). Every turn now begins with a copy of the conversation's first position (the start token), because that position's keys and values come from the weights.
  - **A (recommended):** keep it. Then the "start token only at position 0" rule already holds, since each turn's first row *is* position 0. This is how FlashProve 2's own chat layout works too. It costs one row per turn.
  - **B:** later turns start directly with text. That saves the row, but changes FlashProve 2's verifier check and spec (a "this request continues" flag) and needs a new spec round.
- **Q2. Chunk crossing on the CPU** (EQ-8). FlashProve 2's real boundary is at 8,192 positions, which is too big for the CPU host in a session.
  - **A (recommended):** test crossing on a toy with small chunks (512 positions, as FlashProve 2's own long-text toy tests do), and do the true 8,192 crossing on the H100 in Big Iron.
  - **B:** only test at 8,192, on the H100.
- **Q3. Where carried safeguard state lives** (EQ-9b; can wait for EQ-9a). To match FlashProve 2's chat behaviour, some safeguard state must pass from turn to turn (pattern state, "matched so far", "saturated in text rows"). It can't be sent in the clear.
  - **A:** a few extra committed rows in each turn's KV commitment.
  - **B:** a tiny separate commitment per turn.
  - Recommendation deferred to EQ-9b's design.
- **Q4. Naive re-proving runs** (EQ-6).
  - **A (recommended):** fully prove and verify every plain_t, so the reference tensors are proven to be FlashProve 2's.
  - **B:** only compute them (faster, about half the host time), and prove just the final plain.
- **Q5. The attention weight tables** (each query's weight on each key). The owner's list doesn't name them. They're laid out differently in the two runs.
  - **A (recommended):** don't compare them. Equal attention outputs at every row already carry the claim.
  - **B:** add a comparison that un-tiles them, at about 1 extra agent-day.
- **Q6. The minimum turn.** If FlashProve 2 refuses a request whose prompt is only the start token, is a 2-token turn (1 prompt token + 1 reply token) an acceptable stand-in for "1-token turns"?
  - Recommended: yes, matching FlashProve 2's request rules rather than changing them.

## Done when

- **EQ-0 to EQ-6 are accepted, with real-key evidence** (RK-7):
  - sessions U, S and L are ALL BIT-EQUAL at every turn on the mandatory set;
  - every negative control behaves as specified;
  - dev (test-key) reports exist only as supporting material.
- **EQ-11** marks NONREGRESSION row 14 **verified** for the toy, with the restated requirement.
- **EQ-9a** is delivered. EQ-9b/9c are accepted or explicitly deferred by the owner.
- EQ-7, EQ-8 and EQ-10 are each accepted, or listed as open in row 14 with their blocking milestone.
- The paper and any public text claim only what row 14 says is verified.

## Owner review (Q&A, 2026-12-19)

- **Q1 Start token:** option A, keep position 0 in every turn, as FlashProve 2's nested chats do. The start-token rule already holds, with no verifier change, at a cost of one row per turn. The owner left this to the lead because it is not consequential for the claims.
- **Q2 Chunk crossing:** option A, a small-chunk toy (chunk 512) on the CPU now (EQ-8), and the true 8,192 crossing on the H100 in Big Iron.
- **Q3 Carried safeguard state:** deferred to EQ-9a, as planned.
- **Q4 Naive re-proving baselines:** option A, fully prove and verify every plain run.
- **Q5 Attention weight tables:** option A, not compared directly; equal attention outputs carry the claim.
- **Q6 Minimum turn:** if FlashProve 2 refuses a 1-token turn, a 2-token turn is the accepted stand-in.
- **EQ dependency on RK:** "RK-7" means **RK-7**, the real-key session of at least 10 turns.
- **File ownership in `spike/session.py`:** RK and EQ both edit it. Before parallel dispatch, the lead assigns functions to each lane and records the split here and in `1-real-keys.md`.

# Milestone: Real Keys (RK)

**Status:** full-precision draft, 2026-12-19. Not dispatchable until the owner and the lead have reviewed this file and answered the questions in "Decisions still open" (end of file). Agents are dispatched to one sub-milestone ID (RK-1 … RK-10).

**Pinned code.** Every "current behavior" reference is to the spike tree `~/zk-inference/fp2-spike`, local branch `spike/S1`, commit **`5adf39da`** ("S1: pause snapshot for spec refinement"), unless it says "upstream". Upstream is the pristine FlashProve 2 tree `~/zk-inference/flashprove-v2-upstream` at **`c0b9013`** (in the spike's history as `c0b90132`). `git diff c0b90132 5adf39da -- cpu plan verifier functions/ints/small.py` is the complete list of what the spike changed in FlashProve 2's own files (25 files, +1509/−40 including the driver and docs). Line numbers were read by the spec author on 2026-12-19; an agent that finds a line moved must say so in its report, not silently re-target.

**Global rules.** `../RULES.md` applies in full. In particular: no `--test-keys` in any run that counts (rule 1); every prover call and every heavy build runs as `flock /tmp/kvprove-prove.lock nice -n 10 …` (rule 3); toy security parameters are stated wherever a toy result is quoted.

---

## 1. Goal

Per-turn KV commitments of a multi-turn session are made, booked and read under **real PRF keys** on FlashProve 2's CPU toy route:
- one key file and one ledger per (session, turn, generation) and per role (copy, first table);
- opaque public names and frames, with no session identifier in any file a client receives;
- two or more sessions live on one provider at the same time;
- a witness pass that books nothing;
- the KV commitment's row length as a public session parameter, with the narrow and the weights-length settings both working;
- a 3-turn session that proves end to end, with nothing but real keys.

## 2. Claim this milestone earns

**FlashProve 2 can host per-turn KV commitments under real keys**, at toy scale, on the CPU prover: every KV stack draws its salts, tails and pads from a fresh secret key of its own, each key's spent-randomness ledger lives in exactly one file and only grows, and a 3-turn session proves with no test key anywhere. This is the project's survival question (PROJECT.md, "Biggest open risks", 1).

What RK does **not** claim: that the client's acceptance is trustworthy (Clean Client, CC), that forgeries fail (Attack-Proof, AP), that nothing leaks (AP), bit-equality (EQ), any timing or tax (EX/FT), anything on the GPU prover (BI), or any 128-bit security (the toy is ~12 bits by design: S1-results §0.1 quotes the planner's audit, `together only 15.05 bits a round, 11.80 in all … UNCERTIFIED`).

## 3. Guards

NONREGRESSION rows:
- **Row 4** (headline numbers from a non-hiding format): every RK run uses real `getrandom` PRF keys; every RK evidence file states "toy spec (`examples/toy.par`, `toy = true`), real PRF keys, toy security (~12 bits), not the fastest spec". RK produces no headline number.
- **Row 15** (masks of different commitments share randomness): every KV first table and copy has a key file of its own (RK-3), checked by the key audit (RK-3 test 3).
- **Row 17** (one session learns about another): no session identifier in any client-visible file (RK-4), two live sessions whose files and keys are disjoint (RK-8). RK covers the one-session-per-batch configuration only; what a *shared* batch reveals is an open issue (§10, OI-4).

## 4. Depends on

Nothing. RK starts from `5adf39da`. EQ can run in parallel. CC, AP and EX depend on RK (RK-7 hands CC its interface, §6.8).

## 5. Decisions (binding, from the owner)

| # | Decision | Effect on RK |
|---|---|---|
| D1 | Threat model = FlashProve 2's, extended to sessions: soundness against a cheating provider; zero knowledge against clients, including colluding clients and other sessions in a batch. | Keys and ledgers are provider-private; client-visible files carry no session identifier (RK-4). |
| D2 | Sessions of hundreds of turns; size budgets for ~1,000 turns. | RK-9 states the budget formula and the per-turn file and byte costs at 1,000 turns. |
| D3 | Linear sessions only (no forks); documented limit. | Names are a function of (nonce, turn, generation) with no branch id (§6.2). See §9 for what a fork would need. |
| D4 | Keys and read counts are persisted in files and never rolled back; no crash-recovery tests. | Key files are created once (`O_EXCL`, 0600) and never overwritten; ledger writes are whole-or-nothing and only grow (RK-2); a snapshot check proves "never rolled back" (RK-9). No test kills a prover mid-write. |
| D5 | Zero-knowledge target: FlashProve 2's **fastest** spec with **secret** weights. | The toy is not fastest. RK states this in every evidence file (row 4). Fastest-at-scale is BI. |
| D6 | Objective: minimize GPU proving cost, then verification time; report per turn and cumulative, and the verification tax. | RK records per-turn seconds and bytes (n = 1, labelled **measured, not a benchmark**) so EX can plan; RK reports no tax. |
| D7 | KV commitment row length is a parameter. Start at 2^23 (like FlashProve 2's safeguard stack), keep 2^28 selectable; both are measured in milestone Extendable (EX). RK must make both work. | RK-6. The toy mapping of "2^23" and "2^28" needs an owner answer (Q2); RK-6 is written so that it works for every answer. |
| D8 | Go/no-go: if the projected tax exceeds 2×, stop and rethink. | RK measures no tax. It records the per-commitment inputs EX needs (RK-6 plan-level `t`, `n`, `len`; RK-7 per-turn times). |

**Why the row length matters (context for D7/D8; label: model, with estimated inputs).** The per-opened-commitment cost g comes from `docs/design/cost-per-commitment.md`: about 0.3 H100-s at Maverick shape with 2^28 rows (range 0.13–0.63), and about 0.004–0.02 H100-s at 2^23 rows. These are estimates, not measurements. The lead ran the cost model with only g changed (other constants central; 100 turns × 1,000 tokens; Maverick; merged and batched). Projected tax: g = 0.01 → **1.20×**; g = 0.13 → **1.39×**; g = 0.3 → **1.67×**; g = 0.63 → **2.20×**. The figures of "about 2.2× with merging and 8–9× without" at g ≈ 0.3, from the earlier stub, are **wrong and withdrawn**. Under D8, only the top of the 2^28 range crosses the 2× line, so EX must measure g at both row lengths.

---

## 6. Interfaces and data formats

Everything in this section is the **target** after RK. Where `5adf39da` differs, the sub-milestone that changes it is named.

### 6.1 Directory layout (provider side, under `OUT/provider/`, all provider-private)

| Path | What | Made by |
|---|---|---|
| `keys/model/weights.key`, `keys/model/master.key` | The model's copy and first-table keys (one provider = one model commitment). | `Provider.__init__` (`spike/session.py:205-209`), via `make_key` |
| `keys/<sid>/<name>.copy.key` | Key file of the **copy** of KV stack `<name>`. Holds the copy's ledger. | `Provider.stack_keys(new=True)` (`session.py:224-232`) |
| `keys/<sid>/<name>.first.key` | Key file of the **first table** of `<name>`. Holds the first table's ledger. | same |
| `keys/<sid>/<name>.copy.key.lock`, `….first.key.lock` | Empty lock files, never renamed (RK-2). | `cpu/prove` `spend()` (RK-2) |
| `keys/<sid>/scratch/<8 hex>/…` | Throwaway keys (tamper runs of AP; RK-5 fallback B only). Deleted after use. | `Provider.scratch_keys` (`session.py:234-237`) |
| `sessions/<sid>.json` | Provider's session state (§6.6). | `Provider.save` (`session.py:220-222`) |
| `<sid>/t<T>/plan/…`, `<sid>/t<T>/weights/…` | Turn T's plan, keep folder (`plan/0/cpu`), rows, replay. | `Provider.plan` (`session.py:262-271`) |
| `<sid>/t<T>/plan/0/keys.<8 hex>.map` | The `--session-keys` map of one prover call (§6.4). Kept, never deleted (the key audit reads them). | `Provider.key_map` (`session.py:239-245`) |
| `model-keep/` | The model's heads and one-time proofs, made once by `init` (RK-8). | `Provider.commit_model` (`session.py:280-304`) |
| `OUT/commands.log` | Every prover command line, one per line, prefixed by a UTC timestamp (RK-3). | `run()` (`session.py:88-97`, changed in RK-3) |
| `OUT/times.jsonl` | Per-step seconds and bytes (exists). | `note()` (`session.py:65-67`) |

`<sid>` = `blake2b("provider session " + nonce, digest_size=8).hexdigest()` (16 hex digits; `Provider.sid`, `session.py:213-214`). It is the provider's private handle for a session and must never appear in a client-visible file (RK-4).

### 6.2 Names, descriptions and frames (public functions, computed by both sides)

- **Nonce:** 128 bits, generated by the client: `digest(os.urandom(32).hex(), 16)` = 32 hex digits (`Client.__init__`, `session.py:461-462`). Sent to the provider at session start. Secret between the client and the provider.
- **Generation** `g`: an integer ≥ 0. A turn's first commitment has `g = 0`. A re-commit of the same turn (a retry after a failed proof, or a renewal) takes `g + 1`. A generation that was ever set up is retired forever; its key files stay.
- **Stack name** (changed in RK-3; at `5adf39da` it is `"kv" + 12 digits of H("stack {nonce} {t}")`, `session.py:131-132`):
  ```
  name(nonce, t, g) = "kv" + str(int(blake2b(f"stack {nonce} {t} {g}".encode(), digest_size=8).hexdigest(), 16) % 10**18).zfill(18)
  ```
  i.e. `kv` followed by exactly 18 decimal digits. The C++ prover (`is_session`, `cpu/commit.cpp:298-301`) and the Rust verifier (`is_session`, `verifier/src/stacks.rs:23-25`) accept `kv` followed by any number ≥ 1 of digits, so no change is needed there. Reason for 18 digits instead of 12: with cross-session batching (design §10) a batch may hold ~344 sessions × up to ~10 stacks each; 12 digits gives a birthday collision probability of ~6·10⁻⁶ a batch (~0.1 over a copy's ~16,000 batches); 18 digits gives ~6·10⁻¹². A collision is a liveness failure (duplicate map line refused, `cpu/main.cpp:252`), not a hiding failure. (Owner question Q4.)
- **Description** (changed in RK-3; at `5adf39da`: `session.py:135-139`, without generation):
  ```
  description(nonce, t, g, prev) = f"kv session {nonce}, turn {t}, generation {g}, P {1 + TEXT*(t-1)}, c {TEXT}, chain {chain}"
  chain = blake2b(f"start {nonce}").hexdigest()                                   if t == 1
        = blake2b(prev["description"] + prev["root"] + json.dumps(prompt(t))).hexdigest()   otherwise
  ```
  `prev` is turn t−1's **accepted** stack record (§6.6). `TEXT = C − 4` (`session.py:52-54`; `C = 64` gives `TEXT = 60`). Known only to the client and the provider.
- **Frame** (unchanged; `session.py:142-144`): `frame(description) = "kv frame " + blake2b(description.encode()).hexdigest()` (64 hex digits). It is the stack's header key value in every program (FlashProve 2 appends `", laid as <layout digest>"`, checked at `session.py:515-517`). The frame enters the stack's sample, its tie transcript, its ID and every batch statement that reads it (`cpu/commit.cpp:303-307`, `:345`, `:380`, `:391`, `:397`).
- **Session record** passed to the planner in `FP2_KV` (format: `functions/ints/session.py:8-11`; builder `session_record`, `spike/session.py:147-152`): `{"offset": C*(t-1), "position": TEXT*(t-1), "real": C-3, "past": [[name_j, C//32, frame_j] for j < t], "export": name_t, "rows": [[0, 0]], "description": frame_t}`. It contains names and frames only, never the nonce or the description.

### 6.3 Key file format (one format for every key file the prover reads)

Byte layout, identical to upstream's (`prover/ledger.cpp:3`, `:17-18`; `run/setup.py:179-181`; MACHINE.md:77):

| Offset | Length | Content |
|---|---|---|
| 0 | 32 | The secret key: `os.urandom(32)`. Must not be 32 equal bytes (the test-key constants are bytes 1, 2, 3, 4, 5: `cpu/main.cpp:235`, `cpu/commit.cpp:210`). |
| 32 | 72 | Record `b"keyed streams" + bytes(59)`. Its presence makes the CPU prover draw keyed streams `blake2b(i ‖ label ‖ card ‖ SECRET; key = K)` instead of the legacy unkeyed stream (`cpu/hash.h:45-48`; check at `cpu/main.cpp:316`). |
| 104 + 72k | 72 | Ledger entry k: `H(name; 26)` (32 B) ‖ root (32 B) ‖ count (u64 little-endian, top two bits 0) (8 B). |

- `H(x; tag)` = `blake2b(x ‖ (bytes([0, tag+128]) if len(x) is odd else bytes([tag])))[:32]` — `cpu/hash.h:40-41`, Python twin `run/seeds.py:24-25`. `NAME = 26` (`cpu/hash.h:36`).
- **Entry names.** A stack's values are booked under `H(<stack name without "master/">; 26)` (`cpu/commit.cpp:329`). Its pad's sample points under `H("pad" ‖ H(name;26); 26)` (`:330`).
- **Counts.** `save` and `tie` book 2 (`cpu/commit.cpp:371`, `:386`); every `open` of a kept stack books `t` (`:483`). Limit for values: `count ≤ tails − max(16, tails/256)` (`:334`; `plan/codes.py:89-91`); for a pad: `≤ 16` (`SAMPLES`, `:289`, `:334`). A second, different root under one name is refused: `these tails already hide other weights` (`:333`). Exhaustion: `the tails are used up`, exit code 11 (`:334`). A malformed file: `a key file is in doubt`, exit code 12 (`:331`).
- **File properties** (checked by the prover from RK-2 on; upstream's GPU prover checks the same in `openKey`, `prover/ledger.cpp:121-125`): regular file, owner = effective uid, `mode & 077 == 0`, exactly one name (`st_nlink == 1`), length `≡ 32 (mod 72)` and ≥ 104, bytes 32..103 equal the "keyed streams" record, key bytes not all equal.
- **Invariants** (checked by `spike/keys_audit.py`, RK-3):
  - **I-K1** every key's 32 bytes occur in exactly one file under `OUT/` (the key file itself);
  - **I-K2** one ledger per key: a key file is the only file that books its key's streams (the map, §6.4, never names one file in two roles except the first-table run's `<first> <first>` line);
  - **I-K3** no name has two roots: within a file a name occurs at most once (the prover enforces it); across files, `H(name)` occurs in at most one `.copy.key` and at most one `.first.key`;
  - **I-K4** a copy key file holds exactly the entries of its own stack (`H(name)` and its pad entry); a first-table key file likewise;
  - **I-K5** counts never decrease and entries never disappear between two snapshots (RK-9 `ledger.py check`);
  - **I-K6** no prover command line in `OUT/commands.log` contains `--test-keys`.

### 6.4 The `--session-keys MAP` file

At `5adf39da` (`cpu/main.cpp:246-256`, unbuilt) and after RK-2:

- **Format:** ASCII text, `\n`-terminated lines, each exactly three fields separated by one space: `<stack> <copy key path> <first-table key path>`. `<stack>` matches `^kv[0-9]+$` (RK-2 tightens `main.cpp:252`, which only checks `starts_with("kv")`). Paths are absolute and contain no whitespace. No stack twice (`main.cpp:252`).
- **Meaning:** the prover loads `secret_keys["session:<stack>"]` from the copy file and `secret_keys["session-master:<stack>"]` from the first-table file (`main.cpp:254`); `salt()` (`cpu/commit.cpp:217-218`) and the `random` op (`cpu/arithmetic.cpp:229`, via `session_key`, `commit.cpp:208-213`) draw from them; `spend()` books a `master/<stack>` op in the first-table file and any other op on `<stack>` in the copy file (`commit.cpp:323`).
- **The first-table run.** The first table's setup program names its stack `<stack>` without `master/` (it runs with `--keep <keep>/master`), so its ops look like copy ops. The driver therefore writes the line `<stack> <first> <first>` for that run only (`Provider.key_map`, `session.py:239-245`, argument `first=name`). Result: the first table's randomness and its ledger are in the one first-table file (review M1, fixed by construction at `5adf39da`).
- **Which lines a call gets** (driver, `session.py`): a kv first-table setup gets its stack's line in first-table form; a kv copy setup and its tie get the stack's normal line; a batch of turn T gets one line per past stack `j < T` (generation accepted by the client) and one for the exported stack. A batch map never names a key file outside `keys/<sid>/` of the plan's own session (checked by the key audit, RK-3).
- **Refusals (prover):** `--session-keys` together with `--test-keys` → `--session-keys takes real keys` (`main.cpp:249`); off-toy programs → `this prover takes no care of secrets, so kept keys serve only toys` (`main.cpp:293-294`); a kv op whose stack has no line → `no key for session:<stack>: --session-keys must name the stack` (`commit.cpp:211`) or `no key file for <stack>` (`commit.cpp:321`).

### 6.5 Prover command lines (as run on the x86 proving host)

All via `spike/prove.sh`, which is exactly `flock /tmp/kvprove-prove.lock sh -c '…; exec nice -n 10 cpu/prove "$@"'` (`spike/prove.sh:5`). Shapes (from `session.py:292`, `:298`, `:313-318`, `:333`, `:356`):

```
# model setups (init only), first table then copy:
spike/prove.sh PLAN/0/<stack>.jsonl KEEP/<stack>.unused --weights W --keep KEEP[/master] --weights-key K/model/{master|weights}.key --master-key K/model/master.key
# kv first table of <name>:
spike/prove.sh PLAN/0/<name>.master.jsonl KEEP/master/<name>.unused --weights W --keep KEEP/master --weights-key K/model/master.key --master-key K/model/master.key --session-keys PLAN/0/keys.<x>.map
# kv copy, then its tie (one-time proof):
spike/prove.sh PLAN/0/<name>.setup.jsonl KEEP/<name>.unused --weights W --keep KEEP --weights-key K/model/weights.key --master-key K/model/master.key --session-keys PLAN/0/keys.<y>.map
spike/prove.sh PLAN/0/<name>.jsonl PLAN/0/<name>.cpu.proof --weights W --keep KEEP --check --weights-key … --master-key … --session-keys PLAN/0/keys.<z>.map
# witness pass (RK-5) and batch:
spike/prove.sh <batch program> PLAN/0/witness.unused <both> --requests PLAN/0/batches/0 --weights-key … --master-key … --session-keys … --model functions/ints/model.py --replay PLAN/0/replay --stop-after N
spike/prove.sh <batch program> PLAN/0/batch.cpu.proof <both> --requests PLAN/0/batches/0 --receipts … --openings … --layout … --check --weights-key … --master-key … --session-keys … --model functions/ints/model.py --replay PLAN/0/replay
```
(`KEEP = PLAN/0/cpu`, `W = PLAN/0/weights`, `K = OUT/provider/keys`, `<both>` = `row.both(plan, "0", keep)`.)

### 6.6 State files

**Provider, `OUT/provider/sessions/<sid>.json`** (target; at `5adf39da` only `stacks` with `name`, `description`, `root`, `session.py:407-409`):
```json
{"nonce": "<32 hex>", "params": {"kind": "ten", "C": 64, "kv_running": "second"},
 "stacks": {"1": {"name": "kv<18 digits>", "generation": 0, "description": "kv session …", "root": "<64 hex>"}},
 "retired": [{"turn": 1, "generation": 0, "name": "kv…", "why": "<one line>"}]}
```
**Client, `OUT/<client>/session.json`** (target; at `5adf39da`: `nonce`, `stacks{t: name, description, shown, root}`, `session.py:538-540`):
```json
{"nonce": "<32 hex>", "params": {"kind": "ten", "C": 64, "kv_running": "second"},
 "stacks": {"1": {"name": "kv…", "generation": 0, "description": "kv session …", "shown": "kv frame <64 hex>, laid as <…>", "root": "<64 hex>"}}}
```
plus `OUT/<client>/accepted/<name>.proof` (the tie, ~131 KB at toy size) and `OUT/<client>/accepted/<name>.names` (36 bytes: u32 1 ‖ root; `cpu/commit.cpp:390`). The client stores no key and no provider path.

### 6.7 Public session parameters

Agreed at session start, stored in both state files under `params`, and refused on mismatch (RK-6): `kind` (`"ten"`, `session.py:51`), `C` (`SPIKE_C`, default 64, `session.py:52`), `kv_running` (§6.9). The texts `examples/toy.model`, `examples/toy.constraints`, `examples/toy.par` (via `examples.files_of("toy")`, `session.py:164`).

### 6.8 The interface RK hands to Clean Client (CC)

For each turn T, the provider writes `OUT/<client>/inbox/t<T>/` containing exactly these files and nothing else (`Provider.hand_over`, `session.py:429-445`, plus `turn.json` added in RK-3):

| File | Source |
|---|---|
| `batch.proof` | `PLAN/0/batch.cpu.proof` |
| `receipts`, `openings`, `layout` | `PLAN/0/{receipts,openings,layout}.cpu` |
| `index.seal`, `ranges.index.seal`, `guard.index.seal` | `KEEP/…` |
| `weights.proof`, `safeguard.proof` | the model's one-time proofs |
| `public/weights.names`, `public/safeguard.names` | `KEEP/public/…` |
| `<name>.proof`, `public/<name>.names` | the exported stack's tie and names |
| `turn.json` | `{"turn": T, "generation": g, "stack": "<name>"}` (new, RK-3) |

RK guarantees to CC: (i) the client can recompute `name`, `description` and `frame` from its own state and `turn.json`, and must refuse if `turn.json["stack"] != name(nonce, T, g)`; (ii) the client can plan every program it checks from §6.7 and the session record (§6.2), with no provider file (`Client.programs`, `session.py:470-475`); (iii) no inbox file contains a key, a provider path or the session id (RK-4); (iv) the batch was proved under real keys with `--check` (RK-7). CC owns: the client's acceptance logic and its hardening (rows 3, 16), digest-only client state (row 10), and the file-open proof that the client never reads `OUT/provider`. RK's own client run (the existing `Client.turn`, `session.py:507-542`) is a **smoke check** whose verdict RK records but does not own (owner question Q5).

### 6.9 KV row length parameter `kv_running`

A public session parameter (§6.7), passed to the planner in its engine settings. Values:
- `"weights"` — kv rows have the weights' row length (`weight_running`): toy `ten` 245,760 (`tests/row.py:65`), production 2^28 (`functions/ints/small.py:41`). This is exactly `5adf39da`'s behavior.
- `"second"` — kv rows have the safeguard stack's row length (`second_running`): production 2^23 (`plan/equation.py:66`, MACHINE.md:60); toy `2**16 - 8192 = 57,344` by reading (`TOY`, `plan/equation.py:149`, applied first and then overridden only by keys present in the engine settings, `plan/equation.py:283`; `tests/row.py:59-68` `SMALL` does not set it). **UNKNOWN until RK-6 step 0 prints it from a planned program.**
- a positive integer `L` — rows of exactly `L` entries; must be a multiple of the kv fold's `running_width` with `(L / running_width) % cards == 0` (`plan/running.py:28-30`).

The kv stacks keep the weights' tails (`weight_tails`, toy 4,096, `tests/row.py:62`), because the audit requires a single tails value over all kept trees (`plan/audit/values.py:353`). Default for RK-7 and RK-8: `"second"` (the narrow setting; owner question Q3).

---

## 7. Sub-milestones

Work happens on a new local branch **`rk/real-keys`** in `~/zk-inference/fp2-spike`, created from `5adf39da` (`git switch -c rk/real-keys 5adf39da`). It is never pushed (CONTEXT §5: local branches only for FlashProve trees). Every sub-milestone ends in one or more commits with the trailers of CONTEXT §5; its evidence names the commit it ran on.

**Deploying a commit to the x86 proving host** (every sub-milestone that runs there). From the lead host, with a clean tree (`git status --porcelain` prints nothing), and `$PROVING_HOST` taken from `~/zk-inference/MACHINES.local.md`:
```sh
cd ~/zk-inference/fp2-spike
C=$(git rev-parse --short=8 HEAD); FULL=$(git rev-parse HEAD)
git archive --format=tar --prefix=$C/ HEAD | ssh $PROVING_HOST "mkdir -p ~/kvprove-rk && tar -x -C ~/kvprove-rk && echo $FULL > ~/kvprove-rk/$C/COMMIT"
```
Never `cp -a` a tree, never reuse another agent's directory (CONTEXT §5). On the host every command below runs inside `cd ~/kvprove-rk/$C && nix-shell ~/spike-env/shell.nix --run '…'` (the environment of S1-results §0; it has Python 3.13 with numpy/scipy/torch, g++ 13, make, util-linux, rustup). Below, `ENV` abbreviates `nix-shell ~/spike-env/shell.nix --run`.

Each evidence directory below is `~/zk-inference/fp2-spike/docs/spike/evidence/RK-<n>/`, committed on `rk/real-keys`. Every evidence directory contains `provenance.txt`: the commit (`cat COMMIT` on the host), `uname -m`, `nproc`, `free -g | head -2`, `uptime` before and after, the sha256 of `cpu/prove`, `verifier/target/release/verifier`, `spike/prove.sh`, `spike/session.py`, and the line `toy spec (examples/toy.par, toy = true); real PRF keys (no --test-keys); toy security (~12 bits, planner audit UNCERTIFIED); not the fastest spec`.

---

### RK-1 Build `5adf39da` and fix compile errors

**(a) Current behavior.** At `5adf39da` the C++ prover's real-keys changes are **unbuilt**: the last C++ build that ran under real keys was at `76a2cecd` (old single `--session-key FILE` scheme; turn 1 only: witness 19 s, setup+tie 3 s, batch 167 s, 1,996,738 B; the client then crashed on a harness bug that `5adf39da` says it fixes). `git diff 76a2cecd 5adf39da --stat` changes `cpu/arithmetic.cpp` (2 lines), `cpu/commit.cpp` (32), `cpu/machine.h` (3), `cpu/main.cpp` (20), `plan/audit/commitments.py` (4), `plan/audit/values.py` (2), `plan/commitments.py` (4), `spike/session.py` (559). New C++ symbols: `session_files` (`cpu/machine.h:21-22`), `session_key` (`cpu/commit.cpp:208-213`, declared `cpu/machine.h:23`), `own_stack` (`commit.cpp:207`), the map parser (`cpu/main.cpp:246-256`), the locked `spend()` (`commit.cpp:316-338`; upstream `spend` is `commit.cpp:294-306`). A local syntax check on the lead host is impossible: `cpu/chain/g127.h:5` includes `immintrin.h` (x86 only). The Rust verifier's spike changes (`verifier/src/stacks.rs:22-25,33`, `verifier/src/main.rs:258,713-716`) predate `76a2cecd` and were built before. Build rules: `cpu/Makefile` (`prove: $(OBJECTS)`, g++ 13, `-std=c++20 -march=x86-64-v3 -mpclmul -fopenmp`); verifier: `./build.sh verifier` → `verifier/target/release/verifier` (`build.sh:65`), path used by the driver (`plan/first_visit.py:25`).

**(b) Required change.** Build exactly `5adf39da` on the x86 proving host. If it fails, make the **smallest** change that compiles, in `cpu/` only, and commit it as `RK-1: build fixes` with each fix listed in the commit message as `file:line — compiler message — change`. No behavior change is allowed in RK-1: a fix that changes what any instruction computes, books or refuses is out of scope (stop and report). Also delete nothing.

**(c) Tests** (on the host, in `~/kvprove-rk/$C`):
```sh
flock /tmp/kvprove-prove.lock nice -n 10 ENV 'make -C cpu -j8 prove 2>&1 | tee build-cpu.log; ./build.sh verifier 2>&1 | tee build-verifier.log'
ls -l cpu/prove verifier/target/release/verifier
```
Expected: both files exist; `grep -c " error" build-cpu.log` prints `0`. Then the startup refusals (no proving, run under the lock anyway):
```sh
P="flock /tmp/kvprove-prove.lock nice -n 10 cpu/prove"
$P; echo "exit=$?"
#  expect stderr: line 0 : usage: prove PROGRAM PROOF [options]; see TRACE.md      exit=1
$P /tmp/rk1-$$.p /tmp/rk1-$$.q --test-keys --session-keys /tmp/none; echo "exit=$?"
#  expect: line 0 : --session-keys takes real keys      exit=1
printf 'xx /tmp/a /tmp/b\n' > /tmp/rk1-$$.map; $P /tmp/rk1-$$.p /tmp/rk1-$$.q --session-keys /tmp/rk1-$$.map; echo "exit=$?"
#  expect: line 0 : a session-keys line is malformed or twice      exit=1
strings verifier/target/release/verifier | grep -c 'kv-sample'
#  expect: a number >= 1 (the verifier was built from this tree, with stacks.rs:33)
```
Then one real-keys turn as the build smoke (it proves; it is not RK-7's evidence):
```sh
ENV 'python3 spike/session.py turn out/rk1 1' 2>&1 | tee rk1-turn1.log; echo "exit=${PIPESTATUS[0]}"
#  expect lines: "turn 1: witness … s, kv… set up and tied in … s, batch proved in … s, … bytes (real keys)"
#                "turn 1: client ACCEPTS (YES…) in … s"      exit=0
```
**Negative control** (shows the new key path is in the binary and fails closed): run the turn-1 copy setup without a map, into an empty keep:
```sh
SID=$(ls out/rk1/provider/sessions | head -1); SID=${SID%.json}
NAME=$(python3 -c "import json,sys;print(json.load(open('out/rk1/provider/sessions/$SID.json'))['stacks']['1']['name'])")
T1=out/rk1/provider/$SID/t1/plan/0
$P $T1/$NAME.setup.jsonl /tmp/rk1neg-$$.unused --weights $T1/weights --keep /tmp/rk1neg-$$ --weights-key out/rk1/provider/keys/model/weights.key; echo "exit=$?"
#  expect stderr contains: no key for session:kv          exit=1
```
**(d) Evidence** `docs/spike/evidence/RK-1/`: `provenance.txt`; `build-cpu.log`, `build-verifier.log` (full); `refusals.txt` (each command, its stderr, its exit code, as above); `rk1-turn1.log`; `negative-control.txt`; `fixes.txt` (the commit's fix list, or `no fixes needed`).

**(e)** Depends on: nothing. Unknowns: whether `5adf39da` compiles (**UNKNOWN**; found by this build); whether `./build.sh verifier` needs `./build.sh fetch` first in a fresh directory (**UNKNOWN**; if the build says a third-party source is missing, run `ENV './build.sh fetch'` and record it). Stop and report if: a fix would change behavior; the smoke turn fails for a reason other than a compile error; the client says REJECTS on the smoke turn (that would be a real-keys binding bug, the H2 shape of `review-real-keys.md`). Effort: 0.5 day, ~10 min of proving.

---

### RK-2 Key files and the ledger, hardened in the prover

**(a) Current behavior.**
1. **The lock in `spend()` does not exclude a third writer.** `cpu/commit.cpp:326-327` opens and `flock`s the key file's current inode, then `:335-337` writes `<path>.writing` and `rename`s it over the path. The rename installs a new inode, so the lock protects the old one. Interleaving: A locks inode 1; B opens inode 1 and blocks; A renames (path → inode 2) and unlocks; B gets inode 1's lock and reads the path (inode 2); C opens the path (inode 2) and locks it at once; B and C now both read-modify-write → one booking is lost → a count is **under**-stated → tails can be reused. Today this cannot happen only because `spike/prove.sh` serializes every prover on the host (review L3). Upstream's GPU ledger avoids it by writing in place under the lock (`prover/ledger.cpp:47`, `:59`, `:85-89`). Also: the temp name `<path>.writing` is fixed, and nothing is `fsync`ed.
2. **Session key files are never checked.** `cpu/main.cpp:254` reads 32 bytes from each map file and nothing else. The "keyed streams" check (`main.cpp:313-319`; upstream `:302-308`) covers only `weights`, `master` and their `2` variants; session keys never enter `plain_keys`, so they always use keyed streams **whether or not the file has the record** (correction to the pause report, which says key files lacking the record fall back to the legacy stream: that holds for the model's key files only). Mode, owner, link count and all-equal bytes are not checked for any key file on the CPU route (upstream's GPU route checks them, `prover/ledger.cpp:121-125`).
3. **The map parser** accepts any stack name starting with `kv` (`main.cpp:252`), while the rest of the prover treats only `kv` + digits as a session stack (`commit.cpp:298-301`); a line `kvfoo …` would be loaded and never used.

**(b) Required change.**
- `cpu/commit.cpp` `spend()` (lines 316-338): replace the lock with a lock on a **sidecar file** `<canonical path>.lock`, opened `O_RDWR|O_CREAT|O_CLOEXEC` mode 0600, never renamed or deleted, `flock(LOCK_EX)` held from before the read (`:329`) until after the rename. Write the new contents to `<canonical path>.writing.<pid>` (created by `write_file`, i.e. `O_EXCL` 0600, `cpu/main.cpp:92`), `fsync` it, `rename` it over the path, `fsync` the containing directory. Keep every check and message of `:331-334` byte for byte. Keep the pad's two bookings each under its own lock (`:325`). Apply the same to the model's key files (the function is shared).
- `cpu/main.cpp`, map loading (lines 248-256): for each map line, (i) require `stack` to match `kv` followed by one or more digits, else `a session-keys line is malformed or twice`; (ii) require exactly three fields per line (read line by line, not with `>>`); (iii) call a new `check_key_file(path)` on both paths. `check_key_file` fails with `a key file is in doubt: <reason>` and exit code 12 (the code of `commit.cpp:331`) when: not a regular file / not owned by the effective uid / `mode & 077` / `st_nlink != 1` → reason `it must be a file with one name, for its owner alone`; length < 104 or `(length − 32) % 72 != 0` → `its length is wrong`; bytes 32..103 ≠ the record → `its streams aren't keyed`; the 32 key bytes all equal → `its bytes are all equal`. (Reasons are upstream's, `prover/ledger.cpp:61,122-125`.)
- `cpu/main.cpp`, model key files (after line 244): apply the same `check_key_file` to `--weights-key` and `--master-key` when given. This makes the CPU route refuse a model key file without the record instead of silently using the legacy unkeyed stream (review L1).
- Nothing else changes. In particular the ledger's byte format (§6.3) and every message of `spend()` stay as they are.

**(c) Tests.** Build as in RK-1. All prover calls via `spike/prove.sh` or `flock /tmp/kvprove-prove.lock nice -n 10 cpu/prove`. Use the turn-1 plan of a fresh session `out/rk2` made by `ENV 'python3 spike/session.py turn out/rk2 1'` (exit 0 expected; this also re-checks RK-1's smoke on the new binary).
1. **Key file checks**, each against a copy of the session's turn-1 kv copy setup program run into an empty keep `/tmp/rk2-<case>-$$` with a one-line map `NAME KEY KEY` where KEY is a file made for the case (never a file under `out/rk2/provider/keys/`):
   | Case | How KEY is made | Expected stderr (substring) | Exit |
   |---|---|---|---|
   | good | `python3 -c` writing `os.urandom(32)+b"keyed streams".ljust(72,b"\0")` with `os.open(…, O_WRONLY\|O_CREAT\|O_EXCL, 0o600)` | (none) | 0 |
   | mode | good, then `chmod 644` | `a key file is in doubt: it must be a file with one name, for its owner alone` | 12 |
   | link | good, then `ln KEY KEY.2` | same | 12 |
   | unkeyed | 32 random bytes only | `a key file is in doubt: its length is wrong` | 12 |
   | record | 32 random bytes + 72 zero bytes | `a key file is in doubt: its streams aren't keyed` | 12 |
   | equal | `bytes([4])*32` + record | `a key file is in doubt: its bytes are all equal` | 12 |
   | name | good, map line `kvfoo KEY KEY` | `a session-keys line is malformed or twice` | 1 |
   The `good` row is the positive control: it shows the checks do not refuse a correct file.
2. **The sidecar lock excludes others** (no two provers run at once; the second party is a Python process holding the lock):
   ```sh
   # terminal-free form, on the host:
   python3 - <<'EOF' &
   import fcntl, os, time
   f = os.open("KEYFILE.lock", os.O_RDWR | os.O_CREAT, 0o600); fcntl.flock(f, fcntl.LOCK_EX)
   print("held", time.time(), flush=True); time.sleep(30); print("released", time.time(), flush=True)
   EOF
   sleep 1; /usr/bin/time -f "%e s" flock /tmp/kvprove-prove.lock nice -n 10 cpu/prove <tie program> <proof> … --session-keys <map>
   ```
   where KEYFILE is a `good` copy key file whose stack was set up in a scratch keep just before. Expected: the prover's wall time ≥ 29 s, it exits 0, and `spike/ledger.py report` (RK-9) shows the copy entry's count = 4 (save 2 + tie 2) and its pad entry's count = 4. **Negative control:** the same test against the `5adf39da` binary (built in RK-1, kept as `cpu/prove.5adf39da`): the prover does **not** wait (wall time < 29 s − the Python hold, i.e. it finishes before `released` is printed), which shows the test can tell the difference.
3. **Whole-file writes:** after test 2, `ls KEYFILE.writing.*` finds nothing, and `stat -c '%a %h' KEYFILE` prints `600 1`.

**(d) Evidence** `docs/spike/evidence/RK-2/`: `provenance.txt`; `keyfile-checks.txt` (per case: how the file was made, the exact command, stderr, exit code); `lock-test.txt` (both runs: timestamps of held/released, the prover's wall time, exit code, the ledger report lines for the entry); `diff.txt` (`git diff <RK-1 commit> <RK-2 commit> -- cpu`).

**(e)** Depends on: RK-1. Unknowns: none known. Stop and report if: any existing upstream toy test that uses `--weights-key` now fails `check_key_file` (e.g. a key file made by `run/tests/keeps.py:42` without mode 0600 — that file is created with `write_bytes`, default umask: **UNKNOWN** whether any RK path uses it; RK paths use `make_key`, `session.py:100-106`); the lock test shows the 5adf39da binary also waiting (then the test is not discriminating). Effort: 1 day, ~15 min of proving.

---

### RK-3 Allocation: per (session, turn, generation) names, keys and ledgers; the key audit

**(a) Current behavior.** Per-stack key files exist at `5adf39da`: `Provider.stack_keys` makes `keys/<sid>/<name>.copy.key` and `<name>.first.key` with `O_EXCL` 0600 and the record (`session.py:224-232`, `make_key` `:100-106`), refusing if they exist; the first-table run maps the copy slot to the first-table file (`key_map`, `:239-245`). This closes review H1/H2's key mismatch by construction (a tamper turn takes scratch keys for its whole stack, `:399`, and `wrong-c1` maps the past stack to its scratch keys, `:669-675`; AP must evidence this) and M1 (one file per first table). What is missing:
- **Generation.** Names and descriptions depend on `(nonce, t)` only (`:131-139`). A turn whose stack was set up but whose batch then failed can never be retried: `stack_keys(new=True)` raises `FileExistsError` at `os.open(…O_EXCL…)` (`:103`), and reusing the name with other rows would hit `these tails already hide other weights` (`commit.cpp:333`). Renewal (review H3) is not representable.
- **12-digit names** (`:132`), see §6.2.
- **No command log, no key audit.** Nothing checks I-K1…I-K6 (§6.3). `run()` (`:88-97`) does not refuse `--test-keys`.

**(b) Required change** (all in `spike/session.py` unless named):
- `stack_name(nonce, t, g)` and `description(nonce, t, g, before)` exactly as §6.2. `session_record(nonce, stacks, t, g)` passes `g` through. Every caller passes the generation; the client's `turn()` takes `g` from `inbox/<run>/turn.json` and refuses (`return False, "turn.json names another stack", 0`) if `turn.json["stack"] != stack_name(nonce, t, g)` or `turn.json["turn"] != t`.
- `Provider.turn(nonce, t, …)`: allocate `g = 0` if the session has no record of turn t, else `g = 1 + max` generation ever allocated for turn t (from `stacks` and `retired`). If the turn fails after `stack_keys(new=True)` succeeded, append `{"turn": t, "generation": g, "name": …, "why": <last stderr line>}` to `retired` and save before exiting. Never delete a retired generation's key files.
- `Provider.hand_over(…)`: write `turn.json` (§6.8).
- `run()`: `assert "--test-keys" not in words, "no --test-keys in this tree"` before running; append `f"{utc_iso} {' '.join(words)}\n"` to `OUT/commands.log` (the driver knows `OUT`; pass it or keep it in a module global set by `session()`).
- New file `spike/keys_audit.py`, CLI `python3 spike/keys_audit.py OUT`. It checks I-K1…I-K4 and I-K6 of §6.3 and that every `keys.*.map` under `OUT/provider/*/*/plan/0/` (i) parses as §6.4, (ii) names only files under `OUT/provider/keys/<sid>/` for the `<sid>` in its own path or under `keys/<sid>/scratch/`, (iii) uses `<first> <first>` only in maps written for first-table runs (identify them by the map's line in `commands.log`: the command's program ends in `.master.jsonl`). I-K1 scan: one pass over every regular file under `OUT` with a compiled `re` alternation of all keys' 32 bytes (escape with `re.escape`). Output on success, last line: `KEYS AUDIT OK: <k> key files, <e> ledger entries, <m> maps, <c> prover calls, 0 --test-keys`; exit 0. On any failure: one line per finding, `KEYS AUDIT FAILS: <invariant> <file> <detail>`, exit 1. Option `--plant DIR` (positive control): copy one key file's 32 bytes into `DIR/planted.bin` before scanning (DIR must lie under OUT and be removed afterwards).

**(c) Tests** (on the host; all provers via `spike/prove.sh`).
1. **Two generations of one turn, same rows, different keys and roots.** In `out/rk3`, run turn 1 (`g = 0`). Then, with a new helper subcommand `python3 spike/session.py recommit OUT T` that re-commits turn T's rows (already written in `PLAN/0/weights/<name_0>`) as generation `g+1`: copies the rows to `weights/<name_1>`, plans `<name_1>`'s setup/tie programs (`kv_programs`, `:187-198`), and runs first table, copy and tie under fresh keys (`stack_keys(new=True)`), then records it as retired with `why: "RK-3 renewal test"` (it is never handed over). Expected: `name_1 != name_0`; both `.copy.key` pairs exist; `public/<name_0>.names[4:]` ≠ `public/<name_1>.names[4:]` (different roots for identical rows); `spike/ledger.py report` (RK-9; if RK-9 is not done yet, a 20-line inline reader of §6.3 is acceptable and must be included in the evidence) shows each name's entry only in its own two files, copy counts 4, first-table counts 2.
2. **Negative controls for "new key" and "new name":**
   - Same name, same key, other rows: copy turn 1's keep to `/tmp/rk3neg-$$` **excluding** heads (fresh keep), change one byte of `weights/<name_0>/layer0/k`, run the first-table setup with the real `<name_0>` map → expected stderr `these tails already hide other weights`, exit 1; and `keys_audit.py` afterwards still `OK` with `<name_0>.first.key` unchanged in its count (sha256 of the file before = after, since the prover fails before writing).
   - Same name, same key, **same** rows: re-run the first-table setup unchanged into another fresh keep → exit 0, root identical to `g = 0`'s, and the first-table entry's count rises by 2. This shows why renewal must change the key: the same key reproduces the same randomness.
3. **Key audit**, positive and negative:
   ```sh
   ENV 'python3 spike/keys_audit.py out/rk3'                       # expect last line KEYS AUDIT OK: …; exit 0
   ENV 'python3 spike/keys_audit.py out/rk3 --plant out/rk3/plant'  # expect a line KEYS AUDIT FAILS: I-K1 …planted.bin…; exit 1
   ENV 'python3 -c "import runpy,sys; sys.argv=[\"x\"]; m=runpy.run_path(\"spike/session.py\"); m[\"run\"](m[\"PROVER\"], \"a\", \"b\", \"--test-keys\")"'
   #                                                               expect AssertionError: no --test-keys in this tree
   ```
4. **Retry allocates a new generation:** make turn 2 of `out/rk3` fail on purpose after its stack setup (env `SPIKE_FAIL_AFTER_SETUP=1`, a test hook that exits after `commit_kv`), then run turn 2 normally. Expected: `retired` holds `(2, 0, …)`; turn 2 proves with `g = 1`; `turn.json` says `"generation": 1`; the client accepts with the name of `g = 1`. Negative control: edit the copy of `turn.json` in a scratch inbox to `"generation": 0` → the client says `turn.json names another stack`.

**(d) Evidence** `docs/spike/evidence/RK-3/`: `provenance.txt`; `generations.txt` (names, roots in hex, ledger report lines for both generations); `negative-same-key.txt` (both sub-cases: command, stderr, exit, sha256 before/after); `keys-audit.txt` (both runs' full output and exit codes; the assertion's traceback); `retry.txt` (provider `sessions/<sid>.json` after the retry, `turn.json`, the client's verdict lines, the negative control's verdict); `commands.log` (copied from `out/rk3`).

**(e)** Depends on: RK-2. Unknowns: none. Stop and report if a renewed generation's root equals the old one (that would mean the key is not reaching the stream: a row-15 failure). Effort: 1 day, ~25 min of proving.

---

### RK-4 Opaque public names: the session-id scanner

**(a) Current behavior.** Since `5adf39da` names are `kv` + digits from `H(nonce, t)` and frames are `kv frame H(description)` (`session.py:131-144`); the `sid` and the nonce appear only in provider-private paths and in the client's own `session.json`. Nothing checks this (review M2; NONREGRESSION row 17). `spike/leak.py` (90 lines) scans for k,v values, not identifiers; it belongs to AP.

**(b) Required change.** New file `spike/scan_ids.py`, CLI:
```
python3 spike/scan_ids.py OUT CLIENT [--others CLIENT2 ...] [--plant]
```
- **Scanned set** (what a client receives or plans from public data, and what co-batched clients would see): every regular file under `OUT/<CLIENT>/inbox/`, `OUT/<CLIENT>/accepted/` and `OUT/<CLIENT>/programs/`. Not scanned: `OUT/<CLIENT>/session.json` (the client's private state, which legitimately holds its nonce).
- **Needles**, for the CLIENT's session and for each `--others` session (from `OUT/provider/sessions/*.json`): the nonce as 32 lowercase hex, 32 uppercase hex and its 16 raw bytes; the `sid` as 16 lower/upper hex and its 8 raw bytes; every stack's full `description` string; every chain hash (64 hex) and its 32 raw bytes; the literals `kv session` and `provider session`; the absolute path of `OUT/provider` as bytes. For `--others` sessions also their stack names (a session's files must not name another session's stacks in single-session batches).
- **Output:** on success, last line `NO SESSION ID IN <n> PUBLIC FILES (<bytes> bytes, <k> needles)`, exit 0. On a hit, one line per hit `FOUND <needle kind> <session> IN <file> AT <offset>`, then `SESSION ID FOUND`, exit 1.
- `--plant`: copy the scanned set to a temporary directory under `OUT/scan-plant-<pid>/`, insert the CLIENT's `sid` as raw bytes at a random offset of a random scanned file and its nonce as lowercase hex into another, scan the copy, expect exit 1 with two `FOUND` lines, delete the copy, then print `POSITIVE CONTROL OK` and exit 0; if the planted needles are not found, print `POSITIVE CONTROL FAILED` and exit 2.

**(c) Tests.** On `out/rk7` after RK-7 (or `out/rk3` if RK-7 is not done: then repeat on `out/rk7` before RK-7 closes) and on `out/rk8` after RK-8:
```sh
ENV 'python3 spike/scan_ids.py out/rk7 client'                      # expect NO SESSION ID IN … ; exit 0
ENV 'python3 spike/scan_ids.py out/rk7 client --plant'              # expect POSITIVE CONTROL OK ; exit 0
ENV 'python3 spike/scan_ids.py out/rk8 clientA --others clientB'    # expect NO SESSION ID IN … ; exit 0
ENV 'python3 spike/scan_ids.py out/rk8 clientB --others clientA'    # expect NO SESSION ID IN … ; exit 0
```
**Negative control** (beyond `--plant`): scan with the CLIENT's own `session.json` added to the set (`--include OUT/client/session.json`, a test-only flag) → expect `FOUND nonce …`, exit 1. This shows that a real file holding the nonce is caught, not only planted bytes.

**(d) Evidence** `docs/spike/evidence/RK-4/`: `provenance.txt`; `scan-rk7.txt`, `scan-rk7-plant.txt`, `scan-rk8-A.txt`, `scan-rk8-B.txt`, `scan-negative.txt` (full output, exit codes); `scanned-files.txt` (the list of scanned files with sizes, printed by the scanner with `--list`).

**(e)** Depends on: RK-3 (names with generation). Final runs need RK-7 and RK-8. Unknowns: whether any client-visible file embeds a provider path (e.g. `layout`) — **UNKNOWN**, the scan finds out. Stop and report on any `FOUND` in an honest run: that is a design finding (row 17), not something to filter. Effort: 0.5 day, no proving.

---

### RK-5 A witness pass that books nothing

**(a) Current behavior.** `Provider.witness` (`session.py:336-370`): writes a zero placeholder for the turn's stack (`zeros_kv`, `:633-639`); sets it up and ties it under **scratch keys** in `keys/<sid>/scratch/<8 hex>/` (`:341-342`), which books `H(<real name>)` in scratch ledgers; runs the whole batch (`:356`) with the past stacks under their real keys and the placeholder under the scratch keys; waits until the replay files of the first `ints_project` call per (layer, role) exist (`:344-350`, `:360-361`), sleeps 2 s, and **SIGKILLs** the process group (`:362-363`); deletes the scratch keys (`:369`). Risks (review M4): `spend()` is reached only at `save`, `tie` and the `open` of a kept stack (`cpu/commit.cpp:371`, `:386`, `:483`), and a batch's opens come at its end, so an early kill normally books nothing — but nothing guarantees the kill comes before the first `open`; if it doesn't, the past stacks' copy ledgers and `weights.key` are over-booked (safe for hiding, wastes budget, and is unaccounted). The 2-second sleep is a timing guess. No real-keys run of t ≥ 2 exists.

**Fold into the proof?** Not feasible inside RK. The batch's head absorbs the exported stack's statement (tie ID, root) before any challenge (design §3.1 "Ordering"; `statement_of`, `commit.cpp:394-398`), and the tie is a separate one-time proof. Producing `C_t` inside the same prover call is a protocol change; it is Flat Tax's FT-3. RK specifies the non-folded pass exactly.

**(b) Required change.**
- `cpu/main.cpp`: new option `--stop-after N` (decimal line number of the program file; the header is line 1, as `--dump`, TRACE.md). Before the run loop (`:321`): fail `no line N to stop after` if no kept program line has that number. In the loop (`:321-335`), right after `run(op)` for the line `N`: write `stopped after line N: a witness pass writes no proof\n` to stdout, `fflush`, and `_exit(0)` (no proof file is written; `:336` is not reached). The model child sees its socket close (`cpu/calls.cpp:89-99`).
- `cpu/commit.cpp` `spend()`, first statement: `if (options.count("--stop-after")) fail("a witness pass books nothing");`. Any `save`, `tie` or kept `open` before line N is then a hard error, never a booking.
- `spike/session.py` `Provider.witness`: compute `N = max line number of the wanted ints_project lines` (the loop at `:345-350` already finds them); run the batch with `--stop-after N` and output path `PLAN/0/witness.unused`; drop the Popen/poll/sleep/killpg block (`:355-365`) for a plain `run(...)` that requires exit 0 and the stdout line above.
- **Placeholder without any key (primary, A).** Do not set up or tie the placeholder. Instead write its two files directly, sized from the batch program's `given` line for `<name>` (fields `total`, `n`, `tails`, and the header's `cards`):
  - `KEEP/<name>.head` = `sizes` ‖ 96 random bytes ‖ `answers`, where `sizes = u64le(cards) ‖ u64le(total) ‖ u64le(n) ‖ u64le(tails)` (`sizes_of`, `commit.cpp:294`) and `answers` = `2 · total · cards · 16` random bytes (`stack_answers`, `commit.cpp:273-277`);
  - `KEEP/<name>.index` = 66 random bytes ‖ `32 · (1 + cards · total)` random bytes (the length that `given` checks, `commit.cpp:431-432`).
  The map line for `<name>` points to a fresh scratch key pair (needed only if a `random` op on `session:<name>` comes before line N; it books nothing because `spend()` refuses). After the pass, delete both placeholder files and the scratch keys; `commit_kv` already unlinks the stack's keep files before the real setup (`:309-310`), and `commit_kept` refuses to overwrite a head (`commit.cpp:348`), so a leftover placeholder can never be committed.
- **Fallback (B)**, only if test 2 below fails for A: keep `5adf39da`'s scratch-key setup and tie of the placeholder, with `--stop-after`. Report which variant shipped.

**(c) Tests** (session `out/rk5`, turns 1 and 2; turn 2 is the first witness pass with a past stack under real keys).
1. **No booking anywhere.** Before and after each witness pass: `sha256sum $(find out/rk5/provider/keys -name '*.key' | sort) > before.txt` / `after.txt`; `diff before.txt after.txt` prints nothing for keys that existed before (new placeholder scratch keys excepted; they are deleted). And `spike/ledger.py snapshot` before and `check` after prints `LEDGERS NEVER ROLLED BACK` with zero changed counts (RK-9; inline reader acceptable as in RK-3).
2. **Same k,v as before.** For turn 2, run the old witness (the `5adf39da` function, kept as `witness_legacy` for this test only and removed in the next commit) and the new one into two replay directories; `cmp` every `replay/<line>.k` and `.v` file of the wanted lines: all identical. And against the turn's proved batch: after `prove`, the same files in `PLAN/0/replay/` (the batch writes the same lines) are identical to the witness's.
3. **Exit and output.** The witness pass's prover call exits 0 and its stdout's last line is `stopped after line N: a witness pass writes no proof`; `PLAN/0/witness.unused` does not exist; `pgrep -f cpu/calls.py` finds no process started by it (record `pgrep -af calls.py` before and after).
4. **Negative controls.** (i) `--stop-after` set to the line number of the batch program's first `open` with `"keep"` → stderr `a witness pass books nothing`, exit 1, and the ledgers' sha256 unchanged. (ii) `--stop-after 999999999` → `no line 999999999 to stop after`, exit 1.
5. **Turn 2 then proves** (`python3 spike/session.py turn out/rk5 2`, exit 0, `(real keys)`), showing the witness's rows are the batch's (the prover's `--check` would otherwise fail the export rule).

**(d) Evidence** `docs/spike/evidence/RK-5/`: `provenance.txt`; `ledger-hashes.txt` (before/after, diff output); `kv-identical.txt` (the `cmp` list and results, old vs new vs batch); `stop.txt` (command, stdout, exit, `pgrep` before/after); `negative.txt`; `turn2.log`; `variant.txt` (`A` or `B` and why).

**(e)** Depends on: RK-2, RK-3. Unknowns: whether any line before the last `ints_project` reads the placeholder's head beyond its sizes or needs its tails (**UNKNOWN**; test 2 decides; if A fails there, use B); whether `cpu/calls.py` exits on EOF (**UNKNOWN**; test 3). Stop and report if test 2 finds any differing byte with both variants. Effort: 1 day, ~30 min of proving.

---

### RK-6 KV row length as a parameter: `"weights"` and `"second"` both work

**(a) Current behavior.** A kv stack is "laid like the weights": `Commitments.give` gives it a tree of its own (`plan/commitments.py:394-398`; upstream `give` `:390-402`), `runs` treats it as a long-row stack (`:405-407`), `fold_of` gives it its own `running.Running(self, None)` fold — `None` means the engine's own settings, hence `weight_running` (`:413-418`; `plan/running.py:17-29`). Its code comes from `codes.for_weights(length, self.settings_for(name))` (`:378`), and `settings_for` returns the weights' settings for any non-safeguard, non-index name (`:386-389`). So the kv row length is `weight_running`: toy `ten` 245,760 (`tests/row.py:65`), production 2^28 (`functions/ints/small.py:41`). Measured on the toy: kv `given` lines `rows 2, n 2^19, tails 4096, len 245,760`, `open` `t = 23` (`docs/design/cost-per-commitment.md` §0, from `out/s2/t2/plan/proof.jsonl.thin`). The safeguard stack is the model for another row length: `self.second_settings = replace(self.settings, weight_running=second_running, across=True, limbs=1, weight_cosets=1, weight_rate_bits=second_rate_bits, running_width=32 if toy else 512)` (`plan/commitments.py:214-222`) and `self.second = running.Running(self, self.second_settings)` (`:233`). `Settings` is a frozen dataclass (`plan/equation.py:22-23`) built as `Settings(**(TOY if toy) | settings)` (`:283`), so an unknown engine key raises `TypeError`.

**(b) Required change.**
- `plan/equation.py` `Settings`: add `kv_running: int | str = "weights"  # a session stack's row length: "weights", "second", or a number`.
- `plan/commitments.py` `__init__` (after `:233`): resolve `L = {"weights": s.weight_running, "second": s.second_running}.get(s.kv_running, s.kv_running)`. If `s.kv_running == "weights"`: `self.kv_settings = self.settings` (**no `replace`**, so programs are byte-identical to the parent commit). Otherwise: check `isinstance(L, int) and L > 0 and L % w == 0 and (L // w) % program.cards == 0` with `w = self.settings.running_width`, else `raise ValueError(f"kv_running {s.kv_running!r} must be a multiple of {w} with whole places on each card")`; then `self.kv_settings = replace(self.settings, weight_running=L, weight_cosets=1)`.
- `settings_for(name)` (`:386-389`): return `self.kv_settings` when `name.removeprefix("master/").startswith("kv")`.
- `fold_of(c)` (`:416-418`): `running.Running(self, self.kv_settings)` instead of `None`.
- `runs(c)` and `give` stay as they are (the kv stack is still its own tree and its own fold).
- `spike/session.py`: read `SPIKE_KV_RUNNING` (default `"second"`; integers as decimal), store it in `params` (§6.6) at session start on both sides, refuse on mismatch with `sys.exit("this session's kv row length is <stored>")`, and add `{"kv_running": value}` to the planner's engine settings in `plan_programs` (`:170`, `more = row.TOYS[KIND][1] | {...}`) when `value != "weights"`.
- New subcommand `python3 spike/session.py plancheck OUT T` (plan only, client side, no proving): prints, for the planned batch program and each kv tie program, `sha256 <file>`, then every `given` and `open` line on a `kv…` stack and on `safeguard` as `<op> <stack> len=<len> n=<n> tails=<tails> t=<t> rows=<rows>`, then the planner's audit lines.

**(c) Tests.**
0. **Toy `second_running`:** `SPIKE_KV_RUNNING=weights ENV 'python3 spike/session.py plancheck out/rk6p 2'`: the `safeguard` `given` line's `len` is the toy's `second_running`. Record it. (Expected 57,344 by reading; if it differs, use the printed value everywhere below and say so.)
1. **Regression (byte-identical):** with `SPIKE_KV_RUNNING=weights`, `plancheck` for T = 1 and 2 on the RK-6 commit and on its parent commit (RK-5's, deployed side by side): every printed `sha256` is identical. **Negative control:** the same with `SPIKE_KV_RUNNING=second` on the RK-6 commit: the batch program's and the tie programs' sha256 differ, and the kv `given` lines show `len` = the step-0 value.
2. **Plan level, four settings:** `plancheck` T = 2 with `SPIKE_KV_RUNNING` ∈ {`weights`, `second`, `8388608` (2^23), `268435456` (2^28)}. Expected for each: exit 0; every kv `given` line has `len` = the setting's L; `n` as `codes.for_weights` computes it (`plan/codes.py:94-102`: `n = 2^min(⌈log2(L + 4096)⌉ + 1, 32)` at the toy's `weight_rate_bits = 1`, so by reading 2^19 for 245,760, 2^17 for 57,344, 2^25 for 2^23, 2^30 for 2^28 — the printed values are the evidence, the reading is only a cross-check); `tails=4096`; the planner's audit raises nothing (its usual toy line `AUDIT FAILS: together only … bits … UNCERTIFIED` is the toy's soundness note, expected). **Negative control:** `SPIKE_KV_RUNNING=1000` → `ValueError: kv_running 1000 must be a multiple of 32 with whole places on each card`, exit ≠ 0.
3. **Prove, `"weights"`:** `SPIKE_KV_RUNNING=weights`, `for t in 1 2 3; do ENV "python3 spike/session.py turn out/rk6w $t"; done` → each exit 0 with `(real keys)`; client verdicts recorded.
4. **Prove, `"second"`:** the same in `out/rk6s` (this is also RK-7's configuration; if RK-7 runs on the same commit, RK-7's session may serve as this test — say so in the evidence).
5. **Prove, literal 2^23 (feasibility):** turns 1 and 2 in `out/rk6-23` under `/usr/bin/time -v` around the driver (record `Maximum resident set size` of each prover call from the driver log: wrap `cpu/prove` in `spike/prove.sh` with `/usr/bin/time -v` when `SPIKE_TIME_V=1`). Proceed to turn 2 only if turn 1's peak RSS < 20 GB and its batch took < 60 min.
6. **Literal 2^28 at toy: plan level only** (test 2). By estimate a toy kv row of 2^28 has a code of 2^30 elements × 16 B = 16 GiB per card-row, two cards, plus a Merkle tree of ~64 B × 2^30 (MACHINE.md:65 "64 n / cards bytes a card"), which exceeds the host's 30 GB. Do **not** try to prove it on the shared host. Production 2^28 is the `"weights"` mode's meaning at production settings; test 3 exercises that code path at toy size.
7. **Session parameter mismatch** (negative): start `out/rk6m` with `SPIKE_KV_RUNNING=second`, then run turn 2 with `SPIKE_KV_RUNNING=weights` → `this session's kv row length is second`, exit 1. And a client that planned with `weights` checking a `second` proof (a test hook `SPIKE_CLIENT_KV_RUNNING`) → the client says NO (its own program differs from the proof's).

**(d) Evidence** `docs/spike/evidence/RK-6/`: `provenance.txt`; `second-running.txt` (step 0); `regression.txt` (both commits' sha256 lists, `diff` output, and the negative control); `plan-4-settings.txt` (the `plancheck` output for each setting, plus the 1000 negative); `prove-weights.log`, `prove-second.log` (per turn: the driver's lines, `times.jsonl` rows); `prove-2p23.txt` (per prover call: wall s, peak RSS, exit; or the stop reason); `mismatch.txt`.

**(e)** Depends on: RK-3 (params in state), RK-5 (witness). Unknowns: the toy's `second_running` (step 0); whether the Rust verifier accepts a kv fold with another row length than the weights' (**UNKNOWN**, test 4 decides); whether `t` of kv opens changes with L (printed in test 2); prover time and memory at literal 2^23 (test 5). Stop and report if: the regression test shows any byte difference with `"weights"`; the verifier rejects an honest `"second"` proof; test 5's turn 1 exceeds the limits (report the numbers; RK can close without literal 2^23 proving, see Q2). Effort: 1.5 days, ~1.5 h of proving plus test 5 (unknown, ≤ 2 h by the stop rule).

---

### RK-7 A 3-turn real-key session that proves (and its CC hand-off)

**(a) Current behavior.** Under real keys only turn 1 ran (at `76a2cecd`, before per-stack keys). No evidence files exist under `docs/spike/evidence/` for real keys. `spike/bench.sh` is stale (it runs `tamper` with many kinds in one call, but `tamper` reads only `rest[0]`, `session.py:792-793`, and names `other-chain`/`swapped` where the code has `other-session`/`out-of-order`, `:681`, `:694`); RK does not use it.

**(b) Required change.** New subcommand `python3 spike/session.py init OUT [CLIENT]`: creates the provider (model keys), runs `commit_model` once into `model-keep/` on a throwaway plan, creates the client and its nonce, stores `params` on both sides, and exits. `turn` refuses to run when `OUT/provider/model-keep/` is missing (`sys.exit("run init first")`), so two drivers can never race on the model setup (`commit_model` checks `saved.exists()` without a lock, `session.py:284-286`, `:301-304`). Test hook `SPIKE_NEG_WRONG_KEY=<turn>` (negative control below): in that turn's batch map only, replace the copy key path of turn 1's stack by a fresh scratch key file. Nothing else.

**(c) Tests.**
```sh
cd ~/kvprove-rk/$C
export SPIKE_KV_RUNNING=second
ENV 'python3 spike/session.py init out/rk7' ; echo "exit=$?"            # exit=0
for t in 1 2 3; do ENV "python3 spike/session.py turn out/rk7 $t" 2>&1 | tee -a rk7.log; echo "exit=${PIPESTATUS[0]}"; done
ENV 'python3 spike/keys_audit.py out/rk7'                                  # KEYS AUDIT OK …
ENV 'python3 spike/ledger.py report out/rk7 --tails 4096'                  # RK-9
grep -c -- '--test-keys' out/rk7/commands.log                              # 0
```
Expected in `rk7.log`, for t = 1, 2, 3: `turn t: witness … s, kv<18 digits> set up and tied in … s, batch proved in … s, … bytes (real keys)` and `turn t: client ACCEPTS (YES …) in … s`; each `exit=0`. Expected ledger: kv stack of turn s has copy count `4 + Σ_{u=s}^{3} t_u` (save 2, tie 2, one `open` of `t_u` columns in each batch u ≥ s that exports or reads it) and first-table count 2; pad entries 4; `weights.key`'s copy entry grows by the batch's weights `t` per batch.
**Negative controls.**
1. A 4th run in a scratch session `out/rk7neg` (turns 1, 2 with `SPIKE_NEG_WRONG_KEY=2`): turn 2's batch fails with stderr `these are not the committed rows` (`commit.cpp:482`), the driver exits ≠ 0. This shows the batch really opens turn 1's stack under turn 1's own key (under test keys every stack would share constants).
2. `grep -c -- '--test-keys' out/rk7neg/commands.log` is 0 there too (the negative control does not cheat with test keys).
3. One flipped byte in a copy of `inbox/t3/batch.proof` (scratch inbox) → the client says NO (a sanity check that the client's YES is not vacuous; the full tamper suite is AP).

**(d) Evidence** `docs/spike/evidence/RK-7/`: `provenance.txt`; `rk7.log`; `times.jsonl` (copy); `commands.log` (copy); `keys-audit.txt`; `ledger-report.txt`; `client-session.json` (copy of `out/rk7/client/session.json` — it holds the nonce; acceptable in the local, never-pushed spike branch; **must not** be copied into the public KV-Prove repo); `inbox-listing.txt` (`find out/rk7/client/inbox -type f | sort | xargs ls -l`); `negative.txt`; `per-turn.txt`: a table t | witness s | setup+tie s | batch s | batch B | tie B | client verify s, labelled **measured, n = 1, toy, real keys, not a benchmark**.

**(e)** Depends on: RK-3, RK-5, RK-6 (default `"second"`). Unknowns: none beyond RK-6's. Stop and report if: any turn fails; the client says REJECTS on an honest turn (a binding bug: report the client's line, do not change the client — CC owns it); the ledger counts differ from the formula. Effort: 0.5 day, ~30 min of proving.

---

### RK-8 Two live sessions at once on one provider

**(a) Current behavior.** `5adf39da` keys state and keys by `sid` (`session.py:213-232`) and never overwrites a key file (`O_EXCL`, `:103`), so review M3's "one live session" (overwritten `keys/session.key`) is gone by construction. Not shown: two sessions interleaved; two driver processes at once (the model-setup race of RK-7 (b); `times.jsonl` appends from two processes).

**(b) Required change.** None beyond RK-7's `init`, unless a test below fails.

**(c) Tests.**
```sh
export SPIKE_KV_RUNNING=second
ENV 'python3 spike/session.py init out/rk8 clientA && python3 spike/session.py init out/rk8 clientB'
ENV 'python3 spike/ledger.py snapshot out/rk8 > rk8-snap0.json'
( for t in 1 2; do ENV "python3 spike/session.py turn out/rk8 $t clientA" || exit 1; done ) > rk8-A.log 2>&1 &
( for t in 1 2; do ENV "python3 spike/session.py turn out/rk8 $t clientB" || exit 1; done ) > rk8-B.log 2>&1 &
wait; echo "A,B done"
ENV 'python3 spike/ledger.py snapshot out/rk8 > rk8-snap1.json; python3 spike/ledger.py check rk8-snap0.json rk8-snap1.json'
ENV 'python3 spike/keys_audit.py out/rk8'
ENV 'python3 spike/scan_ids.py out/rk8 clientA --others clientB; python3 spike/scan_ids.py out/rk8 clientB --others clientA'
ls out/rk8/provider/keys/
```
Expected: both logs contain `client… ACCEPTS` for turns 1 and 2; the provers' lock-acquisition timestamps (from `PROVE_STAMP`, `spike/prove.sh:5`, recorded per call in `commands.log` by RK-3) interleave between A and B (show the sequence); `keys/` lists `model/` and two 16-hex `sid` folders with disjoint stack names; `LEDGERS NEVER ROLLED BACK`; `KEYS AUDIT OK`; both scans `NO SESSION ID`.
**Negative controls.** (i) Client A checks B's `inbox/t2` (`python3 spike/session.py check out/rk8 2 clientA --inbox out/rk8/clientB/inbox/t2`, a small subcommand around `Client.turn`) → NO (A computes another name: `turn.json names another stack`). (ii) `python3 spike/ledger.py check rk8-snap1.json rk8-snap0.json` (snapshots swapped) → `ROLLED BACK …`, exit 1, which shows the check can fail.

**(d) Evidence** `docs/spike/evidence/RK-8/`: `provenance.txt`; `rk8-A.log`, `rk8-B.log`; `interleaving.txt` (the prover calls in lock order with session and turn); `keys-listing.txt`; `ledger-check.txt` (both directions); `keys-audit.txt`; `scans.txt`; `negative.txt`.

**(e)** Depends on: RK-7 (`init`), RK-4 (scanner), RK-9 (`ledger.py`). Unknowns: none. Stop and report if: a key file of A changes when only B runs (beyond A's own appended counts); either client rejects an honest turn. Effort: 0.5 day, ~40 min of proving.

---

### RK-9 Budget accounting for ~1,000 turns

**(a) Current behavior.** The prover enforces the limits (§6.3) but nothing reports them. The design note's §2.3 says "the toy's 4096 tails allow about (4096 − 16)/29 ≈ 140 batches per copy"; review L5 notes the weights copy's budget is unplanned.

**(b) Required change.** New file `spike/ledger.py`:
- `report OUT --tails T`: one line per entry of every key file under `OUT/provider/keys/`: `<relpath> <copy|first|model> <stack name or ?> root=<16 hex> count=<n> limit=<T − max(16, T//256) or 16 for pads> left=<limit − n>`. Stack names are recovered by matching `H(name;26)` (§6.3) against the names in `sessions/*.json` (all generations, `retired` included) and `weights`, `safeguard`, `index`. Self-test before printing: at least one entry must match a known name, else `cannot recognize any entry: hash mismatch?`, exit 2.
- `snapshot OUT` → JSON `{relpath: {"key_sha256": …, "entries": {name_hash_hex: [root_hex, count]}}}` on stdout.
- `check A.json B.json` → exit 0 and `LEDGERS NEVER ROLLED BACK: <f> files, <e> entries, <d> counts grew` if every file and entry of A is in B with the same key hash and root and a count ≥ A's; else one `ROLLED BACK <relpath> <entry> <why>` line per finding and exit 1.
- `budget --tails T --t-max t --turns N [--sessions-per-provider S]`: prints the formulas below with numbers.
- The driver refuses to start a batch whose bookings would exceed any copy's limit: before `prove`, `ledger.py`'s functions compute `left` for every stack in the map and for `weights`; if `left < t` (t from the program's `open` lines) → `sys.exit("budget: <stack> has <left> values left, the batch shows <t>")`. (The prover would also refuse, but only after minutes of work, mid-proof.)

**The formula** (one session per batch, no merging, no renewal; from §6.3):
- Values limit per copy or first table: `L(T) = T − max(16, ⌊T/256⌋)`.
- KV copy of turn s, in a session of N turns: `B_s(N) = 2 (save) + 2 (tie) + Σ_{u=s}^{N} t_u`, since batch u opens every stack it reads (s < u) and the one it exports (s = u). It must hold `B_s(N) ≤ L(T)` for s = 1, so **N ≤ k := ⌊(L(T) − 4) / t_max⌋** turns without renewal.
- KV pad entry: 2 (save) + 2 (tie) = 4 ≤ 16, independent of N. First table: 2, independent of N (plus `t` per link if renewal by link, Q1-A).
- Model weights copy: every batch of the provider (all sessions, all regimes — incremental, naive re-proving's and post-hoc's plain batches — and tamper runs) books its weights `t_w`: **total batches per model copy ≤ ⌊L(T_w) / t_w⌋**, minus the copy's tie (2).
- **Toy numbers** (T = 4,096 → L = 4,080; kv `t` = 23 measured on `out/s2`, 29 also seen, NONREGRESSION row 1): k = ⌊4,076/29⌋ = **140** to ⌊4,076/23⌋ = **177** turns. The toy session is capped at ⌊8,191/64⌋ = 127 turns by the position limit (`functions/ints/session.py:41-42`: `offset + positions ≤ 8191`, C = 64), so a toy kv copy **never** needs renewal. The toy **weights copy** allows only ≈ ⌊4,080/23⌋ ≈ **177 batches per provider directory** (if its `t` is 23: **UNKNOWN**, read the `open weights` line): this, not the kv stacks, is the toy's binding budget. Each RK evidence session uses a fresh `OUT` (a fresh provider and model key), and RK uses ~20 batches in all.
- **Production numbers** (fastest, cost-per-commitment A1: T = 2^20 → L = 1,044,480; t = 55): k = ⌊1,044,476/55⌋ = **18,990** turns ≥ 1,000, so no kv renewal for 1,000-turn sessions; at the narrow row length `t` is **UNKNOWN** (planner-computed; it depends on n and `position_bits`), and k must be recomputed with it in EX.
- **Sizes at 1,000 turns** (provider, per session): 2 key files per stack × (104 + 2·72) B = 248 B each → ~0.5 MB; 4 inodes per stack (2 keys, 2 locks) → 4,000 files; a turn-1,000 batch map has 1,000 lines of ~200 B → ~0.2 MB. Client (CC's concern, NONREGRESSION row 10): ~131 KB of tie proof per stack at toy size → ~131 MB per 1,000 turns unless CC keeps digests only.

**(c) Tests.** (1) `ledger.py report` on `out/rk7`: every kv entry's count equals the formula with the `t_u` printed by `plancheck` for each turn; the `weights` entry equals `2 + Σ t_w` over the provider's batches (plus its one-time proof's bookings; list them). (2) `ledger.py budget --tails 4096 --t-max 29 --turns 1000` prints `k = 140`, `renewals needed per stack = ⌈(1000 − s + 1)/140⌉ − 1` and the weights line. (3) **Negative control:** in a scratch session, set a copy entry's count to `L − 1` by a test-only `ledger.py poke` (writes through the same lock and rename, refuses outside `OUT/scratch-*`), then run the next turn: the driver stops with `budget: <stack> has 1 values left, the batch shows <t>`, exit 1, before any prover call (`commands.log` gains no batch line).

**(d) Evidence** `docs/spike/evidence/RK-9/`: `provenance.txt`; `report-rk7.txt` (with the per-entry formula check); `budget.txt`; `negative.txt`.

**(e)** Depends on: RK-2 (format), RK-3 (names). Test (1) needs RK-7. Unknowns: the weights' `t` on the toy; `t` at the narrow row length in production. Stop and report if any count disagrees with the formula (then the formula, or the claim "a batch opens each stack once", is wrong). Effort: 0.5 day, no proving beyond the negative control's planning.

---

### RK-10 Closing: scope statement, forward-compatibility notes, audit hand-off

**(a)/(b)** Write `docs/spike/evidence/RK-10/scope.txt` restating §9 and §10 of this file against the shipped code (with the final commit's file:line for each design choice listed there), and `rows.txt`: for NONREGRESSION rows 4, 15, 17, the evidence files that bear on them and the residual gap (row 17: the shared-batch metadata, OI-4). The independent auditor (not the agent that did RK-1…RK-9) reads the evidence and marks rows 4 and 15 **verified** or not, and row 17 **verified for one session per batch** or not.

**(c) Test.** The auditor re-runs, on the host, from the final commit: `keys_audit.py out/rk7`, `scan_ids.py out/rk7 client --plant`, `ledger.py check` of RK-8's snapshots, and `grep -c -- --test-keys out/*/commands.log` (all zeros). Negative control: the auditor plants a key copy (`keys_audit.py --plant`) and sees it caught.

**(d) Evidence** `docs/spike/evidence/RK-10/`: `scope.txt`, `rows.txt`, `audit.txt` (the auditor's commands and outputs).

**(e)** Depends on: RK-1…RK-9. Effort: 0.5 day.

---

## 8. Evidence index

All under `~/zk-inference/fp2-spike/docs/spike/evidence/` on branch `rk/real-keys`. Every directory has `provenance.txt` (§7 preamble).

| Dir | Files | Shows |
|---|---|---|
| RK-1 | `build-cpu.log`, `build-verifier.log`, `refusals.txt`, `rk1-turn1.log`, `negative-control.txt`, `fixes.txt` | `5adf39da` builds; the new key path fails closed |
| RK-2 | `keyfile-checks.txt`, `lock-test.txt`, `diff.txt` | key files are checked; the ledger lock excludes |
| RK-3 | `generations.txt`, `negative-same-key.txt`, `keys-audit.txt`, `retry.txt`, `commands.log` | one key and ledger per (session, turn, generation, role); renewal changes the root; no test keys |
| RK-4 | `scan-rk7.txt`, `scan-rk7-plant.txt`, `scan-rk8-A.txt`, `scan-rk8-B.txt`, `scan-negative.txt`, `scanned-files.txt` | no session id in client-visible files (row 17, one session per batch) |
| RK-5 | `ledger-hashes.txt`, `kv-identical.txt`, `stop.txt`, `negative.txt`, `turn2.log`, `variant.txt` | the witness pass books nothing and yields the batch's k,v |
| RK-6 | `second-running.txt`, `regression.txt`, `plan-4-settings.txt`, `prove-weights.log`, `prove-second.log`, `prove-2p23.txt`, `mismatch.txt` | row length is a parameter; `weights` and `second` both prove |
| RK-7 | `rk7.log`, `times.jsonl`, `commands.log`, `keys-audit.txt`, `ledger-report.txt`, `client-session.json`, `inbox-listing.txt`, `negative.txt`, `per-turn.txt` | a 3-turn real-key session proves; CC's inputs |
| RK-8 | `rk8-A.log`, `rk8-B.log`, `interleaving.txt`, `keys-listing.txt`, `ledger-check.txt`, `keys-audit.txt`, `scans.txt`, `negative.txt` | two live sessions, disjoint keys, ledgers only grow |
| RK-9 | `report-rk7.txt`, `budget.txt`, `negative.txt` | the ledger matches the formula; the budget refusal works |
| RK-10 | `scope.txt`, `rows.txt`, `audit.txt` | the auditor's verdict on rows 4, 15, 17 |

---

## 9. Out of scope, and the RK choices that bear on later work (forward compatibility)

| Out of scope | Owner | RK choice that bears on it | Blocks it? |
|---|---|---|---|
| **Forks** (two continuations of one prefix) | none (D3) | Names are `f(nonce, t, g)` with no branch id (§6.2). | No, if a fork is a **new session** (new nonce) whose turn 1 reads the parent's stacks: the map can name any stack's key files, and the parent's ledgers count the child's opens (the budget formula then sums over all descendants). Yes, if forks must share the parent's nonce: two children's turn t would collide on `name(nonce, t, 0)`. Documented limit. |
| **Crash recovery** | none (D4) | Ledger writes are whole-or-nothing (rename + fsync); a turn that dies leaves a retired generation (RK-3). | No. Recovery would only add a "resume from retired" path. |
| **GPU prover** | BI | Per-stack key files and the map are CPU-only: `--session-keys` is refused off-toy (`cpu/main.cpp:293-294`); the GPU prover has no session slot and keys one file per keep folder (`prover/ledger.cpp:103-107`), with **marks** on another disk (`:34-39`, MACHINE.md:78) that the CPU route lacks. | Not blocking but real work: one key file per stack ports to the GPU's per-folder model (one keep folder per kv stack, its `key` and `master/key`), plus a map from stack to folder and marks. Open issue OI-1. |
| **Merges** | EX/FT | A merged stack is a new stack: new name (`f(nonce, "merge", inputs, g)`), new key files, fresh ledgers; inputs are retired, their ledgers kept. | No. |
| **Cross-session batching** | EX/FT | One map per batch can hold many sessions' stacks; names and frames are opaque. | Not for keys. But see OI-4 (what a shared batch program reveals). |
| **Renewal end to end** (a client accepting a renewed generation) | EX | RK allocates generations and shows a renewed root differs (RK-3); it hands no renewed stack to a client. | Depends on Q1. |
| **Tamper suite, leak test** | AP | RK keeps `5adf39da`'s scratch-key tamper path. | No. |
| **Timing, tax** | EX/FT | RK records n = 1 times, labelled not a benchmark. | No. |
| **Client hardening** | CC | §6.8. | No. |

---

## 10. Open issues

- **OI-1 (Big Iron).** The scheme is toy- and CPU-only as built: `--session-keys`, `--weights-key`, `--master-key` and `--seed` are refused unless the program header says `toy` (`cpu/main.cpp:293-294`; upstream `:282-283` for the latter three). The GPU prover refuses key files without the "keyed streams" record (`prover/ledger.cpp:125`), keys per folder, and marks keys; it has no `session` slot. BI must port per-stack keys (see §9) and add marks.
- **OI-2 (toy vs `proofs`).** `examples/toy.par` declares `proofs = 16000` (S1-results §0.1), but the toy's ledger allows ~140–177 opens of a copy (RK-9). The relation between the `proofs` parameter and `weight_tails` on toys is **UNKNOWN** (find out: grep `proofs` in `plan/` and `statement/`, and how the planner derives tails from it at non-toy settings). It does not affect RK, but EX/FT campaigns must budget the toy weights copy (~177 batches per provider directory) or renew it by an upstream link (`plan/link.py:1-13`: new folder, new key; review L5).
- **OI-3 (renewal flavor).** Upstream renews a copy by a **link**: same stack name, a new folder with a new key, and the link proof (the tie alone) against the unchanged first table (`plan/link.py:6-8`; PROTOCOL.md:159; MACHINE.md:64). The brief's wording, "renewal = new name + new key", cannot link to the old first table, because the link's `once` reads `master/<same name>` (`cpu/commit.cpp:377`) and the frame is keyed by the name. A new-name renewal needs an equality proof between generations (a twin, PROTOCOL.md:161, or a one-input merge). Q1 asks the owner to choose; RK's allocation supports both.
- **OI-4 (row 17, shared batches).** In a cross-session batch every client plans the same batch program, whose public session config (`functions/ints/session.py:8-11`, written into the program, `:18`) holds every slot's `offset`/`position` (so every co-batched session's prefix length P and turn index) and every stack's name and frame. Frames hide the nonce and chain, but P, c, and the linkability of a session's stacks across batches (same names in every batch that reads them) are visible to co-batched clients. RK's scanner covers single-session batches only. FT-1 must either put this into Λ (NONREGRESSION row 17) or change the layout.
- **OI-5.** `spike/evidence.sh` and `spike/bench.sh` in the spike tree contain a host user and host name and stale tamper names; they are local-only, but nothing from them may be copied into the public KV-Prove repo.
- **OI-6.** `RULES.md` still lists the old milestone files (`milestones/1-honest-toy.md` … `4-ship-it.md`); it should list the eight current ones. (Not RK's file; flagged for the lead.)

### All UNKNOWNs in this file, and how each is resolved

| Unknown | Resolved by |
|---|---|
| Whether `5adf39da` compiles | RK-1 build |
| Whether a fresh directory needs `./build.sh fetch` | RK-1 build |
| Whether any RK path uses a key file made with default umask | RK-2 tests (any refusal names the file) |
| Whether any client-visible file embeds a provider path | RK-4 scan |
| Whether a fabricated placeholder head suffices for the witness pass | RK-5 test 2 |
| Whether `cpu/calls.py` exits when the prover exits | RK-5 test 3 |
| The toy's `second_running` (57,344 by reading) | RK-6 step 0 |
| Whether the verifier accepts a kv fold of another row length | RK-6 test 4 |
| `t` of kv opens at each row length; toy weights' `t` | RK-6 test 2; RK-9 test 1 |
| Prover time and memory at literal 2^23 on the toy | RK-6 test 5 |
| Production `t` at the narrow row length | EX (planner at production settings) |
| `proofs = 16000` vs toy tails | OI-2 |

---

## 11. Done when

RK-1 … RK-9 each have their evidence directory complete as listed in §8, every expected output and every negative control matching, on commits of `rk/real-keys`; and in RK-10 the independent auditor marks NONREGRESSION **row 4** and **row 15** verified and **row 17** verified for one session per batch (with OI-4 recorded as its residual gap). Reporting "not done" or "unknown" for any item is acceptable; an unchecked claim is not.

## 12. Decisions still open (for the owner)

- **Q1 Renewal flavor.** (A) Upstream's link: same public name, a new copy key file, a link proof against the unchanged first table — cheap, already in FlashProve 2, ports to the GPU's per-folder keys. (B) New name and new keys for first table and copy, plus an equality proof binding the new generation to the old — the brief's wording; needs the twin or merge machinery (EX/FT). (C) Both: A for read-budget renewal, B for merges. RK builds the allocation either way; the answer decides what EX builds.
- **Q2 Toy meaning of "2^23" and "2^28".** (A) Mode names: `"second"` (toy 57,344 ↔ production 2^23) and `"weights"` (toy 245,760 ↔ production 2^28), both proved in RK; literal 2^23 tried for one or two turns; literal 2^28 planned only. (B) Literal 2^23 and 2^28 on the toy (2^28 is estimated not to fit the host's 30 GB). (C) Ratio-preserving toy values (245,760 and 245,760/32 = 7,680). RK-6 is written for (A); (C) only changes the values passed.
- **Q3 Default row length for RK-7 and RK-8.** `"second"` (narrow, as "start narrow" suggests), or `"weights"` (the spike's measured status quo)?
- **Q4 Name length.** 18 digits instead of 12 (§6.2), for collision-free shared batch headers?
- **Q5 Client verdict in RK.** Is the existing client's YES on RK-7's turns required for RK to close, or recorded only, with CC owning acceptance? This file assumes: recorded, and a NO stops RK for a report.

## Lead decisions on §12 questions (2026-12-19; the owner may override)

Per the owner's principles (match FlashProve 2; technical choices are the lead's):
- **Q1 Renewal:** follow FlashProve 2. Renew with the same name, a new copy key and a link proof (option A), and use an equality proof (twin or merge) only where merging needs one, i.e. A for read budget and B for merges. Not implemented in RK: by RK-9's formula a production KV copy lasts about 19,000 turns and a toy KV stack never needs renewal.
- **Q2 Toy meaning of the row lengths:** use FlashProve 2's own two layouts, the modes `"second"` (narrow, as the safeguard stack) and `"weights"` (option A). Literal 2^23 and 2^28 values are measured at production scale in Extendable and Big Iron.
- **Q3 Default for RK-7 and RK-8:** `"second"` (narrow).
- **Q4 Name length:** yes, 18 digits.
- **Q5 Client verdict:** recorded, not required. A NO stops RK for a report. Acceptance belongs to Clean Client.

## Owner review, round 1 (Q&A, 2026-12-19)

- **The RK-1 … RK-10 plan and order are approved.** Steps that touch disjoint files may run in parallel.
- **RK-2:** fix the ledger lock race properly now, and reject unsafe key files. Don't rely on the global prover lock.
- **RK-5, changed by the owner:** fold the witness pass into the proving call now (one prover call per turn; KV_t committed inside that call before the export's challenges, preserving §3.1's ordering of the design). This supersedes the "clean stop, merge later" plan. If folding is impossible within FlashProve 2's prover, the agent stops and reports exactly why, with file:line evidence. Only then does the clean-stop fallback (`--stop-after N`, books nothing) get built. In either case the turn's cost must be reported per turn, the witness included.
- **RK-6** is approved as specified: both FlashProve 2 layouts on the toy, default narrow; production size later.

## Owner review, round 2 (Q&A, 2026-12-19)

- **RK-7 done bar raised:** the real-key session must run **at least 10 turns**, every turn proving, with the negative control (a wrong key for turn 1 makes turn 2 fail). RK-8 (two interleaved sessions) is unchanged.
- **Toy budget raised (RK-9):** the toy's weights copy runs out after about 177 proofs per provider setup. Choose toy parameters with more randomness (tails) for the weights copy and the KV stacks, so the long sessions and test suites of RK, EQ and AP don't hit the limit. Record the new values and the resulting budgets with the ledger formula. Production parameters are unchanged.
- **New RK-11, GPU session keys (owner: in Real Keys now):** port the per-session, per-generation key slot and ledger to FlashProve 2's GPU prover. Today it takes KV salts from the weights' key (`prover/kept.cu` ~:71-80, :177 per the B2b report). It must be built by CI (Big Iron BI-0 workflow) and stay untested until the H100. Acceptance: compiles and links for sm_90a in CI; a code review shows the same invariants as RK-2 and RK-3; a CPU-side equivalence check of the key and label derivation where possible.
- **Batch privacy (matches FlashProve 2):** other clients in a shared batch may see each session's prefix length, as FlashProve 2 shows request lengths. Commitment names must not let anyone link a session across batches; RK-3 and RK-4 must demonstrate that.

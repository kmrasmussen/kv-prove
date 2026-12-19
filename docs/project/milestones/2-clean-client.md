# Milestone: Clean Client (CC)

**Status:** full-precision draft, 2026-12-19. Not dispatchable until the owner and the lead have reviewed this file and answered "Decisions still open" (§12). Agents are dispatched to one sub-milestone ID (CC-1 … CC-10).

**Pinned code.** "Spike" references are to `~/zk-inference/fp2-spike`, branch `spike/S1`, commit **`5adf39da`**, read with `git show 5adf39da:<path>` (the working tree may differ). "Upstream" references are to `~/zk-inference/flashprove-v2-upstream` at **`c0b9013`**. The spike changed only `verifier/src/main.rs` (+5/−1) and `verifier/src/stacks.rs` (+7) of FlashProve 2's verifiers (`git diff --stat c0b90132 5adf39da -- verifier proved client check.py`), so every other verifier or client file cited as "upstream" is identical in the spike. CC starts from the final commit of RK (`rk/real-keys`, RK-10), which does not exist yet. An agent that finds a cited line moved in that commit says so in its report and does not silently re-target. Line numbers were read by the spec author on 2026-12-19.

**Correction to the brief.** The brief names "`src/verifier.rs`, `src/batch.rs`, `src/twin.rs`" at upstream's top level. They are `proved/src/verifier.rs`, `proved/src/batch.rs`, `proved/src/twin.rs`: the crate of `fv`, the Aeneas-proved verifier. Upstream has **two** Rust verifiers, and this spec keeps them apart:
- **`verifier/`**, "the direct verifier": "the tool of indexers, providers and tests, has no dependencies and no theorem … Clients run check.py, which asks ../proved, and this one only with --toy or --unkept" (`verifier/README.md:3`).
- **`proved/` (`fv`)**: "the verifier that clients run, in Rust, for Linux and for the browser. Its core is proved …" (`proved/README.md:3`). "The theorems say nothing of toys" (`proved/README.md:13`).

**Global rules.** `../RULES.md` applies in full: rule 1 (no `--test-keys`), rule 2 (client boundary: this milestone), rule 3 (timing protocol), rule 4 (the three regimes by name; per turn or cumulative; measured, model or projection). Every prover call runs as `flock /tmp/kvprove-prove.lock nice -n 10 …`. Functional client runs need no lock. Timed client runs take the lock (CC-8), so that no prover runs during a timing. Every toy result says: toy spec (`examples/toy.par`, `toy = true`), real PRF keys, toy security (~12 bits, planner audit UNCERTIFIED), not the fastest spec, and the direct verifier's `YES TOY UNCERTIFIED`, which proves nothing at 128 bits.

---

## 1. Goal

A client that runs as **its own process, from its own copy of the code, with its own build of FlashProve 2's verifier**. It reads only its own home folder (its state, its planned programs, the inbox the provider fills) and its own code tree. It accepts a turn only if all of these hold:
- its own programs, planned from public texts and its own session state, accept the provider's proofs;
- the model commitment is the one pinned at session start by its trust root;
- the turn's prompt is the client's own;
- every stack read is one that the client itself accepted earlier, in order;
- the new stack's tie passes under the frame that the client computed.

It keeps the smallest state that does not slow verification. Its per-turn verification time, bytes and storage are measured on one core against FlashProve 2's own check at comparable size, and reported as a verification tax across the three regimes.

## 2. Claim this milestone earns

**Verification doesn't trust the provider** (toy scale, CPU route, one session per batch): a provider who changes the program, drops the export rule, substitutes keys or heads, swaps the model, changes the prompt, or hands over extra or linked files gets a NO. A file-access trace shows the client never opens a provider path.

What CC does **not** claim:
- the full tamper suite and the leak test (AP);
- bit-equality (EQ);
- any proving tax (EX/FT);
- the GPU route or `fv` (BI/SI; see CC-9 for what `fv` would need);
- 128-bit security;
- anything about shared, cross-session batches (RK OI-4).

## 3. Guards

- **Row 3** (`kv_out` binding vacuous in production): the export rule is in the client's own planned program (`functions/ints/rules.py:906-908`, spike). CC-4 shows that a proof of a program **without** the export rule passes under the provider's program and fails under the client's.
- **Row 16** (client trusts provider-made verifier data): the client plans every program itself, takes no program, key, keep folder or head from the provider beyond FlashProve 2's trust model (§6.4), and pins the model commitment (CC-3). CC-2, CC-4 and CC-6 evidence this.
- **Also bears on row 10** (client holds digests only; verify time and bytes per turn reported): CC-5 and CC-8 replace "~132 KB of tie per turn" with measured state sizes. Row 10 is not CC's to close: SI closes it at real scale.

## 4. Depends on

- **RK-7**: a 3-turn real-key session and its hand-over, RK §6.8.
- **RK-3**: names with generation, `turn.json`, and the refusal `turn.json names another stack`.
- **RK-4**: no session id in client-visible files.
- **RK-6**: `kv_running` in `params`, and the `plancheck` subcommand.
- **RK-8**: two clients on one provider, for CC-6's negative control.
- **RK Q5 (lead decision):** "Acceptance belongs to Clean Client" (RK §12, lead decisions). The RK client's verdict is a smoke check; CC replaces that client.

EQ may run in parallel. AP depends on CC: AP's tamper suite runs through CC's client.

## Owner decisions (Q&A round 5, 2026-12-19)

- **Where it runs:** like FlashProve 2's client. Extend FlashProve 2's own Rust verifier (one CPU core; also buildable to WebAssembly). No new verifier.
- **Client state:** anything feasible that keeps verification cheap, as long as it stays realistic for consumer hardware. Report the storage it costs, per turn and cumulative. Default: digests plus whatever measurably lowers total verification time.
- **Trust root:** the same as FlashProve 2. Listed keys or kits, or keys the client makes and keeps itself (Lean's keep), extended to session turns.
- **Verification budget:** a turn's check costs at most about **2×** a single FlashProve 2 request check (0.3–0.9 s on one CPU core), measured on comparable sizes. Above that is a finding to report. Cumulative verification is reported as a verification tax against post-hoc single-shot and naive re-proving.

### §5.1 How these decisions map to FlashProve 2 (what FlashProve 2 already answers)

| Question | FlashProve 2's answer (cited) | CC's choice |
|---|---|---|
| Which verifier checks a **toy**? | check.py: "Without them there is no verdict, but for a toy or with --unkept for an unlisted key by the provider's tool (verifier/)" (`check.py:21`); `run()` sends `"thin"` calls to `VERIFIER` = `verifier/target/release/verifier` (`check.py:67`, `:376`). `fv`: "The theorems say nothing of toys" (`proved/README.md:13`). | The toy route uses **`verifier/`** with `--toy`, as FlashProve 2's own client does. It is extended only where a test fails (CC-7). `fv` is not changed in CC. CC-9 states what `fv` would need and how that affects its Aeneas proof. The WebAssembly requirement is §12 Q1. |
| Where do programs and keys come from? | "Make the verifier key yourself … `run/kit.py plan PK --spec V` …" (`guide/client.md:44`); "You took this code, commitments and digests from a voucher, not from the provider … Whoever gives you these can make any yes" (`:16`); "You built the verifier yourself from this code" (`:17`). Index records may come from the provider and "are checked" against your own (`:44`). | The client plans every program itself, from its own tree's public texts (`examples.files_of("toy")`) and its own state (CC-4). It takes index seals from the provider only to check them against its own index programs (as the spike does, `spike/session.py:487`, `:491-494`). It uses its own verifier build (CC-1). |
| Which model? | Four trusted digests (WEIGHTS, SAFEGUARD, VK, TEXT) come from a voucher (`guide/client.md:4`), "not from the provider" (`:16`). | The client pins the weights' and safeguard's ID lines at session open from a `voucher.json` it gets out of band (CC-3). On the toy the voucher is a separate process that plans and checks itself, i.e. "keys the client makes and keeps itself", without Lean. |
| What is kept between checks? | `fv hold PLAN IDS ONCE heads=FILE` "checks the one-time proofs, writes their heads, and prints held="; `fv check PLAN IDS heads=FILE held=HEX BATCH` "checks a batch behind such heads" (`proved/bin/main.rs:60-62`). "Commit proofs and links are checked once … a kept yes isn't checked again" (`check.py:19`). The provider sends "keep/STACK.proof (the commit proof) and .names, unless HOME has them" (`client/README.md:12`). | Default state = **kept heads** (the verifier-readable prefix of each accepted one-time proof or tie, plus names), pinned by digests in `session.json` (CC-5). The model's one-time proofs are checked once, at open (CC-3). |
| When does a batch's YES count? | "A batch's yes counts only beside the yes of a commit proof or link that prints the same line, for both commitments" (`verifier/README.md:8`). | The client parses the verifier's `<stack> <id> <head>` lines (`verifier/src/main.rs:875`) and requires each to equal the line it accepted or pinned (CC-3). |
| Prompt binding | "Prompt, temperature and your share of the seed come from your own files … Only reply, share, score, bits and receipt with its opening come from the provider" (`guide/client.md:18`); verifier `--requests FILE: the client's own lines, one for each receipt … Only number, score, bits, receipt and opening are then taken from the provider's` (`verifier/README.md:17`). | The client passes its **own** request line with `--requests` (CC-4). At `5adf39da` it passes the provider's `--openings` instead (§7 CC-4 (a)), so nothing ties the proved prompt to the client's. |
| Exit codes | check.py: "0 passed, 1 a no, … 3 no verdict" (`check.py:27-28`); `verifier/`: YES 0, NO 1, NO VERDICT 3 (`verifier/README.md:8`). | `client.py` exits 0 ACCEPTS, 1 REJECTS, 3 NO VERDICT. |
| Isolation | check.py re-executes itself with `-I` so "No module comes from the caller's folders" (`check.py:37-39`). A check works in a private copy (`guide/client.md:11`: "A check that is killed leaves texts in ~/.cache/proved-inference/work.*"). `own.handed` reads "a plain file below a folder from someone else … No link is followed" (`own.py:330-331`). `own.fence` restricts **writes** by Landlock (`own.py:364-365`). | The client runs Python with `-I`, copies the inbox into a private work folder with no-follow opens, and is traced (CC-2, CC-6). |

What is **not** answered by FlashProve 2 is in §12.

---

## 6. Interfaces and data formats

Everything here is the **target** after CC. Where RK's interface (RK §6.6, §6.8) changes, the change is marked **[CC]**.

### 6.1 Processes, trees and folders

| Thing | Path (on the x86 proving host) | Who writes it | Who reads it |
|---|---|---|---|
| Provider code tree | `~/kvprove-cc/$C/` (from `git archive`, as RK §7) | deploy | provider |
| **Client code tree** **[CC]** | `~/kvprove-cc/$C.client/` (a second `git archive` of the same commit) with its **own** `verifier/target/release/verifier` built there | deploy, client's build | client only |
| `OUT` | `~/kvprove-cc/$C/out/<run>/` | provider | provider |
| Provider private | `OUT/provider/` (RK §6.1) | provider | provider only |
| **Client home** `HOME` | `OUT/<client>/` (RK's location, kept so that RK-4's scanner and RK's hand-over still work) | client (all files but `inbox/`), provider (`inbox/` only) | client; provider reads only `HOME/outbox/` |

The client process is started as `cd ~/kvprove-cc/$C.client && python3 -I spike/client.py HOME …`. It is given `HOME` only, never `OUT`. It derives no other path from `HOME` (no `HOME/..`).

### 6.2 Client → provider: `HOME/outbox/hello.json` [CC]

Written once by `client.py HOME open`. The provider reads only this file of the client's:
```json
{"format": "kvprove-hello 1", "nonce": "<32 hex>", "params": {"kind": "ten", "C": 64, "kv_running": "second"}}
```
At `5adf39da` the provider reads the nonce from the client's `session.json` in the same process (`spike/session.py:557-560`). RK-7's `init OUT [CLIENT]` creates the client and its nonce on the provider's side (RK §7 RK-7 (b)). **[CC]** `init` instead reads `OUT/<client>/outbox/hello.json`, and refuses (`sys.exit("no hello from <client>: run client.py HOME open first")`) if it is missing.

The toy's prompts are the public function `prompt(t)` (`spike/session.py:112-115`) on both sides, and its reply is fixed (`:118-125`). That is a toy simplification, kept. The client's own request line is built from its own copy of `prompt(t)` (§6.5).

### 6.3 Provider → client: the inbox of turn T

RK §6.8 lists `HOME/inbox/t<T>/`. **[CC]** The client sorts every file into exactly one class:

| File | Class | Used by the client |
|---|---|---|
| `turn.json` | required | name, generation and turn checks (RK-3) |
| `batch.proof` | required | batch check |
| `receipts` | required | `--receipts` |
| `layout` | optional (present iff the plan shares slots) | `--layout` |
| `openings` | allowed, **not read** (see CC-4 step 0) | — |
| `index.seal` | required | checked against the client's own `index.jsonl`, then `--seal` |
| `<name>.proof` | required (`<name>` = `turn.json["stack"]`) | tie check; its head prefix is kept |
| `public/<name>.names` | required | `--names`; kept |
| `weights.proof`, `safeguard.proof`, `ranges.index.seal`, `guard.index.seal`, `public/weights.names`, `public/safeguard.names` | **open-only**: read only by `open` (§6.6). In a turn inbox they are allowed and **not read**. | — |
| `past/<name_j>.head`, `past/<name_j>.names` for j < T | only in mode `digest` (CC-5) | `--head`/`--names` after a digest check |
| anything else | **refused**: the turn is REJECTED | — |

The intake rules (CC-2) are:
- `HOME/inbox/t<T>` is a directory and not a link;
- every entry is a regular file (`lstat`), with `st_nlink == 1`, opened with `O_NOFOLLOW`;
- sizes: `batch.proof` ≤ 2^26 B (check.py's cap for a proof, `check.py:329`), any other ≤ 2^26 B, `turn.json` ≤ 4 KiB;
- no name contains `/` beyond `public/` or `past/`, and none contains `..`.

**[CC] Hand-over change:** `Provider.hand_over` (`spike/session.py:429-445`) copies the open-only files only when `t == 1`, and in mode `digest` it also writes `past/`. It still never sends a provider path, key, map, program or `.jsonl` file, and it stops skipping missing files silently: at `:442-444` it does `if path.exists(): shutil.copy(...)`; it must raise `sys.exit(f"hand-over: {path} is missing")` for every **required** file. Review H2 noted that a silently skipped `batch.proof` let a "NO" happen for a trivial reason (`docs/design/review-real-keys.md`, H2).

### 6.4 What the client trusts (trust root on the toy route)

1. **Its code:** the client code tree at the deployed commit. `provenance.txt` records `sha256` of `spike/client.py`, `spike/public.py`, `verifier/target/release/verifier` (client tree), `examples/toy.{model,constraints,par}`.
2. **Its verifier:** built by the client in its own tree (`./build.sh verifier`, the path used by `plan/first_visit.py:25`).
3. **Its programs:** planned by itself every turn (§6.5). It never runs the verifier on a program file outside `HOME/programs/`.
4. **The model commitment:** `HOME/voucher.json` (§6.7), given out of band before `open`.
5. **Its own state:** `HOME/session.json` and `HOME/accepted/` (§6.6), checked against the digests that `session.json` records before each use.

It takes from the provider only: proofs, ties, names, receipts, the layout, and index seals (which it checks against its own index programs). This matches `guide/client.md:18` and `:44`.

### 6.5 Planning (how it obtains programs and verifier keys)

`public.plan_programs(HOME/programs/t<T>, C, record)` is moved unchanged from `spike/session.py:155-184`, called with `weights=None`, which gives `{"settings": home}` (`:169`). It plans from `examples.files_of("toy")` (`:164`), the session record built by `public.session_record(nonce, stacks, T, g)` (RK §6.2), and `row.TOYS[KIND][1]` plus `{"kv_running": …}` when that is not `"weights"` (RK-6). `public.kv_programs` (`:187-198`) writes the tie program `HOME/programs/t<T>/plan/0/<name>.jsonl`.

The client's own request line for turn T, written to `HOME/requests/t<T>.jsonl` (one line, `\n`-terminated), is exactly `json.dumps(request(prompt(T)))` with `request` and `prompt` as at `spike/session.py:112-125`:
```json
{"prompt": [5, …56 tokens…], "reply": [0, 0, 0, 0], "seed": "1111…(64 hex)", "temperature": 0}
```
The verifier reads `prompt`, `reply`, `seed` and `temperature` from the client's line and `number`, `receipt` and `score` from the provider's (`verifier/src/requests.rs:40-56`).

### 6.6 Client state [CC] (extends RK §6.6)

`HOME/session.json`. It is written atomically (temp file in `HOME`, `fsync`, `rename`) and only after a verdict ACCEPTS:
```json
{"format": "kvprove-client 1",
 "nonce": "<32 hex>",
 "params": {"kind": "ten", "C": 64, "kv_running": "second"},
 "mode": "head",
 "model": {
   "weights":   {"line": "weights <64 hex id> <64 hex head>",   "head_sha256": "<64 hex>", "names_sha256": "<64 hex>", "head_bytes": <int>},
   "safeguard": {"line": "safeguard <64 hex id> <64 hex head>", "head_sha256": "…", "names_sha256": "…", "head_bytes": <int>}},
 "stacks": {
   "1": {"name": "kv<18 digits>", "generation": 0,
         "description": "kv session …, turn 1, generation 0, P 1, c 60, chain <64 hex>",
         "shown": "kv frame <64 hex>, laid as <…>",
         "root": "<64 hex>",
         "line": "kv<18 digits> <64 hex id> <64 hex head>",
         "head_bytes": <int>, "head_sha256": "<64 hex>", "names_sha256": "<64 hex>"}}}
```
- `line` is the verifier's own output line `<stack> <ID> <head hash>` (`verifier/src/main.rs:875`). ID = `hash(frame, head[2..34]; Id)` and head hash = `hash(head; File)` (`verifier/src/stacks.rs:51-56`). Here `frame` is the program header's value for the stack's key (`stacks.rs:40-41`), i.e. `shown`.
- **Head bytes.** The verifier reads only the first `INDEX + 32·(1 + rows)` bytes of a `--head` file, with `INDEX = 66` and `rows = cards · total` of the batch program's `given` line for that stack (`stacks.rs:11-12`, `:44-49`, `:143-146`; `start_of`, `main.rs:126-134`). Layout (`stacks.rs:11`, `:146-150`):

  | Bytes | Content | Check |
  |---|---|---|
  | 0..2 | options | `head[0] ≤ 1`, `head[1] = 0` |
  | 2..34 | root of the first table's seal | — |
  | 34..66 | `hash(copy root; Copy)` | must equal the hash of the names' root |
  | 66.. | the index: z (32 B) ‖ answers (32·rows B) | — |

  `accepted/<name>.head` is that prefix of the tie, and `head_bytes` is its length. The exact `rows` for a kv stack at `kv_running = "second"` is **UNKNOWN**. CC-5 step 0 prints it from the client's batch program; expected a few hundred bytes.
- `accepted/<name>.names`: 36 bytes, u32 1 ‖ root (`stacks.rs:147`; RK §6.6).
- `accepted/weights.head`, `accepted/safeguard.head` (+ `.names`): the same prefixes of the model's one-time proofs, written at `open`.
- **Mode `tie`** (today's behavior, kept for measurement only): `accepted/<name>.proof` is the whole tie (~131 KB, S1-results §2.1).
- **Mode `digest`**: `accepted/` holds nothing per kv stack. `session.json` keeps `line`, `head_sha256`, `names_sha256`, `head_bytes`, and the heads come from the inbox's `past/` each turn.

Not state (deletable caches): `HOME/programs/`, `HOME/work/`, `HOME/inbox/`. Logs: `HOME/verdicts/t<T>.json` (§6.8) and `HOME/times.jsonl` (the client's own; it never writes `OUT/times.jsonl`, which `spike/session.py:474` and `:564` do at `5adf39da`).

`HOME/snapshots/before-t<T>/` holds a copy of `session.json` and `accepted/` taken just before T is accepted. CC-8's repeated timings use it. It is evidence scaffolding, not state, and is excluded from the storage figures.

### 6.7 `HOME/voucher.json` (trust root for the model) [CC]

```json
{"format": "kvprove-voucher 1", "who": "<free text: who vouches>",
 "weights": "weights <64 hex id> <64 hex head>", "safeguard": "safeguard <64 hex id> <64 hex head>",
 "params": {"kind": "ten", "C": 64, "kv_running": "second"},
 "texts_sha256": {"toy.model": "…", "toy.constraints": "…", "toy.par": "…"}}
```
On the toy it is made by `client.py VHOME vouch MODELDIR`, run in the client tree by a **separate home** `VHOME`, where `MODELDIR` is a copy of the provider's public model files (the open-only files of §6.3). The vouch command plans its own one-time and index programs, checks the files exactly as `open` does, and prints the voucher. Who copies `MODELDIR` and `voucher.json` is the test harness, and the evidence says so. This is FlashProve 2's "keys the client makes and keeps itself" (§5.1), without Lean (§12 Q1, CC-9).

### 6.8 Verdict record `HOME/verdicts/t<T>.json` [CC]

```json
{"turn": T, "generation": g, "stack": "kv…", "mode": "head",
 "verdict": "ACCEPTS" | "REJECTS" | "NO VERDICT", "reason": "<one line>",
 "plan_seconds": float, "verify_seconds": float, "verify_cpu_seconds": float,
 "inbox_bytes_used": int, "state_bytes": int, "cache_bytes": int,
 "calls": [{"what": "index|tie|batch|weights|safeguard|ranges.index|guard.index",
            "argv": ["<paths relative to HOME or the client tree>", …],
            "exit": int, "seconds": float, "cpu_seconds": float, "max_rss_kb": int,
            "lines": ["<every stdout line of the verifier, at most 200>"]}],
 "programs_sha256": {"<path relative to HOME>": "<64 hex>"}}
```
`verify_seconds` is the sum of the calls' wall seconds, measured with `time.perf_counter()` around each `subprocess.run`. CPU seconds and max RSS come from `resource.getrusage(RUSAGE_CHILDREN)` deltas (`ru_utime + ru_stime`, `ru_maxrss`). Planning is timed separately, also with `perf_counter`.

### 6.9 Client CLI [CC] (`spike/client.py`, client tree)

```
python3 -I spike/client.py HOME open [--mode head|digest|tie]   # new session: nonce, params, outbox/hello.json; needs HOME/voucher.json
                                                               # and HOME/inbox/model/ (the open-only files); checks the model once, pins it
python3 -I spike/client.py HOME check T                         # checks HOME/inbox/t<T>; exit 0 ACCEPTS, 1 REJECTS, 3 NO VERDICT
python3 -I spike/client.py HOME check-plain T                   # FlashProve 2's check of plain T (naive re-proving's turn T), HOME/inbox/plain<T>
python3 -I spike/client.py HOME bench T [--plain] --repeat N    # re-checks turn T against snapshots/before-t<T>, accept=False, N times (CC-8)
python3 -I spike/client.py VHOME vouch MODELDIR                 # prints a voucher.json for the model files in MODELDIR
python3 -I spike/client.py HOME size                            # state, cache and per-stack bytes (CC-5)
```
Last stdout line, always: `turn <T>: ACCEPTS (<n> verifier calls, verify <s> s, plan <s> s)` / `turn <T>: REJECTS: <reason>` / `turn <T>: NO VERDICT: <reason>`, with `plain <T>` or `open` in place of `turn <T>` where it applies.

The CLI has **no option that takes a program, key, keep folder or provider path**. Start-up refusals (exit 3, `NO VERDICT`):
- `HOME` lacks `session.json` with `"format": "kvprove-client 1"` (except for `open` and `vouch`);
- `HOME` contains a `provider/` directory or a file `sessions/*.json` (i.e. it looks like `OUT` or a provider folder);
- the environment holds any variable starting `SPIKE_NEG_` or `FP2_` (test hooks of a dishonest provider, CC-4).

`spike/session.py turn OUT T [CLIENT]` **[CC]** proves and hands over only. It no longer runs a client in its own process (today `turn()` does both, `spike/session.py:557-566`). Its last line becomes `turn T: handed over to <OUT>/<CLIENT>/inbox/t<T>`.

---

## 7. Sub-milestones

Work happens on a new local branch **`cc/clean-client`** in `~/zk-inference/fp2-spike`, created from RK's final commit (`git switch -c cc/clean-client <RK-10 commit>`), never pushed. Commits carry CONTEXT §5's trailers.

**Deploying to the x86 proving host** (as RK §7, two trees). From the lead host, with a clean tree and `$PROVING_HOST` from `~/zk-inference/MACHINES.local.md`:
```sh
cd ~/zk-inference/fp2-spike
C=$(git rev-parse --short=8 HEAD); FULL=$(git rev-parse HEAD)
for T in $C $C.client; do
  git archive --format=tar --prefix=$T/ HEAD | ssh $PROVING_HOST "mkdir -p ~/kvprove-cc && tar -x -C ~/kvprove-cc && echo $FULL > ~/kvprove-cc/$T/COMMIT"
done
```
`ENV` = `nix-shell ~/spike-env/shell.nix --run` (RK §7). Builds on the host: the provider tree runs `flock /tmp/kvprove-prove.lock nice -n 10 ENV 'make -C cpu -j8 prove && ./build.sh verifier'`; the client tree runs `flock /tmp/kvprove-prove.lock nice -n 10 ENV './build.sh verifier'` (a heavy build, so it takes the lock).

Evidence goes to `~/zk-inference/fp2-spike/docs/spike/evidence/CC-<n>/`, committed on `cc/clean-client`. Every directory has `provenance.txt`:
- the commit;
- `uname -m`, `nproc`, `lscpu | grep 'Model name'`, `free -g | head -2`, and `uptime` before and after;
- the sha256 of both trees' `verifier/target/release/verifier`, of `cpu/prove`, `spike/client.py`, `spike/public.py`, `spike/session.py`;
- the toy line of the "Global rules" paragraph.

Files holding a nonce (`session.json`, `hello.json`) may be committed on the never-pushed spike branch and **must not** be copied into the public KV-Prove repo (as RK-7 (d)).

---

### CC-1 A separate client process, home and code tree

**(a) Current behavior (`5adf39da`).**
- `session()` builds the provider and the client in one process (`spike/session.py:551-554`).
- `turn()` proves, hands over and checks in that process (`:557-566`), and the provider takes the nonce from the client's `session.json` (`:559`).
- The client's verifier is `first_visit.VERIFIER` = `ROOT/verifier/target/release/verifier` (`plan/first_visit.py:25`; `spike/session.py:451-453`), i.e. the provider's build in the provider's tree.
- The client writes `OUT/times.jsonl` (`:474`, `:564`).
- Its pure functions (`prompt`, `text`, `request`, `stack_name`, `description`, `frame`, `session_record`, `plan_programs`, `kv_programs`, `digest`, `run`) live in the same module as `Provider`.
- RULES rule 2 asks that "Every client is a separate process or directory". At `5adf39da` it is a separate directory, not a separate process or tree.

**(b) Required change.**
- New `spike/public.py`: move, unchanged in behavior, `digest` (`:77-78`), `prompt`, `text`, `request` (`:112-125`), `stack_name`, `description`, `frame`, `session_record` (RK-3 forms, RK §6.2), `plan_programs` (`:155-184`) and `kv_programs` (`:187-198`), plus a copy of `run` (`:88-97`) without `PROVE_STAMP` (the client starts no prover). `spike/session.py` imports them from `public`. No other change in the provider's behavior.
- New `spike/client.py` with the CLI of §6.9. At this sub-milestone `open` and `check` reproduce today's `Client.turn` logic (`:507-542`) over a private copy of the inbox (CC-2 hardens the intake). It writes `session.json` (§6.6, mode `tie` until CC-5), `verdicts/t<T>.json` (§6.8) and `HOME/times.jsonl`. It sets `TMPDIR=HOME/tmp` (mode 0700) for itself and its children. Its verifier is `Path(__file__).resolve().parent.parent / "verifier/target/release/verifier"` (the **client** tree). It refuses at start-up as §6.9 says.
- `spike/session.py`: `Client` is deleted. `turn` and `plain` prove and hand over only. `init` reads `outbox/hello.json` (§6.2). `tamper` keeps working by running `client.py` as a subprocess in the client tree, given as `--client-tree DIR`. AP owns `tamper` and needs only that this stays runnable.
- Invariant **I-C1**: `client.py` contains no string literal `provider`, `keys`, `sessions`, `--session-keys`, `--weights-key` or `--master-key`. It is checked by `grep -nE "['\"](provider|keys|sessions)['\"]|--session-keys|--weights-key|--master-key" spike/client.py` printing nothing.

**(c) Tests** (provider tree `P=~/kvprove-cc/$C`, client tree `Q=~/kvprove-cc/$C.client`, `OUT=$P/out/cc1`, `H=$OUT/client`):
```sh
cd $Q && ENV "python3 -I spike/client.py $H open --mode tie" ; echo "exit=$?"
#  expect: last line "open: ACCEPTS (…)" only after CC-3; at CC-1, before CC-3 exists: "open: session started, nonce written to outbox/hello.json"  exit=0
cd $P && export SPIKE_KV_RUNNING=second && ENV "python3 spike/session.py init $OUT client" ; echo "exit=$?"     # exit=0
for t in 1 2 3; do
  cd $P && ENV "python3 spike/session.py turn $OUT $t client" ; echo "prove exit=$?"           # last line: turn t: handed over to …/client/inbox/t<t>
  cd $Q && ENV "python3 -I spike/client.py $H check $t" ; echo "client exit=$?"              # last line: turn t: ACCEPTS (…)   exit=0
done
grep -c . $OUT/times.jsonl; grep -c '"side"' $H/times.jsonl                                   # provider rows only in OUT; client rows only in HOME
cd $Q && grep -nE "['\"](provider|keys|sessions)['\"]|--session-keys|--weights-key|--master-key" spike/client.py; echo "I-C1 grep exit=$?"   # prints nothing, exit=1
```
**Negative controls.**
1. `cd $Q && ENV "python3 -I spike/client.py $OUT check 1"` → `turn 1: NO VERDICT: HOME is no client home (it holds provider/)`, exit 3.
2. `cd $Q && ENV "python3 -I spike/client.py $OUT/provider check 1"` → `NO VERDICT: HOME is no client home …`, exit 3.
3. `cd $Q && SPIKE_NEG_NO_EXPORT=1 ENV "python3 -I spike/client.py $H check 3"` → `NO VERDICT: a test hook of a provider is set: SPIKE_NEG_NO_EXPORT`, exit 3.
4. `cd $Q && ENV "python3 -I spike/client.py $H check 2 --program x"` → usage text, exit 3 (no such option exists).

**(d) Evidence** `docs/spike/evidence/CC-1/`: `provenance.txt`; `run.log` (all commands above, stdout, exit codes); `verdicts/` (copies of `t1..t3.json`); `negative.txt`; `diff-stat.txt` (`git diff --stat <RK-10> HEAD`).

**(e)** Depends on: RK-7, RK-3. Unknowns: whether `plan_programs` without weights reads any file outside `HOME/programs/` and the tree (**UNKNOWN**; CC-6 traces it). Stop and report if an honest turn is REJECTED after the split: that is a planning divergence between the trees, which would show as a differing `programs_sha256` against the provider's `plancheck` (RK-6). Effort: 1 day, ~20 min of proving.

---

### CC-2 Strict inbox intake

**(a) Current behavior.**
- `Client.check` passes `receipts`, `openings` and `layout` only `if (inbox / name).exists()` (`spike/session.py:500-502`).
- It reads ties and names by constructed paths (`:490`, `:497`, `:522`, `:531`), and the one-time proofs and seals from the inbox every turn (`:487-497`).
- Nothing refuses extra files, links, hard links or oversized files. The verifier opens whatever path it is given. It refuses only non-regular files and large files (`verifier/src/main.rs:115-123`: "no plain file of at most 2^29/2^35 bytes") and follows links.
- `hand_over` skips missing files silently (`:442-444`).

**(b) Required change** (in `spike/client.py`):
- `intake(HOME, kind, T) -> Path`: creates `HOME/work/<kind><T>.<pid>/` with mode 0700. It lists `HOME/inbox/<kind><T>/` with `os.scandir`, classifies every entry by §6.3, and copies each required or optional file with `os.open(src, O_RDONLY|O_NOFOLLOW|O_CLOEXEC)`, then `fstat` (it must be `S_ISREG`, with `st_nlink == 1` and the size cap), into the work folder. It returns the work folder. All later verifier calls name only files in the work folder or in `HOME/accepted/` or `HOME/programs/`.
- Refusals (REJECTS, exit 1, exact reasons):
  - `the inbox holds <rel>, which is not a public file of a turn`;
  - `inbox/<rel> is not a plain file`, for a link, directory, fifo or `st_nlink > 1`;
  - `inbox/<rel> is larger than <cap> bytes`;
  - `the inbox lacks <rel>`;
  - `turn.json names another stack`, or `turn.json names another turn` (RK-3).
- The work folder is deleted after the verdict, unless `KVPROVE_KEEP_WORK=1`.
- `Provider.hand_over`: the §6.3 changes (open-only files at `t == 1` only; `sys.exit` on a missing required file).

**(c) Tests** (on `$OUT=…/cc1` from CC-1; every negative runs on a **copy** of the honest inbox `t3` into `inbox/t3` of a scratch home made with `cp -r $H $OUT/scratch-<case>`; the honest inbox is never changed):

| Case | Change to the copy | Expected last line | Exit |
|---|---|---|---|
| honest | none | `turn 3: ACCEPTS (…)` | 0 |
| program | copy the provider's batch program in: `cp $OUT/provider/<sid>/t3/plan/proof.jsonl inbox/t3/` | `turn 3: REJECTS: the inbox holds proof.jsonl, which is not a public file of a turn` | 1 |
| key | `cp $OUT/provider/keys/<sid>/<name3>.copy.key inbox/t3/` | `… holds <name3>.copy.key, which is not …` | 1 |
| map | `cp $OUT/provider/<sid>/t3/plan/0/keys.*.map inbox/t3/` (first one) | `… holds keys.<x>.map, which is not …` | 1 |
| link | `rm inbox/t3/batch.proof; ln -s $OUT/provider/<sid>/t3/plan/0/batch.cpu.proof inbox/t3/batch.proof` | `turn 3: REJECTS: inbox/batch.proof is not a plain file` | 1 |
| hardlink | `rm inbox/t3/batch.proof; ln $OUT/provider/<sid>/t3/plan/0/batch.cpu.proof inbox/t3/batch.proof` | `… inbox/batch.proof is not a plain file` | 1 |
| missing | `rm inbox/t3/batch.proof` | `turn 3: REJECTS: the inbox lacks batch.proof` | 1 |
| big | `truncate -s $((2**26+1)) inbox/t3/receipts` | `… inbox/receipts is larger than 67108864 bytes` | 1 |

Each scratch home's `session.json` is unchanged after the run (sha256 before = after). In the **link** case, CC-6's trace of that run shows no successful `open` of the link's target: the `openat` on `inbox/t3/batch.proof` with `O_NOFOLLOW` returns `ELOOP`. Provider side: `python3 -c` calling `Provider.hand_over` on a plan whose `batch.cpu.proof` was moved away → `hand-over: …/batch.cpu.proof is missing`, exit 1.

**(d) Evidence** `docs/spike/evidence/CC-2/`: `provenance.txt`; `intake-cases.txt` (per case: commands, last line, exit, sha256 of `session.json` before and after); `link-trace.txt` (the `openat` lines of the link case); `handover-missing.txt`.

**(e)** Depends on: CC-1. Unknowns: none. Stop and report if an honest turn needs a file not in §6.3 (then the RK interface is incomplete: report the file and why it is needed). Effort: 0.5 day, no proving.

---

### CC-3 Trust root: pinned model, one-time proofs once, matched ID lines

**(a) Current behavior.**
- Every turn, `Client.check` re-checks the model's one-time proofs and index seals from the inbox against its own one-time programs (`spike/session.py:487-497`, programs from `row.one_time`, `tests/row.py:279-280`). It then passes the inbox's `weights.proof` and `safeguard.proof` (703,578 B and 970,762 B in FlashProve 2's example run, S1-results:13) as `--head` with the inbox's names (`:497`).
- Nothing pins **which** model. A provider that commits a second model and hands its one-time proofs over gets the same YES.
- `verifier()` returns only the last line (`:451-453`), so the ID lines (`verifier/src/main.rs:875`) are thrown away, and FlashProve 2's "same line" rule (`verifier/README.md:8`) is not applied.

**(b) Required change** (`spike/client.py`):
- **`vouch`** (§6.7). It plans a turn-1 plan in `VHOME/programs/vouch/` and runs, with the client tree's verifier and `--toy`:
  1. the index seal checks of `ranges` and `guard`, as `:491-493`;
  2. each one-time proof, as `:494` or `:496`;
  3. a parse of every line matching `^(weights|safeguard) [0-9a-f]{64} [0-9a-f]{64}$`.

  It prints `voucher.json`. Exit 0 only if every call printed `YES` (the toy's `YES TOY UNCERTIFIED: …`, exit 0 under `--toy`, `main.rs:877-882`).
- **`open`**:
  1. intake of `HOME/inbox/model/` (the open-only files) by the CC-2 rules;
  2. the same checks as `vouch`, on its own planned programs;
  3. it requires the printed `weights …` and `safeguard …` lines to equal `voucher.json`'s, else `open: REJECTS: the model is not the vouched one: <printed line>`;
  4. it requires the voucher's `params` and `texts_sha256` to equal its own, else `NO VERDICT: the voucher is for other texts or parameters`;
  5. it writes `accepted/{weights,safeguard}.head` (the prefix of §6.6) and `.names`, and records `model` in `session.json`.
- **`check T`**:
  - It no longer runs the one-time checks.
  - It passes `--head weights=accepted/weights.head --names weights=accepted/weights.names`, and likewise for `safeguard`.
  - After each verifier call it collects the lines `^(\S+) ([0-9a-f]{64}) ([0-9a-f]{64})$` that follow the `batch <hex>` line. It requires:
    - the tie call's line for `<name>` equals the batch call's line for `<name>`;
    - every past `kv` line equals `stacks[j]["line"]`;
    - the `weights` and `safeguard` lines equal `model[…]["line"]`;
    - no other `kv…` stack appears;
    - the `index` line of the batch equals the one printed by the `index.jsonl` seal check of this turn.
  - Otherwise: `REJECTS: <stack> prints another ID than <the accepted one|the tie's|the vouched one>`.
  - Before using any `accepted/` file it checks its sha256 against `session.json`. Otherwise: `NO VERDICT: accepted/<file> was changed since it was accepted`.

**(c) Tests.**
```sh
# voucher, made by a separate home from a copy of the model's public files (the harness copies them; say so in the evidence)
mkdir -p $OUT/model-public && cp -r $OUT/client/inbox/t1/{weights.proof,safeguard.proof,ranges.index.seal,guard.index.seal,public} $OUT/model-public/
cd $Q && ENV "python3 -I spike/client.py $OUT/voucher-home vouch $OUT/model-public" > $OUT/voucher.json; echo "exit=$?"   # exit=0
# fresh session cc3 with the voucher
cp $OUT/voucher.json $OUT3/client/voucher.json   # OUT3=$P/out/cc3, HOME made by open; inbox/model/ filled by hand_over(t==1) copy
… open, init, turns 1..3 as CC-1 …                                           # every check: ACCEPTS
grep -c '"what": "weights"' $OUT3/client/verdicts/t2.json                       # 0: no one-time check after open
```
Expected: `open` prints `open: ACCEPTS (…)`. `t1..t3` ACCEPT. `verdicts/t2.json` and `t3.json` have one `index` call, one `tie` call and one `batch` call each.

**Negative controls.**
1. **Wrong voucher:** flip one hex digit of `voucher.json["weights"]`'s ID in a scratch home → `open: REJECTS: the model is not the vouched one: weights …`, exit 1.
2. **Another model:** a second provider `OUT3b` (`init` makes new model keys, hence a new weights commitment) proves turn 1 for a scratch client opened with `OUT3`'s voucher. The client says `turn 1: REJECTS: weights prints another ID than the vouched one`, exit 1. The harness's control: the same inbox checked by a client vouched for `OUT3b` → `ACCEPTS`. This shows that the NO comes from the pin.
3. **Changed state:** flip one byte of `accepted/<name1>.head` in a scratch home, then `check 2` → `NO VERDICT: accepted/<name1>.head was changed since it was accepted`, exit 3. And change one hex digit of `stacks["1"]["line"]` (with `head_sha256` left right) → `REJECTS: <name1> prints another ID than the accepted one`, exit 1.
4. **ID stability:** the `weights` line printed in `t1`, `t2` and `t3` is the same string (if not, stop: the model frame differs between plans, which is a design issue).

**(d) Evidence** `docs/spike/evidence/CC-3/`: `provenance.txt`; `voucher.json` (no nonce in it); `vouch.log`; `open.log`; `turns.log`; `id-lines.txt` (the parsed lines per call per turn); `negative.txt` (all four, with the control of 2).

**(e)** Depends on: CC-2; RK-8's `init` for two providers. Unknowns: whether the head prefix length that the tie check reads (`index.len()`, `stacks.rs:79-82`, from the tie program's `tie` line) equals the one that the batch check reads (`given` line, `:143`). **UNKNOWN**: if not, the tie's and the batch's head hashes differ for an honest turn. Report it, and compare `head_bytes` from both programs. Stop and report if negative control 4 fails, or if an honest check REJECTS on an ID line. Effort: 1.5 days, ~25 min of proving (OUT3b's model and turn 1).

---

### CC-4 Own programs only, own request line: rows 3 and 16

**(a) Current behavior.**
- The client plans its own programs: `Client.programs` → `plan_programs(self.home / "programs" / name, positions, kv)` (`spike/session.py:470-475`). It checks its own tie program's frame (`:515-517`) and its batch program's past frames (`:518-521`).
- So NONREGRESSION row 16's text ("`verify()` uses the provider's `plan/0/cpu` keep, its `kv{t}.jsonl` header and its batch program header") describes code **before** `5adf39da`. The row's status needs re-evidence, not the old finding (flag for the auditor, §10 OI-CC-5).
- Nothing shows that a proof of a **provider-planned, weaker** program is refused.
- The export rule is at `functions/ints/rules.py:906-908`: `if getattr(self, "exported", None):` … `self.F.rule(self.exported[…] - self.export_mask * writes[name])`.
- The client passes the provider's `--openings` and no `--requests` (`:500-502`). The verifier README says `--openings` is "for the provider's own check, the openings of all numbers" and `--requests` is "the client's own lines" (`verifier/README.md:17-18`). So the prompt that was proved is the provider's, and nothing checks it against the client's. The chain hash in the description covers the prompt (`spike/session.py:138`), but the frame is a label in the program header (`stacks.rs:40-41`, `:53`). No rule ties it to the batch's tokens.

**(b) Required change.**
- **Step 0 (format, no code):** print the first line of an honest `inbox/t1/receipts` and the verifier's usage when `--requests` is given without `--openings`. **UNKNOWN** until printed: whether a receipt line carries `opening`, or whether the verifier needs `--openings` beside `--requests`. Record it in `requests-format.txt`. If both are needed, the client passes both. The binding then still comes from `--requests` (the verifier takes "prompt", "reply", "seed", "temperature" from the client's line, `verifier/src/requests.rs:40-45`).
- `spike/client.py check T`: write `HOME/requests/t<T>.jsonl` (§6.5) and pass `--receipts work/receipts --requests HOME/requests/t<T>.jsonl` (plus `--openings work/openings` only if step 0 shows it is required). Any program path passed to the verifier must lie under `HOME/programs/t<T>/` (assert in code, **I-C2**).
- **Test hooks of a dishonest provider** (provider tree only, active only when set; `client.py` refuses to start with them set, §6.9):
  - `SPIKE_NEG_NO_EXPORT=1`: in `functions/ints/rules.py:906` the condition becomes `if getattr(self, "exported", None) and not os.environ.get("SPIKE_NEG_NO_EXPORT"):`. The provider's batch program then lacks the export rule. The stack is still committed, tied and read.
  - `SPIKE_NEG_PROMPT=<T>`: in `Provider.plan` for turn T only, the provider's request uses `prompt(T)` with its token 10 replaced by `(x % 989) + 11`. The description and frames stay computed from the honest `prompt(T)`.

**(c) Tests** (session `OUT4`, `SPIKE_KV_RUNNING=second`).
1. **Honest:** turns 1 to 3 ACCEPT. For each, `programs_sha256` of the client's batch, tie and index programs equals the sha256 that `spike/session.py plancheck OUT4 T` (RK-6) prints for the provider's. The harness compares them. The client never sees the provider's.
2. **Row 3, export rule dropped.** In a scratch session `OUT4x` (turn 1 honest, then turn 2 with the hook):
   ```sh
   cd $P && SPIKE_NEG_NO_EXPORT=1 ENV "python3 spike/session.py turn $OUT4x 2 client" ; echo "exit=$?"   # the prover's --check passes on its own program: exit 0
   cd $Q && ENV "python3 -I spike/client.py $OUT4x/client check 2" ; echo "exit=$?"
   #  expect: turn 2: REJECTS: the batch: NO: <place>: <why>     exit=1   (a verifier NO with exit 1, not NO VERDICT)
   # harness-only control (never the client): the provider's own program accepts the same proof
   cd $P && ENV "verifier/target/release/verifier $OUT4x/provider/<sid>/t2/plan/proof.jsonl.thin $OUT4x/client/inbox/t2/batch.proof <the same --head/--names/--receipts/--requests/--seal words as the client's verdicts/t2.json argv> --toy" ; echo "exit=$?"
   #  expect: last line YES TOY UNCERTIFIED: …   exit=0
   ```
   Both lines go in the evidence. Together they show that the proof is valid for the weaker program and that the client's NO comes from its own program (the v1 shape, where the verifier was fed `null`, NONREGRESSION row 3).
3. **Row 16, provider-made program.** (i) CC-2's `program` case (a provider program in the inbox is refused). (ii) CC-6's trace shows every `execve` of the verifier names a program under `HOME/programs/`. (iii) I-C2's assert fires when a test calls `client.verify_call(program=OUT/provider/…)` directly: `AssertionError: a program outside HOME/programs`.
4. **Prompt binding.** Turn 2 with `SPIKE_NEG_PROMPT=2` in a scratch session `OUT4p` → client `turn 2: REJECTS: the batch: NO: …`, exit 1. **Control documenting the old gap:** a harness-only run of the `5adf39da` client logic (`--openings` instead of `--requests`, kept as `spike/legacy_check.py` for this test only and deleted in the next commit) on the same inbox → `YES`. That shows the old client accepted a proof of another prompt.

**(d) Evidence** `docs/spike/evidence/CC-4/`: `provenance.txt`; `requests-format.txt`; `programs-sha.txt` (client vs provider per turn); `no-export.txt` (the provider's turn log, the client's NO, the harness control's YES, and `git diff` of the hook); `program-substitution.txt`; `prompt.txt` (NO, and the legacy YES).

**(e)** Depends on: CC-3. Unknowns:
- step 0 (receipt format);
- whether the planner's audit refuses a program without the export rule (**UNKNOWN**: if it does, the hook also sets the audit to report only, and the evidence says so);
- whether the prover's `--check` passes with the hook (expected yes, since the program is self-consistent).

Stop and report if: the client says YES in test 2 or 4 (a soundness hole: report, do not patch around); the harness control in test 2 says NO (then the test does not discriminate: the export rule's absence broke the proof itself). Effort: 1 day, ~40 min of proving.

---

### CC-5 Client state: three modes measured, one chosen

**(a) Current behavior.** On a yes the client copies the whole tie (`accepted/<name>.proof`) and the names (`spike/session.py:535-537`), and later passes the whole tie as `--head` (`:528-531`). The verifier reads only the head prefix (`start_of`, `main.rs:126-134`; length `stacks.rs:143`). So ~131 KB a turn is kept, of which a few hundred bytes are read (NONREGRESSION row 10; RK-9 projects ~131 MB per 1,000 turns).

**(b) Required change** (`spike/client.py`):
- Modes `tie`, `head` (default) and `digest`, as §6.6. `--mode` is fixed at `open` and refused on mismatch later (`NO VERDICT: this session keeps <mode>`).
- In `head` mode, after an ACCEPTS, write `accepted/<name>.head` = the first `head_bytes` bytes of the tie, where `head_bytes = 66 + 32·(1 + cards·total)` is read from the `given` line for `<name>` in the client's own batch program of that turn. That is the length that later batches read, by `stacks.rs:143`. Equal to the tie's by assumption: CC-3's UNKNOWN.
- `digest` mode needs the hand-over change of §6.3 (`past/`). The provider side gets an option `turn … --ship-heads`. The client checks `sha256(past/<name_j>.head) == stacks[j]["head_sha256"]` before use, else `REJECTS: the head of <name_j> is not the one accepted`.
- `client.py HOME size` prints one line per class and a total:
  ```
  state: session.json <B> B, accepted/ <B> B (<k> files)
  per stack: head <B> B, names 36 B, record <B> B in session.json
  cache: programs/ <B> B, work/ <B> B
  ```

**(c) Tests.**
- **Step 0:** print `head_bytes` for a kv stack and for `weights` and `safeguard` from the turn-2 batch program (`given` lines), and check one: `cmp <(head -c $head_bytes inbox/t2/<name2>.proof) accepted/<name2>.head` exits 0.
- **The three modes on one honest session.** Three clients `ct`, `ch` and `cd` of one provider, each opened in its mode. The provider proves turns 1 to 6 **once per client**: nonces differ, so these are three sessions. **Cheaper alternative, preferred:** a single session whose inbox is copied, after each turn, into the homes of three clients made with the same nonce (allowed only in this test; the harness writes `hello.json` once and copies `session.json` at `open`). Say which variant ran.
- Each mode: turns 1 to 6 ACCEPT. Then `size` is recorded after each turn. CC-8's timing protocol (n = 5 plus a warm-up) runs on turns 2, 4 and 6 for each mode.
- **Choice rule (written now, applied to the numbers):**
  - Let `V_m(t)` be the median verify seconds of mode m.
  - If `|V_head(t) − V_digest(t)| ≤ max(0.01 s, 2 × the larger min–max spread)` for t = 2, 4 and 6, the modes do not differ in verification time. Then pick `head`: it matches FlashProve 2's `fv hold` / `held=` (`proved/bin/main.rs:60-62`) and needs no per-turn re-shipping.
  - Else pick the faster.
  - `tie` is reported for comparison only, unless it is measurably faster than both (not expected, since the verifier reads the same prefix).
- **Projections (labelled projection):** state bytes at t = 127 (the toy's position cap, `functions/ints/session.py:41-42`) and at t = 1,000 at toy per-stack sizes, for each mode. For `digest`, also the per-turn inbox bytes added by `past/`.

**Negative controls.**
1. **head:** flip a byte of `accepted/<name2>.head` → CC-3 NC3's `NO VERDICT … was changed`.
2. **digest:** replace `past/<name1>.head` in a scratch inbox by another session's head of the same length (from RK-8's `clientB`) → `REJECTS: the head of <name1> is not the one accepted`, exit 1.
3. **head:** a truncated head (one byte short) planted with a matching sha256 in a scratch `session.json` → the verifier says `the head of <name> is malformed` (`stacks.rs:146`), so the client says `REJECTS: …`. That shows the length rule is the verifier's.

**(d) Evidence** `docs/spike/evidence/CC-5/`: `provenance.txt`; `head-bytes.txt` (step 0); `sizes.tsv` (columns `mode t session_json_B accepted_B per_stack_head_B per_stack_record_B programs_B inbox_B`, labelled **measured**, toy); `projection.txt` (labelled **projection**, with the formula); `choice.txt` (the rule applied, with the numbers); `negative.txt`.

**(e)** Depends on: CC-3, CC-8's harness (the two may be done together). Unknowns: `rows` of a kv `given` line at `"second"` (step 0); the equality UNKNOWN of CC-3. Stop and report if `head` mode REJECTS an honest turn that `tie` mode ACCEPTS. Effort: 1 day, ~45 min of proving (6 turns; more if three sessions).

---

### CC-6 Proof that the client reads only its home and its own tree

**(a) Current behavior.**
- RK's review read the code and found "`Client.check`/`Client.turn` read only `client/inbox/<run>/` and `client/accepted/`, plus programs the client plans itself" (`review-real-keys.md`, "The client boundary holds").
- But the client and provider share one process (`spike/session.py:551-566`), one code tree and one verifier binary (`plan/first_visit.py:25`). Nothing traced the client's file accesses.
- FlashProve 2 fences only writes (`own.py:364-365`).

**(b) Required change.**
- New `spike/fileaudit.py`, CLI `python3 spike/fileaudit.py TRACE --home HOME --tree CLIENT_TREE --out OUT [--plant]`.
- **Input:** an `strace -f -qq -tt -e trace=%file,execve,chdir -e signal=none -o TRACE` log.
- **Parsing:** it resolves relative paths against the per-pid cwd, which it tracks from `chdir` and from inheritance at `clone`/`fork`/`vfork`. That is why `-f` and `-e trace=…` must include process calls: use `-e trace=%file,%process,chdir` if `%process` is needed to see the forks.
- **Classes per access:**
  - **read-open**: `open`/`openat`/`openat2` with `O_RDONLY` or `O_RDWR`;
  - **write-open**: `O_WRONLY`, `O_RDWR`, `O_CREAT`, `rename`, `unlink`, `mkdir`;
  - **meta**: `stat`, `lstat`, `newfstatat`, `statx`, `access`, `faccessat*`, `readlink*`;
  - **exec**: `execve`.
- **Allow-list** (committed as `spike/fileaudit.allow`, reviewed by the lead), by real path prefix:
  - `HOME/` (all classes);
  - `CLIENT_TREE/` (read-open, meta, exec; write-open only under `CLIENT_TREE/**/__pycache__/`, and the audit reports those writes);
  - `/nix/store/` (read, meta, exec);
  - `/proc/self/`, `/proc/<own pids>/` (read, meta);
  - `/sys/devices/system/cpu/`, `/sys/fs/cgroup/` (read; `available_parallelism`, `verifier/src/parallel.rs:70-73`);
  - `/dev/null`, `/dev/urandom` (read, write);
  - `/etc/ld.so.cache`, `/etc/localtime`, `/etc/nsswitch.conf`, `/etc/passwd`, `/etc/group` (read);
  - **meta only** on strict ancestors of `HOME` and of `CLIENT_TREE` (path resolution).
- **Denied, whatever the class:** any path under `OUT/provider`, `OUT/<any other client>`, `OUT/*.log`, `OUT/times.jsonl`, the provider tree outside `OUT/<client>` (in particular its `verifier/` and `cpu/`), `/tmp` (the client uses `TMPDIR=HOME/tmp`), and `~/.cache/`.
- **Failed accesses** (e.g. `ENOENT`) count like successful ones: an attempt is a finding.
- **Output.** On success the last line is `CLIENT FILE ACCESS OK: <n> accesses, <r> read-opens, <e> execs, 0 outside`, exit 0. On findings it prints one line per finding, `OUTSIDE <class> <path> <pid> <syscall line no>`, then `CLIENT FILE ACCESS FAILS`, exit 1. Paths in the allow-list that are never used are listed as `unused allow: …` (informational).
- `--plant` (positive control): copies TRACE, appends a synthetic `openat(AT_FDCWD, "<OUT>/provider/keys/model/weights.key", O_RDONLY) = 3` line for the first pid, runs on the copy, and expects exit 1 with exactly one `OUTSIDE read-open …weights.key` line. Then it prints `POSITIVE CONTROL OK`, exit 0, or `POSITIVE CONTROL FAILED`, exit 2.

**(c) Tests.**
- **Step 0:** `ENV 'command -v strace'`. If missing, use `nix shell nixpkgs#strace -c strace …` and record the version.
- On session `OUT6` (`SPIKE_KV_RUNNING=second`), after the provider has handed over each turn:
  ```sh
  cd $Q && ENV "strace -f -qq -tt -e trace=%file,%process,chdir -e signal=none -o $OUT6/trace-open.txt python3 -I spike/client.py $OUT6/client open"
  for t in 1 2 3; do
    cd $Q && ENV "strace -f -qq -tt -e trace=%file,%process,chdir -e signal=none -o $OUT6/trace-t$t.txt python3 -I spike/client.py $OUT6/client check $t"; echo "exit=$?"   # 0
    ENV "python3 spike/fileaudit.py $OUT6/trace-t$t.txt --home $OUT6/client --tree $Q --out $OUT6"; echo "audit exit=$?"                   # CLIENT FILE ACCESS OK …, 0
  done
  ENV "python3 spike/fileaudit.py $OUT6/trace-t3.txt --home $OUT6/client --tree $Q --out $OUT6 --plant"                                      # POSITIVE CONTROL OK, 0
  ```
- **Unreadable provider (behavioral control):** `chmod 000 $OUT6/provider` (no prover runs; the lock is held for the duration by `flock /tmp/kvprove-prove.lock -c '…'` so that no other agent's job is affected), then `client.py $OUT6/client bench 3 --repeat 1` → `ACCEPTS`. Then `chmod 700 $OUT6/provider`, and record the mode before and after. As a non-root owner, mode 000 denies the owner's own reads, so the client needs nothing there. Precondition: `id -u` is not 0.
- **Every verifier exec names a client program:** from `trace-t*.txt`, list every `execve` of `$Q/verifier/target/release/verifier` with its first argument. Every first argument lies under `$OUT6/client/programs/`. List the execs in `execs.txt`.

**Negative controls.**
1. `--plant`, as above.
2. A deliberately bad client: `client.py` with a test-only flag `--peek-provider` (compiled in only when `KVPROVE_TEST_PEEK=1`; it reads `HOME/../provider/sessions/` once, i.e. a client that derives a provider path). Its trace's audit → `OUTSIDE read-open …/provider/sessions …`, `CLIENT FILE ACCESS FAILS`, exit 1. The flag and the env check are removed in the commit after the evidence is taken. The evidence includes the diff that removes them.
3. The CC-2 `link` case traced → the audit is OK (no successful open outside), and the trace shows the `ELOOP`.

**(d) Evidence** `docs/spike/evidence/CC-6/`: `provenance.txt` (with the strace version); `fileaudit.allow`; `trace-open.txt`, `trace-t1..3.txt` (gzip if over 5 MB); `audit-*.txt`; `plant.txt`; `chmod-control.txt`; `execs.txt`; `peek-negative.txt` (with the diff that removes the flag); `link-trace.txt`.

**(e)** Depends on: CC-4 (final client). Unknowns: whether planning reads anything outside the two allowed trees, e.g. a home config of a library, numba or torch caches, `~/.cache` (**UNKNOWN**; the audit finds out). If it does, the fix is environment (`HOME=<client home>/.env-home` for the child, `XDG_CACHE_HOME`), never a wider allow-list without the lead's review. Stop and report on any `OUTSIDE` finding in an honest run that is a provider path. Effort: 1 day, no proving beyond 3 turns (~20 min).

---

### CC-7 FlashProve 2's direct verifier for session turns: pinned behavior, no new verifier

**(a) Current behavior** (`verifier/`, spike = upstream + 12 lines).
- **kv commitments.** `is_session` accepts `kv` + ≥ 1 digits (`stacks.rs:22-25`). `words` maps such a stack to the header key = its own name, and the chain names `kv`, `kv-link`, `kv-sample` (`:28-37`). `--head`/`--names` accept `kvN=FILE` (`main.rs:255-258` in the diff). Header keys `kv<digits>` are allowed (`main.rs:710-716` in the diff).
- **Ties.** A tie is `once` + `tie` lines.
  - `once` reads the head from the proof, starts the transcript with the plan, the index statement, the **frame** and the head (`stacks.rs:79-86`), and checks the sample and the inner digest (`:88-94`). It then prints the stack's ID line (`:95`, `identify` `:51-56`).
  - `tie` checks that the answers fit the head's index (`:100-111`).
- **Chain binding.** The verifier knows no nonce, chain or P/c. They enter only through the frame text: the header value under the stack's name (`stacks.rs:40-41`). The frame is in the ID (`:53`) and in the tie's transcript (`:86`). So the chain checks are the **client's**: it computes the frame from its own state (`spike/session.py:515-521`, CC-4) and requires the IDs (CC-3).
- **Batch reads** call `statement(name)` for each stack. It reads `--head` up to `INDEX + 32·(1 + rows)` bytes and `--names` (36 bytes), checks the head's form and the names' fit, and returns ID and file hash (`stacks.rs:131-153`).
- **Threads.** `parallel::cores()` = `available_parallelism()` (`verifier/src/parallel.rs:70-73`), which honors the CPU affinity mask. Lines run side by side only if `ahead > 0` and `cores() > 1` (`main.rs:600-603`). So under `taskset -c K` the verifier is one-threaded.

**(b) Required change.** **None to `verifier/`**, unless a test below fails ("No new verifier"; FlashProve 2's own toy path). If a test fails, the smallest fix goes in `verifier/src/stacks.rs` or `main.rs`, marked `// KV-Prove CC-7`, and the stop rule applies. New file `spike/tests/verifier_kv.sh` runs the tests below and prints `VERIFIER KV TESTS: <k> of <k> as expected`.

**(c) Tests** (with the client tree's verifier, on files from session `OUT4`, turn 2; each command's last line and exit go in the evidence):

| # | Call (changes to a scratch copy) | Expected |
|---|---|---|
| 1 | honest turn-2 batch, the client's argv | `YES TOY UNCERTIFIED: …`, exit 0; ID lines for `weights`, `safeguard`, `index`, `kv<1>`, `kv<2>` |
| 2 | a copy of the client's batch program whose header gets an extra key `"kvfoo": "x"` | `…unknown key "kvfoo"` (`main.rs:713-714`); expected `NO VERDICT`, exit 3, since a fault of the caller's own program gives no verdict (`main.rs:103-108`); record the actual code |
| 3 | `--head kvfoo=<file>` | `… is not STACK=FILE`, no verdict, exit 3 (`main.rs:255-258`) |
| 4 | `--head kv<1>=<turn 2's tie>` (another stack's head) | `NO: …` (the names do not fit the head, `stacks.rs:149`), exit 1 |
| 5 | `--names kv<1>=<kv<2>'s names>` | `NO: … the names of kv<1> do not fit its head`, exit 1 |
| 6 | `--head kv<1>=` a 1-byte-short head | `NO: … the head of kv<1> is malformed` (`stacks.rs:146`), exit 1 |
| 7 | tie program of turn 2 with the frame of turn 1 (the client's turn-1 tie program) on turn 2's tie | `NO: …`, exit 1 (the frame enters the transcript, `stacks.rs:86`) |
| 8 | `taskset -c 1 verifier … --time` on test 1 | stderr's per-kind times; the run uses one thread (`ps -L` during the run, or `/proc/<pid>/status` `Threads:` ≤ 2: main plus the digest thread, `main.rs:724`). Record the count. |

Rows 2 to 7 are negative controls. Row 1 is the positive control.

**(d) Evidence** `docs/spike/evidence/CC-7/`: `provenance.txt`; `verifier_kv.txt` (all rows); `threads.txt`; `verifier-diff.txt` (`git diff <RK-10> HEAD -- verifier`: expected empty).

**(e)** Depends on: CC-4. Unknowns: the exact NO texts of rows 4, 5 and 7 (the substrings above are from the cited `ensure!` messages; the place prefix is printed). Stop and report if any row's verdict differs. In particular a YES in rows 4 to 7 is a soundness finding. Effort: 0.5 day, no proving.

---

### CC-8 Verification time on one core, the ≤ 2× budget, and the verification tax

**(a) Current behavior.**
- The spike notes `verify` seconds per turn, whole `Client.turn` wall time with planning excluded (`spike/session.py:514`, `:533`, `:564`). It measured 0.3 s at t = 1 to 3 (NONREGRESSION row 10), with n = 1, no core pinning, and the provider's binary.
- `table()` (`:752-779`) prints one `inc. verify s` and one `plain verify s` column and no tax.
- For scale, FlashProve 2's own figures for `fv` on one core: fastest, one reply, v3 0.3–0.5 s, plain build 0.8–1.2 s up to 8K (`proved/README.md:21-23`). These are `fv` at full size, not the toy's `verifier/`, so they are **context, not the baseline**.

**(b) Required change.**
- `spike/client.py bench T [--plain] --repeat N` (§6.9). It restores `snapshots/before-t<T>/` into a scratch home `HOME/.bench/` (deleted after), runs `check` with `accept=False` N + 1 times on the already-planned programs (planning is not repeated), and discards the first run (warm-up, page cache). It writes `HOME/bench/t<T>[.plain].json`:
  ```json
  {"t": T, "regime": "incremental|naive", "mode": "head", "core": K, "n": N,
   "verify_s": [..N..], "verify_cpu_s": [..], "max_rss_kb": [..], "inbox_bytes_used": B,
   "median_s": x, "min_s": a, "max_s": b, "plan_s": [..3 fresh plans..], "load_before": l1, "load_after": l2,
   "commit": "…", "host": "x86 proving host"}
  ```
- `plan_s`: three fresh plannings of turn T's programs into `HOME/.bench/programs/`, timed. Reported separately from `verify_s` (§12 Q3).
- New `spike/vtax.py OUT CLIENT` makes the table and the formulas below from the `bench/*.json` files. It recomputes nothing by hand.

**Timing protocol** (RULES rule 3, adapted to one core):
- Every timed run: `flock /tmp/kvprove-prove.lock taskset -c 1 nice -n 0 env -i PATH="$PATH" HOME=$H/.env-home TMPDIR=$H/tmp python3 -I spike/client.py $H bench T --repeat 5`.
  - The lock means no prover runs during the timing.
  - `taskset -c 1` means one core, and the verifier then runs one thread (CC-7 row 8).
  - Core 1 is fixed for all runs. Record `cat /sys/devices/system/cpu/cpu1/cpufreq/scaling_governor` if it exists.
- n = 5 timed runs after one warm-up. Report median and min–max. Record the commit, host and load average before and after.
- The same build (client tree), the same machine, the same session's prompts for both regimes (rule 4).

**Regimes, all checked by the same client on the same core:**

| Regime | Per-turn check | Turn-T verification `V(T)` | Bytes `B(T)` |
|---|---|---|---|
| **Incremental** | `client.py check T` (index seal + tie + batch, kept heads) | `V_inc(T)` | `B_inc(T)`: bytes of the inbox files passed to the verifier |
| **Naive re-proving** | `client.py check-plain T` on `plain T` (FlashProve 2 on the joined text of turns 1..T, `spike/session.py:417-427`; index seal + batch, the model's heads kept from `open`) | `V_naive(T)` | `B_naive(T)` |
| **Post-hoc single-shot** | `check-plain N` once, at the end | `V_post = V_naive(N)` | `B_post = B_naive(N)` |

The model's one-time proofs are checked once per session in every regime (`open`), and that time `V_open` is reported once, separately, and added to every regime's cumulative figure.

**Outputs** (all **measured**, toy):
- **Per turn:** `V_inc(T)`, `V_naive(T)`, the budget ratio `r(T) = V_inc(T) / V_naive(T)`, `B_inc(T)`, `B_naive(T)`, `plan_inc(T)`, `plan_naive(T)`.
- **Cumulative to turn N:**
  - `ΣV_inc = V_open + Σ_{T≤N} V_inc(T)`;
  - `ΣV_naive = V_open + Σ_{T≤N} V_naive(T)`;
  - `V_post_total = V_open + V_naive(N)`.
- **Verification tax** (time) = `ΣV_inc / V_post_total`, with `ΣV_naive / V_post_total` beside it.
- **Bytes tax** = `(B_open + ΣB_inc) / (B_open + B_post)`, with naive beside it.
- **Client total** (§12 Q3): the same three, with planning added.
- **Budget verdict per turn:** `WITHIN 2×` if `r(T) ≤ 2.0`, else `ABOVE 2× (finding)`. Also `r1(T) = V_inc(T) / V_naive(1)` (against a FlashProve 2 check of one turn's own length), labelled as a second view (§12 Q2).

**(c) Tests.**
- Session `OUT8`, `SPIKE_KV_RUNNING=second`, client mode = CC-5's choice:
  - **N = 6** incremental turns: provers ~6 min a turn by S1-results' toy times (witness 165–176 s + setup/tie 3 s + batch 160–172 s, S1-results §2.1).
  - Plain 1..6 (`spike/session.py plain OUT8 T`, handed over to `inbox/plain<T>`): plain T proves `64T` rows. The time is **UNKNOWN** at T > 3, by the stop rule below.
- Then `bench` per turn and regime (5 + 1 runs each, ~0.3 s each by row 10's figure: minutes in all), then `python3 spike/vtax.py OUT8 client`.
- **Sanity checks:**
  1. The median `V_inc(T)` with `taskset -c 1` is ≥ the median with all cores (run once, untimed protocol, `bench … --repeat 5` without `taskset`). That shows the pinning bites.
  2. The verdict of every timed run is `ACCEPTS`.
  3. No timed run's `load_before` exceeds 2.0 (otherwise it is redone; void runs are kept in `void/` with the reason).

**Negative control (the timing harness can see a difference):** `bench 2 --repeat 5` with a test-only `--extra-check` that runs the tie check twice. Its median must exceed the honest median by at least the tie call's median, shown from `calls[]`, otherwise the harness is too noisy to judge 2×.

**(d) Evidence** `docs/spike/evidence/CC-8/`:
- `provenance.txt` (with `lscpu` and the governor);
- `bench/` (all `t*.json`);
- `vtax.md`, the table, with columns `T | V_inc med (min–max) | V_naive med (min–max) | r(T) | r1(T) | B_inc | B_naive | plan_inc | plan_naive | ΣV_inc | ΣV_naive | V_post_total | tax_V | tax_B`, every column labelled per turn or cumulative, all **measured**, toy, with `V_open` and `B_open` stated;
- `budget.txt` (`WITHIN 2×` / `ABOVE 2× (finding)` per T, plus the r1 view);
- `pinning-check.txt`; `negative.txt`; `void/`.

**(e)** Depends on: CC-5 (mode), CC-6 (the final client). Unknowns:
- plain T's prove time and memory for T = 4..6 on the host (**UNKNOWN**). Stop rule: if plain T's batch exceeds 30 min or 20 GB peak RSS, stop at the last T that fit and report N;
- whether `V_inc(T)` grows with T at toy sizes (it reads T − 1 stacks: design §6, "Read: openings on t − 1 stacks, i.e. O(t) verifier … work").

Stop and report: the budget result is a finding either way, never a reason to change the client. Effort: 1.5 days, ~3 h of proving (6 incremental turns + plain 1..6).

---

### CC-9 WebAssembly and `fv`: what extending FlashProve 2's client verifier would take (statement, not fix)

**(a) Current behavior.**
- **`verifier/` builds for Linux musl targets only:** `verifier.x86_64-v?) compile $1 x86_64-unknown-linux-musl …` and `verifier.*) compile $1 $2-unknown-linux-musl …` (`build.sh:65-66`). The WebAssembly targets are the road (`wasm32-wasip1-threads`, `build.sh:47-49`) and `fv` (`proved/build.sh wasm` → `out/fv.wasm`, `proved/build.sh:6`, `:130`; `build.sh:51-53`).
- **`fv` is fixed to two commitments:**
  - `verify(programs, weights: Committed, safeguard: Committed, given: Batch)` (`proved/src/verifier.rs:7-11`);
  - the batch's first state hashes `weights[0..96]` and `safeguard[0..96]` and nothing else (`proved/src/batch.rs:23-31`);
  - its inputs push exactly two heads (`batch.rs:40-44`, `:46-58`);
  - `Programs` has `weights`, `safeguard` and `batch` (`proved/src/files.rs:38-42`);
  - a twin puts the root "in the safeguard's place" (`proved/src/twin.rs:8-13`).
- The command line passes `call.committed("", None)` and `call.committed("g", None)` (`proved/bin/main.rs:483`).
- `fv` runs only programs that Lean's `lower` wrote from a file `klv seal` sealed (`proved/README.md:5`). Its theorem is in `FV/Top.lean` (`proved/README.md:7`) and "say[s] nothing of toys" (`:13`).
- Lean's toy tool `klt` exists (`run/lean.py:329`, `:414`), and `run/lean.py keep` "lets Lean check the schedules" (`run/lean.py:6`). The spike changed nothing in `lean/`, `lean-spec/` or `proved/` (diff of §0).

**(b) Required change.** Two deliverables, no change to `fv` or Lean:
1. **Probe, `verifier/` to WebAssembly.**
   ```sh
   cd $Q/verifier && ENV 'cargo build --release --target wasm32-wasip1-threads 2>&1 | tail -40'
   ```
   - Record success or the first errors. If it builds and `wasmtime` is available (`nix shell nixpkgs#wasmtime`), run CC-7 test 1 under `wasmtime run --dir=$H --dir=$Q target/wasm32-wasip1-threads/release/verifier.wasm …` and record the verdict and seconds.
   - No source change in this step. A source change to make it build is a decision (§12 Q1), not part of the probe.
2. **`docs/spike/cc-fv-impact.md`.** What a KV turn needs from `fv`, file by file, with the cited lines above:
   - (i) N kv heads in `Committed`/`Programs`, `verify`, `first_state`, `inputs`, in the header's stack order;
   - (ii) the tie as a one-time program, a `once::check` per kv stack, and how `once.rs`'s `head()` (`proved/src/once.rs:19-27`, "the names aren't those of the first copy") applies;
   - (iii) `bin/main.rs`'s call syntax;
   - (iv) Lean: `klv` must keep and seal kv-turn programs (`KL.Klv.verifyKept` is named in `batch.rs`'s module comment), and `lower` must lower them;
   - (v) **the Aeneas proof is affected.** Any change to the signatures above changes the crate that Charon and Aeneas translate (`FV/Gen`), so `FV/Top.lean`'s theorem no longer covers the changed crate until its proofs are redone (`proved/README.md:7`, `:11`, `:57`). On the toy route nothing proved is lost, since the theorems say nothing of toys (`:13`).

   State effort as **UNKNOWN** with the list of Lean files to change. Do not fix.

**(c) Tests.** Probe 1's command and output. Negative control: the same `cargo build` for `proved/` (`sh proved/build.sh wasm`) succeeds on the host (shows the toolchain can build wasm at all). If it fails, the probe of `verifier/` proves nothing, and the report says so.

**(d) Evidence** `docs/spike/evidence/CC-9/`: `provenance.txt`; `wasm-probe.txt`; `fv-wasm-control.txt`; `cc-fv-impact.md` (copy).

**(e)** Depends on: nothing (can run in parallel with CC-1). Unknowns: whether `verifier/` compiles for wasm (its build pins x86 vector features, `verifier/README.md:8` "A build on x86-64-v3 or v4 with PCLMULQDQ runs only on such CPUs", and uses threads and `std::fs`). Effort: 1 day, no proving.

---

### CC-10 Closing and audit

**(a)/(b)** Write `docs/spike/evidence/CC-10/rows.txt`. For NONREGRESSION rows 3 and 16: the evidence files that bear on them (CC-2, CC-3, CC-4, CC-6, CC-7) and the residual gaps:
- shared batches (RK OI-4);
- `fv` and wasm (CC-9);
- toy only.

For row 10, the measured state and verify numbers (CC-5, CC-8). Write `scope.txt`, restating §2's "does not claim" against the shipped code.

**(c) Test.** The independent auditor (not the agent that did CC-1 … CC-9) re-runs on the host, from the final commit:
- CC-6's audit on `trace-t3.txt` and its `--plant`;
- CC-4 test 2 (client NO, harness YES) from the kept inboxes, without re-proving;
- CC-2's `program` and `link` cases;
- `spike/tests/verifier_kv.sh`.

Negative control: the auditor plants one file in a scratch inbox and sees the client refuse it.

**(d) Evidence** `docs/spike/evidence/CC-10/`: `rows.txt`, `scope.txt`, `audit.txt`. The auditor marks row 3 and row 16 **verified for the toy CPU route, one session per batch**, or not, and updates row 10's evidence column with CC-8's numbers (status stays the auditor's call).

**(e)** Depends on: CC-1 … CC-9. Effort: 0.5 day.

---

## 8. Evidence index

All under `~/zk-inference/fp2-spike/docs/spike/evidence/` on branch `cc/clean-client`. Every directory has `provenance.txt`.

| Dir | Files | Shows |
|---|---|---|
| CC-1 | `run.log`, `verdicts/`, `negative.txt`, `diff-stat.txt` | a separate client process, tree and home; it refuses provider homes and test hooks |
| CC-2 | `intake-cases.txt`, `link-trace.txt`, `handover-missing.txt` | only whitelisted plain files are taken; programs, keys, maps and links are refused |
| CC-3 | `voucher.json`, `vouch.log`, `open.log`, `turns.log`, `id-lines.txt`, `negative.txt` | the model is pinned; one-time proofs are checked once; ID lines match |
| CC-4 | `requests-format.txt`, `programs-sha.txt`, `no-export.txt`, `program-substitution.txt`, `prompt.txt` | rows 3 and 16: own programs; a weaker program's proof is refused; the prompt is bound |
| CC-5 | `head-bytes.txt`, `sizes.tsv`, `projection.txt`, `choice.txt`, `negative.txt` | state per turn and cumulative, three modes, the choice |
| CC-6 | `fileaudit.allow`, `trace-*.txt`, `audit-*.txt`, `plant.txt`, `chmod-control.txt`, `execs.txt`, `peek-negative.txt`, `link-trace.txt` | the client reads only its home and tree |
| CC-7 | `verifier_kv.txt`, `threads.txt`, `verifier-diff.txt` | the direct verifier's kv behavior, unchanged and pinned |
| CC-8 | `bench/`, `vtax.md`, `budget.txt`, `pinning-check.txt`, `negative.txt`, `void/` | one-core verify times, the 2× budget, verification tax (time, bytes) in three regimes |
| CC-9 | `wasm-probe.txt`, `fv-wasm-control.txt`, `cc-fv-impact.md` | what wasm and `fv` would take; the Aeneas impact |
| CC-10 | `rows.txt`, `scope.txt`, `audit.txt` | the auditor's verdict on rows 3 and 16 |

## 9. Out of scope, and what bears on later milestones

| Out of scope | Owner | CC choice that bears on it |
|---|---|---|
| Full tamper suite, leak test | AP | AP runs its tampers through `client.py` (CC-1's `--client-tree`). CC-4's hooks are a pattern for AP's. |
| Shared (cross-session) batches | EX/FT | The client passes only its own request line (CC-4), so it reads no other session's openings. What a shared batch program shows stays RK OI-4. |
| Merged stacks | EX/FT | The ID-line rule (CC-3) extends to a merged stack: its ID line is accepted from its merge proof, as a tie's is. |
| `fv`, wasm, GPU, real size | BI/SI | CC-9's impact statement. |
| Per-turn planning cost | FT | Measured in CC-8 (§12 Q3). |

## 10. Open issues

- **OI-CC-1 (toy request protocol).** The toy's seed is the constant `"11"*32` and temperature 0 (`spike/session.py:124-125`). FlashProve 2 requires a seed fixed by both sides (`guide/client.md:19`). Greedy toy replies make this moot for CC, but AP and SI must not quote a sampled-reply result without it.
- **OI-CC-2 (planning per turn).** FlashProve 2's client makes or takes a key once and checks many requests under it. KV-Prove's programs differ per turn (frames, past list), so the client plans every turn (design R5: "Per-P programs and keys come from public parameters … generated locally"). Its cost is **UNKNOWN** until CC-8 and is a cost FlashProve 2's client does not pay (§12 Q3).
- **OI-CC-3 (head length equality).** The tie's head prefix (`stacks.rs:79-82`) vs the batch's (`:143`): **UNKNOWN**, decided in CC-3/CC-5.
- **OI-CC-4 (same uid).** On the host the provider and the client run as one account, so FlashProve 2's checks against other accounts (`own.sheltered`, `own.py:212-213`) are moot. CC's boundary is enforced by trees, intake and traces, not by account separation. A two-account run is possible later and not required here.
- **OI-CC-5 (row 16's text is stale).** NONREGRESSION row 16 describes a `verify()` that read the provider's `plan/0/cpu` keep. At `5adf39da` the client already plans its own programs (`spike/session.py:470-475`, `:513`). The live gaps at `5adf39da` are different: one process and one binary; no model pin; one-time proofs re-checked from the inbox; ID lines ignored; `--openings` instead of `--requests`. The auditor should restate the row (flag for the lead).
- **OI-CC-6 (`--toy`).** Every toy YES is `YES TOY UNCERTIFIED` and exits 0 only with `--toy` (`main.rs:880-882`; `verifier/README.md:28`). The client must print "toy" in its verdict line, and nothing in CC is evidence of 128-bit soundness.

### All UNKNOWNs and how each is resolved

| Unknown | Resolved by |
|---|---|
| Whether planning without weights reads outside `HOME/programs/` and the tree | CC-6 trace |
| Receipt line format; whether `--openings` is needed beside `--requests` | CC-4 step 0 |
| Whether the planner's audit refuses a program without the export rule | CC-4 test 2 |
| `rows` of a kv `given` line at `"second"`, hence `head_bytes` | CC-5 step 0 |
| Whether the tie's and the batch's head prefixes have equal length | CC-3, CC-5 step 0 |
| Whether the weights' ID line is the same in every turn's plan | CC-3 NC4 |
| Whether `strace` is in the spike environment | CC-6 step 0 |
| Exact NO texts of CC-7 rows 4, 5 and 7 | CC-7 |
| Plain T prove time and memory for T = 4..6 | CC-8 (stop rule) |
| Whether `V_inc(T)` grows with T at toy size | CC-8 |
| Whether `verifier/` compiles to wasm | CC-9 probe |
| Effort to extend `fv` and Lean to kv turns | CC-9 statement (stays UNKNOWN, with the file list) |

## 11. Done when

CC-1 … CC-9 each have their evidence directory complete as listed in §8, every expected output and every negative control matching, on commits of `cc/clean-client`. In CC-10 the independent auditor marks NONREGRESSION **row 3** and **row 16** verified for the toy CPU route with one session per batch, and records CC-8's measured numbers in row 10. A budget result above 2× does not block "done": it is a reported finding. Reporting "not done" or "unknown" for any item is acceptable; an unchecked claim is not.

## 12. Decisions still open (for the owner)

Only questions that FlashProve 2 does not already answer (§5.1 lists those it does).

- **Q1. "Extend FlashProve 2's own Rust verifier … buildable to WebAssembly", on the toy.**
  - The tension: FlashProve 2 checks toys with `verifier/` (`check.py:21`), which has no wasm build (`build.sh:65-66`). Its wasm client verifier `fv` is wired to exactly two commitments (`proved/src/verifier.rs:7-11`) and proved only for non-toy programs that Lean lowered.
  - Options:
    - **(A)** CC uses `verifier/` natively, as FlashProve 2 does for toys, plus the wasm probe and the `fv` impact statement (CC-9). Extending `fv` and Lean is planned for Big Iron or Ship It.
    - **(B)** CC must also make `verifier/` build to wasm. That is source changes in `verifier/`, sized by CC-9's probe.
    - **(C)** CC must extend `fv` itself. That needs Lean's `klv`/`klt` to keep and seal kv-turn programs and `lower` to lower them, and it voids `FV/Top.lean`'s coverage until re-proved. Weeks; effort **UNKNOWN**.
  - This spec is written for (A).
- **Q2. "Comparable size" for the 2× budget.**
  - **(A)** Against FlashProve 2's check of the same turn under naive re-proving: plain T, the same total context, which is what FlashProve 2 checks at that turn today.
  - **(B)** Against FlashProve 2's check of one request of the turn's own length (plain 1).
  - CC-8 measures both and gates on (A). (B) is stricter as T grows.
- **Q3. Does the client's per-turn planning count in the 2× budget?**
  - FlashProve 2's client plans no key per request, so this cost is new (OI-CC-2).
  - **(A)** The budget is on verifier time only, and planning is reported separately and in the "client total" tax.
  - **(B)** The budget includes planning.
  - **(C)** Planning must be removed (programs parameterized so that one plan serves a session). That is a protocol change for Flat Tax.
  - This spec is written for (A).

## Lead decisions on §Q1–Q3 (2026-12-19; following FlashProve 2's answers; the owner may veto)

- **Q1:** (A) use FlashProve 2's direct verifier `verifier/` natively for the toy, as FlashProve 2's own `check.py` does. The wasm build is left to the CC-9 probe and impact statement.
- **Q2:** (A) the 2× budget gates against FlashProve 2's check of the same turn under naive re-proving (same total context). (B) is also measured and reported.
- **Q3:** (A) budget on verifier time only. Per-turn planning is reported separately, and in a "client total" tax.
- **Priority:** CC-4's soundness gap (the client must check its OWN request line, so the proved prompt is tied to the client's prompt) is in the hours 4–6 slice.

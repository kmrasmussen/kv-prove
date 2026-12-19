# Review: `fp2-spike/docs/spike/real-keys-design.md` (real keys for session stacks)

*Independent, read-only review, 2026-12-19. Tree: `~/zk-inference/fp2-spike` at HEAD 76a2cecd (the note targets e5730758; the code it describes is unchanged since then, apart from the first-table key files added in 76a2cecd). Sources checked: `cpu/commit.cpp`, `cpu/main.cpp`, `cpu/hash.h`, `prover/ledger.cpp`, `plan/commitments.py`, `plan/tie.py`, `plan/link.py`, `plan/twin.py`, `plan/audit/{commitments,values,messages}.py`, `spec/{PROTOCOL,LIMITS,MACHINE}.md`, `spike/{session,bench,prove,evidence}.sh/py`. Context: DESIGN-KV-LAYER-FP2 §9–§10, DEFINITION-OF-DONE, NONREGRESSION rows 1, 4, 15, 16, 17. Nothing was run; every claim below comes from reading the code.*

## Verdict: **build with changes**

The core of the scheme is sound and matches FlashProve 2's ledger semantics:
- KV stacks have their own key slot, drawn per session.
- Each stack's stream is separated by a per-name label.
- The ledger lives outside the keep folders.
- Merges mint new names.

Row 15 is closed on the honest path. On the honest path every kv commit draws from a fresh (key, label) pair, and the "one name, one root" rule cannot fire.

Three things must change before real-keys runs count as Honest Toy evidence:
- **The tamper harness breaks under real keys.** H1 and H2 together void the DoD's "rejected through the separate client" item, including row 3's "export removed".
- **One statement in the note is false.** Link renewal does not work as the note says (H3).
- **The first table's ledger is split across two files** (M1).

One design choice should change now, before it hardens: the key is resolved by parsing the session id out of a readable public stack name (M2). That choice also blocks the cross-session item of row 17.

## What holds (confirmed in source)

- **KV randomness is per session, never the weights' key.**
  - Salts: `cpu/commit.cpp:206-207` (slot `session` / `session-master`).
  - Tails and pads: `plan/commitments.py:171-174` (`weight_tail`, key `session*`, label `named_label(name)`). The batch side goes through the same function (`commitments.py:421-422`, `c.keep` = `kvN`).
  - Counts: `commit.cpp:306,310` (file = `--session-key`, or `.master` for `master/` ops).
  - The audit accepts this slot only for `kv…` stacks (`plan/audit/commitments.py:137-139`).
  - The key is 32 fresh bytes per session (`spike/session.py:196-211`), so global rule 5 is met by the key itself.
- **First table and copy are independent.** They use different key bytes (`FILE` vs `FILE.master`), and the leaf tree number is 1 vs 2 (`commit.cpp:224`).
- **The placeholder never shares a stream with the real `kv_t`.** The witness pass commits it under a scratch key (`session.py:312-313`). All scratch files, `.first*` included, are deleted afterwards (`session.py:343-344`). The real `kv_t` is then the only root under `H("kv_t")`.
- **Copying heads between turns no longer copies counts.** The ledger is in `provider/keys/`, not in the keep folder. So `bring_past` (`session.py:346-353`) copies heads, indexes and names but not counts. Every plan of the session books into the same file, tamper and plain runs included. On this point the spike is safer than upstream's "the folder is the count" (`plan/link.py:11-13`).
- **The prover fails closed without a key file.** With no `--session-key` it draws fresh keys per call (`cpu/main.cpp:251-253`). A forgotten flag then fails the root check (`commit.cpp:462`) instead of silently using constants.
- **The counting rules are cited correctly.** save and tie book 2 (`:351`, `:366`), open books `t` (`:463`), the limit is `tails − max(16, tails/256)` (`:316`), and a root change is refused (`:315`). This matches MACHINE.md §5 ("Behind the PRF key … two counts").
- **The client boundary holds (question 4).**
  - `Client.check`/`Client.turn` read only `client/inbox/<run>/` and `client/accepted/`, plus programs the client plans itself (`session.py:437-510`).
  - The verifier needs no key file.
  - `hand_over` sends no file from `keys/` (`session.py:401-417`).

## Issues

| # | Sev. | Issue | Evidence | Minimal fix |
|---|---|---|---|---|
| H1 | **High** (blocks DoD tamper evidence) | **The change-tampers re-commit `kv1` under the real session key, and the ledger refuses them.** The tampers are `flip-k`, `row0`, `export-removed` and `pad`. They call `provider.turn(nonce, 1, kind, change=…)`, and `commit_kv(plan, "kv1")` runs with `key=None`, i.e. the real `session.key`. `bench.sh` runs the honest turns first, so `H("kv1")` is already booked with the honest root. The first table's save then fails with "these tails already hide other weights", and `run()` calls `sys.exit`. The tampers run inside one list comprehension, so `row0`, `export-removed`, `pad`, `wrong-c1` and `other-chain` never run. No client ever sees them, and row 3 can't be verified. The ledger is right to refuse; the harness is wrong. | `session.py:627-635`, `:368-371`, `:282-288`, `:88-89`, `:754`; `spike/bench.sh` (tamper line after turns 1–3); `commit.cpp:315` | A dishonest provider picks its own key. Run each tamper turn wholly under one scratch key: give `Provider.turn` a `key=` that it passes to `witness`, `commit_kv` and `prove`. Alternatively, run each tamper in a fresh session (new nonce, new key). Also run each tamper kind in its own process, so one failure can't hide the rest. |
| H2 | **High** | **`wrong-c1` degenerates under real keys.** `kv1′` is set up under scratch key K1, but turn 2's batch runs with the real `--session-key`. Opening `kv1′` rebuilds its tails and salts under the wrong key, and the prover stops at "these are not the committed rows". `prove(check=False)` carries on, no `batch.proof` is written, and `hand_over` skips the missing file. The client says NO to a missing proof, and the control ("same proof with kv1′ as head: YES") also says NO. So the test now measures the prover's self-check, not the client's binding. Under test keys K1 equalled the real key, which hid this. The note's "as a cheating provider would" (§2.2) doesn't hold: a cheater uses its own key for the whole turn. | `session.py:639-645`, `:301-306`, `:220-223`; `commit.cpp:461-463`; `main.cpp:334` | Same as H1: one key K for `kv1′`, `kv2` and the batch. The control must then print YES, and the evidence must include that line. |
| H3 | **High** (false claim in the note; matters for R4 and merges) | **"A link renews a copy … a new copy under a new folder, as upstream" (§2.3) is wrong for this scheme.** Upstream gets fresh copy randomness from a fresh key per folder: MACHINE.md §5 says "Salts come from the folder's key", `prover/ledger.cpp` makes `keep/key` with `O_EXCL`, and `link.py:7-8` says the same. Here the key and the ledger are per session, not per folder. Setting up `kvN` again under the same `FILE` gives the same (key, label), hence the same tails, salts, root and ledger entry, which is already near its limit. The result is an immediate "the tails are used up". Hiding is safe, because the ledger catches it, but renewal is impossible. The same holds for any re-commit that keeps a name. | `commit.cpp:204-207,316`; `commitments.py:171-174`; MACHINE.md §5; `link.py:7-13` | Either (a) give each **copy** a key file of its own (per stack and generation; the first table keeps its own per-stack key), which is upstream's per-folder model and ports to the GPU prover; or (b) mint a new name per generation and bind the generation in the frame. Correct §2.3 accordingly. |
| M1 | Medium | **The first table's key sits in three files with two independent ledgers.** `new_key` writes the master bytes to `FILE.master`, `FILE.first` and `FILE.first.master`. The first table's save books into `FILE.first`, but any later `master/kvN` op books into `FILE.master`. FlashProve 2 treats a key copied into another file as void (the mark: `ledger.cpp:3-5`, MACHINE.md §5). Today nothing spends on `master/kv…` after setup. A merge proof that opens first tables ("Other programs open the first table, as master/STACK", MACHINE.md §5) would split the counts. The note says "the first table's save books 2 in FILE.master", which is wrong: it books into `FILE.first`. | `session.py:206-212,220-222`; `commit.cpp:306-317` | Make `FILE.first` a symlink to `FILE.master` (`spend` writes through `canonical()`, `commit.cpp:317`) and drop `FILE.first.master`. Or add a prover flag that maps the session slot to `FILE.master` in a first-table run. Fix the note. |
| M2 | Medium-high (forward-compat (a); row 17) | **The key is resolved from the public name.** §3 resolves `kv<sid:4><n:4>` to `DIR/<sid>.key` and says "These are names, not secrets". In a cross-session batch every client gets every stack's name and frame. The frame holds nonce, turn, P, c and chain hash (§2.2). So client A learns B's session slot, turn count and prefix length. That is row 17 (open), and it undoes B4's opaque names (f07f857e). It also ties the public name format to provider-internal ids. "B's heads are public … A can't tell B's rows" covers rows, not this metadata. | design §2.2, §3; NONREGRESSION row 17; `commit.cpp:287-296` | Have the prover take an explicit map, `--session-keys MAP` (one line per stack: stack name → copy key file, first-table key file). Names become `kv` + PRF digits (`is_session` accepts any digits: `commit.cpp:287-290`, `verifier/src/stacks.rs`). Frames become per-session digests that only the owning client opens. The same map fixes H1, H2, H3(a) and M4. |
| M3 | Medium (blocks batch smoke) | **One live session per provider.** `begin()` overwrites `keys/session.key` (with no `O_EXCL`) and `session.json` whenever a nonce differs. Hiding is safe, since the old key dies with its ledger. But it silently ends every other session, it can't host two sessions, and it overwrites a ledger in place. | `session.py:196-211` | Create `keys/<sid>/…` with `O_EXCL`, never overwrite, and key the state by nonce. This is the §3 target; build it before the batch smoke, not after. |
| M4 | Medium (unverified) | **For t ≥ 2 the witness pass runs the batch under the scratch key, while kv1…kv_{t−1} are under the real key.** It works only because the prover is killed by SIGKILL before the openings, where `commit.cpp:462` would fail. Any earlier line that rebuilds kept tails breaks it. No real-keys run of turn ≥ 2 is in evidence. The pass also runs with the real `--weights-key`, and `spend` writes non-atomically, so a SIGKILL during a ledger write could truncate `weights.key`. | `session.py:308-345`; `commit.cpp:317` | Through the M2 map: placeholder → scratch, past stacks → real. Make `spend` write to a temp file and rename it. Show a real-keys turn 3 log. |
| L1 | Low | **The model's key files have no "keyed streams" record.** The CPU prover therefore puts them in `plain_keys` and uses the legacy unkeyed stream `H(8‖i‖key‖label‖card)`. That is still secret, but it is not FlashProve 2's real-key format. The GPU prover refuses such files ("its streams aren't keyed"). | `session.py:187`; `main.cpp:311-317`; `hash.h:43-47`; `run/setup.py:180`; `prover/ledger.cpp:126` | Write `urandom(32) + "keyed streams"(72) [+ "toy"(72)]` for every key file, session keys included. |
| L2 | Low | **Key files get the default umask** (Python `write_bytes`, usually 0644) on a shared host. FlashProve 2 requires mode `&077 == 0` and one name. | `session.py:187,210-211`; `ledger.cpp:121-123` | `os.open(p, O_WRONLY\|O_CREAT\|O_EXCL, 0o600)`. |
| L3 | Low | **`spend()` is an unlocked read-modify-write.** It is safe only because `prove.sh`'s host-wide flock serializes every prover. Parallel provers sharing a session file (cross-session batching) would lose updates, under-count, and so over-use tails. | `commit.cpp:311-317`; `spike/prove.sh` | Flock the key file inside `spend`, as `ledger.cpp` does (`key.lock()`). |
| L4 | Low | **§3's "the change is local" leaves out some changes.** The audit's exact-string key checks need prefix matching for `session/<x>`, and the random ops look keys up by name with `secret_keys.at`. | `plan/audit/commitments.py:137-139`; `plan/audit/values.py:352`; `cpu/matrix.cpp:94`; `cpu/arithmetic.cpp:229` | List these files in §3. |
| L5 | Low (Flat Tax) | **The weights copy has no renewal plan.** Every batch the provider proves (incremental, plain, tamper) books `t` in `weights.key`. Flat Tax needs ≥ 8 turns × 2 lengths × 3 regimes × n ≥ 3, plus tampers, which may exhaust the copy, about (tails − r)/t batches. | design §2.3 "made once per provider" | Compute the toy weights' budget. Document a weights link (upstream `plan.link`: a new folder with a new key). |
| L6 | Note (Big Iron) | **The scheme is CPU- and toy-only as built.** `--session-key` is refused off-toy (`main.cpp:291-292`). The GPU prover has no session slot, and its keys are per folder, with marks (`ledger.cpp` `keyPath`). The per-copy key files of fix H3(a) port directly; a single per-session file holding many names doesn't. | as cited | State this in §5 of the note. |

## Questions asked

1. **Does the scheme work with the ledger?** On the honest path, yes: fresh (key, label) per commit, no reuse, persistent external ledger, and copied heads that carry no counts. It does not work on the tamper path (H1, H2), for renewal (H3), or for the first table's counts (M1).
2. **Are the masks per session, and does hiding hold?** Yes: the session key is fresh per session and the label is fresh per stack, never the weights' key. Per-copy accounting is FlashProve 2's own, booked against `H(name)` in the session file. Hiding holds within the copy's budget, provided no name is ever re-committed with other rows. The ledger enforces that.
3. **Forward compatibility.**
   - (a) **Several sessions in one batch:** possible, but resolving keys from a readable `<sid>` in the name is the wrong lock-in (M2). M3 must be done before the batch smoke.
   - (b) **Re-commits under fresh randomness:** supported, because merges mint new names. Renewal of the same name is not supported unless copies get their own keys (H3). Nothing locks in one-session-per-batch or no re-commits, once M2 and H3 are fixed.
4. **Client/provider boundary:** OK. The client uses only public data and its own programs.
5. **Risks of reintroducing v1 failures:**
   - H1 and H2 would leave v1 #2 and #3 (forgeries accepted; export binding vacuous) **unevidenced** under real keys: the tamper suite either aborts or rejects for the wrong reason.
   - M2 would carry v1's cross-session leakage into the committed design (row 17).
   - Nothing reintroduces clear masks (row 1) or the shared-randomness failure of row 15.

## Minimal change list, in order

1. Run each tamper turn wholly under one scratch key, one process per tamper kind, and require `wrong-c1`'s control to print YES (H1, H2).
2. Make `FILE.first` a symlink to `FILE.master`, and correct §2.3 of the note (M1).
3. Correct §2.3 on renewal: per-copy key files, or a new name per generation (H3).
4. Before the batch smoke: a prover key map `--session-keys MAP`, opaque PRF names and frames, never-overwritten `O_EXCL` key files with mode 0600 and a "keyed streams" record, and a flock in `spend` (M2, M3, L1–L3).
5. Show a real-keys turn-3 log covering the witness pass (M4).

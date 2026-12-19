# Milestone: Extendable (EX)

**Status:** full-precision draft, 2026-12-19. Not dispatchable until the owner and the lead have reviewed this file and answered "Decisions still open" (§12). Agents are dispatched to one sub-milestone ID (EX-1 … EX-8).

**Pinned code.** "Current behavior" references are to the spike tree `~/zk-inference/fp2-spike` at commit **`5adf39da`** (the Real Keys base, `1-real-keys.md` preamble), unless they name another commit. The paused lanes are read-only sources, read by `git -C ~/zk-inference/fp2-spike show <commit>:<path>`:
- **B4 (batching):** `functions/ints/{session,rules,model}.py` at **`fca54650`**, driver `spike/multi.py` at **`d66ff341`** (branch `lane/B4-own`; status `fp2-B4/docs/B4-status.md`). Never run beyond one single-session plan (`B4-status.md:47-50`).
- **B5 (merging):** branch `lane/B5` at **`5cfba371`**: `plan/merge.py`, `spike/session.py`, and the segment hunks in `plan/commitments.py`, `plan/function.py`, `functions/ints/{rules,session}.py` (status `fp2-B5/docs/B5-status.md`). Never run (`B5-status.md:7`). `fp2-B5/.git` was renamed to `.git.shared-pointer-DISABLED`; never use that tree's git.
- **Upstream** FlashProve 2: `~/zk-inference/flashprove-v2-upstream` at **`c0b9013`**.
- **Cost model:** `~/zk-inference/wt-CM/costmodel` at **`9b9add35`** (branch `fix/CM-costmodel` of the KV-Prove repo).

Line numbers were read by the spec author on 2026-12-19. An agent that finds a line moved must say so in its report, not silently re-target.

**History an agent must know before porting.** Both lanes are *absent in behavior* from `5adf39da`, although B4's commits are its ancestors:
- `fca54650` (B4 functions) and `f07f857e` (B4 driver) are ancestors of `5adf39da`. But S1's `feac4d76` replaced B4's `functions/ints/{session,rules,model}.py` with S1's own (`git diff --stat f07f857e 5adf39da -- functions` is empty, while `git diff --stat fca54650 5adf39da -- functions` shows 111/62/36 changed lines). S1's `e5730758` then deleted `spike/multi.py` and `spike/locked-prove` (its commit message says so).
- B5 branched from `ca56e714`. That is before R3 (`feac4d76`: row 0 of every turn is position 0), before B4, and before real keys.

So "porting" means **re-implementing both lanes' mechanisms on the RK/CC/EQ code base**, as functions of `spike/session.py`, `functions/ints/*` and `plan/*`, under real keys. It does not mean cherry-picking.

**One-codebase rule (binding for EX):**
- no second driver (no `spike/multi.py`), and no module that imports `spike/session.py` and monkey-patches it (B4 does: `multi.py:30-32`, `:42-44`, `:80`);
- no second lock wrapper (`spike/locked-prove`, B5's `spike/prove-locked`): every prover call goes through `spike/prove.sh`;
- no `--test-keys` anywhere;
- no session-naming scheme other than RK §6.2's (B4's `next_stack`, `multi.py:141-155`, and B5's `kvn`, `B5 spike/session.py:50-60`, are dropped).

**Global rules.** `../RULES.md` applies in full:
- rule 1: no `--test-keys`;
- rule 2: client boundary;
- rule 3: timing protocol: lock, n ≥ 3, median and min–max, commit, host and load in every row, the same end-to-end accounting;
- rule 4: regimes by name, and every number labelled per turn or cumulative, and measured, model or projection.

Toy security parameters are stated wherever a toy result is quoted.

---

## 1. Goal

Show, under real keys on FlashProve 2's CPU toy route, that the foundation built by Real Keys (RK) and Clean Client (CC) extends to what Flat Tax (FT) needs, and measure early what FT's tax hinges on:
1. **Batch smoke:** two sessions' turns are proved in one batch. Both clients accept. A slot that reads the other session's commitment is rejected.
2. **Merge smoke:** one 2-way merge of a session's commitments is proved and accepted. The next turn reads the merged commitment. A merge with a changed row, or with its sources in swapped order, is rejected.
3. **Cost check:** the marginal proving cost of one more opened KV commitment (g) and of one more row read (f) and exported (e), at both of FlashProve 2's layouts (`kv_running` = `"second"` and `"weights"`). It is measured under the timing protocol, with FT-0's scaling sanity check on the same setup.
4. **Projection and go/no-go:** the measured constants go into the cost model. The projected tax of a 100-turn session is computed at the small-real-model scale and at Maverick scale. Then the owner's go/no-go rule is applied, and the lead records the row-length decision.

## 2. Claim this milestone earns

**This foundation supports Flat Tax.** Batching and merging work under real keys at toy scale. The per-commitment cost has been measured and projected, and the projected tax is either within the owner's 2× bound or the milestone has stopped and gone back to the owner.

What EX does **not** claim:
- any measured tax (FT);
- flat per-turn cost (FT);
- that shared batches hide anything beyond FlashProve 2's request lengths (see OI-1 and the owner's round-2 batch-privacy rule);
- bit-equality of batched or merged turns (EQ; merged reads are EQ-7);
- forgery resistance beyond the listed negative controls (AP);
- anything on the GPU prover (BI);
- 128-bit security (the toy is ~12 bits).

Every number EX prints at full size is a **PROJECTION**.

**Why the small-model gate is the hard one (label: MODEL, computed by the spec author).** In the cost model, incremental cumulative cost is linear in g. With Maverick, scenario A (100 turns × 1,000 tokens), fastest, and the other constants at `kv_levels` central (`project.py:90-94`):
- the tax is 1.180 + 1.619 · g, with g in H100-s;
- Σ_t pop(t) = 316 openings, and post-hoc single-shot is 195.1 H100-s;
- so the 2× line is at **g\* ≈ 0.506 H100-s**.

The lead's sweep reproduces exactly: g = 0.01 → 1.20×, 0.13 → 1.39×, 0.3 → 1.67×, 0.63 → 2.20×.

The g term of the tax is g · Σpop / PH, where PH is post-hoc single-shot's cost. PH shrinks with the model's per-token cost, but g does not: g depends on the row length L, not on the model. So at the small-real-model scale the same g weighs roughly (Maverick per-token cost / small per-token cost) times more. Two partial offsets:
- f and e per token shrink with the model's KV width;
- the `"weights"` layout's row length shrinks with the model, because `functions/ints/small.py:352-353` picks `weight_running` by `codes.sized` (`plan/codes.py:105-114`) for models of at most `ROWS · 2^28 / 2` weight entries.

`"second"` stays at 2^23 (`plan/equation.py:66`) whatever the model. EX-7 computes all of this. This paragraph only says why the gate needs the small-model shape, which is not chosen yet (§12, D-EX-2).

## 3. Guards

NONREGRESSION rows:
- **Row 8** (unlike-with-unlike comparisons, n = 1). Every EX timing row:
  - comes from one build (the commit in its row);
  - is taken under the lock, with the load after the lock was taken (`PROVE_LOAD`, EX-5);
  - is void if a foreign process used CPU (EX-5 rule V);
  - has n ≥ 3, reported as median and min–max.
- **Row 9** (understated tax). EX-7 reports every projected tax with:
  - its conditions: batched F = 0, merged, the cost model's commit and level;
  - the provenance of each measured constant;
  - the transfer assumptions (§6.9);
  - the ablations (no merge; one session per batch).

  EX computes **no measured tax**.

Also touched, not guarded (no claim):
- **row 17**: shared batches. OI-1 states exactly what EX-2 shows crossing between sessions.
- **row 15**: per-stack keys in shared batches. The EX-2 key audit covers it.

## 4. Depends on

| EX | Depends on (IDs) | Why |
|---|---|---|
| EX-1 | RK-3 (names, generations, `keys_audit.py`), RK-4 (`scan_ids.py`), RK-5 (the witness variant it shipped: folded into the proving call per owner round 1, or the `--stop-after` fallback), RK-6 (`kv_running`), RK-7 (`init`), RK-8 (two live sessions), **EQ-3** (session record v2) | B4's record changes `functions/ints/session.py`, which EQ owns (EQ "Depends on", file ownership). One record format: EX extends v2 and does not fork it. If EQ-3 is not merged at dispatch, the lead either waits or waives. A waiver means EX-1 uses v1 past entries plus B4's 4th field `real`, and EQ rebases later. |
| EX-2 | EX-1; RK-9 (raised toy budget, owner round 2); **CC's client entry point** (CC has no sub-milestone IDs yet: `2-clean-client.md` §"Sub-milestones"; called **CC-client** here, and the lead binds it at dispatch) | Acceptance must come from the clean client (rule 2). |
| EX-3 | EX-1 (same files, done first), RK-3, RK-6 | B5's segment hunks touch `functions/ints/{session,rules}.py` after EX-1. |
| EX-4 | EX-3, RK-7, RK-9, CC-client | |
| EX-5 | EX-1 (gates, multiple exports), EX-3 (segment stacks), RK-5, RK-6 | Its measurement hooks reuse those mechanisms. |
| EX-6 | EX-5; RK-6 test 0 (the toy's `second_running`); RK-9 (budget formula and raised tails) | |
| EX-7 | EX-6; decision D-EX-2 (small-model shape) | |
| EX-8 | EX-1 … EX-7 | |

EX-1 then EX-3 are sequential (shared files). EX-2 runs on EX-1's commit while EX-3 is written. EX-4 and EX-5 may run in parallel; they touch disjoint files after EX-3.

## Owner decisions (Q&A round 6, 2026-12-19)

- **Go/no-go:** if the cost check's projected tax (incremental cumulative / post-hoc single-shot, 100-turn session, small real model) is **above 2×**, stop and rethink the design with the owner before Flat Tax.
- **KV commitment row length:** both 2^23 and 2^28 are measured. The lead decides from the data and records the reason.

### 5. Decisions made elsewhere that bind EX

| Source | Decision | Effect on EX |
|---|---|---|
| RK lead Q2 (`1-real-keys.md` §"Lead decisions") | Toy meaning of the row lengths: FlashProve 2's two layouts, the modes `"second"` (↔ production 2^23) and `"weights"` (↔ production 2^28). Literal 2^23 and 2^28 are measured at production scale in EX and BI. | EX-6 measures both modes on the toy. EX-7 projects the literal lengths 2^23 and 2^28 (and, at the small model, the `"weights"` length the planner picks, if it differs from 2^28). This is how EX meets "both 2^23 and 2^28 are measured". |
| RK lead Q1 | Renewal: link (same name, new copy key) for read budget; **new name and new keys plus an equality proof for merges**. | A merged stack is a new stack with new key files (§6.6). Its sources are retired from "live", and their key files are kept forever. |
| RK lead Q4 | Names are `kv` + 18 digits. | Merged and measurement stacks use the same form (§6.6, §6.7). |
| RK owner round 1 | RK-5: the witness pass is folded into the proving call if possible. | EX uses the RK-5 variant that shipped (`RK-5/variant.txt`) for every batch, single- or multi-session. It records the variant in provenance. |
| RK owner round 2 | Toy budget raised (RK-9); **batch privacy matches FlashProve 2:** other clients may see each session's prefix length; **commitment names must not let anyone link a session across batches.** | EX-2 measures cross-batch linkability (§7 EX-2 test 5) and reports it against this rule. The expected finding and its options are OI-1 / D-EX-1. |
| FT-0 (`6-flat-tax.md`) | Every FT measurement needs a setup in which naive re-proving grows with history. | EX-6 runs FT-0 (a) and (b) on its own toy setup and reports them. EX computes no tax, so a failure does not void EX's differential measurements, but it is reported to FT. |
| PROJECT.md decisions | Target spec: fastest, secret weights. Real scale: one H100, small real model. | EX-7 projects the fastest spec only. |

---

## 6. Interfaces and data formats

Everything in this section is the **target** after EX. Where `5adf39da` (or the RK/EQ commit EX starts from) differs, the sub-milestone that changes it is named.

### 6.1 Branch, deployment, evidence, provenance

- **Branch:** `ex/extendable` in `~/zk-inference/fp2-spike`, created from **`EX_BASE`**: the commit on which RK-10's audit, CC-client and EQ-3 all hold. The lead names it at dispatch (UNKNOWN now): `git switch -c ex/extendable $EX_BASE`. It is never pushed (CONTEXT §5).
- The cost-model code of EX-7 goes on a new local branch **`ex/projection`** of `~/zk-inference/wt-CM`, from `fix/CM-costmodel` (`9b9add35`). It is a public repository, so nothing host-specific goes in it (§6.8).
- **Deployment** to the x86 proving host follows RK §7's preamble exactly, with `~/kvprove-ex` in place of `~/kvprove-rk`:
  - `git archive` of a clean tree;
  - `$PROVING_HOST` taken from `~/zk-inference/MACHINES.local.md`, never written into any file;
  - `ENV` = `nix-shell ~/spike-env/shell.nix --run`.
- Every prover call is `spike/prove.sh …`, which is `flock /tmp/kvprove-prove.lock … nice -n 10 cpu/prove` (`spike/prove.sh:5` at `5adf39da`). Heavy builds run as `flock /tmp/kvprove-prove.lock nice -n 10 ENV 'make …'`.
- **Evidence:** `~/zk-inference/fp2-spike/docs/spike/evidence/EX-<n>/`, committed on `ex/extendable`, plus EX-7's copy in `wt-CM/costmodel/out/ex/` (§6.8).
- **`provenance.txt`** in every evidence directory contains:
  - RK §7's lines (commit, `uname -m`, `nproc`, `free -g | head -2`, `uptime` before and after, sha256 of `cpu/prove`, `verifier/target/release/verifier`, `spike/prove.sh`, `spike/session.py`);
  - the sha256 of `spike/ex_cost.py` (from EX-5 on);
  - `cat RK-5/variant.txt` of the base;
  - `kv_running = <mode>`;
  - the line `toy spec (examples/toy.par, toy = true); real PRF keys (no --test-keys); toy security (~12 bits, planner audit UNCERTIFIED); not the fastest spec`.
- **Host naming:** evidence names the host only as "the x86 proving host". Logs that hold a host name or user (e.g. `uname -a`, `$HOME` paths) stay in the never-pushed spike branch, and are never copied into `wt-CM` or `wt-project`.

### 6.2 Shared-batch session record (v3)

`FP2_KV` for a batch of k ≥ 1 sessions (EX-1). It is a strict superset of EQ's v2 (`3-exact-equality.md` §I-2):

```json
{"sessions": [ <v2 record of session 1>, <v2 record of session 2>, ... ]}
```

- Each element is exactly a v2 record (`offset`, `position`, `real`, `past` with 4-field entries `[name, spans, frame, ranges]`, `export`, `rows`, `description`), with `rows` = `[[card, slot]]`: **one** request slot, the session's sticky slot (§6.4).
- A bare v2 record (no `"sessions"` key) is still accepted. It is wrapped as `{"sessions": [record]}`, so every single-session RK/EQ run is unchanged. **Regression invariant:** for a single-session record, the planned batch program is byte-identical to the one planned at `EX_BASE` (EX-1 test 1).
- `checked(kv, positions)` (`functions/ints/session.py:34-49` at `5adf39da`) becomes the composition below. Its error strings are exact. Lines marked † come from B4's `fca54650` `checked`/`one`; the others are new or EQ's.
  1. Each element passes EQ's v2 checks unchanged.
  2. † `len(rows) != 1` → `a session's turn is one request`.
  3. † Two elements with the same `rows[0]` → `two sessions in one slot`.
  4. † A stack name (export or past, segments reduced by `stack_of`, §6.6) occurring in two elements, or twice in one → `a stack is named twice in a batch (each belongs to one session)`.
  5. New: a slot outside the toy's request slots (`card ≥ cards` or `slot ≥ slots` of the program) → `no such slot`.
  6. The normalized result is `{"sessions": [...], "past": [[name, spans, frame, ranges, owner], ...], "longest": max(position) + positions}`. `owner` is the element's index. It is internal only and never in the JSON.
- **Gate and hiding semantics** (B4, with S1's R3 applied; see §7 EX-1 (b)):
  - a past stack is read only at its owner's slot (`gate = 1` there, `0` elsewhere);
  - at every other slot all its keys are hidden;
  - at its owner's slot the keys outside its `ranges` are hidden, and key 0 is always hidden (R3).
- **What the record makes public** to every client of the batch (that is all of it; FlashProve 2's precedent is `spec/ENDS.md:154`; owner round 2): each session's slot, `offset`, `position` (P), `real` (n_t), the names, spans, frames and ranges of its past stacks, and the name and frame of its export.

### 6.3 Shared-batch inbox, `batch.json`, `turn.json`

The provider writes, for each participating client, `OUT/<client>/inbox/b<B>/` containing exactly:

| File | Source |
|---|---|
| everything of RK §6.8 for this batch | as `Provider.hand_over` (`spike/session.py:429-449` at `5adf39da`), with `stacks` = this client's export |
| `batch.json` | the exact bytes passed as `FP2_KV` to the planner (provider copy: `OUT/provider/batches/b<B>/batch.json`) |
| `others/<name>.proof`, `others/public/<name>.names` | for every stack in `batch.json` not exported by this client and not among its accepted stacks: the tie (one-time proof) and names (u32 1 ‖ root) |
| `turn.json` | `{"batch": B, "turn": T, "generation": g, "stack": "<name>", "slot": [card, slot]}` (RK §6.8's, plus `batch` and `slot`) |

No other file. In particular: no provider path, no key, no `sid`, no other session's nonce or description (checked by `scan_ids.py --shared`, §6.5).

### 6.4 Slots

- The toy has `CARDS = 2` (`spike/session.py:51`) and 2 slots a card. That is B4's `SLOTS = 2` (`multi.py:81`) and B5's docstring "two cards of two slots" (`B5 spike/session.py:18`). Request number = `slot · CARDS + card` (`multi.py:82`, `:86-88`).
- A session's slot is chosen at `init` (`--slot card,slot`, default `0,0`). It is stored in both state files under `params.slot` and never changes (a stack is laid by (card, slot): `fca54650 functions/ints/session.py` docstring).
- A batch's requests are numbered 0 … max taken number. A number that no participating session takes gets a filler request. That is B4's rule (`multi.py:259`), with RK's request format: `request([5, *numpy.random.default_rng(9000 + number).integers(10, 1000, C - 4)])`.

### 6.5 Keys, maps and audits in shared batches

- One `--session-keys` map per prover call (RK §6.4), holding one line per stack the call opens or sets up, across all participating sessions. Each line names the key files under `OUT/provider/keys/<sid>/` of the session that owns the stack.
- New provider-private file `OUT/provider/batches/b<B>/owners.json` = `{"<stack name>": "<sid>", …}` for every stack in the batch.
- `spike/keys_audit.py` (RK-3) changes in EX-1: rule (ii) for a map under `OUT/provider/batches/b<B>/plan/0/` allows a key file under `keys/<sid>/` only for the stack names that `owners.json` assigns to that `sid`. Under `keys/<sid>/scratch/` it allows them only in tamper runs (`b<B>.<kind>`). Everything else of RK-3 is unchanged.
- `spike/scan_ids.py` (RK-4) gains:
  - **`--shared`**: in shared batches, the other sessions' stack names and frames are public by construction (§6.2), so they are dropped from the needles. Their nonce, sid, full descriptions, chain hashes and the provider path stay.
  - **`--link`** (linkability across batches; owner round 2):
    - for the CLIENT, collect from all its `inbox/b*/` every identifier of another session: stack names, frames (`kv frame …` strings), roots (bytes 4..35 of `others/public/*.names`), tie digests (blake2b-256 of `others/*.proof`), and the `public/<name>.id` values if present;
    - print one line per identifier seen in two or more of the client's batches: `LINKABLE <kind> <first 16 hex> IN b<i>,b<j>[,…]`;
    - last line `LINK SCAN: <k> identifiers linkable across <m> batches`;
    - exit 0 always: it is a measurement, not a pass/fail check.

### 6.6 Segment stacks, merged stacks, merge state

- **Segments** (B5): a KV stack `kvN` is one tree whose commitments are `kvN/s00`, `kvN/s01`, …, each laid as one turn's export. A turn's own stack has one segment.
  - `stack_of(name) = name.split("/")[0]` (`B5 functions/ints/session.py`, the hunk after `:25`).
  - The C++ prover keys and books by `op["stack"]`. B5's `give` makes that `kvN` for every segment (`B5 plan/commitments.py` hunk at `:393-398`). So RK's `is_session` (`cpu/commit.cpp:298-301` at `5adf39da`: `kv` + digits) and the `--session-keys` map (one line per `kvN`) need **no** change, and the ledger books one root a stack (`spend`, `:316-338`).
- **A past entry per segment** (B5's form, kept by EX-3): `["kvN/sJJ", spans_J, frame_N, ranges_J]`. All segments of one stack are consecutive, numbered `s00 …` in order, and carry the same frame. `checked()` refuses otherwise: `a stack's segments are out of order or under two frames`.
  - **Why not one entry per merged stack** (EQ-7's form, `3-exact-equality.md:532`): one tensor of `32·(spans_a + spans_b)` positions is not laid row-aligned with two separately laid segments. LongRows packs the per-layer tensors end to end into long rows (`B5-status.md:14`). See OI-4.
- **Merged stack name** (RK §9 "Merges"): `name_merge(nonce, sources, g) = "kv" + str(int(blake2b(f"merge {nonce} {' '.join(sources)} {g}".encode(), digest_size=8).hexdigest(), 16) % 10**18).zfill(18)`.
- **Merged description:** `f"kv session {nonce}, merge of {' '.join(sources)}, turns {a} to {b}, generation {g}, P {P_a}, c {c_total}, segments {m}, chain {chain}"`, where:
  - `chain = blake2b("".join(d_i + r_i for each source i, in order).encode()).hexdigest()`, with `d_i` the accepted description and `r_i` the accepted root (hex), as B5's `pending` (`B5 spike/session.py:151-163`);
  - `P_a` and `c_total` use EQ's P_t and c_t definitions (`3-exact-equality.md` "Owner decisions").

  Frame = RK §6.2 `frame(description)`.
- **Merge policy (EX):** Bentley–Saxe carry merges (B5 `merge_due`, `:139-148`), **only when `SPIKE_MERGE=bentley-saxe`** (default off, so RK/EQ/AP runs are unchanged).
- **State.** Provider `sessions/<sid>.json` and client `session.json` both gain:
  - `"live": [names, in order]`, with the default being turn stacks 1 … t−1;
  - `"merged": {"<name>": {"sources": [...], "turns": [a, b], "segments": m, "generation": g, "description": "…", "root": "<64 hex>"}}`; the client's entry also holds `"shown"`.

  Sources leave `live` when the merge is accepted. Their key files are never deleted.

### 6.7 Measurement hooks (EX-5)

These are measurement-only. They are accepted only when the environment has `KVP_EX_HOOKS=1`, else `ValueError("extra stacks are for EX measurements")`. No product client ever sets it. Per session element of the record:
- `"extra": [["kvX/s00", spans, frame_X, ranges], …]`: an **opened, constrained, unread** stack.
  - `checked()` gives these past entries `owner = -2` (no slot).
  - Its gate is 0 at every slot, and all its keys are hidden at every slot. It is in the batch's statement, `given` and `open` like any past stack, but no attention output depends on it (EX-5 test 3 proves this).
  - `-2` is used because `owners()` uses `-1` for vacant slots (`fca54650 functions/ints/session.py` `owners`), and a gate `1 * (at == -1)` would open at vacant slots.
- `"ghost": ["kvG"]`: an extra **export** with an all-zero export mask. The rule `kvG/<layer>/<k|v> − 0 · writes = 0` forces every row of kvG to 0, and kvG is set up and tied from zero rows under its own keys.
- Measurement stack names: `"kv" + 18 digits of blake2b(f"ex {kind} {nonce} {layout} {m} {g}")`, with kind ∈ {`extra`, `ghost`}. Keys come from `stack_keys(new=True)`. The names are recorded as retired with `why: "EX measurement stack"`, so they never enter a session chain.

### 6.8 Measurement and projection data formats

**`OUT/ex-cost.jsonl`** (EX-6, one row per prover call; provider-private, spike branch only):
```json
{"label": "measured", "config": "x2", "layout": "second", "rep": 2, "commit": "<40 hex>", "host": "x86 proving host",
 "nproc": 0, "load_after_lock": [0.0, 0.0, 0.0], "load_after": [0.0, 0.0, 0.0], "foreign_cpu_max": 0.0,
 "lock_wait_s": 0.0, "prove_s": 0.0, "proof_bytes": 0, "verify_s": 0.0, "verify": "YES",
 "op_times": "op-times/second-x2-2.tsv", "R": 0, "void": false, "why_void": null}
```
- `config` ∈ {`base`, `x1`, `x2`, `x4`, `ghost`, `setup-m1`, `setup-m2`, `setup-m4`, `setup-turn`, `plain-1` … `plain-8`}.
- `R` = the extra stack's rows as printed by `plancheck` (§7 EX-5), summed over segments (0 for base).
- `prove_s` = the wall time from the `PROVE_STAMP` (lock held) to exit. For `setup-*` it is the sum over first table, copy and tie.

**`--op-times FILE`** (EX-5, `cpu/prove`): first line `# op-times v1 <program path>`. Then one line per executed program line: `<line>\t<op>\t<stack or ->\t<tag or ->\t<ns>`. Last line `total\t<ns>` (the whole run loop). The file is written by `write_file` (`cpu/main.cpp:100-104`, via `anew`, `:89-98`), and an existing non-empty file is refused before the run by the output check at `:259-261` (EX-5 adds `--op-times` to that list).

**`docs/spike/evidence/EX-6/measured.json`**, copied with its sha256 into `wt-CM/costmodel/data/ex/measured.json`. All values are toy CPU seconds or bytes; `[median, min, max]` where marked:
```json
{"label": "MEASUREMENT (toy, CPU, real keys)", "commit": "<40 hex>", "host": "x86 proving host", "n": 3,
 "layouts": {
  "second":  {"L": 0, "T": 4096, "n": 0, "t": 0, "R1": 0, "cards": 2,
              "g0_s": [0,0,0], "f_row_s": [0,0,0], "f_open_row_s": [0,0,0],
              "e_commit_row_s": [0,0,0], "e_inbatch_stack_s": [0,0,0], "R_export": 0,
              "bytes_stack0": [0,0,0], "bytes_row": [0,0,0], "verify_stack_s": [0,0,0],
              "kappa_s_per_ps": [0,0,0], "resolved": {"g0": true, "f_row": true}},
  "weights": { ... same keys ... }},
 "ft0": {"alpha_s": 0, "beta_s_per_turn": 0, "beta_ci95": [0, 0], "pass_a": true, "variable_fraction_t8": 0},
 "hypotheses": {"H1": {"ratio": 0, "predicted": 0, "pass": true}, "H3": {"second": 0, "weights": 0}}}
```

**`wt-CM/costmodel/data/ex/shapes.json`** (EX-7; the lead fills `small`):
```json
{"maverick": {"source": "flashprove-v2-upstream@c0b9013 tests/drawn.py:43-60; guide/model.md:9 (17B active)",
              "layers": 48, "heads": 40, "kv_heads": 8, "head_dim": 128, "d_model": 5120,
              "active_params": 1.7e10, "weight_entries": 4.0e11},
 "small": {"source": "UNSET", "layers": null, "heads": null, "kv_heads": null, "head_dim": null,
           "d_model": null, "active_params": null, "weight_entries": null}}
```
`ex_project.py` refuses a shape whose `source` is `UNSET`: `shape small has no source; see D-EX-2`, exit 2.

**Outputs:** `wt-CM/costmodel/out/ex/projection.{md,json}`, and a copy in `docs/spike/evidence/EX-7/`. Every number is labelled **PROJECTION**, per turn or cumulative.

### 6.9 Element-count model and the CPU → H100 transfer (used by EX-7)

Notation per setting S (toy or production) and layout:
- L = kv row length;
- T = tails;
- t = opened columns;
- n = code length;
- E_tok = KV entries per token = 2 · layers · kv_heads · head_dim (Maverick 98,304; cost-per-commitment §0).

The production code (n, t) for a layout comes from the planner: `codes.for_weights(L, settings)` (`plan/codes.py:94-102`) with ints production settings (`functions/ints/small.py:38-42`: `SMALLEST | LEAN | dict(…, weight_running=2**28, running_width=512, …)`), and `kv_settings` as RK-6 defines it (`replace(settings, weight_running=L, weight_cosets=1)`).

**Per-stack fixed work g** (cost-per-commitment §1a, items P3–P5: the stack's running fold F of 2(L+T) elements, folded twice, committed, and tested at t + 4 points). The relative weights of P3, P4 and P5 are unknown, so the count ratio is bracketed:
- `r_g,low = (L_S + T_S) / (L_toy + T_toy)`, if fold and commit dominate;
- `r_g,high = r_g,low · (t_S + 4) / (t_toy + 4)`, if the test dominates;
- `r_g,central = sqrt(r_g,low · r_g,high)`.

**Per-row read f** (P6 + P1 + P3 accumulation): `r_f = L_S (t_S + 2) / (L_toy (t_toy + 2))`. The low end is `L_S / L_toy`.

**Per-row commit e_commit** (first table + copy + tie of a row; `codes.time` is ∝ n per row, `plan/codes.py:127-129`): `r_e = n_S / n_toy`.

**Per-row in-batch export work e_inbatch:** as f.

**CPU → H100.** κ (CPU-s per planner card-picosecond) is measured on the toy (EX-6, from `--op-times`):

`κ = Σ_lines measured_s / Σ_lines (price_ps(line) · cards)`

The sum runs over the base batch's `commit` lines that carry `n`, `rows` and `len` and are not woven. Here `price_ps = codes.time(n, rows, len)` (`plan/codes.py:127-129`). The planner's prices are card picoseconds (`plan/equation.py:47`: "picoseconds that a card may spend"). A toy quantity Q (CPU-s) then transfers as

`Q_H100(S) = Q_toy · r_Q(S) · 1e-12 / κ`   [H100-s, summed over cards]

**Assumption A-T** (stated in every EX-7 output): the CPU:H100 speed ratio of g's, f's and e's work equals that of commit lines. Only BI-5 can check it.

**Cross-check M2:** cost-per-commitment §2–§3's itemized ESTIMATE, g = 0.13 / 0.3 / 0.63 H100-s at L = 2^28. It is scaled to another L by `r_g,low`, e.g. ÷ 28.56 at 2^23, since (2^28 + 2^20) / (2^23 + 2^20) = 28.56.

**Per token:** tokens_per_row = L_S / E_tok(shape). So f = f_row,H100 / tokens_per_row, and e = (e_commit,row + e_inbatch,row)_H100 / tokens_per_row. The merge constant is h = 2e (central), with a 1e … 3e bracket, keeping `kv_levels`' h:e ratios (`project.py:91-93`).

**a and b:**
- Maverick: `units_for("fastest")` (`project.py:68-72`) gives a = 7.272e-4 H100-s/token (`a_long`) and b = 2.448e-8 H100-s/pair (both computed by the spec author with that function).
- Small model: `a_small = a · active_small / active_maverick` and `b_small = b · (layers · heads · head_dim)_small / (48 · 40 · 128)` (**assumption A-S**; there is no published small-model rate).
- F = 0 (batched headline, `project.py` assumption 1).

---

## 7. Sub-milestones

### EX-1 Port cross-session batching (B4) onto the RK/CC/EQ code base: code and plan level

**(a) Current behavior** (at `5adf39da`; EQ-3 changes of `EX_BASE` are named where they matter).
- One session a batch, always:
  - `session.checked` (`functions/ints/session.py:34-49`) takes one record;
  - `export_mask(cards, slots, positions, rows, real)` (`:57-62`) exports rows `1:real` (R3, `:61`);
  - `past_hidden(spans, past, real)` (`:65-67`) hides keys `≥ real` and key 0.
- `rules.py`:
  - RoPE rows are `[0, P+1 … P+positions−1]` for **all** slots from the one record (`:220`);
  - `first` is row 0 of every slot (`:360-361`);
  - `session_axes` (`:372-410`) adds one tile group per past stack and one export (`:408`), with no per-slot gate;
  - the export rule is `exported − export_mask · writes` (`:906-908`);
  - attention reads every past stack ungated (`:994`).
- `model.py`: row 0 of every slot takes `first_k/v` (`:210-212`). Past keys are concatenated for all slots, with one hidden-gap pattern (`:239`, `:250`).
- Driver `spike/session.py`: `Provider.turn` (`:384-415`) proves one session's turn, with `SESSION_ROWS = [[0, 0]]` (`:57`), one record from `session_record` (`:147-152`), plans under `OUT/provider/<sid>/t<T>/`, and does `hand_over` (`:429-449`). `Client.turn` (`:507-542`) plans its own program from its own record (`Client.programs`, `:470-475`).
- **B4 had** (written, never run):
  - multi-session `checked`, `owners`, `by_slot`, `gates`, per-session `export_mask` and per-slot `past_hidden` (`fca54650 functions/ints/session.py`);
  - per-slot RoPE, `first`/`not_first` per (card, slot), `gate` per past stack, and a list of exports (`fca54650 rules.py`, new-side hunks `:212-228`, `:362-376`, `:383-442`, `:919-927`, `:1007-1013`);
  - per-slot gate and gaps (`fca54650 model.py`, new-side hunks `:208-231`, `:245-273`);
  - driver functions `record`, `batch`, `verify`, `view`, `tamper` (`multi.py:168-176`, `:251-305`, `:308-356`, `:359-404`, `:474-526`).
- **Conflict to resolve:** B4's `at_zero` makes row 0 the session's position 0 only where `offset == 0`. R3 (`feac4d76`, kept by EQ) makes row 0 position 0 in **every** turn. R3 wins (§6.2), so B4's `at_zero` is not ported.

**(b) Required change.**
- `functions/ints/session.py` (EQ owns this file; EX-1 adds only the parts below):
  - `checked` as in §6.2;
  - `owners(kv, cards, slots)` (B4's; `-1` = vacant);
  - `by_slot` (B4's);
  - `gates(kv, cards, slots)` → for past entry j, `1 * (owners == past[j].owner)`;
  - `export_mask(cards, slots, positions, x)`: 1 at `(card, slot)` of x, at the rows inside x's v2 `ranges` (row 0 never);
  - `past_hidden(kv, cards, slots, spans)` → shape (cards, slots, past tiles, 32): 1 everywhere, except at the owner's slot, where a key is 1 iff it is outside the entry's ranges or is key 0;
  - delete nothing that EQ uses.
- `functions/ints/rules.py`:
  - **RoPE per slot:** `self.cos, self.sin = table.take(range(longest), …)` (B4), and per (card, slot) with session P the rows `[0, *range(P + 1, P + positions)]` (R3); a vacant or filler slot uses `range(positions)`.
  - `self.turn` is a public on `(card, slot, own_span, pos, C)` when `self.kv` is set (B4's form), else unchanged.
  - **`first`/`not_first` stay as at `5adf39da` (`:360-361`):** row 0 of every slot.
  - `session_axes`: `F.session_frames` keyed by stack (with `stack_of`, so EX-3 needs no further change here); the `later` plane gets the per-(card, slot) hidden tiles (B4's hunk `:400-413`); each past entry gets `gate = F.public((F.card, self.slot), gates[j])`; `self.exported` is a list, one per element with an export (B4's hunk `:417-429`).
  - The export rule loops over the list (B4's hunk `:919-927`). Attention multiplies each past stack's k and v by its gate (B4's hunk `:1007-1013`).
- `functions/ints/model.py`:
  - per slot, `row = arange(positions) − starts()` (unshifted);
  - `zero = row.ravel() == 0` (every slot, R3);
  - `position = where(row == 0, 0, row + P_slot)`, with `P_slot` from `by_slot(kv, cards, slots, "position", 0)`;
  - `longest` from the normalized record;
  - past rows multiplied by their gate;
  - `gaps` per (card·slot): for owner rows, outside ranges or key 0 → hidden; for all other rows → hidden (B4's hunk `:245-273`, plus R3's `== 0`).
- `spike/session.py` (driver; RK owns keys, EQ owns `session_record`/`prompt`/…; EX-1 adds new functions and touches only the lines listed):
  - `init OUT CLIENT --slot c,s` (extends RK-7's `init`): stores `params.slot` on both sides, and refuses a slot already held by another live session of the provider (`sys.exit("slot c.s is taken")`).
  - `Provider.batch(B, entries)`, CLI `python3 spike/session.py batch OUT B CLIENT:T [CLIENT:T …]`. Steps, in this order:
    1. per entry, check `T` = 1 + the session's last turn (else `sys.exit("<client>: its next turn is <t'>, not <T>")`), and allocate g as RK-3;
    2. build the v3 record from each session's `session_record` (EQ's v2) with `rows = [params.slot]`;
    3. requests per §6.4;
    4. plan under `OUT/provider/batches/b<B>/` and write `batch.json` and `owners.json`;
    5. `commit_model`;
    6. `bring_past` for each session's past stacks into the batch plan (rows, heads, key-map entries);
    7. the witness per RK-5's shipped variant, with every export;
    8. for each export, `write_kv` with rows only at its session's slot and only its ranges (B4's `write_kv`, `multi.py:218-237`, with the R3 row-0 exclusion), then `commit_kv` under `stack_keys(new=True)`;
    9. `prove` with `--check` and one map (all lines);
    10. on success, record each session's stack (RK §6.6) and `note(what="batch", b=B, sessions=k, witness=…, kv_setup_tie=…, prove=…, proof=…, ties=[…])`;
    11. `hand_over` per client (§6.3).

    With `KVP_PLAN_ONLY=1` it stops after step 4 and prints the plan path.
  - `plan-record OUT FILE`: plans a batch from a given v3 record file (plan only, no keys, no proving) into `OUT/plan-record/<first 12 hex of the file's sha256>/`, then prints `plancheck`'s lines for it. This is for plan-level tests.
  - `Client.batch_turn(B, T, inbox)`, the shared-batch check. It is written into **CC-client's** client, with the same checks mirrored in RK's smoke client. The checks, in order:
    1. `turn.json` exactly as §6.3 with `stack == name(nonce, T, g)` and `slot == params.slot`, else `turn.json names another stack`;
    2. `checked(batch.json)`; a `ValueError` → `batch.json: <message>`;
    3. any other element whose export or past (by `stack_of`) names one of this client's stacks (accepted, or this turn's export) → `batch.json: another slot reads this session's stack <name>`;
    4. exactly one element at this client's slot, else `batch.json: no turn of this session at slot c.s`;
    5. that element equals the client's own `session_record(nonce, stacks, T, g)` with `rows = [slot]`; on a past mismatch → `batch.json: slot c.s reads <name>, which isn't this session's turn-<j> stack`, otherwise → `batch.json: slot c.s's entry isn't this session's turn <T>`;
    6. plan the batch program from `batch.json` (`Client.programs`);
    7. RK's frame checks (`spike/session.py:515-521`);
    8. verify this client's export tie, and **every other stack's tie** in `others/` against tie programs the client plans itself with `kv_programs(plan, name)` from its own batch plan (UNKNOWN U-3: whether this gives a past stack's tie program byte-identical to the one planned at its exporting batch; B5 relies on it for merged stacks, `B5-status.md:16`);
    9. the batch verifier with heads: own accepted ones from `accepted/`, own export from the inbox, others' from `others/`;
    10. on YES keep only its own export (as RK).

    Every NO reason above is a fixed string, so AP can test it.
  - `Provider.tamper_batch(kind)`, CLI `python3 spike/session.py tamper-batch OUT foreign-read`. It proves batch `b9.foreign-read` holding **clientA's next turn alone** (clientB's slot gets a filler request). The record element of A has its last past entry replaced by clientB's turn-1 stack (same spans). A's export is under scratch keys (RK `scratch_keys`); B's stack is opened under B's own keys (B's ledger grows by t; honest data). The prover runs **without** `--check`. Then:
    - (i) A's client checks it;
    - (ii) B's client checks the same inbox (B4's `view` idea, made a check);
    - (iii) `verify_raw`: the provider's own verifier call with the provider's heads of every stack (B4 `multi.py:543-552`).
  - `keys_audit.py` and `scan_ids.py`: §6.5.
- Nothing in `cpu/`, `verifier/` or `plan/` changes in EX-1.

**(c) Tests** (plan level, on the lead host or the proving host; no proving except where marked).
1. **Regression (single session, byte-identical).** On `EX_BASE` and on the EX-1 commit, side by side: `python3 spike/session.py plancheck OUT 2` (RK-6) for `SPIKE_KV_RUNNING` ∈ {`second`, `weights`}. Expected: every printed `sha256` identical. **Negative control:** the same with a 2-session v3 record (test 2) differs.
2. **Two-session plan.** `KVP_PLAN_ONLY=1 python3 spike/session.py batch out/ex1 1 clientA:1 clientB:1` (a plan-only switch that stops before `commit_model`), with A at `1,0` and B at `0,0`. Expected:
   - exit 0;
   - the batch program's header `config.session.sessions` has two elements with `rows` `[[1,0]]` and `[[0,0]]`;
   - `plancheck` lists two exported stacks, each with one `given` and one `open`;
   - `batch.json` and `owners.json` exist.

   Then `python3 spike/session.py plan-record out/ex1 docs/spike/evidence/EX-1/record-b2.json`, where `record-b2.json` is a hand-written v3 record of batch 2 (A at `1,0` and B at `0,0`, each reading one made-up turn-1 stack `kv` + 18 digits, with frames `kv frame ` + 64 hex). Expected: two past stacks, each with a `gate` public that is 1 at exactly its owner's (card, slot), and a hidden plane that is all 1 at the other slot. Print the gate and hidden arrays with `python3 -c` from the planned config.
3. **`checked()` negative controls** (pure Python, no planning). Each prints the exact `ValueError`:
   - two elements at one slot → `two sessions in one slot`;
   - one stack name in two elements → `a stack is named twice in a batch (each belongs to one session)`;
   - `rows` with 2 slots → `a session's turn is one request`;
   - slot `(2, 0)` → `no such slot`;
   - `extra` without `KVP_EX_HOOKS` → refused (once EX-5 lands; skip in EX-1).

   **Positive control:** a bare v2 record → wrapped, no error.
4. **RoPE rows per slot (plan level).** From `record-b2.json`'s planned config, print the `cos` rows of the public `turn` array at A's and B's slots. Expected: `[0, P+1, …, P+positions−1]` of each session's own P (R3), and `range(positions)` at a vacant slot. The CPU-model check of R3 per slot is EX-2 test 9.
5. **Key audit and id scan on the plan:** `keys_audit.py` on the plan-only OUT gives `KEYS AUDIT OK` (no maps yet: `0 maps`).

**(d) Evidence** `docs/spike/evidence/EX-1/`: `provenance.txt`; `regression.txt` (both sha256 lists, the diff, the negative control); `record-b2.json`; `plan-two-sessions.txt` (headers, plancheck, gate and hidden arrays); `checked-negatives.txt`; `rope-per-slot.txt`; `diff.txt` (`git diff $EX_BASE HEAD -- functions spike`).

**(e)** Depends on RK-3, RK-4, RK-5, RK-6, RK-7, RK-8 and EQ-3 (§4).
- Unknowns: U-1 (does the planner accept a per-(card, slot) `later` plane and gates together with EQ's ranges?) is decided by test 2; U-3 is decided in EX-2.
- Stop and report if:
  - test 1 shows any byte difference for a single session (that breaks RK/EQ evidence);
  - the planner refuses the two-session record for a reason that needs a change in `plan/`;
  - a file outside those listed would need changing (EQ/RK own them).
- Effort: 2 days, no proving.

---

### EX-2 Batch smoke under real keys: 2 sessions, both clients accept; a foreign read is rejected

**(a) Current behavior.** No multi-session batch has been planned, proved or verified anywhere (`B4-status.md:9-13`). B4's only run was one single-session plan under test keys, killed before proving (`B4-status.md:47-50`).

**(b) Required change.** None beyond EX-1, unless a test fails (then stop and report; do not patch around it).

**(c) Tests** (on the x86 proving host, `cd ~/kvprove-ex/$C`, every prover call via `spike/prove.sh`).
```sh
export SPIKE_KV_RUNNING=second
ENV 'python3 spike/session.py init out/ex2 clientA --slot 1,0 && python3 spike/session.py init out/ex2 clientB --slot 0,0'
ENV 'python3 spike/ledger.py budget --tails <RK-9 toy tails> --t-max <RK-9 t_max> --turns 4'   # expect no budget line below the need
ENV 'python3 spike/ledger.py snapshot out/ex2 > ex2-snap0.json'
for b in 1 2; do ENV "python3 spike/session.py batch out/ex2 $b clientA:$b clientB:$b" 2>&1 | tee -a ex2.log; echo "exit=${PIPESTATUS[0]}"; done
ENV 'python3 spike/ledger.py snapshot out/ex2 > ex2-snap1.json; python3 spike/ledger.py check ex2-snap0.json ex2-snap1.json'
ENV 'python3 spike/keys_audit.py out/ex2'
ENV 'python3 spike/scan_ids.py out/ex2 clientA --others clientB --shared; python3 spike/scan_ids.py out/ex2 clientB --others clientA --shared'
grep -c -- '--test-keys' out/ex2/commands.log
```
1. **Honest batches.** Expected in `ex2.log`, for b = 1, 2:
   - `batch b (2 sessions): witness … s, 2 stacks set up and tied in … s, batch proved in … s, … bytes (real keys)`;
   - `batch b: clientA ACCEPTS (YES …) in … s`;
   - `batch b: clientB ACCEPTS (YES …) in … s`;
   - each `exit=0`.

   In batch 2 each slot reads only its own turn-1 stack: show `batch.json`'s two `past` lists.
2. **Ledgers.**
   - `LEDGERS NEVER ROLLED BACK`.
   - `ledger.py report`: each turn-1 stack's copy count = 4 + t(b1) + t(b2). It was exported in b1 and read in b2; the t values come from `plancheck` of each batch.
   - The weights copy grew by its t once per batch (two batches), not once per session.
3. **Keys:** `KEYS AUDIT OK` (shared-batch maps checked against `owners.json`). `--test-keys` count `0`.
4. **No private ids:** both scans print `NO SESSION ID IN …` (exit 0). No nonce, sid, description or chain hash of the other session appears in a client's inbox.
5. **Linkability across batches** (owner round 2; a measurement):
   ```sh
   ENV 'python3 spike/scan_ids.py out/ex2 clientA --others clientB --link; python3 spike/scan_ids.py out/ex2 clientB --others clientA --link'
   ```
   **Expected by construction** (§6.2, OI-1): B's turn-1 stack is exported in b1 and read in b2, and its name, frame, root and tie digest appear in A's inbox for both. So `LINKABLE name …`, `LINKABLE frame …`, `LINKABLE root …` and `LINKABLE tie …` show `IN b1,b2`, and symmetrically for A.

   This is recorded as a **finding against the owner's round-2 rule**. It does not fail the smoke; it goes to the owner as D-EX-1. If RK's final name scheme already makes names unlinkable across batches, the `name` and `frame` lines must be absent; the `root` and `tie` lines are expected regardless (OI-1 says why).
6. **Negative control: a slot reads the other session's commitment.**
   ```sh
   ENV 'python3 spike/session.py tamper-batch out/ex2 foreign-read' 2>&1 | tee ex2-foreign.log; echo "exit=${PIPESTATUS[0]}"
   ```
   Expected:
   - the prover **finished** (exit 0, `b9.foreign-read/plan/0/batch.cpu.proof` exists and is > 1 MB), so the rejection is not trivial;
   - A's client: `REJECTS (batch.json: slot 1.0 reads kv<B1>, which isn't this session's turn-2 stack)`;
   - B's client on the same inbox: `REJECTS (batch.json: another slot reads this session's stack kv<B1>)`;
   - `verify_raw`: `YES`. This shows that the client's chain binding is what rejects, not a broken proof.

   The driver exits 0 iff all three hold.
7. **Negative control: a client must not accept a correct batch with a wrong head.** In a scratch copy of A's `inbox/b2`, replace `others/<B1>.proof` by B's `inbox/b1/<B1>.proof` with one flipped byte → A's client says `NO` at the foreign tie check (step 8 of §7 EX-1 (b)).
8. **Verification cost of foreign stacks** (n = 1, labelled **measured, not a benchmark**): per client and batch, the verify seconds and the bytes it fetched (`du -b inbox/b<B>`), against RK-7's single-session values for the same turn. This is the first data point of the verification tax that sharing adds.
9. **R3 per slot, in the CPU model of a proved batch.** From batch 2's replay files (`OUT/provider/batches/b2/plan/0/replay/`, decoded with `cpu/calls.py decode` as `written()` does, `spike/session.py:586-607`): at every (card, slot), the `ints_project` k and v at row 0 equal `first_k`/`first_v` shifted by `finer` (as `functions/ints/model.py:211-212` writes them). **Negative control:** row 1 at A's slot differs from row 1 at B's slot (different P, different RoPE).

**(d) Evidence** `docs/spike/evidence/EX-2/`:
- `provenance.txt`;
- `ex2.log`, `ex2-foreign.log`;
- `times.jsonl`, `commands.log` (copies);
- `batch-b1.json`, `batch-b2.json`;
- `ledger-check.txt`, `ledger-report.txt`, `keys-audit.txt`;
- `scans.txt`, `link-scan.txt`;
- `foreign-head.txt`, `verify-cost.txt`, `r3-per-slot.txt`;
- `inbox-listing.txt` (`find out/ex2/client*/inbox -type f | sort | xargs ls -l`).

**(e)** Depends on EX-1, RK-9 and CC-client.
- Unknowns:
  - U-3 (tie programs of past stacks, from a reading batch's plan): test 1, at A's check of b2;
  - U-4 (does the Rust verifier take two exported kv stacks and two gated past stacks in one program?): test 1;
  - U-5 (does a filler request in a lower-numbered slot change anything for the sessions?): test 6 uses one.
- Stop and report if:
  - either client rejects an honest batch (report the client's line; do not change the client: CC owns it);
  - the foreign-read prover stops (then the tamper is not discriminating);
  - `verify_raw` says NO in test 6;
  - any scan of test 4 finds a private id;
  - a ledger count disagrees with RK-9's formula as extended in test 2.
- Effort: 1 day; about 1.5 h of proving (3 batches of 2 sessions, plus 4 stack setups and ties).

---

### EX-3 Port segment stacks and the merge proof (B5) onto the EX-1 commit: code and plan level

**(a) Current behavior.**
- At `5adf39da`, a kv stack is one commitment named `kvN`:
  - `give` sets `c.stack = name` for `kv` names (`plan/commitments.py:394-398`);
  - `plan/function.py:638-639` gives each stack in `session_frames` its own ID by `w.name`;
  - `rules.py:378` keys frames by the entry name.
- There is no `plan/merge.py`, and no merge state in either side's files.
- **B5 had** (never run, test keys):
  - segment hunks: `plan/commitments.py` `name.split("/")[0]`, `plan/function.py` `stack(w)`, `rules.py` `session.stack_of`, `session.py` `stack_of` (`git -C ~/zk-inference/fp2-spike diff ca56e714 lane/B5 -- plan/commitments.py plan/function.py functions/ints`);
  - `plan/merge.py` (135 lines): a twin with k + 1 trees and no requests. It draws a mix per merged segment and gives each source segment the mix of its place (`:81-83`). It commits each source's folded rows and each tree's folded tails (`:85-99`), tests each source tree against its own fold, and tests the merged tree against the **sum** of the sources' folds (`:101-117`);
  - driver `merge_due`, `pending`, `reading`, `fill_merged`, `merge_step`, `verify_merge` (`B5 spike/session.py:139-148`, `:151-163`, `:166-171`, `:591-598`, `:601-647`, `:650-…`).
- **B5's client used the provider's merge program** (`verify_merge` reads `home/merge-<name>.jsonl` from the provider's plan). That violates rule 2.

**(b) Required change.**
- `plan/commitments.py` `give` (`:394-398`): for `kv` names, `c.stack = folder + name.split("/")[0]` (B5's hunk). `settings_for` (`:386`) and `fold_of` (`:413`) already test `startswith("kv")` after RK-6, so segments get `kv_settings` and one fold a stack. Check this in test 2; it must not be assumed.
- `plan/function.py:638-639`: `stack = lambda w: w.name.split("/")[0]`, and `kind` uses `stack(w)` (B5's hunk).
- `functions/ints/session.py`: `stack_of`, and the segment-ordering check (§6.6).
- `functions/ints/rules.py`: none beyond EX-1 (EX-1 already keys `session_frames` by `stack_of`).
- `plan/merge.py`: B5's file, unchanged except:
  - (i) the module docstring cites this file instead of `DESIGN-KV-LAYER-FP2.md`;
  - (ii) `write()` (`:122-127`) prints `certify(path)` (unchanged) and also the program's `given` and `open` lines per stack, in `plancheck`'s format.

  Any other change needed to plan it is a stop-and-report with the planner's traceback.
- `spike/session.py`:
  - `merge_due`, `pending` (B5's), with RK names and descriptions (§6.6) and generations;
  - `Provider.merge(nonce, t)`, called from `Provider.turn` before turn t's witness when `SPIKE_MERGE=bentley-saxe` and `merge_due` is non-empty. It:
    1. plans turn t's batch with past = the live stacks, the sources replaced by the merged stack's segments;
    2. cuts the merged stack's setup from that plan (`kv_programs(plan, name_m)`);
    3. fills its segment rows file for file from the sources' rows (B5 `fill_merged`);
    4. runs `commit_kv` under `stack_keys(new=True)`;
    5. plans the merge program with `python3 -m plan.merge PROGRAM SETUP_M name_m SETUP_1 name_1 SETUP_2 name_2`;
    6. proves it with `--check` and a map that has lines for `name_m` and every source (each under its own keys);
    7. hands over `inbox/t<t>-merge/` = {`merge.proof`, `<name_m>.proof`, `public/<name_m>.names`, `merge.json`}, with `merge.json` = `{"name": name_m, "sources": [...], "turns": [a, b], "segments": m, "generation": g}`.
  - `Client.merge(inbox)`, the client side:
    1. recompute `pending()` from its own state; refuse unless `merge.json` matches (`merge.json names another merge`);
    2. plan its own turn-t batch and cut `name_m`'s setup and tie programs from it;
    3. plan the merge program itself with `plan.merge` from its own setups (B5's `verify_merge` checks, `:650-…`, but on the client's own programs);
    4. check the tie's frame starts with `frame(description_m) + ", laid as "`;
    5. check the merge program's header names exactly `name_m` and the sources, each under its accepted frame;
    6. verify the tie, then the merge proof with **its own** accepted heads of the sources and the new tie as `name_m`'s head;
    7. on YES, replace the sources in `live` by `name_m` and store `merged[name_m]`.
  - Turn t's own client check then proceeds as RK or EX-1 does, with past = the live stacks' segments.
  - Tamper kinds (`tamper OUT KIND`, B5's semantics):
    - `merge-row`: one entry of the last segment's `layer2/k` changed before the merged stack is committed;
    - `merge-swap`: the sources' segments in swapped order, so C_m = C_b ‖ C_a;
    - `merge-heads`: an honest merge, with the client given its own source heads swapped;
    - `unmerged-read`: after an accepted merge, the provider proves turn t with past = the two unmerged stacks.

    A tampered merged stack is set up and tied under scratch keys. Tamper merge provers run **without** `--check`.

**(c) Tests** (plan level).
1. **Regression:** with `SPIKE_MERGE` unset, RK-6's `plancheck` sha256 lists on EX-1's commit and EX-3's are identical for T = 1, 2 and both layouts. **Negative control:** a record with segments `kvN/s01` before `kvN/s00` → `a stack's segments are out of order or under two frames`.
2. **A 2-segment stack plans as one tree.** Plan turn 3 with past = `[kvM/s00, kvM/s01]` (rows copied from turns 1 and 2 in a dry run). Expected from `plancheck`:
   - **one** `open kvM` line, and as many `given` lines as there are segments, with `stack = kvM`;
   - one running fold for kvM (grep the program for the fold's buffer of kvM: one);
   - kv lines use `kv_settings`' `len` (the layout's L).
3. **The merge program plans and certifies.** `python3 -m plan.merge …` on those setups. Expected: exit 0; `certify` prints its usual toy line (`AUDIT FAILS: together only … bits … UNCERTIFIED` is the toy's soundness note, expected per RK-6); one `open` per tree (3 trees); the header names exactly the three stacks.
4. **Client plans the same merge program as the provider:** the sha256 of the client's `merge-<name>.jsonl` equals the provider's. **Negative control:** a client whose state lists the sources in the other order gets a different sha256, and `Client.merge` says `merge.json names another merge`.

**(d) Evidence** `docs/spike/evidence/EX-3/`: `provenance.txt`, `regression.txt`, `segments-plan.txt`, `merge-plan.txt`, `client-plan.txt`, `diff.txt`.

**(e)** Depends on EX-1, RK-3 and RK-6.
- Unknowns:
  - U-6: does `plan.merge` plan with RK-6's `kv_settings` (it rebuilds its own `Commitments` from the setup's `commit` line, `merge.py:51-65`, including `weight_rate_bits` from `n`, `len` and `tails`, `:62`)? Decided by test 3.
  - U-7: does the CPU prover accept a program with three kv running folds and empty model folds (`B5-status.md:26`)? Decided in EX-4.
- Stop and report if:
  - test 1 shows a byte difference;
  - `plan.merge` needs changes beyond (b);
  - a segment stack gets more than one fold or `open`.
- Effort: 2 days, no proving.

---

### EX-4 Merge smoke under real keys: one 2-way merge, a turn reads it, bad merges are rejected

**(a) Current behavior.** No merge program has been planned, proved or verified (`B5-status.md:7`). No session has read a merged stack.

**(b) Required change.** None beyond EX-3, unless a test fails.

**(c) Tests** (proving host).
```sh
export SPIKE_KV_RUNNING=second SPIKE_MERGE=bentley-saxe
ENV 'python3 spike/session.py init out/ex4'
for t in 1 2; do ENV "python3 spike/session.py turn out/ex4 $t" 2>&1 | tee -a ex4.log; echo "exit=${PIPESTATUS[0]}"; done
for k in merge-row merge-swap; do ENV "python3 spike/session.py tamper out/ex4 $k" 2>&1 | tee -a ex4-tamper.log; echo "exit=${PIPESTATUS[0]}"; done
ENV 'python3 spike/session.py turn out/ex4 3' 2>&1 | tee -a ex4.log; echo "exit=${PIPESTATUS[0]}"     # merges kv1, kv2, then proves turn 3
for k in merge-heads unmerged-read; do ENV "python3 spike/session.py tamper out/ex4 $k" 2>&1 | tee -a ex4-tamper.log; echo "exit=${PIPESTATUS[0]}"; done
ENV 'python3 spike/keys_audit.py out/ex4; python3 spike/ledger.py report out/ex4 --tails <RK-9 tails>'
grep -c -- '--test-keys' out/ex4/commands.log
```
1. **The merge proves and is accepted.** Expected in `ex4.log`, before turn 3's lines:
   - `merge kv<M> = kv<1> ‖ kv<2>: planned in … s, committed and tied in … s, proved in … s, … bytes (real keys); client ACCEPTS (YES …) in … s`;
   - then `turn 3: … (real keys)` and `turn 3: client ACCEPTS (YES …)`;
   - each `exit=0`.
2. **Turn 3 really reads the merged commitment.** From the client's own turn-3 program (`OUT/client/programs/t3/…/proof.jsonl`):
   - the header has `kv<M>` with the accepted merged frame, and no key `kv<1>` or `kv<2>`;
   - `plancheck` shows `open kv<M>` once and no `open kv<1>` or `open kv<2>`;
   - the client's `session.json` has `live == ["kv<M>"]`.
3. **Rejections** (each: the prover finished, with exit 0 and a proof file > 0 bytes, then the client's NO line):
   - `merge-row` → `REJECTS` at the merge proof (the verifier's NO line);
   - `merge-swap` → `REJECTS` at the merge proof, or at the merge program's frames if the client's own program differs (record which);
   - `merge-heads` → `REJECTS` (the same honest proof with the client's source heads swapped);
   - `unmerged-read` → `REJECTS` (the client's own turn-3 program reads `kv<M>`, so a proof of a program reading `kv<1>, kv<2>` fails).

   **Controls:** each tamper's log also shows the honest merge (or turn) with the same code accepted, from test 1. Each tamper leaves the client's state unchanged (sha256 of `session.json` before = after).
4. **Ledger.** Show each source's copy count: 4 + t(its exporting batch) + t(the reads before the merge) + t(merge program's `open` of it). The merged stack's count is 4 + t(merge) + t(turn 3). Each t comes from `plancheck` of the program that opened it. The tamper runs' bookings are in scratch files only, except the honest sources' opens (list them).
5. **Keys:** `KEYS AUDIT OK`; `--test-keys` count `0`.

**(d) Evidence** `docs/spike/evidence/EX-4/`:
- `provenance.txt`;
- `ex4.log`, `ex4-tamper.log`;
- `merge.json`, `merge-program-header.txt`;
- `turn3-reads.txt`, `ledger-report.txt`, `keys-audit.txt`;
- `times.jsonl`, `commands.log`;
- `per-step.txt`: merge plan s, merge setup+tie s, merge prove s, merge bytes, client merge verify s, all labelled **measured, n = 1, not a benchmark**.

**(e)** Depends on EX-3, RK-7, RK-9 and CC-client.
- Unknowns: U-7 (test 1); the merge program's prove time and memory (stop rule below).
- Stop and report if:
  - the merge prover fails on an honest merge;
  - the client rejects an honest merge or turn 3;
  - any tamper is accepted;
  - a tamper's prover stops instead of finishing (the control would then be trivial);
  - the merge prove takes > 60 min or > 20 GB peak RSS (record `/usr/bin/time -v` via `SPIKE_TIME_V=1`, RK-6 test 5).
- Effort: 1 day; about 1.5 h of proving.

---

### EX-5 Cost instruments: per-op times, load stamps, measurement stacks, the harness

**(a) Current behavior.**
- The CPU prover prints no per-op timing. Its only per-line outputs are `--dump` and `--last-sums` (`cpu/main.cpp:325-333` at `5adf39da`).
- `spike/prove.sh` stamps only the time the lock was taken (`PROVE_STAMP`, `:5`).
- There is no way to add an opened-but-unread stack to a batch, and no harness for differential timing. B4 and B5 have none either.

**(b) Required change.**
- `cpu/main.cpp`, run loop (`:321-336`):
  - with `--op-times FILE`, take `std::chrono::steady_clock::now()` before and after `run(op)`;
  - keep (line, op name, `op["stack"].text` if present, `op["tag"].text` if present, ns) in memory;
  - after the loop, before `write_file(paths[1], transcript.proof)` (`:336`), write the file of §6.8 with `write_file`;
  - add `"--op-times"` to the list of outputs that must not exist yet (`:259`), so an existing non-empty file is refused with `<path> is there already, so it stays as it is` unless `PROVE_REPLACES` is set;
  - if RK-5's `--stop-after` exists and fires, write the file before `_exit`;
  - no other change. In particular nothing is written into the proof or the transcript.
- `spike/prove.sh`: after the lock is held, if `PROVE_LOAD` is set, `cat /proc/loadavg > "$PROVE_LOAD"`. This sits beside the `PROVE_STAMP` line and changes nothing else.
- `functions/ints/session.py` and `rules.py`: the `extra` and `ghost` hooks of §6.7. They are implemented with EX-1's gate and export-list mechanisms, owner `-2`, and the `KVP_EX_HOOKS` guard.
- New file `spike/ex_cost.py`, CLI:
  - `prepare OUT LAYOUT`:
    - `init` and turns 1, 2 under `SPIKE_KV_RUNNING=LAYOUT` (both accepted by the client);
    - measurement stacks X_m for m ∈ {1, 2, 4} (m segments, each a copy of the turn-1 stack's rows) and G (zeros), each committed under fresh keys;
    - five turn-3 plans under `OUT/ex/<config>/` for configs `base` (past = turns 1, 2), `x1`, `x2`, `x4` (base + `extra` = X_m) and `ghost` (base + `ghost` = G), each with its own export committed once, or per RK-5's variant inside the batch call;
    - writes `OUT/ex/configs.json` = `{config: {"plan": path, "record_sha256": …, "R": rows of X_m or G from plancheck, "map": path}}`, and prints `plancheck` for every config.
  - `run OUT --reps N`: for r = 1 … N, for config in the fixed order `base, x1, x2, x4, ghost`:
    1. `ps -eo pid,ppid,pcpu,comm --sort=-pcpu | head -20` before;
    2. the batch prover call exactly as `Provider.prove` makes it, plus `--op-times OUT/ex/op-times/<layout>-<config>-<r>.tsv`, with `PROVE_STAMP` and `PROVE_LOAD`;
    3. the same `ps` after, and `/proc/loadavg`;
    4. the measurement client's verify (the client planned with `KVP_EX_HOOKS=1`; labelled "measurement client") with its seconds;
    5. append one row to `OUT/ex-cost.jsonl` (§6.8).
  - `setup OUT --reps N`: for X_1, X_2, X_4 and the turn export: first table + copy + tie into a fresh keep each rep, under the stack's own keys (same rows, same keys, so the same root: RK-3 test 2 shows this is allowed). Rows `setup-m1`, `setup-m2`, `setup-m4`, `setup-turn`.
  - `ft0 OUT --turns K --reps N`: `Provider.plain` for t = 1 … K, round-robin over t within each rep, with rows `plain-t`.
  - `fit OUT` → `OUT/ex-fit.json` and `OUT/ex-fit.txt` (§7 EX-6 (b) gives the exact statistics).
  - `collect OUT_SECOND OUT_WEIGHTS OUT_FT0` → prints `measured.json` (§6.8) from the three fits, with the commit taken from each OUT's `provenance.txt`; it refuses OUTs whose commits differ (`collect: the three runs are of different commits`, exit 2).
  - **Rule V (void rows):** a row is void if any process outside the prover's own process tree shows ≥ 50% CPU in either `ps` snapshot, or if `load_after_lock[0] > 1.0`. Void rows are kept (`void: true`, `why_void`) and the configuration is re-run at the end, until n non-void rows exist or 2n attempts were made.

**(c) Tests.**
1. **op-times changes nothing it shouldn't.**
   - The `base` config proved with and without `--op-times`: both `--check` exit 0, and both are verified YES by the measurement client.
   - Proof sizes are equal (proof bytes differ, because the proof key is fresh per run under real keys: `cpu/main.cpp:235-240`).
   - Σ ns of the lines is within 1% of `total`, and `total` is within 5% of the wall time.
   - **Negative control:** `--op-times` pointing at an existing non-empty file → stderr `<path> is there already, so it stays as it is`, exit ≠ 0, and the file is unchanged (sha256).
2. **The hooks plan as intended** (`plancheck` of every config):
   - base has no `kvX`/`kvG` lines;
   - `x_m` has exactly one `open kvX` and m `given kvX/sJJ` lines, with rows summing to `R(m) = m · R1` (R1 = one turn stack's rows at this layout, printed);
   - `ghost` has one `given` and one `open` on kvG, plus the export-rule lines on kvG.
   - **Negative control:** a record with `extra` and `KVP_EX_HOOKS` unset → `extra stacks are for EX measurements`.
3. **The extra stack is opened but not read.** Compare the replay `ints_attend` outputs (`mix`, `o`) of config `x1` against `base`, using RK-5's replay files and EQ's `compare` or `written()` (`spike/session.py:586-607`): `ALL EQUAL` on every layer.
   - **Negative control:** the same with X_1 given owner `0` (gate 1: read by session 0's slot) → `DIFFERENT` at layer 0 `mix`. This shows the comparison can see a read.
4. **Smoke of the harness:** `prepare` and `run --reps 1` for `second` → five non-void rows, all `verify: YES`. `fit` runs and prints a table (no claim at n = 1).
5. **Load stamp:** `PROVE_LOAD` holds three floats. **Negative control:** a deliberate `yes > /dev/null &` during one run makes that row `void: true` with `why_void: "foreign process yes at 100% CPU"`. Kill it afterwards.

**(d) Evidence** `docs/spike/evidence/EX-5/`: `provenance.txt`; `op-times-check.txt`; `hooks-plancheck.txt`; `unread.txt` (both compare outputs); `harness-smoke.txt`; `void-control.txt`; `diff.txt`.

**(e)** Depends on EX-1, EX-3, RK-5 and RK-6.
- Unknowns:
  - U-8: does the planner keep a stack whose only terms are gated to 0 (owner −2)? Test 2. If the planner drops it, stop and report: the measurement design must change.
  - U-9: are the CPU prover's per-op times stable enough (≤ 5% spread across reps on the base)? Visible in EX-6.
- Stop and report if:
  - test 1 shows op-times changing any verdict or size;
  - test 3's positive comparison is DIFFERENT (the extra stack leaks into attention);
  - the negative control is EQUAL (the comparison is blind).
- Effort: 1.5 days; about 40 min of proving.

---

### EX-6 Cost measurement campaign: g, f, e at both layouts, under the timing protocol, with FT-0 sanity

**(a) Current behavior.** The only per-stack cost signal is n = 1 under test keys: +17,984 B for the first stack (`out/s2`, cost-per-commitment §5). The toy logs "cannot separate g from f or b" (same §5). There is no timing at all for batching or merging.

**(b) Required change.** None beyond EX-5. The design is cost-per-commitment §5, made exact:
- **Controlled pair:** turn 3 with its two past stacks (base) against the same turn with one extra stack that is opened, constrained and unread (`x_m`), at R(m) = m · R1 rows for m = 1, 2, 4. Attention is unchanged (EX-5 test 3).
- **Paired differences:** for rep r and config `x_m`, Δ_r(m) = prove_s(x_m, r) − prove_s(base, r). The same pairing gives Δbytes and Δverify.
- **Fit per rep:** ordinary least squares Δ_r(m) = g0_r + f_row,r · R(m) over m ∈ {1, 2, 4}. Report g0 and f_row as `[median over r, min, max]`, and the pooled OLS over all (m, r) with standard errors.
- **Resolution:** g0 is "resolved" iff all per-rep g0_r have the same sign and the median |g0| > max−min of base `prove_s` over its reps. The same rule holds for f_row with its slope. If unresolved at n = 3, run 2 more reps (n = 5). If still unresolved, report `g0 < <spread> s (unresolved)`, and EX-7 uses the spread as g0's high value.
- **f_open,row** (the lower bound of f) = the same fit on Σ op-times of lines whose `stack` field is `kvX`. **f_row** (the upper bound) = the total fit, which also contains the masked tiles' attention work.
- **e_commit,row** = OLS slope of `setup-m*` `prove_s` against R(m). **e_inbatch,stack** = median_r(prove_s(ghost, r) − prove_s(base, r)) − g0, at the export's rows `R_export` (printed by plancheck).
- **κ** (§6.9) from the base rows' op-times: per rep, then `[median, min, max]`. Validity: κ computed separately over the base's commit lines of different `n` must agree within 2×, otherwise `kappa: invalid` and EX-7 uses M2 only.
- **Bytes:** bytes_stack0 and bytes_row = the same OLS on Δbytes. Compare with `codes.proof_bytes(code, R, cards)` (`plan/codes.py:116-125`) for kvX's code (n, t from plancheck): **H3** ratio measured / formula, per layout.
- **H1 (g ∝ L + T, cost-per-commitment §5's refutation test):** ρ = g0(weights) / g0(second) against ρ_pred = (L_w + T) / (L_s + T). With L_s = 57,344 by reading (RK-6 test 0 decides) that is 249,856 / 61,440 = 4.07. **Pass iff ρ ∈ [ρ_pred / 2, 2 ρ_pred].** If it fails, "g ∝ row length" is refuted (cost-per-commitment §5): stop and report before EX-7.
- **FT-0 on this setup** (`6-flat-tax.md` FT-0): naive re-proving `plain-t` for t = 1 … 8, n = 3, same build:
  - OLS `prove_s = α + β t` (and the residual of a `+ γ t²` term, reported);
  - **(a)** passes iff the 95% CI of β (t-distribution, df = 22) excludes 0;
  - **(b)** variable fraction = (α + 8β − α) / (α + 8β) at t = 8, reported.

**(c) Commands** (proving host; one layout per fresh OUT, so each has its own provider, model keys and ledgers; RK-9 budgets are checked first).
```sh
for L in second weights; do
  export SPIKE_KV_RUNNING=$L
  ENV "python3 spike/ledger.py budget --tails <RK-9 toy tails> --t-max <RK-9 t_max> --turns 2" | tee ex6-$L-budget.txt
  ENV "python3 spike/ex_cost.py prepare out/ex6-$L $L" 2>&1 | tee ex6-$L-prepare.log
  ENV "python3 spike/ex_cost.py run out/ex6-$L --reps 3" 2>&1 | tee ex6-$L-run.log
  ENV "python3 spike/ex_cost.py setup out/ex6-$L --reps 3" 2>&1 | tee ex6-$L-setup.log
  ENV "python3 spike/ex_cost.py fit out/ex6-$L" | tee ex6-$L-fit.txt
done
ENV "python3 spike/ex_cost.py ft0 out/ex6-ft0 --turns 8 --reps 3" 2>&1 | tee ex6-ft0.log
ENV "python3 spike/ex_cost.py fit out/ex6-ft0" | tee ex6-ft0-fit.txt
ENV "python3 spike/ex_cost.py collect out/ex6-second out/ex6-weights out/ex6-ft0 > measured.json"
for L in second weights ft0; do ENV "python3 spike/keys_audit.py out/ex6-$L"; grep -c -- '--test-keys' out/ex6-$L/commands.log; done
```
- Before the campaign, the agent posts to the lead that the host must be quiet for about 5 h, and starts only on the lead's go. Other agents' provers then wait on the lock, but their builds could still run; rule V catches them.
- Expected outputs: every non-void row has `verify: YES`, and per config and layout there are ≥ 3 non-void rows. `fit` prints, per layout, g0, f_row, f_open,row, e_commit,row, e_inbatch,stack, bytes_stack0, bytes_row, verify_stack_s and κ, each with `[median, min, max]` and `resolved`, plus H1, H3 and FT-0 (a)/(b). `measured.json` matches §6.8.
- **Negative controls:**
  1. One `x2` row re-run with X_2's map line pointing to a scratch key → the batch fails with `these are not the committed rows` (`cpu/commit.cpp`, the `open` instruction, RK-7 test 1's message). This shows that the extra stack is really opened under its own key.
  2. `fit` run on a copy of `ex-cost.jsonl` in which the `x4` rows are relabelled `x1` → the fit's residual for m = 4 jumps (report it). This shows that the fit is sensitive to R.
  3. Rule V triggered once on purpose (as EX-5 test 5) and the row re-run.

**(d) Evidence** `docs/spike/evidence/EX-6/`:
- `provenance.txt` (per OUT);
- `ex-cost-second.jsonl`, `ex-cost-weights.jsonl`, `ex-cost-ft0.jsonl`;
- `op-times/` (all TSVs, gzipped);
- `ex6-*-prepare.log`, `ex6-*-run.log`, `ex6-*-setup.log`, `ex6-*-budget.txt`;
- `fit-second.txt`, `fit-weights.txt`, `fit-ft0.txt`;
- `measured.json` with `measured.json.sha256`;
- `hypotheses.txt` (H1, H3, FT-0 with their numbers and pass/fail);
- `negative.txt`, `keys-audit.txt`;
- `void-rows.txt` (every void row and why).

Every table is labelled **measured, toy, CPU, real keys, n = <n>, median (min–max)**, with the commit, host and load.

**(e)** Depends on EX-5, RK-6 test 0 and RK-9.
- Unknowns: U-9 (stability); U-10 (R1 at each layout: plancheck); U-11 (t of kv opens at `"second"` on the toy: plancheck).
- Stop and report if:
  - H1 fails;
  - κ is invalid at both layouts (then only M2 remains: report before EX-7);
  - more than 25% of rows are void;
  - any verify says NO;
  - the ledger budget would be exceeded.
- Effort: 1 day of agent time; about 5–6 h of quiet host. Each toy batch is about 160–200 s under test keys (cost-per-commitment §5), so per layout 3 reps × 5 configs ≈ 50 min plus setups and prepare, and FT-0 is 24 plain runs of growing length, ≈ 2–2.5 h.

---

### EX-7 Projection, go/no-go and the row-length decision

**(a) Current behavior.**
- `project.py` projects Maverick only, from published rates (`:29-33`), with **assumed** KV constants `kv_levels` (`:75-94`). It has no input for measured g, f or e, and no small-model shape.
- The lead's g sweep (g alone changed, the rest central) was done outside the repo. The spec author reproduced it with `project.py`'s own functions (see §2).

**(b) Required change.** New file `wt-CM/costmodel/ex_project.py` on branch `ex/projection`. It imports `model.py` and `project.py` (no copy of their code) and changes neither. CLI:
```
python3 ex_project.py --measured data/ex/measured.json --shapes data/ex/shapes.json [--g-sweep] [--zero-kv]
```
It works as follows.
1. For each shape ∈ {small, maverick} and each layout length L ∈ {2^23, 2^28}, plus `L_w(shape)` = `codes.sized(weight_entries, 0, 2**28)["weight_running"]` if the shape has at most `codes.ROWS · 2^28 / 2` entries (`functions/ints/small.py:352-353`; printed with its source) and that value differs from 2^28:
   - compute the production code (n, t) with the planner (§6.9), importing `plan.codes` and `plan.equation` from `~/zk-inference/flashprove-v2-upstream`;
   - print `L, T, n, t` per row.
2. The toy layout that measures each production length is `"second"` for 2^23 and `"weights"` for 2^28 and for L_w (RK lead Q2).
3. Transfer g, f_row, e_commit,row and e_inbatch,row per §6.9, giving H100-s with low, central and high brackets. M1 uses κ's median. Low and high combine the brackets of r_Q, κ's min–max and the measured min–max. M2 is cost-per-commitment's range scaled by r_g,low.
4. Units: `Units(F=0, a, b, e, f, g, h=2e)` with a and b per shape (§6.9). Then:
   - the merged, batched headline `tax_m` for scenarios A, B and C (`project.py:97-101`);
   - the ablations `tax_nomerge` and, at Maverick only (published rates), `tax_alone`;
   - per-turn proving cost at turns 1, 10, 50 and 100 for the three regimes;
   - per-turn proof bytes beyond FP2: pop(t) · `codes.proof_bytes(code, R(t), cards)` + ties;
   - per-turn verifier time: pop(t) · v (v from `verify_stack_s`, scaled by t·log2 n / (t_toy·log2 n_toy), cost-per-commitment §1c).
5. **The go/no-go table:** for shape = small, scenario A, each L: tax_m with M1 central, M1 low–high, and M2 low–high. Then the verdict line (step 6).
6. **Verdict rule** (applies the owner's decision; D-EX-3 may change the treatment of the bracket):
   - `NO-GO` if every L has M1-central tax_m > 2.00 (M2-central if κ is invalid). EX stops, and the lead takes the table to the owner before any FT dispatch.
   - Otherwise `GO`. If the chosen L's high bracket exceeds 2.00, it is `GO, FLAGGED`, and the lead reports it to the owner (lead default; see D-EX-3).
7. `--g-sweep` (positive control): Maverick, scenario A, fastest, `kv_levels` central except g ∈ {0.01, 0.13, 0.3, 0.63} → prints `1.20 1.39 1.67 2.20` (these values were reproduced by the spec author). `--zero-kv` (control): e = f = g = h = 0 → `tax_m = 1.0000` exactly for every shape and scenario, by `attn_telescope` (README).
8. Writes `out/ex/projection.{md,json}`. The header carries the labels and assumptions A-T and A-S, the sha256 of `measured.json` and `shapes.json`, and the wt-CM commit.

- **The row-length decision record** `docs/spike/evidence/EX-7/row-length-decision.txt`, written by the **lead** (not the agent), in this exact form:
  ```
  decision: kv_running = second | weights   (production row length 2^23 | 2^28 | L_w = <value>)
  decided by: lead, <date>
  inputs: measured.json sha256 <…>; projection.json sha256 <…>; shapes.json sha256 <…>
  table: per L — g (M1 c/l/h, M2 l/h) H100-s; f, e per token; bytes per turn at t = 100; verify per turn; tax_m small A (c/l/h); tax_m Maverick A (c/l/h)
  criteria, in order: (1) tax_m, small, A, M1 central; (2) its high bracket ≤ 2.00; (3) proof bytes per turn; (4) verifier per turn against CC's budget (≤ 2× one FlashProve 2 request check)
  reason: <one paragraph>
  verdict: GO | GO, FLAGGED | NO-GO
  ```
  The agent prepares the table rows. The lead writes the decision and the reason.

**(c) Tests.**
- `python3 tests/test_model.py` passes (unchanged model).
- `--g-sweep` prints exactly `1.20 1.39 1.67 2.20`.
- `--zero-kv` prints `1.0000` everywhere.
- **Negative control:** `shapes.json` with `small.source = "UNSET"` → `shape small has no source; see D-EX-2`, exit 2.
- **Negative control:** `measured.json` whose sha256 differs from EX-6's `measured.json.sha256` → refused: `measured.json is not EX-6's`, exit 2.
- The full run then produces `projection.md`, whose go/no-go table has one row per L for the small shape and for Maverick.

**(d) Evidence:**
- `wt-CM/costmodel/out/ex/projection.{md,json}`;
- `docs/spike/evidence/EX-7/`: `provenance.txt`, `projection.md` and `projection.json` (copies), `controls.txt` (g-sweep, zero-kv, both refusals), `inputs.txt` (sha256 of the inputs; the planner's n, t, L per row), and `row-length-decision.txt` (the lead's).

**(e)** Depends on EX-6 and D-EX-2.
- Unknowns: U-12 (which P-items the planner price covers; §6.9 brackets it); U-13 (A-T and A-S, checkable only in BI-5).
- Stop and report if:
  - a control fails;
  - the planner cannot compute (n, t) for a production layout;
  - the verdict is NO-GO: report to the lead at once, with the table, and **no** FT work starts.
- Effort: 1 day, no proving.

---

### EX-8 Closing and audit

**(a)/(b)** The agent writes `docs/spike/evidence/EX-8/scope.txt`, restating §2's claims and non-claims against the evidence of EX-1 … EX-7, with the final commit's file:line for each mechanism. It also writes `rows.txt`, which maps NONREGRESSION rows 8 and 9 (guards) and 15 and 17 (touched) to the EX evidence and to the residual gaps (row 17: OI-1).

**(c) Test** (an independent auditor, not the agent that did EX-1 … EX-7):
- re-run `ex_cost.py fit` from the raw `ex-cost-*.jsonl` and check that the output is identical;
- re-run `ex_project.py` from `measured.json` and `shapes.json` and check that the output is identical;
- check every void row's reason;
- check `grep -c -- --test-keys out/*/commands.log` (all 0) and `keys_audit.py` on `out/ex2`, `out/ex4`, `out/ex6-*`;
- check that no file in `wt-CM` or `wt-project` holds a host name, user or address (`grep -rn` for the names in `MACHINES.local.md`, run locally, never written down).

**Negative control:** the auditor alters one `prove_s` in a copy and sees the re-fit differ.

The auditor marks row 8 **verified for EX's measurements** or not, and row 9 **verified for EX's projection** (conditions stated, ablations present) or not.

**(d) Evidence** `docs/spike/evidence/EX-8/`: `scope.txt`, `rows.txt`, `audit.txt`.

**(e)** Depends on EX-1 … EX-7. Effort: 0.5 day.

---

## 8. Evidence index

All under `~/zk-inference/fp2-spike/docs/spike/evidence/` on branch `ex/extendable`, plus EX-7's copy in `wt-CM/costmodel/out/ex/` on `ex/projection`. Every directory has `provenance.txt` (§6.1).

| Dir | Files | Shows |
|---|---|---|
| EX-1 | `regression.txt`, `record-b2.json`, `plan-two-sessions.txt`, `checked-negatives.txt`, `rope-per-slot.txt`, `diff.txt` | B4 re-implemented on the RK/EQ base; single-session programs unchanged; R3 holds per slot |
| EX-2 | `ex2.log`, `ex2-foreign.log`, `batch-b1.json`, `batch-b2.json`, `ledger-check.txt`, `ledger-report.txt`, `keys-audit.txt`, `scans.txt`, `link-scan.txt`, `foreign-head.txt`, `verify-cost.txt`, `r3-per-slot.txt`, `inbox-listing.txt`, `times.jsonl`, `commands.log` | 2-session batches prove under real keys; both clients accept; a foreign read is rejected; what links across batches |
| EX-3 | `regression.txt`, `segments-plan.txt`, `merge-plan.txt`, `client-plan.txt`, `diff.txt` | B5 re-implemented; one tree per segment stack; the client plans its own merge program |
| EX-4 | `ex4.log`, `ex4-tamper.log`, `merge.json`, `merge-program-header.txt`, `turn3-reads.txt`, `ledger-report.txt`, `keys-audit.txt`, `per-step.txt`, `times.jsonl`, `commands.log` | a 2-way merge proves and is accepted; turn 3 reads it; four bad merges and reads are rejected |
| EX-5 | `op-times-check.txt`, `hooks-plancheck.txt`, `unread.txt`, `harness-smoke.txt`, `void-control.txt`, `diff.txt` | the instruments change no verdict; the extra stack is opened and unread |
| EX-6 | `ex-cost-*.jsonl`, `op-times/`, `fit-*.txt`, `measured.json` (+ sha256), `hypotheses.txt`, `negative.txt`, `void-rows.txt`, `keys-audit.txt`, logs | g0, f, e, bytes and verify per stack at both layouts (n ≥ 3); H1, H3; FT-0 (a)/(b) |
| EX-7 | `projection.md`, `projection.json`, `controls.txt`, `inputs.txt`, `row-length-decision.txt` | projected tax at the small model and at Maverick; GO / NO-GO; the lead's row-length decision |
| EX-8 | `scope.txt`, `rows.txt`, `audit.txt` | the auditor's verdict on rows 8 and 9 |

---

## 9. Out of scope, and EX choices that bear on later work

| Out of scope | Owner | EX choice that bears on it |
|---|---|---|
| Measured tax, flat per-turn cost, long sessions | FT-4, FT-5 | EX's harness (`ex_cost.py`, op-times, rule V) is reusable for FT-4. FT-0 has a first result on the toy setup. |
| Merge policy | FT-7 | EX uses Bentley–Saxe carries only behind `SPIKE_MERGE`; h is not measured beyond EX-4's n = 1 step times. |
| Bit-equality of batched and merged turns | EQ (EQ-7 for merged) | EX-3 keeps B5's one-entry-per-segment record; EQ-7's single-entry form needs revising (OI-4). |
| Tamper suite for batches and merges | AP | EX-2 and EX-4 fix the client's NO strings so that AP can test them. |
| GPU | BI | EX-7's transfer assumption A-T is checkable only in BI-5. The GPU prover has no session key slot yet (RK-11). |

## 10. Open issues

- **OI-1 (row 17, owner round 2): cross-batch linkability in shared batches.**
  - To verify a shared batch, a client must hold the head (root, sample, answers) of every stack the batch opens. The batch statement absorbs each stack's ID, `H(index)` and `H(names)` before any challenge (`statement_of`, `cpu/commit.cpp` at `5adf39da`, the function after `tie`), and the openings are checked against the root.
  - So a stack read in two batches shows the same root and tie in both, whatever its name. Every co-batched client can then tell that the same (unknown) session took part in both batches.
  - FlashProve 2 reveals request lengths, and which requests of **one** batch are turns of one chat (`spec/ENDS.md:154`). It has no persistent per-session object across batches, so it has no answer here.
  - The owner's round-2 rule ("commitment names must not let anyone link a session across batches") is met for names only if names change per batch, and roots would still link. EX-2 test 5 measures this. The options are D-EX-1.
- **OI-2 (trust in foreign heads).** B4's client took the other sessions' heads from the provider unchecked (`multi.py:308-356`, docstring: "the other sessions' stacks it takes from the provider"). EX-1 makes the client verify every foreign tie, because an unchecked head's answers are not bound to its root. That costs client time per co-batched stack, measured in EX-2 test 8. It is part of the verification tax.
- **OI-3 (B4 vs R3).** B4's `at_zero` (row 0 is position 0 only at offset 0) contradicts R3. EX-1 adopts R3 for every slot (§7 EX-1 (b)).
- **OI-4 (EQ-7's merged-entry form).** `3-exact-equality.md:532` makes a merged stack one past entry with the spans summed. B5 found that this is not row-aligned with the sources' commitments (`B5-status.md:14`). EX-3 keeps one entry per segment. EQ-7's text needs that change. Flagged for the lead; EX does not edit EQ's file.
- **OI-5 (planner price coverage).** `codes.time`, `dropping_time` and `woven_time` (`plan/codes.py:127-150`) price commits and folded rows. Items P5 (testing F at t + 4 points) and P6 (recomputing t columns) have no planner price that the spec author found. §6.9 therefore brackets g's count ratio rather than pricing each item. Resolve by `grep -n "codes.time\|woven_time\|dropping_time\|FOLD_PRICE" plan/*.py` and a per-item table in EX-7's `inputs.txt`.
- **OI-6 (CC IDs).** `2-clean-client.md` has no sub-milestone IDs. EX-2 and EX-4 name "CC-client", which the lead binds at dispatch.
- **OI-7 (`B4`/`B5` worktrees).** The `fp2-B4` working tree holds `fca54650`'s functions files as uncommitted changes against its HEAD `d66ff341`, an artifact of the shared-metadata incident (`B4-status.md:52-59`). The port reads `fca54650` and `d66ff341` from `fp2-spike`'s object store, never the trees.

### All UNKNOWNs in this file, and how each is resolved

| # | Unknown | Resolved by |
|---|---|---|
| U-0 | `EX_BASE` (the commit with RK-10, CC-client and EQ-3) | the lead, at dispatch |
| U-1 | The planner accepts per-(card, slot) hidden tiles and gates together with EQ's ranges | EX-1 test 2 |
| U-2 | The toy's slots per card is 2 | EX-1 test 2 (the program header's slots) |
| U-3 | `kv_programs(plan, name)` gives a past stack's tie program, byte-identical to its exporting batch's | EX-2 test 1 (the clients' foreign-tie checks) |
| U-4 | The Rust verifier takes several exports and gated past stacks in one program | EX-2 test 1 |
| U-5 | A filler request in a lower slot is neutral | EX-2 test 6 |
| U-6 | `plan.merge` plans under RK-6's `kv_settings` | EX-3 test 3 |
| U-7 | The CPU prover proves a program with three kv folds and empty model folds | EX-4 test 1 |
| U-8 | The planner keeps a stack whose only terms are gated to 0 | EX-5 test 2 |
| U-9 | Per-op time stability (≤ 5% spread) | EX-6 |
| U-10 | R1 (rows of one turn stack) at each layout | EX-5/EX-6 plancheck |
| U-11 | t of kv opens at `"second"` on the toy; the toy's `second_running` (57,344 by reading) | RK-6 test 0 and test 2; EX-6 plancheck |
| U-12 | Which P-items the planner prices | OI-5 grep; EX-7 `inputs.txt` |
| U-13 | Transfer assumptions A-T (CPU:H100 ratio) and A-S (small-model a, b) | BI-5 only; EX-7 states them |
| U-14 | The small real model's shape | D-EX-2 (BI-4) |

## 11. Done when

EX-1 … EX-7 each have their evidence directory complete as listed in §8, with every expected output and every negative control matching, on commits of `ex/extendable` (and `ex/projection` for EX-7). The lead has written `row-length-decision.txt`. EX-7's verdict is `GO` or `GO, FLAGGED`, or else `NO-GO` has been taken to the owner, which ends EX with the stop. In EX-8 the independent auditor has marked row 8 verified for EX's measurements and row 9 verified for EX's projection. Reporting "not done" or "unknown" for any item is acceptable; an unchecked claim is not.

## 12. Decisions still open

For the owner (each new: FlashProve 2's own answer was checked first):
- **D-EX-1: cross-batch linkability (OI-1).** FlashProve 2 shows lengths, and chat membership within one batch (`spec/ENDS.md:154`). It has nothing persistent across batches, so it has no answer here. Options:
  - **(A) Accept and declare.** Co-batched clients can tell that the same unknown session took part in two batches; Λ (row 17) grows by exactly that. Costs nothing.
  - **(B) Re-randomize every read stack per batch** by an upstream link: a new copy key gives a new root (`plan/link.py:6-8`). This costs one copy setup and tie per read stack per turn, about e_commit per prefix row per turn (cumulative ~N²/2 · c · e). EX-7 can compute its tax as an extra ablation if asked.
  - **(C) Share batches only among turns that read no stack, or not at all.** Then F is not amortized: the "one session per batch" ablation, `tax_alone`, which EX-7 prints at Maverick.
  - **(D) Research:** per-session sub-statements, so that foreign heads are not needed.

  Lead default for EX: run EX-2 as built, record the linkage, and block FT-1 on this decision.
- **D-EX-2: which small model shape gates the go/no-go before BI-4 has chosen.** FlashProve 2's listed models (Maverick, Nemotron 3 Super; `guide/model.md:9-10`) do not fit one H100. Options:
  - **(A)** The lead fixes a provisional public shape now (a small model of a type FlashProve 2's ints function takes, or synthetic weights of a real shape, as PROJECT.md's fallback says), and EX-7 re-runs after BI-4;
  - **(B)** wait for BI-4 before EX-7;
  - **(C)** gate on Maverick only until BI-4. This is weaker: the small model is the harder case (§2).
- **D-EX-3: how the go/no-go treats the projection's uncertainty.** Options:
  - **(A)** central only (the rule's literal reading);
  - **(B)** stop if the high bracket exceeds 2×;
  - **(C)** central gates; a high bracket above 2× is "GO, FLAGGED" and goes to the owner (lead default in EX-7).

For the lead (technical, at dispatch): `EX_BASE` (U-0); the binding of CC-client (OI-6); a waiver of EQ-3 for EX-1 if EQ is late (§4); OI-4 with EQ's owner.

# gI1 incremental lane: where the all-clients verify time goes

Sources: `pod-pull-2026-12-19/s1/gI1/times.jsonl` (records `verify batch`, one per client per turn), `lanes/lane-incremental-clean.log`,
code `spike/multi.py batch_turn` / `client_programs` / `plan_batch`, `spike/session.py kv_programs` (fp2-gpu-batch-int, identical to the
staged tree of run 50523787693).

## What the timed section contains (multi.py batch_turn)

`start` → JSON checks → `client_programs` (the client's batch plan; **precomputed** in `prepare`, so a cache hit here, ~0 s; the real
planning, 70–86 s per client per batch, is recorded separately as `plan side clientN run bN` and is outside the timed section) →
`started` → own tie verify → loop over every OTHER session's `export` and `past` stacks: `s1.kv_programs(plan, stack)` then
`s1.verifier(tie program, tie)` → `foreign_s = now − started` → `client.check` (index seal, one-time proofs, batch proof with all heads).

`kv_programs` is a no-op for the k exports (plan_batch already made their tie programs), but for each **past** stack of another session
it plans the tie program on the spot: `common.write_part`, `master.write`, and two `python -m plan.link` subprocesses. The plan folder is
per batch (`programs/b<t>`), so the same foreign stacks are re-planned and their ties re-verified every turn.

## Numbers (per client; `foreign_ties` field = own tie + foreign ties incl. kv_programs; rest = batch check + JSON checks)

| t | others (3t) | foreign past stacks 3(t−1) | foreign window, s (c1..c4) | rest, s (sum of 4) | all-clients total, s |
|---|---|---|---|---|---|
| 1 | 3 | 0 | 0.1, 0.3, 0.2, 0.1 | 1.8 | 2.5 |
| 2 | 6 | 3 | 3.4, 3.4, 3.2, 3.3 | 1.0 | 14.3 |
| 3 | 9 | 6 | 6.9, 6.5, 6.5, 9.4 | 1.2 | 30.5 |
| 4 | 12 | 9 | 9.6, 9.5, 10.2, 16.0 | 1.1 | 46.3 |

Per foreign past stack: (window − 0.2) / 3(t−1) = 1.00–1.12 s at load ≤ 40; 1.5–1.8 s for client4 at t3/t4 (host load 43 → 130,
other lanes running; the clients run one after another, so the late ones get the busy host).

## Split at t = 4 (46.3 s all clients)

- **Batch proof itself (client.check incl. index seal and one-time proofs) + pre-checks: ~1.1 s** (0.2–0.3 s per client, flat in t;
  includes the turn-1 0.5 s first-call warmups).
- **Tie verification proper (own + 12 foreign): ≤ ~3 s.** Bound from t = 1, where 4 tie verifications cost 0.1–0.3 s per client
  (≤ 0.08 s each); 13 × 4 × 0.06 ≈ 3 s. Not measured separately on the pod (the per-call times aren't logged and the gI1 inboxes were
  pulled without ties), so this is an upper estimate.
- **Client planning inside the timed section (kv_programs for the 9 foreign past stacks per client, 36 in all): ~42 s.**
  That is ~90 % of the total and all of the growth: 3(t−1) × ~1.05 s per client, i.e. 4 · 3(t−1) · 1.05 ≈ 12.6 (t−1) s all clients,
  matching 14.3 → 30.5 → 46.3 (+16, +16 with load inflation).

So "foreign ties" as a category is ~45 of 46 s, but within it the verifier is small; the cost is re-planning each foreign past stack's
tie program (two Python interpreter starts for `plan.link` per stack) every turn.

## Caveats

- Load rose from 18 to 130 during t3/t4 (other lanes); per-stack cost at quiet load is ~1.05 s.
- The tie-verify bound comes from turn 1, not a direct timer; adding `kv_s` and `tie_s` fields to the `verify batch` record
  (around the two calls in the loop) would make the split exact on the next run.
- The client's batch plan (70–86 s per batch) is real client work but outside this timer.

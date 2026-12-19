# Shared batches: attention work vs k × history (MODEL, from planned programs, no proving)

**Command:** on the x86 proving host, in a git archive of df6531f5 (plus `spike/ex/fairness.py` from 0170adb4, and its `x.get("n", 0)` fix in this commit):
- `python3 spike/ex/fairness.py plan out/fair 4 8 3` plans 32 batch records: k = 1..4 sessions, each at turn t = 1..8 with t − 1 past stacks of 2 spans.
- `python3 spike/ex/fairness.py table out/fair 4 8` builds the table → `table.txt`.

**Toy:** 2 cards × 2 slots, 64 positions a slot, c = 60 text tokens a turn.

**Labels:** MODEL (program sizes). These are not times.

**Audit:** every plan prints `AUDIT FAILS ... the tails aren't random`. This is the audit-only trailing-"2" bug (`docs/spike/requests/audit-trailing-2.md`): session 0's turn-1 stack is `kv851008682282`, which ends in "2". The bug doesn't change the planned programs.

## How to read it

- **Baseline ("own").** All 4 request slots run whatever k is. A slot that read only its own session's history would therefore have the tile axis of the k = 1 program at the same t. Overhead = work(k, t) / work(1, t).
- **Measured.**
  - **tiles/slot** = 3 + 4 · k(t − 1). Every slot's attention covers the past tiles of all k sessions; the gate and hidden keys make the other sessions' tiles contribute nothing, but they are still computed.
  - **attend elems** = elements of the buffers the `ints_attend` calls read or write: 4.62 M + 2.54 M per past stack in the batch, exactly linear in k(t − 1).
  - **all elems** = every buffer of the batch program.

## Results (toy)

1. **Attention.** Overhead over own history grows toward k as t grows: 1.79× (k = 2), 2.59× (k = 3), 3.38× (k = 4) at t = 8. The per-batch attention work is quadratic in the batch: (slots) × (sum of all sessions' history).
2. **Whole program.** Attention is 0.7–8 % of all elements on the toy, so the whole batch grows only 1.0–1.31×. Per session, one shared batch of k costs 0.25–0.54 of k separate one-session batches: amortizing the fixed cost dominates at toy scale.
3. **Prediction for the H100 run.** At a real model with long histories, attention's share of a turn grows, with history × positions × layers × heads against the MLP's positions × width². The term to watch is this one:

   shared-batch attention = slots × Σ_sessions history, against own-history attention = Σ_slots own history.

   With F full batches of S slots, each session at history h, the extra attention is about (S − 1) × S × h per batch.
   - If attention stays a small fraction of the turn, shared batches win, as on the toy.
   - If it doesn't, the batched H100 series will show a per-turn cost growing with S × h. That would be our cost, not FlashProve 2's.
4. **Mitigation (design, not built).** Give each slot only its own session's past tiles. The tile axis would then become per slot, and the planner's tile axis is shared by all slots today (`functions/ints/rules.py` `batch_axes`), so this is a planner change.

# Milestone 2: Flat Tax (FT)

**Status:** outline, to be refined with the owner before dispatch. **Starts after:** Honest Toy (HT-11).

## Goal

Show, on the toy, the scaling claim:
- incremental per-turn cost stays flat as turns grow;
- incremental cumulative cost approaches post-hoc single-shot (a small tax);
- naive re-proving grows.

All three regimes are measured fairly.

## Why

This is the "is it worth it" question at toy scale, and it calibrates the cost model so the full-size projection rests on measured constants. It guards NONREGRESSION rows 8, 9, 10 and 17.

## Sub-milestones (draft)

- **FT-1 Cross-session batching:** k ≥ 2 sessions in one batch, each client verifying only its slot. Reading another session's commitment is rejected. Document exactly what crosses sessions.
- **FT-2 Merging:** k-way merge proofs (Bentley–Saxe). Honest merges are accepted; a changed row or swapped order is rejected. Reads over merged commitments are bit-equal.
- **FT-3 Single commit per turn:** fold the witness pass into the proving call, or report its cost separately and honestly.
- **FT-4 Measurement harness:** the three regimes with identical end-to-end accounting, the timing protocol, n ≥ 3, and provenance in every row.
- **FT-5 Long sessions:** 8 or more turns at two turn lengths. Per-turn and cumulative curves for the three regimes, and the tax curve.
- **FT-6 Cost-model refit:** measured constants replace the assumed ones, with prediction error on held-out turns.
- **FT-7 Merge policy:** decide when to merge, from the measured per-commitment cost against the re-commit cost.
- **FT-8 Audit:** rows 8, 9, 10 and 17 verified.

## Open questions to refine together

- **Toy fixed cost:** the toy's fixed cost (about 160 s per proof) dominates. What toy size, or how many sessions per batch, makes the trend visible?
- **Tax criterion:** what tax counts as success at toy scale, given fixed costs?

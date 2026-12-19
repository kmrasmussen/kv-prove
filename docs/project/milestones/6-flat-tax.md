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

## Hard gate: the setup must scale (added 2026-12-19 after the owner spotted it)

At the stock toy size, FlashProve 2's cost is dominated by a fixed ~160 s per proof and by fixed padded slots (4 × 64 positions), so re-proving more history costs almost nothing extra. Measured: naive re-proving took 166 s at turn 1 and 197 s at turn 2. In such a setup the three regimes look alike, and no asymptotic claim can be tested.

**FT-0, scaling sanity (precondition for every measurement in FT):** choose the configuration (turn length, context length, slot sizes and count, model shape, or the small real model on the H100) so that, measured under the timing protocol:
- **(a)** naive re-proving's per-turn proving time grows with the turn number, with a fitted slope clearly above noise over at least 8 turns;
- **(b)** the variable (token-dependent) part of a proof is a stated, non-trivial fraction of the total, reported.

If (a) or (b) fails, the setup is wrong. Change it before measuring any tax, and never report a tax from a setup that fails FT-0.

**Expected shapes, to check against:**
- **per turn:** naive re-proving grows linearly in t; incremental is roughly flat (trace) plus a small linear attention term;
- **cumulative:** naive re-proving grows about quadratically; incremental grows linearly and tracks post-hoc single-shot.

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

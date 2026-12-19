# Milestone: Exact Equality (EQ)

**Status:** spec being refined to full technical precision. Not dispatchable until the owner and the lead have reviewed this file.

- **Goal:** Per-layer bit-equality with naive re-proving for every turn of a session.
- **Claim this milestone earns:** Incremental computes exactly what naive re-proving computes.
- **Guards:** NONREGRESSION row 14.
- **Depends on:** none (can run in parallel).
- **Global rules:** `../RULES.md` applies.

## Sub-milestones

To be written at the required precision. Each sub-milestone has:
- current behavior with file:line references at a pinned commit;
- the required change per file and function, with data formats and interfaces;
- the exact test commands, expected outputs and negative controls;
- evidence paths;
- dependencies, unknowns, stop conditions and effort.

Material carried over from the earlier combined Honest Toy draft: see `0-honest-toy-SPLIT.md`.

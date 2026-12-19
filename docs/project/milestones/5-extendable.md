# Milestone: Extendable (EX)

**Status:** spec being refined to full technical precision. Not dispatchable until the owner and the lead have reviewed this file.

- **Goal:** Batch smoke test, merge smoke test and marginal-cost sanity check, all under real keys.
- **Claim this milestone earns:** This foundation supports Flat Tax.
- **Guards:** NONREGRESSION rows 8, 9.
- **Depends on:** Real Keys, Clean Client.
- **Global rules:** `../RULES.md` applies.

## Owner decisions (Q&A round 6, 2026-12-19)

- **Go/no-go:** if the cost check's projected tax (incremental cumulative / post-hoc single-shot, 100-turn session, small real model) is **above 2×**, stop and rethink the design with the owner before Flat Tax.
- **KV commitment row length:** both 2^23 and 2^28 are measured. The lead decides from the data and records the reason.

## Sub-milestones

To be written at the required precision. Each sub-milestone has:
- current behavior with file:line references at a pinned commit;
- the required change per file and function, with data formats and interfaces;
- the exact test commands, expected outputs and negative controls;
- evidence paths;
- dependencies, unknowns, stop conditions and effort.

Material carried over from the earlier combined Honest Toy draft: see `0-honest-toy-SPLIT.md`.

# Milestone: Attack-Proof (AP)

**Status:** spec being refined to full technical precision. Not dispatchable until the owner and the lead have reviewed this file.

- **Goal:** The full tamper suite through the clean client, every rejection non-trivial, plus the leak test.
- **Claim this milestone earns:** Forgeries fail and nothing leaks.
- **Guards:** NONREGRESSION rows 1, 2, 3.
- **Depends on:** Real Keys, Clean Client.
- **Global rules:** `../RULES.md` applies.

## Sub-milestones

To be written at the required precision. Each sub-milestone has:
- current behavior with file:line references at a pinned commit;
- the required change per file and function, with data formats and interfaces;
- the exact test commands, expected outputs and negative controls;
- evidence paths;
- dependencies, unknowns, stop conditions and effort.

Material carried over from the earlier combined Honest Toy draft: see `0-honest-toy-SPLIT.md`.

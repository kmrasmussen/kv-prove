# Milestone: Real Keys (RK)

**Status:** spec being refined to full technical precision. Not dispatchable until the owner and the lead have reviewed this file.

- **Goal:** Sessions run under real keys: per-session, per-generation keys and ledgers, opaque public names, several live sessions at once.
- **Claim this milestone earns:** FlashProve 2 can host per-turn commitments for real. This is the project's survival question.
- **Guards:** NONREGRESSION rows 4, 15, 17.
- **Depends on:** none.
- **Global rules:** `../RULES.md` applies.

## Design inputs that must be decided in this spec

- **KV commitment row length (decision needed).** Today every KV commitment uses the weights' row length, 2^28. That gives each commitment its own running fold of about 2·(2^28 + 2^20) elements, committed, folded and tested on every turn that opens it. The estimate is g ≈ 0.3 H100-s per opened commitment at Maverick shape (range 0.13–2), which alone pushes the projected tax to about 2.2× with merging and 8–9× without. A shorter KV row length, as FlashProve 2 already uses for the safeguard stack (2^23), would give g ≈ 0.004–0.02 H100-s, at the price of about 85 B per prefix token per turn of opened columns (estimate, not checked). See `../../design/cost-per-commitment.md`. The key and ledger design must support the chosen row length.

## Sub-milestones

To be written at the required precision. Each sub-milestone has:
- current behavior with file:line references at a pinned commit;
- the required change per file and function, with data formats and interfaces;
- the exact test commands, expected outputs and negative controls;
- evidence paths;
- dependencies, unknowns, stop conditions and effort.

Material carried over from the earlier combined Honest Toy draft: see `0-honest-toy-SPLIT.md`.

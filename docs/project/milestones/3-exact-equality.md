# Milestone: Exact Equality (EQ)

**Status:** spec being refined to full technical precision. Not dispatchable until the owner and the lead have reviewed this file.

- **Goal:** Per-layer bit-equality with naive re-proving for every turn of a session.
- **Claim this milestone earns:** Incremental computes exactly what naive re-proving computes.
- **Guards:** NONREGRESSION row 14.
- **Depends on:** none (can run in parallel).
- **Global rules:** `../RULES.md` applies.

## Owner decisions (Q&A round 4, 2026-12-19)

- **Equal means** bit-equal on **every per-layer tensor** at every position of the turn: q, k, v, attention outputs, residual streams, all norms (inner and outer), logits. Comparison is against naive re-proving on the joined conversation.
- **Edge cases, all required:** uneven turn lengths (not aligned to 32; 1–3-token turns; long turns); crossing FlashProve 2's 8K-position chunk boundaries; sessions of 10+ turns; turns that read merged KV commitments (once merging exists).
- **Test models:** the toy with random non-zero weights, the head included (the stock toy's zero head makes logits meaningless), on the CPU prover now; and the real small model on the H100 in Big Iron.
- **Safeguards must match the whole conversation** (lower priority). Working hypothesis, to verify by reading FlashProve 2's `spec/ENDS.md` (request end, question, patterns) before any design:
  - **probe and question bits:** computed by a question appended after the reply. In incremental proving the question attends over the full conversation through committed KV, so these should equal the joined result if the question is placed identically. The spike's observed safeguard-logit differences must be explained under this hypothesis.
  - **saturated:** an OR over positions, so the whole-conversation bit is the OR of the per-turn bits.
  - **patterns:** an automaton over the prompt. Its state must be carried across turns as session state.

## Sub-milestones

To be written at the required precision. Each sub-milestone has:
- current behavior with file:line references at a pinned commit;
- the required change per file and function, with data formats and interfaces;
- the exact test commands, expected outputs and negative controls;
- evidence paths;
- dependencies, unknowns, stop conditions and effort.

Material carried over from the earlier combined Honest Toy draft: see `0-honest-toy-SPLIT.md`.

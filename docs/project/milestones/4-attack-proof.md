# Milestone: Attack-Proof (AP)

**Status:** spec being refined to full technical precision. Not dispatchable until the owner and the lead have reviewed this file.

- **Goal:** The full tamper suite through the clean client, every rejection non-trivial, plus the leak test.
- **Claim this milestone earns:** Forgeries fail and nothing leaks.
- **Guards:** NONREGRESSION rows 1, 2, 3.
- **Depends on:** Real Keys, Clean Client.
- **Global rules:** `../RULES.md` applies.

## Owner decisions (Q&A round 6, 2026-12-19)

**Principle:** match FlashProve 2's guarantees exactly. Nothing beyond them; only what is new because proofs are incremental.

**Attacks.** FlashProve 2 proves each request on its own. Our turn proofs rely on a history carried by KV commitments from earlier proofs. The one new attack class is therefore **proving a turn against the wrong history**:
- **Forged history:** KV that doesn't match what earlier turns computed (flipped entries, a non-zero padding row, row 0 exported, the export rule removed or a wrong C_t).
- **Another session's history:** commitments from a different session, including relabelled commitments in a shared batch.
- **Truncated or reordered history:** a turn proved using only an earlier prefix of this session's commitments, or commitments out of order. The reply would be correct for a shorter or different conversation.

Everything else (cheating provider in general, curious or colluding clients, weight privacy) is FlashProve 2's guarantee. We inherit it and must not weaken it.

**Leak testing: the same layers as FlashProve 2** (its `guide/weight-hiding.md`):
1. **Proof:** zero knowledge in Lean. For us this is SI-4, the remaining assumption, stated or proved.
2. **Audit and scans:** FlashProve 2's audit of every value in a proof's bytes (masked or accounted for), extended to KV commitments and openings. Scans of runs for out-of-place values, plus our byte scan of every client-visible file for exported k,v values and mask evaluations, with a positive control.
3. **Blind test:** in FlashProve 2's style, can a classifier distinguish proofs from two sessions with different histories (and two different weight sets, as FlashProve 2 does)? Report AUC with confidence intervals; about 0.5 is the target.

## Sub-milestones

To be written at the required precision. Each sub-milestone has:
- current behavior with file:line references at a pinned commit;
- the required change per file and function, with data formats and interfaces;
- the exact test commands, expected outputs and negative controls;
- evidence paths;
- dependencies, unknowns, stop conditions and effort.

Material carried over from the earlier combined Honest Toy draft: see `0-honest-toy-SPLIT.md`.

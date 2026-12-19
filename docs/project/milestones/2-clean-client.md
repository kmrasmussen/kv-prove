# Milestone: Clean Client (CC)

**Status:** spec being refined to full technical precision. Not dispatchable until the owner and the lead have reviewed this file.

- **Goal:** A separate client that receives only public files and plans and checks its own programs and keys.
- **Claim this milestone earns:** Verification doesn't trust the provider.
- **Guards:** NONREGRESSION rows 3, 16.
- **Depends on:** Real Keys.
- **Global rules:** `../RULES.md` applies.

## Owner decisions (Q&A round 5, 2026-12-19)

- **Where it runs:** like FlashProve 2's client. Extend FlashProve 2's own Rust verifier (one CPU core; also buildable to WebAssembly). No new verifier.
- **Client state:** anything feasible that keeps verification cheap, as long as it stays realistic for consumer hardware. Report the storage it costs, per turn and cumulative. Default: digests plus whatever measurably lowers total verification time.
- **Trust root:** the same as FlashProve 2. Listed keys or kits, or keys the client makes and keeps itself (Lean's keep), extended to session turns.
- **Verification budget:** a turn's check costs at most about **2×** a single FlashProve 2 request check (0.3–0.9 s on one CPU core), measured on comparable sizes. Above that is a finding to report. Cumulative verification is reported as a verification tax against post-hoc single-shot and naive re-proving.

## Sub-milestones

To be written at the required precision. Each sub-milestone has:
- current behavior with file:line references at a pinned commit;
- the required change per file and function, with data formats and interfaces;
- the exact test commands, expected outputs and negative controls;
- evidence paths;
- dependencies, unknowns, stop conditions and effort.

Material carried over from the earlier combined Honest Toy draft: see `0-honest-toy-SPLIT.md`.

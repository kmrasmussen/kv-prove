# Global rules: the contract for every KV-Prove agent

*Written 2026-12-19, before further dispatch. Derived from the version-1 failures (`docs/project/NONREGRESSION.md`).*

**Rule:** a milestone is done only when every item below is met. "Met" means **evidence**: the exact command, its output, and the commit it ran on, checked by the auditor, not stated by the agent that did the work. Reporting "not done" or "unknown" is always acceptable; reporting an unchecked claim is not.

## Global rules (every agent, every milestone)

1. **Keys.** No run counts unless it uses real keys, i.e. no `--test-keys`. Toy security parameters are stated wherever a toy result is quoted.
2. **Client boundary.** Every client is a separate process or directory. It receives only public files: proofs, tie proofs, commitment descriptions, and public keys or programs that it generates or checks itself. It never reads the provider's plan directory, its witness or replay data, or clear KV.
3. **Timing protocol.**
   - Every proving run takes the shared lock: `flock /tmp/kvprove-prove.lock nice -n 10 …`, so nothing else proves at the same time.
   - Each configuration is run n ≥ 3 times; report the median and min–max.
   - Record the commit, host and load average in every result row.
   - **The same end-to-end accounting is used for all three regimes:** witness, setup, commit and tie, and proof all count.
4. **The three regimes, by name.** Post-hoc single-shot, naive re-proving and incremental are measured on the same build, the same machine and the same prompts. Every number is labelled **per turn** or **cumulative**, and **measured**, **model** or **projection**.
5. **Masks.** KV mask randomness comes from a per-session key or label that includes the session nonce, never from the weights' key alone.
6. **No clear KV.** A leak test scans every file the client receives for exported k,v values and mask evaluations. It must find none.
7. **Bit-equality means per-layer tensors** (attention outputs, residual streams, k,v) at every turn position, against naive re-proving on the joined prompt, for **every** turn. Logits alone don't count if the toy's head is zero.
8. **Position 0 is never exported.**

## Milestone specifications

The detailed, sub-milestone-level contracts live in one file per milestone:
- `milestones/1-real-keys.md` (RK-*), `2-clean-client.md` (CC-*), `3-exact-equality.md` (EQ-*), `4-attack-proof.md` (AP-*), `5-extendable.md` (EX-*)
- `milestones/6-flat-tax.md` (FT-*)
- `milestones/7-big-iron.md` (BI-*)
- `milestones/8-ship-it.md` (SI-*)

An agent is dispatched to exactly one sub-milestone ID. The global rules above apply to every one of them.

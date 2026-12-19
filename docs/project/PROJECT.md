# KV-Prove: project node

*The single description of the project, kept in the repository under `docs/project/`. The owner and the lead refine it together; every agent reads it first. Last update: 2026-12-19, 15:45.*

## What we are building

Zero-knowledge proofs for **multi-turn LLM agent sessions** that are produced **incrementally**. Each turn gets its own proof, which the client checks before the agent acts on a tool call. The turn proves only its new tokens, against KV cache committed by earlier turns, instead of re-proving the whole history.

We build on **FlashProve 2 (0.20.0)**, Anthropic's verifiable-inference system. Its release states that chat history is proved again at each turn, and that long agent sessions cost 160–190× vLLM serving time. That gap is what we close.

## How we judge it: three regimes

- **Post-hoc single-shot:** one proof of the whole session at the end. Cheapest in total, but nothing is proved before acting.
- **Naive re-proving:** every turn re-proves the full history (FlashProve 2 today). Per-turn cost grows with history.
- **Incremental (KV-Prove):** every turn proves only its new tokens.

**The claim we want to earn:** incremental's cumulative cost is close to post-hoc single-shot's (a small **tax**), and its per-turn cost stays flat while naive re-proving's grows. Every number says per turn or cumulative, and measured, model or projection.

## Milestones

The former "Honest Toy" is split into five milestones, each earning one claim:

1. **[Real Keys](milestones/1-real-keys.md) (RK-*):** per-turn commitments under real keys: per-session and per-generation keys, opaque names, several live sessions, and the KV row length decision. *FlashProve 2 can host them for real.*
2. **[Clean Client](milestones/2-clean-client.md) (CC-*):** a client that sees only public files and checks its own programs. *Verification doesn't trust the provider.*
3. **[Exact Equality](milestones/3-exact-equality.md) (EQ-*):** per-layer bit-equality with naive re-proving for every turn. *Incremental computes the same thing.*
4. **[Attack-Proof](milestones/4-attack-proof.md) (AP-*):** the full tamper suite through the clean client, plus the leak test. *Forgeries fail; nothing leaks.*
5. **[Extendable](milestones/5-extendable.md) (EX-*):** batch smoke test, merge smoke test and marginal-cost sanity check under real keys. *The foundation supports Flat Tax.*
6. **[Flat Tax](milestones/6-flat-tax.md) (FT-*):** batching and merging at toy scale; flat per-turn cost; the tax measured across the three regimes.
7. **[Big Iron](milestones/7-big-iron.md) (BI-*):** the same on the GPU prover; a fair real-size comparison.
8. **[Ship It](milestones/8-ship-it.md) (SI-*):** every non-regression row verified, the Lean done to the stated assumption, the write-up.

Each milestone file holds numbered sub-milestones written to full technical precision:
- file:line references at a pinned commit;
- the exact changes, data formats and interfaces;
- the exact test commands, expected outputs and negative controls;
- evidence paths, stop conditions and effort.

A milestone is not dispatchable until the owner and the lead have reviewed its file. Agents are dispatched to one sub-milestone ID. The global rules in [RULES.md](RULES.md) apply to all of them.

## What we have now

- **Settled and checked:**
  - the design (reviewed adversarially, revised);
  - **Lean:** a turn computed on cached KV equals the whole conversation, and a valid turn equals FlashProve 2's relation on the joined text (no gaps);
  - a cost model with Lean theorems about it, whose projected tax is about 1.2× (central, *projection*);
  - version-1 bugs reproduced as tests, and the public repo corrected (PRs #33 and #39, awaiting the owner).
- **Honest Toy, in progress:** three turns prove and verify, but only under test keys, which hide nothing.
  - The real-keys design was reviewed: build with changes.
  - The spike is now implementing real keys, real-key-safe tamper tests, the leak test and per-layer equality.
- **Measured so far (toy, test keys, n = 1):** incremental costs 3.45× post-hoc single-shot over 2 turns. That is expected without batching, because every turn pays a full fixed proof cost.
- **Also running:**
  - the GPU attention-kernel port (needed for Big Iron);
  - the Lean proof that committed KV equals the true KV;
  - an estimate of the per-commitment cost from FlashProve 2's source.
- **Paused:** batching and merging (code written, not run), the paper (draft PR #40), the blog (PR #41).

## Decisions

- **First public result (owner, re-aim 2026-12-19):**
  - real keys;
  - per-layer equality with naive re-proving;
  - wrong-history attacks rejected, with no clear KV in client-visible files (byte scan);
  - **H100 numbers for the three regimes with cross-session batching**, at a scale where costs grow.

  Directly after it, not before: FlashProve 2-style blind tests, the extension of its byte audit, safeguard equality, merging (EQ-7/EX-3/EX-4) and Lean SI-4. Nothing is cut; this is ordering.
- **Batching now (owner):** cross-session batching is central to a fair GPU comparison, because FlashProve 2's numbers come from full batches. It is built now, in parallel, aimed at the H100 run.

- **Zero-knowledge target:** FlashProve 2's fastest spec (owner: no hidden architecture). Its theorem hides the weights, but the shape and fitted settings (over 400,000 numbers) count as public. FlashProve 2 itself says: "So take fastest for public weights, or where such a fingerprint may show." The paper quotes this caveat verbatim.
- **Real scale:** one H100 with a small real model (owner, 2026-12-19). This needs FlashProve 2's pipeline to run below its supported 8-card size.
- **What makes it noteworthy:** a measured flat tax, plus a working secure prototype.
- **Objective function:** minimize GPU proving cost first, then verification time. Report both per turn and cumulative, in all three regimes. Besides the proving tax, we report a **verification tax**: incremental's cumulative verification time and bytes relative to post-hoc single-shot, with naive re-proving alongside. FlashProve 2 has optimized verification heavily, and we should at least keep that. Batching is used wherever it lowers cost.
- **Model for real scale:** the smallest real model FlashProve 2 supports that fits one H100, a small MoE model preferred, since MoE changes the per-token cost the KV costs are compared against. Fall back to synthetic weights of a real shape.
- **Lean stays on:** it proves the correctness chain (committed KV = true KV across a session, then the protocol enforcing the export and merge rules).
- **Process:** each milestone's spec is refined with the owner in Q&A rounds before dispatch.
- **Guarantees principle:** match FlashProve 2's guarantees exactly; add only what incremental proving makes new. The new attack class is proving a turn against the wrong history. Leak checks use FlashProve 2's three layers (Lean ZK, audit and scans, blind tests).
- **Parallelism:** Real Keys and Exact Equality run in parallel.

- FlashProve 2 is the base. No version without zero knowledge.
- Merging and batching are part of the design.
- The paper is parked until there are results.
- Nothing is claimed in public until its non-regression row is verified.

## Biggest open risks

1. Real keys: FlashProve 2's randomness ledger and per-turn commitments must fit together.
2. Whether the per-commitment cost is small enough for a flat tax.
3. The GPU attention kernel port.

## Links

- **Plan page:** https://claude.ai/artifact/88EgaygAcSx9sqAsLJQfRi
- **Contract:** `docs/project/RULES.md`
- **Agent rules:** `docs/project/CONTEXT-FOR-AGENTS.md`
- **Non-regression:** `docs/project/NONREGRESSION.md`
- **Design:** `docs/design/kv-layer-fp2.md`

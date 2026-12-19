# KV-Prove: the dream and the Monday target

*Written Saturday 19 December 2026, 16:45 CET. The owner has given the lead free rein. The owner's role is to provide H100 access on request (7 hours in total) and to check in.*

## The dream, as I understand it

An agent that acts in the world (runs code, sends mail, moves money) should not have to be trusted on its word. Before each action, the provider proves in zero knowledge that the reply that triggered it came from the committed model on the **whole conversation so far**, without revealing the weights.

FlashProve 2 makes such proofs practical for single requests. For conversations, though, it proves the history again at every turn. Its own release measures long agent sessions at 160–190× vLLM serving time.

**KV-Prove** proves each turn incrementally:
- the turn's new tokens are proved against the KV cache that earlier turns committed;
- the cumulative cost stays close to proving the whole session once afterwards (a small **tax** over post-hoc single-shot);
- per-turn cost stays flat, while naive re-proving grows with every turn.

The deliverable is a paper on GitHub that does not lie: real code, real measurements, honest proofs, and honest limits. Version 1 of the paper (on FlashProve 0.16) set out this vision. Its zero-knowledge layer turned out to be broken, and several of its claims were overstated. This is the salvage.

## The Monday target (ambitious; 22 December 2026)

**On GitHub (kmrasmussen/kv-prove):**

1. **A working incremental prover on FlashProve 2:**
   - per-turn KV commitments under **real keys**, each bound to its session;
   - an export rule over all rows;
   - prefix reads only through FlashProve 2's masked openings;
   - a separate client that checks its own request line;
   - **cross-session batching**.
   
   CPU (toy) and GPU (H100) paths, with GPU binaries built by CI from upstream plus our patches.
2. **Security evidence (toy, real keys):**
   - per-layer bit-equality with naive re-proving on every turn of uneven and long sessions;
   - every wrong-history attack rejected for a real reason (forged, another session's, truncated, out of order, export removed), plus byte flips;
   - no KV or mask in any client-visible file (byte scan with positive controls).
3. **H100 measurements:**
   - the three regimes (post-hoc single-shot, naive re-proving, incremental) on one H100, at a configuration where proving cost actually grows with tokens;
   - with batching, n ≥ 3, the same build;
   - per-turn and cumulative proving time;
   - the tax, and the verification tax.
4. **Lean, mechanized:**
   - incremental turn = full-prefix evaluation (done);
   - turn validity = FlashProve 2's relation on the joined text (done);
   - committed KV = true KV across a session (in progress).
   
   The one remaining cryptographic assumption is stated exactly, not hidden.
5. **The paper.** Version 1's text, which the owner wrote, revised so that every claim is true and every number comes from a log. Its structure, figures and argument are kept, and only what is false or unsupported is changed. Agent prose is kept to a minimum.
6. **An independent skeptical audit** of the non-regression checklist, with every row the paper relies on marked verified.

**Explicitly after Monday** (ordering, not cuts):
- FlashProve 2-style blind tests;
- the extension of FlashProve 2's byte audit;
- safeguard equality;
- merging of KV commitments;
- a real (non-synthetic) small model, if the scaled toy is all that fits;
- the Lean proof of the remaining assumption.

## Decisions I have taken (free rein)

- **Linkability under batching** is accepted and declared: other clients can tell that a conversation continues across batches, but not its content.
- **Go/no-go:** the central projected tax under 2× means go; a high end above 2× is flagged.
- **Gate model:** a provisional small shape until the H100 model is fixed.
- **Paper:** revise version 1 rather than write a new one.

## H100 plan (7 hours in total; I ping when needed)

| Session | When (estimate) | Hours | What |
|---|---|---|---|
| 1 | tonight, once CI is green and GPU session keys compile | about 1 | Bring-up. Kernel equality against the CPU (test keys), then a 2-turn real-key session, then both baselines on the scaled toy shape. All dumps are copied out and the pod is shut down. |
| 2 | Sunday | about 3–4 | The measurement: three regimes with batching, n ≥ 3, scaled toy; a small real model if it fits. |
| 3 | Monday morning | about 2 | Reruns for anything the audit or the first results flag. |

No builds on the pod, ever. Every session is a script prepared in advance.

## The next 4 hours (until about 20:45 CET)

In flight, with dated commitments on the plan page's Commitments tab:
- a 3-turn and then a 10-turn real-key session;
- per-layer equality on real-key turns;
- the wrong-history attack suite under real keys;
- the clean client;
- a toy configuration where naive re-proving visibly grows;
- batching under real keys;
- the CI GPU build going green, and GPU session keys compiling.

If those land, I ping for H100 session 1 tonight.

## Honesty safeguards

- Nothing is claimed without evidence (command, output, commit).
- An independent skeptical auditor reviews everything before it reaches the paper.
- Misses on the Commitments tab stay visible.

## The 4-hour verdict (owner, 2026-12-19)

A negative result is as valuable as a positive one: it saves days. At the check-in (about 20:45 CET) the lead gives a straight verdict, with evidence either way:
- **CONTINUE:** we still believe the contribution can be salvaged and shown honestly, so we continue to the Monday target, with more H100 hours from Sunday.
- **STOP:** something fundamental fails, and the evidence for that is written up so the owner can move on.

What would make it STOP:
- FlashProve 2 cannot host per-turn commitments under real keys;
- equality fails for reasons that aren't fixable bugs;
- a wrong-history attack is accepted with no fix in sight;
- measured or credibly projected per-commitment costs put the tax far above 2×, with no layout that helps.

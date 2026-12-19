# Proving each turn once: incremental zero-knowledge proofs for multi-turn LLM sessions on FlashProve 2

*Draft, not published. Sections marked **TODO** or **PROJECTION** are placeholders. The full paper is the primary write-up; this post will be derived from it.*

**Abstract.** FlashProve 2 lets a provider prove which committed model produced a reply, without revealing the weights. In a multi-turn session it proves the whole chat history again at every turn, which Anthropic's release puts at 160–190 times vLLM's serving time for long agent sessions on synthetic loads. We describe a construction that proves each turn's tokens once: every turn commits the keys and values (KV) of its own tokens, and later turns read them through committed-stack openings, never in the clear. Over N equal turns this cuts proved token-local work by a factor of (N+1)/2 and attention work by about N/3. A Lean proof against FlashProve 2's own `eval` shows that the incremental computation equals the full-history one. Security across turns rests on two stated assumptions that are not yet mechanized. A toy prototype on FlashProve 2's CPU route is in progress.

## 1. The problem: agents act before anyone checks

LLM agents act on their replies. A reply may call a tool that runs code, sends a message or moves money. A client that wants to know *which model* produced a reply has to check that before the action runs, so it needs a proof for each turn while the session is live. A proof of the whole transcript after the session ends comes too late.

FlashProve 2 proves single requests. A request in a session carries its whole history, so each turn proves that history again. The release post says so directly: "Real traffic costs more, since requests are padded and chat history is proved again at each turn. On synthetic loads, the fast variant took 6–16 times vLLM's serving time for chats and 160–190 times as long for long agent sessions" ([Progress on FlashProve](https://www.anthropic.com/research/progress-on-flashprove)). The repository says the same: "A chat's history is proved again with each reply, while vLLM keeps it" (`guide/performance.md:36`, FlashProve 0.20.0 at `c0b9013`).

Read those figures precisely. They are for the fast variant, on synthetic loads, against vLLM's serving time. The 163× measured figure (187× against counted serving time) comes from 133 made-up turns up to 123K, and it scales to about 190 against fresh vLLM draws. The same page also counts padding to length keys and prover starts (`guide/performance.md:36`). So history re-proving is a large part of the overhead, but not all of it.

## 2. The idea in one picture

A serving engine keeps the KV cache of earlier tokens and computes only the new ones. We give the proof side the same structure.

```
turn 1:  prove x1,y1 ───────────► commit C1 = KV(turn-1 tokens)
turn 2:  prove x2,y2  reads C1 ─► commit C2
turn 3:  prove x3,y3  reads C1,C2 ─► commit C3
...                    (openings of committed stacks; KV never in the clear)
client state: (C_W, [C1 … Ct], session nonce, chain hash, P)
```

- **Export.** Turn t's batch commits a new stack C_t holding the k and v rows, for every layer, of exactly that turn's tokens. An export rule ties *every* row of C_t to the computed k, v: token rows equal them, and pad and other rows are 0. Exporting only at queried columns would be unsound.
- **Read.** Later turns read C_1 … C_{t−1} as committed stacks, by openings at the batch's fold points, the way FlashProve 2 reads weights. No KV value and no mask evaluation is sent in the clear.
- **Binding.** C_t follows FlashProve 2's commitment flow (first table, copy, tie, ID). Its description includes a session nonce, a chain hash over the previous stack, the prefix length P_t and the turn length c_t, so a stack from another session or out of order is rejected.
- **Position 0** is never exported. Its k and v come from the weights (`first_k`, `first_v`) and stay there.

This export is needed because FlashProve 2 binds q, k and v only inside one proof. They are *prescribed* tables (`functions/ints/FUNCTION.md:128`), "never committed in full" (`spec/PROTOCOL.md:10`). A later proof cannot reopen them.

## 3. Why it saves on the order of N×

Take a session of N turns of c tokens each, so turn t starts at P_t = (t−1)c.

**Re-proving.** Turn t proves all tc tokens: token-local work ∝ tc, attention ∝ (tc)²/2 query–key pairs.

**Incremental.** Turn t proves its c tokens, with attention over the prefix: token-local work ∝ c, attention ∝ c·P_t + c²/2 = c²(t − ½).

Summed over the session:

| | Re-proving | Incremental | Ratio |
|-|-|-|-|
| Token-local trace | c·N(N+1)/2 | c·N | (N+1)/2 |
| Attention pairs | c²·N(N+1)(2N+1)/12 | c²·N²/2 | (N+1)(2N+1)/(6N) ≈ N/3 |

Some values:

| N | trace ratio | attention ratio |
|-|-|-|
| 2 | 1.5× | 1.25× |
| 10 | 5.5× | 3.85× |
| 50 | 25.5× | 17.2× |
| 100 | 50.5× | 33.8× |

At turn t alone, the trace saving is t× and the attention saving is t²/(2t−1) ≈ t/2. So the saving grows linearly with session length, with constant ½ for the trace and ⅓ for attention over a session.

These are ratios of *proved work*, not predictions of time. They leave out fixed per-batch costs, padding to length keys, and two new costs. The first is the export, ∝ 2·L·d_kv·c entries per turn. The second is the read, where the prover folds every past stack once per turn, ∝ 2·L·d_kv·P_t entries. The read term grows with the prefix like attention does, but per prefix token rather than per pair. In FlashProve 2 one request also takes a whole batch with filler (`guide/performance.md:35`), so the savings become time savings only when many sessions' turns share a batch.

## 4. What we built (TODO: prototype results)

A toy prototype on FlashProve 2 0.20.0's CPU route (README route 3, synthetic model). **TODO: fill from the prototype lane.**

- **TODO (sessions):** N-turn sessions that prove and verify, with values of N, model shape, host and FlashProve commit. Bit-equality of each turn's logits against plain FlashProve 2 on the joined prompt (compared at G = 0, since score noise is indexed per request, `spec/ENDS.md:37`).
- **TODO (tamper tests):** list and outcomes. Planned cases:
  - a flipped k entry in C_1;
  - a different C_1′ given to turn 2;
  - a turn proved with a wrong C_t (export rule removed);
  - a flipped byte in each proof;
  - a stack from another session or out of chain order.
- **TODO (cost per turn):** a table and plot of prove time, verify time and proof size per turn and cumulative, incremental vs re-proving.

## 5. What is proved, and what is assumed

**Proved in Lean (mechanized).** The equivalence at the heart of the construction is proved against FlashProve 2's own integer-transformer `eval`, in `KL/TurnEquiv.lean` (built on FlashProve 0.20.0's Lean library at `c0b9013`; no `sorry`, no new axioms beyond `propext`, `Classical.choice`, `Quot.sound`):

- `evalTurn_eq`: evaluate a turn at absolute positions P, P+1, … against the KV cache of the prefix alone. The turn's activations then equal the full eval of prefix ++ turn at those positions, and the extended cache *equals* the joined text's cache. So the result chains over turns.
- `run_eq_turn`: the same holds for the run's logits, saturation bit and activations on every text that ends in the turn.
- `blockKV_zero`: the cache row at position 0 is the same for every text, so it can be taken from the weights and never exported.
- `relative_key_zero` (counterexample): a *request-relative* turn, which evaluates the turn on its own from position 0 even with the cache spliced in, is wrong. Its key at relative position 0 is `firstK` whatever the token. RoPE, the chunked mask, the blockwise softmax rule and the temperature all read the relative position instead of the absolute one. So absolute positions are required, not a stylistic choice.

The theorem has no side condition on alignment or prefix length. The 32-token alignment and the 8,191-position limit are conditions of the circuit and key layer, not of the semantics.

**Not proved.** The Lean result is about `eval` only. It does not claim that a circuit or key computes `evalTurn`. Security *across* turns is a paper theorem, conditional on two assumptions:

- **A1 (extraction).** FlashProve 2's extractor, which is indexed by digest, extends to prover-created, tied, ID'd KV stacks. Every proof that names C_s then sees the same extracted rows. Under A1, session soundness follows by induction over turns, using the equivalence above.
- **A2 (simulation).** FlashProve 2's joint simulator extends to KV stacks with fresh PRF keys, as long as each KV copy stays within a read budget that the provider enforces.

Both are plausible because a KV stack has the structure that FlashProve 2's arguments use: a first table, a copy fixed by a tie, an ID hashing the answers, and counted openings. Neither is mechanized. FlashProve 2's theorems cover setup-time commitments, hold only for keys whose schedules Lean has checked (`guide/what-is-proved.md:7`), and hold "without chats" (`spec/LIMITS.md:32`). Our turn programs add rules and a third commitment kind, so the published theorems do not cover them as they stand.

## 6. Projection (PROJECTION — TODO)

**PROJECTION, to be filled from the cost-model lane.** It will be clearly separated from measured results, and will state its inputs (unit costs, batch economics, padding) and what it leaves out.

## 7. Honest limits

- **Toy scale.** CPU toy route only. Full size needs eight H100s and about 2 TB of host RAM (FlashProve 2 `README.md:66-71`). We make no claim about full-size cost.
- **Conditional security across turns.** A1 and A2 are assumptions, and the turn programs are not kept by Lean.
- **Batching.** One session per batch pays for a whole batch. Cross-session batching is needed before the work savings show up as time savings.
- **The KV read grows with the prefix.** Turn t opens t−1 stacks, so verifier work, proof size and client state grow linearly per turn (O(N²) per session). A future append-merge proof would bring this to O(log t) stacks.
- **Bounded sessions.** The read budget bounds session length and forks. Renewal is future work.
- **Short keys only** (≤ 8,191 positions). Each (P_t, c_t) shape is its own program and key.

## 8. Relation to our earlier KV-Prove on FlashProve 1

An earlier version of this project, built on FlashProve 0.16, had a zero-knowledge KV layer that was broken: its merge proof sent mask evaluations in the clear and was forgeable. Its README and paper also overstated what was proved. Review found both, and they are documented in [KNOWN-ISSUES.md](https://github.com/kmrasmussen/kv-prove/blob/fix/L0/KNOWN-ISSUES.md) (**TODO:** repoint to `main` once PR #39 merges). This post describes the rebuild on FlashProve 2, which reads past KV only through FlashProve 2's own openings and states its assumptions.

## 9. What's next

- Prototype results (section 4).
- Mechanize A1/A2 in FlashProve 2's Lean statement layer.
- Connect `evalTurn` to the circuit and key layer.
- Append-merges.
- Cross-session batching.
- Full-size runs.

## Credits

FlashProve 2 is by Anthropic (Allain, Chiesa, Christ, Dalal, Fenzi, Mayer, Rinberg, Weissenberg; [post](https://www.anthropic.com/research/progress-on-flashprove), [source](https://github.com/anthropics/FlashProve) 0.20.0). This work was written with Claude Code agents under the author's direction. The author chose the problem and scope, made the design decisions, and is responsible for the content.

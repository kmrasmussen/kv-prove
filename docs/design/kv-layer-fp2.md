# Design Z0v2: incremental zero-knowledge KV layer on FlashProve 2 (v1, toy-scale scope)

*Lead design, 2026-12-19. Status: draft for adversarial review (Z0r).*

Code references are to `flashprove-v2-upstream` at `c0b9013` and the S0 mapping (`~/zk-inference/fp2-spike/docs/spike/S0-bringup.md`). Lean references are to F1's report (PR #38).

## 1. Goal

A session is N turns. Turn t appends c_t tokens x_t (a user message or tool output) and the reply y_t.

For each turn t, the provider sends a proof π_t that the client verifies *before acting*, with these properties:

- **Soundness:** y_t is the committed model's output on the *whole* history x_1, y_1, …, x_t.
- **Zero knowledge:** π_t reveals nothing about the weights beyond what FlashProve 2 already reveals.
- **Incrementality:** the proving cost of turn t is that of the c_t new tokens, plus attention from those tokens over the prefix, plus a small per-turn KV cost. It does **not** include re-proving the history.

## 2. Objects

- **C_W**, the weights commitment: FlashProve 2's existing model commitment, unchanged.
- **C_t**, the KV block of turn t: a new committed stack over p. It holds the k and v rows, for every layer, of exactly the tokens of turn t.
  - It is a third commitment kind, `"kv"`, routed like the twin's root stack (`plan/commitments.py:390`, `plan/function.py:636-656`, `record.py:90`).
  - Its one-time program is the tie alone, as for the twin root: its *format* is established by the batch that exports it (§3.1), not by a one-time test.
- **Session state held by the client:** (C_W, [C_1 … C_{t−1}], P), where P is the prefix length. It is public and small: a few digests per turn.

There is no merging and no re-blinding in v1 (see §5).

## 3. Turn t: what the batch proves

Turn t is one FlashProve 2 batch. Its description is FlashProve 2's integer function, with two changes.

### 3.1 Export: binding this turn's new k,v to C_t

After the k and v of the turn's own positions are computed (`functions/ints/rules.py:815`, `:841-843`), add the rules:

```
kv_t[layer].k[pos] − k[layer][pos] = 0      for every own position pos and layer
kv_t[layer].v[pos] − v[layer][pos] = 0
```

These rules are linear in the committed stack `kv_t` and in the prescribed tables k and v.

- Sumcheck reduces them to one opening of C_t, plus linear terms on the `keys` table, inside the batch's normal running claim.
- **They range over all positions, not only the queried ones.** Their soundness is therefore the stage's own. A decoded matrix that differs from the reference violates one of the table's constraints, and if no decoded matrix exists, the queries catch it (PROTOCOL.md §7).
- **Do not export only at the queried columns.** That would be unsound (S0 §3).

**Ordering.** C_t is committed and absorbed into the batch head before any challenge of the export rules. The export claims are batched in before the `keys` table's step 3 closes.

### 3.2 Read: attention over the prefix

- In `make_axes` (`rules.py:318-363`), the keyspan covers P + c_t positions. Rows 1.. of a turn are positions P+1..; their causal triangle is offset by P, so they see every past text key. Row 0 is position 0 (R3) and sees **no** past key, only itself, exactly as plain FlashProve 2's position 0. A public term hides every past key from query row 0 (`rules.py` first-row term; `model.py` attention; `attend.cu` `advance()`).
  - *Correction, 2026-12-19:* the first implementation let row 0 attend to earlier turns' keys. Per-layer equality caught it (rows 1..63 equal, row 0 different); fixed on branch fix/row0 (2ff4746a), re-checked bit-equal under real keys.
- At `weigh` (`rules.py:928`), each key position reads `past·kv[i] + own·heads`, where:
  - `past` and `own` are public 0/1 masks, built like `first`/`not_first` (`:354-355`);
  - kv[i] is the concatenation of C_1 … C_{t−1} for layer i.
- `plan/bounds.py` learns the bounds of the past k and v. They are the same as the own k and v, because they were produced by the same rules.
- Each C_s is read as a committed stack, exactly like the weights are read: by openings at the batch's fold points. **No KV value and no mask evaluation is sent in the clear.** This is the M3 fix. The 0.16 failure (masks in the clear, full codewords, a shared mask row) cannot arise here, because FlashProve 2's openings go through running claims with its own masks (`PROTOCOL.md:38,45`), whose hiding is proved.

### 3.3 What the verifier checks

It runs FlashProve 2's verifier on π_t, with commitment IDs (C_W, C_1 … C_{t−1}, C_t) in the batch head. Then it appends C_t to its state. The verifier never sees KV.

## 4. Security argument (paper proof; v1 does not mechanize the session layer)

### 4.1 Per-turn soundness, inherited

FlashProve 2's soundness-and-binding theorem gives an extractor indexed by digest alone (`TensorExtractor : Commitment → Trace → Option Tensors`, F1 / `lean-spec Core.lean:34`). So every proof that reads digest C_s sees the *same* extracted rows K̂_s.

For one accepted π_t, except with FlashProve 2's per-proof error ε_FP (q_H/2^124 + 2^−101 class, in the ROM): with Ŵ extracted from C_W and K̂_1 … K̂_{t−1} from the read digests,

1. y_t = the integer model's output at the turn's positions, with weights Ŵ and past keys and values K̂_{<t};
2. K̂_t = the k and v rows of the turn's own positions under the same computation (by §3.1).

### 4.2 Session soundness, by induction on t

- **Base:** the first turn reads no past stacks, so K̂_1 = kv(Ŵ, x_1 y_1).
- **Step:** if K̂_s = kv(Ŵ, history up to turn s) for all s < t, then by causality the computation in 4.1 equals the full-prefix computation. So y_t = model(Ŵ, history_t) and K̂_t = kv(Ŵ, history_t).
- The causality step is "incremental = full prefix" against FlashProve 2's `eval`. It must be re-proved for 0.20, whose RoPE counts per 8K chunk, whose first token reads k,v from the weights, and which has a per-segment top-score rule. For v1 this is **tested bit-for-bit** (turn t against plain FlashProve 2 on the joined prompt), and argued on paper. It is not mechanized.
- **Session error:** ≤ Σ_t ε_FP(q_H,t) + the probability that the extractor is undefined on a read digest. The latter is covered by FlashProve 2's binding, because each C_s is opened under its own batch's soundness.

### 4.3 Zero knowledge

- Each π_t is simulatable by FlashProve 2's simulator given the public batch head, which includes the commitment digests.
- A KV stack C_s is opened in each later batch that reads it. Its hiding holds while its copy's use count stays within FlashProve 2's budget, about 16,000 batches per copy (R2 §0.2, LIMITS.md:57). A **link** renews the copy beyond that.
- **Session ZK:** a hybrid argument over the N batches gives N·ε_ZK, valid while every C_s stays within budget. A toy session (N ≤ about 10) is far inside it.
- **Open for review (Z0r):**
  - FlashProve 2's hiding accounting assumes setup-time commitments, while ours are made during proofs, and R2 flagged this as unknown;
  - whether the prover's PRF-based randomness and use counts extend to per-turn commitments.

## 5. Why there is no merging or re-blinding in v1, and what v2 adds

- **The 0.16 horizon trap came from a mask budget of about r ≈ q per block.** FlashProve 2's per-copy budget is about 16,000 batches, and links renew it. So hiding needs no LSM.
- **The remaining cost is the verifier and the batch head.** Turn t reads t − 1 stacks, so the per-turn verifier and opening work grow with t.
  - v2 can bound this with a **merge**: an append-twin proving that C_merged = C_a ‖ C_b. Twins today prove equality only (`Twins.lean:12-58`), so this is new (F1: L).
  - That gives O(log t) stacks per turn via Bentley–Saxe, without any hiding role.
- **Cross-session batching** (full traffic, many sessions' turns in one batch) is v2. v1 runs one session per batch on toys.

## 6. Costs (asymptotic, per turn)

- **Trace:** O(c_t) token-local, the same as FlashProve 2 on c_t tokens.
- **Attention:** O(c_t · (P + c_t)).
- **Export:** O(c_t · L · d_kv) committed entries.
- **Read:** openings on t − 1 stacks, i.e. O(t) verifier and batch-head work. This becomes O(log t) with v2 merges.
- **Against re-proving:** turn t costs O(P + c_t) trace and O((P + c_t)²) attention.
  - **Corrected 2026-12-19, with equal turn lengths c:**
    - token-local trace saving = (N+1)/2;
    - attention saving = (N+1)(2N+1)/(6N), about N/3 (3.85× at N=10, 33.8× at N=100).
  - Incremental total attention equals that of one post-hoc proof of the whole session.

## 7. v1 deliverable checks

1. A toy 2-turn and an N-turn session prove and verify, and the verifier holds only digests.
2. Turn t's outputs are bit-equal to plain FlashProve 2 run on the joined prompt.
3. Tamper tests are rejected:
   - a flipped k entry in C_1;
   - a different C_1′ given to turn 2;
   - an export rule removed (prove with a wrong C_t);
   - a flipped byte in each proof.
4. An N-turn benchmark: per-turn and cumulative prove time, verify time and proof size, incremental against re-proving.

## 8. Questions for the adversarial review (Z0r)

1. Does the export over all positions really carry no new error term under FlashProve 2's "decoded matrix may differ in ≤ e places" analysis (SECURITY.md 4.4)?
2. Is the cross-proof extractor consistency in §4.1 really what FlashProve 2's binding theorem gives, when the commitment was made *by the prover during a proof* rather than at setup?
3. Hiding of prover-made stacks under FlashProve 2's copy accounting.
4. Can a prover choose C_t adaptively after seeing challenges? The ordering in §3.1 must prevent it.
5. Bit-equality hazards in 0.20's semantics: per-chunk RoPE, the first-token weights, and segment top-scores across the turn boundary.

---

## 9. Revision 1, after review Z0r (`REVIEW-Z0v2.md`). These changes override §§2–5 where they conflict.

### R1: C_t is a real FlashProve 2 commitment, bound to its session (I3, I5)

- C_t follows FlashProve 2's commitment flow: first table → save → copy → tie → ID (MACHINE.md:66-68), with its own PRF key slot.
- The client verifies the tie.
- C_t's description includes:
  - a session nonce;
  - a chain hash H(C_{t−1}'s description ‖ turn data);
  - P_t (the prefix length);
  - c_t (the turn length).
- The verifier rejects a stack out of order or from another chain.
- The provider enforces per-session access.

### R2: every row of C_t is constrained (I2)

- Pad, vacant, safeguard-question and end rows are constrained to 0.
- They are excluded from later reads through the `later`/foreign planes (rules.py:380), following FlashProve 2's own nested-chat rules (ENDS.md:143-154).
- Only real token rows are readable as prefix keys.

### R3: position 0 is never exported (I1)

- Position 0's k,v are weights (`first_k`/`first_v`). Later turns keep reading them from the weights, as today.
- Row 0 attends to no past stack: in every turn its attention is exactly plain FlashProve 2's position 0.

### R4: a read budget per KV copy (I1, I6)

- The provider keeps a durable read counter per copy and refuses past a declared maximum (from FlashProve 2's per-*answer* accounting, not "16,000 batches").
- That makes forks bounded.
- Links don't chain, so renewal is v2.

### R5: bit-equality by construction (I4)

The turn's semantics must be made prefix-relative:
- RoPE positions offset by P;
- the first-token mask and the start-token check only at the absolute position 0;
- turn boundaries aligned to 32 tokens (pad turns), or causal tiles generalized;
- chunk, warmth and segment indices computed from absolute positions;
- the total kept ≤ 8,191 positions for v1.
- the next-token list at row 0 is input-defined (the turn's first text token, not the session's token 1). It feeds no judged, scored, noised or exported row, so the equality check declares it at row 0 only;
- **open:** a turn whose prompt is only the start token is not supported. Its first reply token would be scored against position 0's output, while the correct predictor is position P in the past stack. Until designed, each turn's prompt has ≥ 1 text token.

Further rules:
- **Equality is checked on logits.** Scores carry request-relative noise (ENDS.md:37), so they are compared only with G=0.
- **Per-P programs and keys** come from public parameters, never from the provider. In the toy, they are generated locally and the procedure is documented.

### R6: the security statement is honest (I3, I6, I7)

- §4 becomes a **conditional paper theorem**: *if* FlashProve 2's binding and simulation extend to prover-created, tied, ID'd stacks (stated assumption A1, with the reason it is plausible), *then* the induction in §4.2 gives session soundness.
- ZK is FlashProve 2's joint simulator extended to KV stacks (assumption A2), within the R4 read budget. Not N·ε.
- The relation is FlashProve 2's "within score"; G=0 fixes the reply.
- The client stores the nonce, the chain hash, `[C_s]`, tie proofs and per-turn keys.
- If a turn can't be served, the session ends. A new session restarts the proof from scratch, so nothing is resumed unproven.

**v1 claim:** a construction, plus a toy prototype, plus the conditional theorem with its assumptions stated. **v2:** mechanize A1/A2 (F1's route), merges, cross-session batching, full size.

## 10. Decision (2026-12-19): merging and cross-session batching are part of the committed design

- **Merging is committed.** KV-block merging (Bentley–Saxe; a merge proof that C_m = C_a ‖ C_b) and cross-session batching are part of the design the paper presents. They are not optional extras for v2.
- **Effect on block reads:** turn t reads about log₂ t blocks, not t − 1.
- **Effect on overhead:** each batch's fixed overhead is shared across sessions.
- **The no-merge, one-session-per-batch configuration is an ablation only.** §5's "no merging in v1" is superseded.

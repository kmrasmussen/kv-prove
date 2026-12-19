# Review Z0r of DESIGN-KV-LAYER-FP2 (Z0v2)

*Adversarial review, 2026-12-19. Source: `flashprove-v2-upstream` at `c0b9013`, version 0.20.0, read-only. `FP2:` paths are relative to that tree. Every claim the design makes about FlashProve 2 was checked against the source.*

## Verdict

**Fixable with stated changes. Not sound as designed.**

- **§3.1 export:** the rule is sound for the rows it constrains (Q1 holds).
- **§4.1 "per-turn soundness, inherited":** false as stated. FP2's theorem does not cover a third commitment kind.
- **§4.3 hiding:** the budget it cites is the wrong one.
- **Rows the export doesn't constrain:** the design leaves undefined how pad, question and end rows are read, and one reading lets the prover inject arbitrary keys and values (I2).
- **Hiding against clients:** a client that forks sessions can exhaust a KV stack's randomness, and then read secret weight material directly (I1).

Each issue is fixable. None needs merging or re-blinding.

Severity scale:
- **H:** breaks soundness or ZK, or the argument rests on something FP2 does not give.
- **M:** a gap that needs a stated rule or extra machinery.
- **L:** a misstatement or an operational point.

---

## I1 (H, ZK): client forks exhaust a KV stack's randomness and leak weights

**Attack**

1. The client holds a state [C_1].
2. It asks for turn 2 R times, from the same state: forks, regenerations, or edited follow-ups.
3. Each of those batches opens C_1's copy at t fresh positions (63 over p). A copy's rows have only `tails − r` spare coefficients (FP2:spec/MACHINE.md:77,166). The simulator needs a row's randomness to "cover all positions ever opened" (FP2:spec/SECURITY.md:181).
4. After about (tails − r)/t forks, the opened columns determine C_1's rows.

**What leaks**
- Row 0 of C_1 is `first_k`/`first_v`: weights verbatim, a "secret prefix" (FP2:functions/ints/FUNCTION.md:163; rules.py:792).
- The other rows are secret-weight functions of the client's chosen text.

**Why FP2's own accounting does not cover this.** In FP2 the provider alone decides which batches read a copy, and counts them (PROTOCOL.md:147; LIMITS.md:57). Here the client names the stacks in every batch head (design §3.3), so the client drives the use count. The design's "16,000 batches per copy" is not this budget; see I6.

**Fix**
- Keep a durable read counter for each KV copy, written before a proof leaves, as MACHINE.md:77 does for stacks.
- Size `tails` for a declared maximum number of reads, counting forks and retries.
- Refuse any read past that maximum. The fallback is I9.
- Do not export position 0. Later turns read `first_k`/`first_v` from C_W, as plain FP2 does, so no KV stack holds weights verbatim.

## I2 (H, soundness and semantics): rows the export doesn't constrain are read as prefix keys

**The problem.** §3.1 exports "every own position". §3.2 reads kv as "the concatenation of C_1 … C_{t−1}" over a keyspan of exactly P + c_t positions. But FP2's C_t holds more than the turn's text rows:
- **Padding:** positions are padded to multiples of 32 (rules.py:227-233), and token 0 pads each request (ENDS.md:78).
- **Safeguard rows:** the question follows the reply at rows n … n+q−1 of the same pass (ENDS.md:108), plus the end span.
- **Vacant lines:** a rule holds only "where all its terms are live" (plan/function.py `rule` docstring), and stack padding meets weight 0 (SECURITY.md:109).

So these rows of C_t are not constrained by any export.

**Attack.** Suppose the read sets `past = 1` over the whole region a C_s occupies. Then the prover chooses arbitrary k and v for those rows of C_s. Every later turn attends to them, so the prover can steer every later reply while every proof verifies.

**If the read sets `past = 0` there instead:**
- k = v = 0 enters with score 0, and still gets weight exp(−top). It isn't excluded unless it is marked "later" (rules.py:360; FUNCTION.md:122).
- The result is not the joined-prompt computation, and §7.2 fails.

**If question or end rows are read:** later replies condition on the secret safeguard question. FP2's own chat layout forbids this: "No later turn sees the spans of a turn's end and question" (ENDS.md:152).

**Fix**
- Export over every row of C_t, and constrain the non-text rows to 0.
- Exclude non-text keys through the `later`/foreign planes, as `share_slots` does (rules.py:380, `layout.foreign`), not by a multiplicative mask.
- Count RoPE and causal positions over text rows only.
- Take FP2's nested-chat rules (ENDS.md:143-154) as the spec for what later turns see.
- Add tamper test: a nonzero pad row in C_1 must be rejected.

## I3 (H, argument): §4.1 "inherited" relies on things FP2 doesn't provide

**1. The extractor is misquoted.** It is `Commitment → Trace → Option Tensors` (FP2:lean-spec/Statements/Core.lean:34): it takes the digest *and* the adversary's query log, not the digest alone. It is defined only for setups of picked files:
- `GivesModel` and `GivesSafeguard` require `Within V x`, i.e. the rows of `V.rooms.setup i` (lean-spec/Proofs/Core/Extract.lean:19-26).
- The keyed check has exactly two commit keys, weights and safeguard (Statements/Core.lean:21-22).
- No extractor exists for a `"kv"` kind.
- No theorem composes proofs in which a commitment is the *output* of one proof and the *premise* of another. FP2 discharges a batch's premises ("both commitments' formats, their copies' ties", SECURITY.md:18) only by commit proofs, ties and the indexer.

**2. Soundness is claimed only for kept schedules.**
- Only schedules that Lean has checked, and readable/'s closed sets, are shown sound (PROTOCOL.md:129).
- Keys with unlisted rules have no spec and are checked only under `--toy`/`--unkept` (LIMITS.md:15).
- The modified function has new rules, a third commitment kind and offset masks, so it is unkept.

**3. The quoted error is FlashProve 0.16's.** "q_H/2^124 + 2^−101" comes from the 0.16 column in FP2:guide/what-is-proved.md:119. FP2's own figure is `adaptiveSoundnessError n = n/2^128 + 2^-115 + 32(m+1)(m+2)/2^256` (Statements/Core.lean). Several commitments add `errorForManyCommitments`.

**4. Cross-proof consistency on paper needs commitment structure.** It holds only when all of these hold (SECURITY.md:196):
- the outside points come from the root and key description alone;
- the answers are in the ID: `ID = H(description | H(root|sample|answers|salt))` (MACHINE.md:66);
- every program reads the rows "in one code and at one share".

If C_t were a batch-own oracle of π_t (m = 5 or 6 in-transcript points, private sample), its value in π_t would be fixed by π_t's answers, and π_{t+1}'s by other answers. The two could be different members of the list. That costs at most α^t per batch, so it is not a practical attack, but the claimed theorem has no proof in that case.

**Fix.**
- Specify C_t as a commitment proper, as S0 §3.1–3.3 says and the design compresses away:
  1. Commit a first table under a fresh key.
  2. Save, with ID as in MACHINE.md:66.
  3. Commit a copy.
  4. Run a tie proof.
  5. π_t reads the copy.
  6. π_t's head absorbs the stack's statement `ID | H(tie head) | H(names)` (MACHINE.md:68).
- Restate §4.1 as a paper theorem: per-turn soundness conditional on format(C_s), each discharged by an accepted π_s under the same trace-indexed extractor, with errors summed.
- Mark v1 proofs "unkept, toy" until klv keeps the new schedules and a `GivesKV` extractor with a uniqueness lemma (like `GivesModel.one`) exists.

## I4 (H, semantics and completeness): 0.20 semantics that are relative to the request

Each item below makes turn t differ from plain FP2 on the joined prompt, unless it is changed.

**(a) First-token weights.** `sums = not_first·sums + first·first_k` at the request's first position (rules.py:354,792). "Only the request's first token has k and v of its own" (FUNCTION.md:76). For t ≥ 2, `first` must be 0 on every own position. Also, `input` rejects unless x_0 = start whenever start is named (ENDS.md:27), so a turn t ≥ 2 request needs no start, and that requires an ENDS change. The design mentions neither.

**(b) RoPE offset.** `cos, sin = rotary.take(range(positions), mode="wrap")` (rules.py:214), indexed by `own_span` (rules.py:356). This gives turn t the angles for 0 … c_t−1. The angles must be those of positions P … P+c_t−1. Rotary layers count from the start of their chunk, which is absolute (FUNCTION.md:76).

**(c) Alignment.** `triangle` and `later` are built on 32-aligned tiles, with `later` only on diagonal tiles (rules.py:358-362). An offset P ≢ 0 (mod 32) breaks the causal mask, unless pads are excluded as in I2.

**(d) Chunk, warmth and segment rules.** Three rules are stated relative to the request:
- warmth[(position+1) div chunk], for global layers;
- "the rows of the request's first chunk take all their keys as one segment" (FUNCTION.md:77-78);
- the shut row S = chunk − 1 (ENDS.md:131).

All three need the absolute position.

Short ints keys take at most 8,191 positions (LIMITS.md:85; rules.py:60, `TURNS = 8192`). Past that, LONG programs are needed (pages, chain), and the design does not cover them.

**v1 rule:** P + c_t ≤ the key's positions. Refuse when that is exceeded. Never truncate silently.

**(e) Noise.** The Gumbel noise is N(t, v) = H(seed | u32 t | …) with t relative to the request (ENDS.md:37). Scores and gaps therefore differ from the joined prompt even when the logits match. §7.2 must compare logits, or index the noise by absolute position.

**(f) Safeguards.** Patterns, probe windows and the `back()` marks carry state across tokens and "stop at the request's start" (ENDS.md:108,123-125). That state is not exported. v1 must say that safeguard bits are per turn, or export the state too.

**(g) Per-P programs.** cos/sin and the layout are baked into the program config (rules.py:215-221). So every (P, c_t, past layout) is a separate batch program and verifier key: about 70 GB of index each at full size (LIMITS.md:63). The key must come from the client or an honest indexer, never the provider: "a false key passes any proof" (LIMITS.md:10; PROTOCOL.md:168).

**Fix.** Make (a)–(d) explicit changes in rules.py and ENDS, driven by an absolute offset that is a public input. Treat (e) and (f) as declared differences. State (g) as a trust requirement.

## I5 (M, soundness of session state): stacks bind no context

C_t's ID binds none of: session, turn index, P_s, c_s, the predecessor list.

**Consequences**
- **Mixing:** a state [C_1^A, C_2^B] is accepted. K̂_2 was computed over C_1^B, so turn 3 is proved over a prefix that is no text's history, and §4.2's induction has no history to name.
- **Reordering:** the stacks hold post-rotation keys. Reordering them moves relative positions.
- **Provider-supplied state:** if the client loses its state, any digest from an accepted export, including another conversation's, is a valid "history".
- **Cross-user leak:** a client that learns another session's digest asks the provider to continue it. The provider holds that session's KV, and the reply is conditioned on the other user's text. This leaks private data at the system level; FP2's simulator does not cover it.

**Fix.**
- C_t's description includes `H(C_1 … C_{t−1})`, P_s, c_s, a session nonce and the program digest. π_t's head absorbs the chain, and the client checks it.
- The provider reads a stack only for the session that owns it.

## I6 (M, ZK accounting): §4.3's budget, links and hybrid are wrong for prover-made stacks

**1. Wrong budget.**
- "About 16,000 batches per copy" is the *weight* copy's budget at its parameters (what-is-proved.md:125; LIMITS.md:62 gives 18,900 beside a twin).
- LIMITS.md:57 counts answers (16 a row), not batches.
- A KV copy's budget is `(tails − r) div t − 3` for the `tails` this design chooses (MACHINE.md:166), and the design chooses none.

**2. Links don't renew freely.**
- Each save and tie spends 2 of a first table's 16 sample points, so a first table takes 8 saves and a copy 7 ties (MACHINE.md:77).
- "Links don't chain. They spend the first table's encoding randomness" (LIMITS.md:70).
- "run/ never gives a root a fresh copy" (LIMITS.md:65), and the design routes `"kv"` like a root.

**3. PRF keys.**
- MACHINE.md:47 has keys only for weights, master, weights2 and master2. There is none for KV.
- Keys must be fresh "for each first table, copy and root", and that is "up to the prover" (SECURITY.md:200).
- A root may use the *published* key (MACHINE.md:47), so routing `"kv"` like a root must not inherit that.
- A turn re-proved under the same KV key with different content leaks the difference of opened columns. FP2's re-proofs use a new key (LIMITS.md:52).
- A restored backup of the counters repeats randomness (LIMITS.md:57).

**4. Hybrid argument.** "N·ε_ZK" has the wrong shape. FP2's ZK is perfect on paper within budget (PROTOCOL.md:188), apart from exact constraints. It comes from *one joint* simulator in which a shared stack's openings repeat across batches. KV stacks extend that simulator; they do not add terms. Lean's hiding claim (what-is-proved.md:122) does not cover them.

**Fix**
- Choose the KV code's tails and pad for (maximum reads + 1)·t.
- Use a fresh secret key for each KV first table and copy.
- Keep durable counters, as in I1.
- Restate §4.3 as an extension of the joint simulator, argued on paper.

## I7 (M, semantics): §1 overstates the relation

FP2 proves that "the reply's gaps under F_w keep within the score" (PROTOCOL.md:30). "Only G = 0 fixes a reply" (LIMITS.md:25), and passes are judged on groups of 30 (LIMITS.md:29).

"y_t is the committed model's output", and "verify before acting" on a single proof, hold only at G = 0. Fix: state §1 per turn as FP2's relation over history_t.

## I8 (M): what the client must store, and verify

The design's state (C_W, [C_s], P) is not enough. The client must also:
- for each s: keep C_s's statement (ID, tie head hash, copy names), c_s and P_s;
- keep the chain hash (I5);
- keep the verifier key or program digest for each turn shape (I4g);
- verify each KV tie proof and any link proof. A batch only *assumes* ties (SECURITY.md:18), and klo's link check alone took a false link (LIMITS.md:64);
- keep its own transcript, which is the history that the proofs speak of;
- remember each turn's head and programs (LIMITS.md:21).

## I9 (M): refusal and fallback are undefined

Turns that can't be served:
- a KV budget is exhausted (I1);
- a session passes the key's length (I4d);
- a batch is given up or the prover crashes (LIMITS.md:52,58).

These need one defined fallback:
1. Re-prove the joined history as one plain FP2 request.
2. Export it into a single fresh stack, under fresh keys.
3. Restart the chain from that stack.

Stacks from a batch that was given up must never be read: they may have been shown in a tie. A refusal driven by budget shows one bit; that is acceptable, but it should be stated.

## I10 (L)

- **Running folds.** KV stacks need their own running fold if their code differs from the weights' code. FP2 has three folds (plan/commitments.py:408), and Lean has the same three.
- **Batch head.** The head must absorb every KV statement before any challenge. Q4 depends on this (I3 fix, step 6).
- **The twin precedent.** The twin "counts only beside the ties of its two heads" (PROTOCOL.md:161). The KV analogue is I8's tie verification.
- **Prior art.** FP2's nested chat layout (ENDS.md:143-154) is the in-batch version of this design. It is toys-only, and kit.py, run/ and Lean refuse it. Reuse its visibility rules.

---

## §8 answers

**Q1 (export under "≤ e places"): yes, no new error term.** That holds for the rows the export constrains, given three conditions.
- The terms land on the decoded matrix of the `keys` table. k is the Virtual `writes["k"]` (plan/function.py:319-324; rules.py:815-817) and v is `keys.code − half` (rules.py:843).
- Under the own constraints and *one setting*, the decoded matrix equals the reference (SECURITY.md:128). The e-slack sits inside the stage's argument, not in its conclusion.
- The cost is one batching (degree/q), plus a share of the rounds it rides.
- Since k is whole (rules.py:817), equality mod p makes C_t's entries residues of small integers.

The conditions: batch in before the keys table's step 3 (PROTOCOL.md:88); never export through copies; let the batching range over *every* row of C_t (I2).

**Q2 (cross-proof extractor for prover-made commitments): no, as stated.** The ROM extractor takes digest and trace, and adversarial commitments are already allowed. But no extractor or composition theorem exists for a third kind (I3). On paper, consistency needs the save/tie structure of MACHINE.md:66-68 and one code and one share for all readers (SECURITY.md:196).

**Q3 (hiding of prover-made stacks): no, as designed.** The client drives the use count (I1). Budget, links and keys are misattributed (I6).

**Q4 (adaptive C_t): safe,** provided the full KV statement is absorbed in π_t's head before any challenge. Grinding over KV randomizations is already counted by the ROM query bound. The only adaptive freedom is in rows the export doesn't constrain (I2).

**Q5 (bit-equality across the turn boundary): not equal as designed.** The hazards are I4 (a)–(f), plus I2's pads and question rows.

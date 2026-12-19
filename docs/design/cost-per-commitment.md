# COST: what one extra committed KV stack adds to a FlashProve 2 batch (g and f)

Lane: analysis only, read-only. Author: subagent for the lead, 2026-12-19.
Sources: upstream `~/zk-inference/flashprove-v2-upstream` (c0b9013), spike `~/zk-inference/fp2-spike` (HEAD 76a2cecd), `fp2-B5/docs/B5-status.md`, `wt-CM/costmodel/{README.md,out/projection.md}`, x86 proving host toy logs `~/fp2-spike/out/s2/` (read with ls/cat/scp only; nothing was run there).

**Labels.** Following CONTEXT-FOR-AGENTS.md: **MEASUREMENT** = toy logs (CPU, test keys, n = 1). **ESTIMATE** = my analytical projection from source + published rates. **MODEL** = the cost model's assumed constants. Every number at Maverick shape is an ESTIMATE. Nothing here is measured at full size.

## 0. Shape of a kv stack in the spike (what "one extra stack" is)

- The spike puts each `kvN` in **a tree of its own, laid like the weights (long rows), with a running fold of its own**. Evidence: `fp2-spike/plan/commitments.py:397-398` (own stack), `:407` (`runs`), `:411` and `:416-418` (`fold_of`: one `running.Running` per kv stack). Chain labels are `kv`, `kv-link` and `kv-sample` (`fp2-spike/cpu/commit.cpp:345`, `:380`).
- The "laid like the weights" requirement forces a kv row to have length exactly `weight_running`. Evidence: `plan/codes.py:84-86` (`runs`: length == weight_running), `:94-101` (`for_weights`).
- Production ints settings: `weight_running = 2^28` (`functions/ints/small.py:41`, default `plan/equation.py:82`), `weight_tails = 2^20` (`equation.py:36`), weight rate bits 5 under SMALLEST (`equation.py:126`; default 2, `:81`), position bits 108 under SMALLEST (`equation.py:129`; default 115, `:35`). Rows are across the 8 cards, so a card holds 2^25 entries of each row.
- Planner-computed code (ESTIMATE, I ran `plan/codes.py` `for_weights`/`proof_bytes` locally on these settings; script `/tmp/costpc/scripts/shape.py`): **n = 2^32, t = 55** at rate bits 5 / 108 position bits; n = 2^31, t = 73 at rate bits 2 / 108 bits.
- In the batch program each kv stack contributes exactly one `given` (answers at 2 points, from the tie) and one `open` (t columns). MEASUREMENT on the toy's verifier program: `out/s2/t2/plan/proof.jsonl.thin` lines 5 and 9 (`given kv1/kv2`: rows 2, n 2^19, tails 4096, len 245,760) and lines 2914 and 2925 (`open kv1/kv2`: t = 23). Turn 3 adds a third pair. Each stack adds about 28–34 verifier lines (3,474 → 3,502 → 3,536 lines for turns 1–3).
- Maverick shape: L = 48, d_kv = 1024 (8 kv heads × 128). So **98,304 k,v entries per token**, and a 2^28 row holds about 2,731 tokens. A 1,000-token turn holds 9.83e7 entries = **0.37 of one row, padded to R = 1 row**. A merged stack of 2^k such turns has R = ⌈0.366 · 2^k⌉ rows: k = 0..3 → 1, 1, 2, 3; k = 4 → 6; 5 → 12; 6 → 24; 7 → 47; 8 → 94; 10 → 375.

## 1. Itemized cost of one extra stack opened in one batch

Notation: L_run = the row length (2^28), T = tails (2^20), R = rows a card, C = cards (8), n = code length, t = opened columns, E = real entries in the stack (≤ R · L_run).

### 1a. Prover work

| # | item | formula | scales with | evidence |
|-|-|-|-|-|
| P1 | two sum-checks per oracle (over columns, then places of a row) to bring its terms to one b | ~c · R · L_run field ops (≤ E if padding is skipped) | rows (f) | PROTOCOL.md:49 |
| P2 | row values v under b, committed in a sheet | R · C values | rows, tiny | PROTOCOL.md:49 |
| P3 | **running fold F of this stack**: F gains m·W. Kept rows fold **twice** | 2 · R · (L_run + T) for the accumulation; F itself has 2 · (L_run + T) elements | accumulation ∝ rows; **F's size fixed ∝ L_run** | PROTOCOL.md:47 ("fold twice"), :49; `plan/commitments.py:647` (`c.folds = 2 if c.keep`); planner price `FOLD_PRICE = 100` ps a folded element (`plan/codes.py:15`, used in `:127-151`) |
| P4 | **commit F** ("At the end F is committed"): 2 · (L_run + T) ≈ 5.4e8 elements go into the late sheets, which are encoded, hashed and opened, then fold into ever smaller sheets | encode+hash ∝ 2(L_run + T) · 2^rate_sheet | **fixed ∝ L_run** | PROTOCOL.md:49; PROTOCOL.md:129 ("the three running folds, a few openings of ever smaller sheets"). MEASUREMENT (toy): the late sheet grows by about 2 × (245,760 + 4,096) elements per kv stack: (16 × 38,912) → (22 × 39,936) → (24 × 47,104) per card on 2 cards for turns 1, 2, 3 (diff of the `.thin` programs) |
| P5 | **test F** at the t positions and at the outside points: weights (powers) on all of F's coefficients | (t + 2·2) · (L_run + T) field ops | **fixed ∝ t · L_run** | PROTOCOL.md:49; `plan/commitments.py:713-730` (`positions`, `test_tail`: powers over `col=c.length`) |
| P6 | **opened columns**: the prover keeps only the tree, not the code word, and computes the t columns again from the rows | t · E field×small-int ops (+ t · T for tails) | rows (f) | MACHINE.md:57 (`open`), :73 (`given`: "the prover computes the columns again"), :76 (`block`); `equation.py:79` (largest_code: "of a larger code word the prover holds only the tree") |
| P7 | Merkle tree of the stack (built at setup, not in the batch) | storage **64 B · n** if kept whole (n = 2^32 → ~275 GB a stack), or a cap plus re-hashing of the t subtrees at open | **fixed per stack ∝ n** | MACHINE.md:65 (leaves 64 n / cards bytes a card) |
| P8 | spent-randomness ledger | t tail coefficients a row per opening; T − r ≈ 1.04e6 allows ~19,000 openings at t = 55 | none (a bound, not a cost) | MACHINE.md:61, :77; `fp2-spike/cpu/commit.cpp:316-323` (`spend`) |
| P9 | verifier circuit (delegation) grows by the stack's lines | ~30 lines a stack (MEASUREMENT, toy) | fixed, small | PROTOCOL.md:131-140; `.thin` line counts above |

### 1b. Proof bytes

`plan/codes.py:116-125` (`proof_bytes`): **bytes = 32 + 16 · (t + points) · R · C / ways + 32 · E[siblings]**. Separately, P4's F adds rows to the late sheets' columns.

- Planner check against the toy (MEASUREMENT vs formula): `proof_bytes(n = 2^19, t = 23, R = 2, C = 2)` = **11,655 B**. The measured per-stack delta is t1 − plain1 = 1,995,106 − 1,977,122 = **17,984 B** (`out/s2/times.jsonl`), which is the opening plus the late-sheet growth. Consistent.
- Maverick shape, t = 55, n = 2^32 (ESTIMATE): **R = 1: 51,929 B, of which 44,633 B are a fixed Merkle-path part, plus 7,296 B per extra row a card.** Merged stacks: 2^2 → 59 KB, 2^4 → 88 KB, 2^6 → 220 KB, 2^8 → 730 KB, 2^10 → 2.78 MB. At t = 73, n = 2^31: 65.5 KB fixed-ish, +9.6 KB a row.
- Plus F's columns in the late sheets: 10–60 KB a stack (ESTIMATE; the toy's growth suggests ~6 KB at toy scale).
- So **bytes a stack opened ≈ 55–110 KB + 7.3 KB · (R − 1)**. MODEL: 0.05 / 0.3 / 1 MB a block opened. My estimate sits near the **low** case.

### 1c. Verifier work

- Merkle: about t · (log2 n − log2 t + 1) ≈ 55 × 27 ≈ 1,500 BLAKE2b compressions, plus hashing t columns of R · C · 16 B (MACHINE.md:57).
- The given answers and statement: ID | H(head; 9) | H(names; 9), and a head of 66 + 32(1 + C·total) bytes (MACHINE.md:68-69).
- About 30 lines and a few F-test lines in closed form.
- ESTIMATE: **v ≈ 2–10 ms a stack on one core.** MODEL: v = 5 / 20 / 100 ms. My estimate is around the low case.
- MEASUREMENT (toy): verify took 0.3 s at turns 1, 2 and 3 (0, 1 and 2 stacks read) (`out/s2/times.jsonl`). The per-stack verifier cost is below that resolution.

## 2. Numbers at Maverick shape (all ESTIMATE)

**Assumptions:**
- A1: the ints "fastest" setting: L_run = 2^28, T = 2^20, rate bits 5, n = 2^32, t = 55, C = 8.
- A2: the published rate is 3,680 tok/s/H100 with 344 requests of ~1,001 tokens a proof (guide/performance.md:9). So a batch is ≈ 11.7 s on 8 H100 ≈ **94 H100-s**.
- A3: Maverick's ~4e11 weights are one field element an entry (PROTOCOL.md:20), so ≈ 1,490 rows of 2^28. **All of them are read every batch.** So the per-row read cost must be ≤ 94/1,490 ≈ 0.063 H100-s, and realistically ≤ 0.03 (reading weights is part of the batch, not all of it).
- A4: H100 throughput for 128-bit field × small-int ops: 1e11–1e12 a second (not measured; bracketed by A3).
- A5: per-card ps prices from the planner's own model (`plan/codes.py:15`, `:127-151`).
- A6: PROTOCOL.md:49 says committing each weights oracle's fold separately "would cost over 10%, or another layout and 4 MB (format II)". With ~27 weight oracles (toy: 5; Maverick ≈ 24 trees at `layers_a_tree = 2` plus embedding, head, firsts), that implies **≳ 0.35 H100-s and ~150 KB for each extra committed fold of length ~2^28**. This is an upper anchor for P4, since a separate fold also pays its own tree and opening.

### g: fixed cost a stack opened a turn (does not depend on the stack's content)

| item | ESTIMATE (H100-s) |
|-|-|
| P3 F fold (2 · 100 ps · 2^25 a card · 8) | 0.01–0.05 |
| P4 commit F (5.4e8 elements into late sheets, their openings and smaller sheets; ~270 ps an element by the planner's woven price; ≤ A6 anchor) | 0.10–0.40 |
| P5 test F at t + 4 points ((t+4) · 2^28 ≈ 1.6e10 ops) | 0.015–0.15 |
| P1 sum-checks at full row width, if padding is not skipped | 0.003–0.03 |
| P9 circuit lines | < 0.005 |
| **g, kept tree (sum)** | **0.13–0.63, central ≈ 0.3** |
| P7 alternative: tree not kept, so a 2^32 code is re-encoded and hashed at each opening (e-scale) | +0.3–1.5 → **g ≈ 0.4–2** |

- **A 1,000-token turn's stack (R = 1)** opened in a batch: g ≈ 0.13–0.63 H100-s + one row's read (below) ≈ 0.14–0.66 H100-s, and ≈ 52–110 KB.
- **A merged stack of 2^k turns:** the same g, plus R(k) rows of read. For example, 2^6 turns: R = 24 → 0.12–0.72 H100-s of row reads + 0.22 MB of columns. Under Bentley–Saxe a turn opens pop(t) ≤ ⌊log2 t⌋ + 1 stacks, so the fixed part per turn is g · pop(t) ≈ 0.13–0.63 × (1 to ~11) H100-s.

### f: per-row / per-prefix-token read

- **Per row of 2^28:** P6 + P1 + P3-accumulation ≈ 55 · 2^28 ≈ 1.5e10 ops, giving **0.005–0.03 H100-s a row** (A3 caps it at 0.063). Bytes: **7.3 KB a row**.
- **Per prefix token per turn:** divide by 2,731 tokens a row: **≈ 1.8e-6 to 1.1e-5 H100-s ≈ 75b to 450b** (b = 2.448e-8). By op count alone (A4) the floor is ≈ 50b.
- **Comparison with the cost model (MODEL f = 0.1b / 1b / 10b):** **the estimate is 5–45× above the model's HIGH f.**
  - Relative to attention on the prefix at c_t = 1,000 (b · c_t = 2.45e-5 H100-s a prefix token), reading adds **≈ 5–45% to the attention-on-prefix term**.
  - That is not fatal, but the f range in `kv_levels` should be widened before the Flat Tax projection is trusted.
  - Bytes a prefix token: 16 · (t+2) · C · 98,304 / L_run ≈ 2.7 B, so P = 100K adds ≈ 0.27 MB a turn.
- **Caveat that may cut f by up to 4×:** Llama 4 Maverick attends only within an 8,192 chunk on 36 of 48 layers (spec/LIMITS.md:42). So prefix KV beyond 8K is needed for only 12 layers, if stacks are laid by layer group. Not modelled here.

## 3. Verdict

**g estimate ≈ 0.3 H100-s at Maverick shape (range 0.13–0.63 with kept trees; 0.4–2 if kv trees must be re-encoded at each opening); relative to the cost model: well above low (0.001) and central (0.01) by 13–60×, below high (1) by 1.6–8×. So the HIGH case g = 1 H100-s is plausible, not pessimistic, for the spike's layout (kv stacks laid like the weights with rows of 2^28). It becomes likely if per-stack trees can't be kept.**

Why: almost all of g is the stack's own running fold F, whose length is the row length (2^28 + 2^20, folded twice), not the stack's content. F is committed, folded and tested at t + 4 points on every turn that opens the stack.

**Design lever (ESTIMATE, not checked):** give kv stacks their own row length, sized to a turn, the way the safeguard stack has `second_running = 2^23` and its own rate (`equation.py:66-67`; `plan/commitments.py:213-221`).
- At L_kv = 2^23, items P3–P5 shrink 32×, to **g ≈ 0.004–0.02 H100-s ≈ the model's central case**.
- The cost is column bytes: about 85 B a prefix token a turn instead of 2.7 B (≈ 8.5 MB a turn at P = 100K), because column bytes ∝ entries / L_run.
- So L_kv trades prover g against proof bytes. It should be chosen with the byte budget (byte_price, `equation.py`) in mind.

Bytes a stack: ≈ 55–110 KB, the **low** case. Verifier a stack: ≈ 2–10 ms, **low** to central.

## 4. Costs per stack that do NOT shrink with merging

Merging lowers the number of stacks opened a turn (t → pop(t)). Everything below is paid once per stack opened (or per stack existing), whatever its size:

1. **F's commit, fold and test (P3–P5), ∝ L_run.** This is the bulk of g. Merging reduces how many are paid, not their unit size.
2. **Merkle-path bytes**, ≈ 44.6 KB a stack opened (`proof_bytes` with R → 0), and ~1,500 hashes for the verifier.
3. **Tree storage**, 64 B · n ≈ 275 GB a stack at n = 2^32 if kept whole (MACHINE.md:65). Per live stack, independent of content. Merging reduces live stacks to popcount, but each fresh turn stack still pays it.
4. **Padding a short stack to a full row.** A 1,000-token turn fills 37% of a 2^28 row, but commit (e) and tie encode the whole row and its 2^20 tails. Every leaf turn pays this, and merging only helps once 2^k · 0.37 ≥ 1 row.
5. **One-time proof (tie) a stack:** toy 131–132 KB a stack, MEASUREMENT `out/s2/times.jsonl` "tie". Paid for every new stack, merged ones included (part of e/h, not g).
6. **Header and statement absorption** (ID, H(head), H(names), frame) and ~30 verifier/circuit lines a stack. Small.

**What merging does not change:** column bytes and the per-row read work (P1, P6) stay ∝ total rows read = P_t. This matches B5's caveat (`fp2-B5/docs/B5-status.md`, "Cost caveat").

## 5. What a toy measurement would confirm or refute

The quantity to time is **the prover seconds and proof bytes added by one extra stack opened, with attention held fixed**, split into a fixed part and a per-row part.

- **Controlled pair, same plan except the stacks:** turn T with k stacks vs k + 1 stacks, where the extra stack is opened and constrained but masked out of attention (zero read tiles). Then b · pairs is unchanged.
  - Measure Δprove-seconds and Δbytes (the toy's `batch` bytes, and the prover's per-tag times for the tags of `open kvN`, the kv fold, and the late sheet that holds F).
  - Repeat with the extra stack at R = 1, 2, 4 rows a card. **Fit Δ = g0 + f_row · R.**
- **Prediction to refute (toy settings):**
  - The bytes part should match `proof_bytes(n = 2^19, t = 23, R, C = 2)` + ~2 · (L_run + T) late-sheet elements' columns: ≈ 11.7 KB + ~6 KB at R = 2.
  - The prover time's fixed part g0 should scale with the toy L_run (245,760), not with R.
  - Then repeat with a shorter kv row length: g0 should drop about in proportion.
  - **If g0 does not scale with L_run, the "g ∝ row length" conclusion is wrong.**
- **What is in the logs now (MEASUREMENT, toy, n = 1, test keys):**
  - Turn 1 (export kv1, no read): 160.0 s, 1,995,106 B.
  - Turn 2 (+ read kv1): 172.1 s, 2,023,522 B.
  - Turn 3 (+ read kv2): 204.7 s, 1,950,410 B.
  - plain1: 166.1 s, 1,977,122 B. plain2: 196.8 s, 2,002,266 B.
  - Source: `~/fp2-spike/out/s2/times.jsonl`.
  - These mix the stack cost with growing attention reads, and turn 3's program differs elsewhere (index/tape 1,408 vs 1,536 rows, other sheet shapes), which is why its proof is smaller. **They cannot separate g from f or b. They are not evidence for or against this estimate.**
  - The only clean per-stack signal is bytes: +17,984 B for the first stack vs plain1, consistent with the formula.

## 6. Criteria (lead's addendum)

- a. Itemized per-stack costs as formulas with file:line evidence (prover, bytes, verifier): **done** (§1).
- b. Which items shrink with merging and which are fixed per stack: **done** (§1 "scales with" column, §4).
- c. Numeric estimates labelled ESTIMATE, assumptions listed: **done** (§2, A1–A6). GPU throughput A4 is an unmeasured assumption, bracketed by the weights anchor A3.
- d. Verdict line: **done** (§3).
- e. The toy measurement that would confirm or refute it: **done** (§5). Running it is **not done** (read-only lane).
- **Unknown:**
  - whether a production KV layer would keep per-stack trees (P7);
  - the real H100 time of F's commit and test (no per-phase timings are published, only the PROTOCOL.md:49 "over 10%" anchor);
  - whether padding is skipped in the column sum-checks (P1).

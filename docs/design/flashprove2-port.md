# Porting KV-Prove's incremental layer to FlashProve 2

Node R2 of the review-1 plan. Covers review S2 and question Q7.

Source read: `flashprove-v2-upstream` at commit `c0b9013`, `VERSION` = `0.20.0`. Every path below is relative to that tree unless it starts with `paper/` or `kv-prove/`, which are in this repository. Line numbers are those of that commit.

## The short version

The paper says KV-Prove's incremental layer "applies directly atop FlashProve 2's bit-trace/checksum prover and holographic verifier stack" (`paper/sections/introduction.tex:22`), and that porting it eliminates both the 160–190× multi-turn overhead and the client-verification bottleneck (`discussion.tex:39,54`, `evaluation.tex:156`). The FlashProve 2 source does not support "directly". The port looks feasible in principle, and FlashProve 2 even has machinery that fits the problem well. But it needs a new kind of cross-proof commitment, new programs and indexes, and new Lean keeps. Nothing has been built or measured.

1. **In FlashProve 2, the K and V tensors are checksum-bound, never RS-encoded.** They are *prescribed* tables. Such a table is closed for good inside the stage of the batch that computes it, and only its syndromes are committed. A syndrome commitment cannot be reopened in a later proof, soundly or with hiding. So the KV boundary has to be *exported* into a commitment that outlives the batch, and that commitment is RS-encoded: either a binary root over GF(2^64) or a stack over p.
2. **The holographic index fixes the *program*, not the witness commitments.** Model and safeguard commitments enter each batch by name at proof time, so a per-turn KV commitment could enter the same way. What the index does fix is shape: sizes, the oracles, the layout. A KV-Prove turn changes shape with the prefix length and with the LSM block population, so it needs a family of indexes or padding to a fixed maximum shape.
3. **Obstacles.** Most are engineering. The one that needs new theory is the cross-proof KV commitment, with its soundness and hiding theorems in FlashProve 2's Lean framework. FlashProve 2's *copy / tie / link* and *twin* machinery is the natural starting point for it.
4. **Claims.** "Applies directly", "eliminates the 160–190× overhead" and "eliminates the client T_verify bottleneck completely" should all be downgraded. Suggested wording is in §4.

---

## 1. How FlashProve 2 commits a trace

### 1.1 Three kinds of committed object

FlashProve 2's protocol has three kinds of oracle, each with a different lifetime.

| object | encoding | lifetime | what goes in it | evidence |
|---|---|---|---|---|
| **Stack** (oracle over p = 2^128 − 9·2^32 + 1) | RS rows with encoding randomness, a pad and m out-of-domain *answers*, under a Merkle root | **across proofs**: model and safeguard commitments, and the public index | weights, safeguards; the index (no randomness) | `spec/PROTOCOL.md:5,43,45` |
| **Binary root** (RS over GF(2^64)) | 64 rows of an RS code, with encoding randomness but **no pad** ("the answers read the whole row") | **one proof** | *hashed* (free) tables laid as words; a stage's syndromes Y′ and the copies of queried places | `spec/PROTOCOL.md:54,76`; `GLOSSARY.md:60,71` |
| **Syndromes** (the "linear checksums") | Y′ = X·**A**′ + d′ for a fixed sparse parity-check matrix **A**; the *held* syndromes H = X·**A**″ + d″ are **never committed** | **one stage of one proof** | *prescribed* tables, which make up most of the trace | `spec/PROTOCOL.md:10,74,76`; `GLOSSARY.md:80,84` |

A *prescribed* table has "own constraints" that determine it uniquely from tensors fixed earlier (`spec/PROTOCOL.md:27`). A *hashed* table is free, and its reference is its committed bits (`spec/PROTOCOL.md:26`). Prescribed tables are "never committed in full, but [their] syndromes bind [them], and [they are] tested at queried places" (`spec/PROTOCOL.md:10`). This follows Reingold–Rothblum–Rothblum batch verification (`spec/PROTOCOL.md:74`; `CREDITS.md:33`). So the paper's "RRR16-inspired linear checksums (Y = XA)" (`paper/sections/background.tex:55`) is accurate in substance.

The paper's "≈93% of determined trace bits" figure could not be found anywhere in the repository. If it comes from the FlashProve 2 report, cite the report for that number specifically.

### 1.2 Where K and V sit

In the integer functions, **q, k and v are prescribed**: "Each lays a number in its one way … so all are prescribed. Hashed are the stream's code, o and the row words" (`functions/ints/FUNCTION.md:121,128`). The schedule note agrees: "In ints and exact only the stream, attention's output and a few words a token are hashed … a layer has about one stage, so its tables close in the stages of later layers" (`spec/PROTOCOL.md:129`).

So within one FlashProve 2 batch, **the per-layer K, V of past tokens are checksum-bound, not RS-encoded.** They exist only as syndromes under that stage's binary root A, plus copies of a few queried places.

### 1.3 Can a syndrome commitment be opened at a later turn?

**Not soundly, and not with hiding, without a new construction.** Three properties of the stage argument rule it out.

1. **It does not bind on its own.** The syndromes are deliberately "so wide that they fit for any bits". Binding holds only relative to a *reference*: "At most one matrix has the syndromes Y′ and is within e places of the reference" (`spec/PROTOCOL.md:74,76`). The reference of a prescribed table is defined by its own constraints over tensors fixed earlier *in the same proof* (`spec/PROTOCOL.md:27`). In a later proof, no such reference exists for the old K, V.
2. **Its soundness check is interactive and per-stage.** The check of a stage needs fresh λ, a fold u under root E, and *samples* of the held syndromes H, all within that stage (`spec/PROTOCOL.md:81`). H is never committed (`spec/PROTOCOL.md:76`; `GLOSSARY.md:84`), so a later proof has nothing to sample it against. The "why it works" argument closes inside the stage: "the queries meet one" (`spec/PROTOCOL.md:90`).
3. **The table is closed for good.** "A stage closes some tables for good", and "No term reaches a table after its step 3 but those of the stage's own tests" (`spec/PROTOCOL.md:74,88`).

Hiding fails too. The only Merkle-committed object of the stage is binary root A, and its encoding randomness hides exactly the positions opened in that proof (`GLOSSARY.md:71`; `spec/PROTOCOL.md:62`). Reopening it at later turns would spend randomness that nothing budgeted for. That is the same "zero-knowledge horizon trap" that KV-Prove's LSM re-blinding solves (`paper/sections/method.tex:63`), and FlashProve 2 has no such budget for per-proof roots.

**Consequence.** To carry KV across turns, the turn-t proof must additionally **commit its new K, V into an RS-encoded object that outlives the batch**, and prove it equal to the prescribed K, V tables at the queried places. This is the analogue of KV-Prove's existing cross-commitment opening between C_trace and C_KV (`paper/sections/method.tex:92`). Two natural carriers:

- **A binary root (GF(2^64))** kept beyond the batch. Encoding is cheap in that field (`spec/PROTOCOL.md:54`). But binary roots have no pad, and their randomness is sized for a single proof, so they would need a re-randomization scheme of their own.
- **A stack over p**, like the model commitment. This fits FlashProve 2's existing re-randomization machinery (§1.4), at the cost of RS encoding over a 128-bit field.

Either way, the KV boundary adds 2·L·d_kv RS-encoded entries per token that FlashProve 2 currently does not encode. For a Maverick shape this is on the order of 10^5 per token: 48 layers (`spec/HIDING.md:77`), 8 key heads of 128 (`functions/ints/FUNCTION.md:91`). That partly gives back FlashProve 2's checksum saving for exactly these tensors. The cost is per new token only, Θ(c) per turn, which is what KV-Prove promises. But it has not been measured.

### 1.4 What FlashProve 2 already has that fits

FlashProve 2 already solves "open one long-lived commitment in many proofs while keeping hiding", for weights.

- **First table, copy, tie.** A commitment has a *first table*, whose format is proved once, and a *copy*: "the same entries under fresh randomness and pads, [which] serves batches, each of which uses up t random coefficients a row". The *tie* proves that copy and first table agree (`spec/PROTOCOL.md:147`; `GLOSSARY.md:20`).
- **Links.** A *link* is a tie for a fresh copy, and their number is bounded (`spec/PROTOCOL.md:159`; `GLOSSARY.md:46`). A copy serves about 16,000 batches, and a new copy with its links took 12–42 minutes (`ARCHITECTURE.md:18`; `guide/performance.md:37`).
- **Twin.** A *twin* proves that one commitment's rows equal another's. It draws row weights, commits a folded row of entries and each stack's folded randomness and pad, and tests them against both trees (`spec/PROTOCOL.md:161`).

The copy budget is the analogue of KV-Prove's per-level mask budget r_ℓ (`paper/sections/method.tex:66`). The tie/link is the analogue of re-blinding. A twin-like proof is structurally close to KV-Prove's blinded merge identity p_M = p_L + α·p_R (`paper/sections/method.tex:67-74`).

A port should therefore probably **re-express LSM blocks as FlashProve 2 stacks with copies, and LSM merges as twin-like proofs**, rather than transplant KV-Prove's ZK-RS rows. KV-Prove's rows use rate-1/4 RS over Goldilocks with explicit mask symbols (`kv-prove/KVProve/ZKRS.lean:7`; `kv-prove/KVProve/LSMReblind.lean:58`), a different field and a different hiding argument from FlashProve 2's.

One difference matters. FlashProve 2's copy count is kept by the provider and is not checked by the verifier: "which only the provider can count" (`spec/PROTOCOL.md:147`); "safe only while its count is true" (`spec/LIMITS.md:57`). KV-Prove's r_ℓ budget is enforced by the protocol structure. Since hiding protects the prover, a provider-kept count is acceptable, but the paper's hiding statement would have to say so.

---

## 2. Holographic preprocessing

### 2.1 How it works

- The **index** is "a batch program's parity-check matrices and verifier circuit, committed in public, without randomness" (`GLOSSARY.md:21`). It is a sparse polynomial commitment: Spark with one-hot address digits (`spec/PROTOCOL.md:112`).
- "No challenge depends on the verifier's arithmetic, which so is one fixed **circuit**, and the prover proves it against the committed index" (`spec/PROTOCOL.md:12`). Up to the delegation point, the verifier's arithmetic is a fixed polynomial map of its inputs. The prover commits the wires and proves them against the index's one-hot address digits with masked and bare sum-checks (`spec/PROTOCOL.md:132-140`). The verifier itself runs only short final checks, and reads the index through an *index record*: root, a two-point sample and answers (`spec/PROTOCOL.md:155`).
- Keys are made once per computation: "Keys are made once for a computation, the index (preprocessing)" (`ARCHITECTURE.md:3,10`). The verifier key holds the verifier programs, late circuits, index records, spec and parameters (`spec/PROTOCOL.md:168`).

### 2.2 Does it assume a commitment fixed at preprocessing time?

**For the witness, no. For the program shape, yes.**

- The model and safeguard commitments are *not* in the index: "no commit key names a batch's index, slots or a key's length", and several keys share one model commitment (`spec/PROTOCOL.md:157`; `ARCHITECTURE.md:16`). A batch binds its commitments at proof time: "The batch begins with the program digest, the index's digest and sample, the layout, and the strings that name both commitments and their copies" (`spec/PROTOCOL.md:115`).
- What *is* fixed at index time: the matrices **A**, the circuit, and the layout and sizes of the batch program. Lengths are handled by a finite family of *length keys* (1K … 256K), and requests are padded up to the next one: "5K tokens cost 8K and 9K cost 16K" (`GLOSSARY.md:22`; `guide/performance.md:36`).

### 2.3 How a per-turn-changing KV commitment would interact

- **The commitment itself is unproblematic.** A turn's active KV roots, or their copies, could be named in the batch head the way the model and safeguard commitments are (`spec/PROTOCOL.md:115`). Nothing in the index needs to know them.
- **The shape is the problem.** The turn-t program reads the c new tokens plus popcount(t−1) active LSM blocks of differing sizes (`paper/sections/method.tex:60`), so each (c, prefix bucket, block configuration) is a different program with a different circuit and index. There are two options:
  - **Pad to a fixed maximum** number of levels with blank blocks. FlashProve 2 already has blank pages and regions in its hiding layer (`spec/HIDING.md:55,57`).
  - **Build a bounded family of indexes**, as length keys already are.

  Either way, every new index needs Lean's keep before the theorems apply: "These theorems hold of keys only once their schedules have passed Lean's checks" (`guide/what-is-proved.md:7`).
- **LSM merges** are a different program again, closer to a twin or commit proof. Twins and links have their own programs and no index (`spec/PROTOCOL.md:153,161`).
- **Client verify time** should stay near FlashProve 2's per-batch figure. Single-core verification is 0.3–0.9 s from 1K to 128K in `fastest` (`guide/performance.md:9`; `proved/README.md:23`). On top of that comes O(log t) block openings per turn, which are "lines in the clear" the verifier runs itself (`spec/PROTOCOL.md:132`), plus the client's session state. This is plausible but unmeasured.

---

## 3. What KV-Prove's incremental layer would need to change

| # | obstacle | evidence | fundamental or engineering |
|---|---|---|---|
| 1 | **The KV boundary must leave the syndrome world.** The turn-t batch must additionally RS-commit its new K, V and prove them equal to the prescribed tables at queried places, because syndromes cannot be reopened (§1.3). | `spec/PROTOCOL.md:10,74,76,88,90`; `functions/ints/FUNCTION.md:128` | **New construction**, likely sound: it is a cross-commitment equality like KV-Prove's existing C_trace ↔ C_KV binding. It needs a soundness proof in FlashProve 2's stage framework. |
| 2 | **Hiding has to be re-derived.** KV-Prove's argument uses ZK-RS mask symbols over Goldilocks; FlashProve 2 uses copies, pads, out-of-domain answers and a 2^-160-style per-copy accounting over p and GF(2^64). | `kv-prove/KVProve/ZKRS.lean:7`; `spec/PROTOCOL.md:45,147,188`; `guide/weight-hiding.md:30` | **New theory, probably tractable.** Map LSM levels to copies, re-blinding to ties or links, and merges to twin-like proofs (§1.4). This is the main research item. |
| 3 | **The program shape varies per turn.** Prefix bucket, active-block count and merge turns each need their own program and index, or padding to a maximum. | `spec/PROTOCOL.md:12,112,157`; `GLOSSARY.md:22` | Engineering, with a combinatorial blow-up to manage. Padding trades away part of the Θ(c) claim. |
| 4 | **Batching across sessions.** A FlashProve 2 proof covers a batch of 104–344 requests, and "one request … takes a whole batch, with filler … still reads all weights, counts as one of a copy's proofs". An incremental turn is c tokens of one session, and pre-action gating forbids waiting long for a batch. | `guide/performance.md:9-14,35`; `ARCHITECTURE.md` exception 12 | **Systems obstacle.** Either batch turns from many sessions, each with its own KV commitments in one proof, or pay a full batch per turn. This directly limits the speedup. |
| 5 | **Multi-card layout.** FlashProve 2 shards by cards and slots, with "an early and a late chunk on each card, with keys and values fetched ahead". KV blocks committed across turns must follow that layout or be re-laid. | `functions/menu/FUNCTION.md:78`; `spec/PROTOCOL.md:21,49` | Engineering. |
| 6 | **Long-context attention is a different argument.** Past 8K, bf16 uses "the chain", which "commits nothing for a pair of query and key", and a different function: a variant with a fast program that may refuse rows. Cross-turn attention against committed past KV must be written for each function. | `GLOSSARY.md:45,64`; `spec/LONG.md` | Engineering per function, possibly hard for the bf16 *far* variant. |
| 7 | **The integer semantics differ from v1.** The equivalence theorem relies on v1's clamped 12-bit K, V and absolute-RoPE projections (`paper/sections/introduction.tex:26`). FlashProve 2's ints use per-chunk RoPE in rotary layers, global layers with warmth-scaled late queries, and "segments" of keys. | `functions/ints/FUNCTION.md:74-79` | Engineering plus re-proof. Incremental equivalence must be re-established for FlashProve 2's eval, since the chunk and segment structure ties some terms to absolute position. |
| 8 | **Lean.** FlashProve 2's guarantees hold only for kept schedules and for the `proved/` verifier tied to Lean's. KV-Prove's Lean is a separate development on v1. | `guide/what-is-proved.md:7`; `proved/README.md:3`; `ARCHITECTURE.md` exception 11 | Engineering, but large: new schedules, keeps, and an extension of the Aeneas-verified verifier. |
| 9 | **Fields.** KV-Prove works over Goldilocks (2^64 − 2^32 + 1); FlashProve 2 works over p = 2^128 − 9·2^32 + 1 and GF(2^128). | `kv-prove/KVProve/Crypto.lean:25`; `spec/PROTOCOL.md:5,54` | Engineering. Soundness bounds must be recomputed. |

None of these looks like a proof that the port is impossible. Obstacles 1 and 2 are the open research questions. Obstacle 4 is the one that most limits the claimed end-to-end gain.

---

## 4. Which paper claims are supportable

### 4.1 The facts about FlashProve 2

| paper claim | status | evidence |
|---|---|---|
| 3,680 tok/s/H100 (`introduction.tex:9`, `discussion.tex:39`) | Correct, but needs a qualifier: it is `fastest` *under the published PRF key, which hides no weights*. The hiding `hidden` spec is 2,900. | `guide/performance.md:9-10,24` |
| 0.3–0.6 s at 1K, 0.7–0.9 s at 128K, single core (`background.tex:56`, `evaluation.tex:155`) | Roughly right. 1K: 0.3 s (`fastest`, `hidden`), 0.6 s (bf16). 16K–128K: 0.3–0.9 s (`fastest`), 0.3–0.7 s (`hidden`), 0.9–1.3 s (long bf16) on v4, one core. Suggest "0.3–0.9 s on one core up to 128K". | `guide/performance.md:9-14`; `proved/README.md:21-32` |
| 160–190× on long agent sessions | Supported, with the source of the range named: 163× measured (187× against counted serving time) on 133 made-up turns up to 123K, scaled to about 190 against fresh vLLM draws. The same page attributes it to history being re-proved *and* to length-key padding and prover starts. | `guide/performance.md:36` |
| Rust/WASM verifier translated into Lean via Aeneas | Supported. | `proved/README.md:3,11,46-49` |
| ≈93% of trace bits avoid RS encoding | Not found in the repository. Cite the report for it, or drop the number. | (search of all `*.md`) |

### 4.2 Claims about KV-Prove on FlashProve 2

| claim | verdict |
|---|---|
| "applies directly atop FlashProve 2's … stack" (`introduction.tex:22`) | **Unsupported.** K, V are syndrome-bound in FlashProve 2, and the boundary needs a new cross-proof commitment (§1.3). |
| "orthogonal to FlashProve 2's static-window protocol upgrades" (`introduction.tex:31`) | **Partly.** It is orthogonal to the prover speedups and holography. It is *not* orthogonal to the checksum commitments, which are exactly where K, V live. |
| "directly attacks both … 160–190× … and the client verification bottleneck" (`discussion.tex:39`) | Fine as an *expectation* about the history-re-proving component. Not fine as a claim about the whole overhead. FlashProve 2's base prover overhead is 2.8–5.2× (`fastest`) to 12–22× (bf16) over vLLM prefill (`guide/performance.md:9-12`), padding to length keys remains, and per-turn batching (obstacle 4) is unsolved. |
| "offers a direct path to eliminating both …" (`discussion.tex:54`) | **Unsupported** as worded. |
| "Pairing … with FlashProve 2's holographic verifier therefore eliminates the client-side T_verify bottleneck completely" (`evaluation.tex:156`) | **Unsupported.** FlashProve 2's holography removes the bottleneck for FlashProve 2's own batches. A holographic KV-Prove turn has not been built, and adds O(log t) openings and per-shape indexes. |

### 4.3 Suggested exact wording

For owner P6 (background) and P7 (introduction and discussion), per the plan's file ownership.

- **`introduction.tex:22`** — replace "and because our incremental KV-cache + LSM re-blinding layer operates strictly at the cross-turn state boundary, it applies directly atop \FlashProve{}~2's bit-trace/checksum prover and holographic verifier stack" with:
  > We expect the incremental layer to port to \FlashProve{}~2~\cite{flashprove2_2026}, but not directly: \FlashProve{}~2 binds $K$ and $V$ only by per-stage syndromes, which cannot be reopened in a later proof, so the cross-turn boundary needs a new commitment that outlives a batch (\S\ref{sec:discussion}).
- **`introduction.tex:31`** — replace "orthogonal to \FlashProve{}~2's static-window protocol upgrades" with:
  > complementary to \FlashProve{}~2's prover speedups and holographic verification, though it interacts with its checksum commitments
- **`discussion.tex:39`** — replace the sentence with:
  > Porting this layer to \FlashProve{}~2~\cite{flashprove2_2026} is future work. We expect it to remove the history re-proving component of the $160$--$190\times$ overhead that \FlashProve{}~2 reports for long agent sessions, though not its base per-token prover overhead or its padding to length keys. The open issues are (i)~committing each turn's new $(K,V)$, which \FlashProve{}~2 binds only by per-stage syndromes, into an RS-encoded commitment that outlives the batch, for which \FlashProve{}~2's copy/tie/link and twin proofs are natural building blocks for LSM re-blinding and merging; (ii)~re-deriving hiding in \FlashProve{}~2's copy-based accounting; (iii)~indexes for per-turn program shapes; and (iv)~batching turns of many sessions into one proof.
- **`discussion.tex:54`** — replace "offers a direct path to eliminating both the $160$--$190\times$ multi-turn agentic proving blowup and the client verification bottleneck" with:
  > is a promising route to reducing the multi-turn proving overhead, while \FlashProve{}~2's holographic verifier addresses client verification
- **`evaluation.tex:156`** — replace with:
  > Holographic verification of this kind should carry over to incremental turns, but we have not built or measured it. Each turn would add $O(\log t)$ KV block openings and require indexes for per-turn program shapes.
- **`background.tex:55`** — keep the RRR16 description, but attribute "$\approx 93\%$" to the report explicitly, or drop the number.
- **`introduction.tex:9` and `discussion.tex:39`** — after "$3{,}680$ tok/s/H100" add "(non-hiding \texttt{fastest} spec; $2{,}900$ for the hiding \texttt{hidden} spec)".

---

## 5. What this analysis could not determine

- **The cost of exporting K, V.** Whether adding an RS commitment of new K, V per turn, plus the equality proof, eats a significant share of FlashProve 2's speed. This needs a prototype; it was not estimated beyond the entry count.
- **Whether the cross-commitment equality composes with FlashProve 2's stage argument** without a new Lean-level error term. Prescribed tables speak of the *decoded matrix*, not the bits (`spec/PROTOCOL.md:56,76`), so the equality would hold up to e places unless it is tied in at the stage's queried places. Whether that is enough for incremental equivalence is not settled.
- **Whether FlashProve 2's copy-based hiding bound** (`guide/weight-hiding.md:30`; `lean/CARDS.md:69`) extends to commitments created *during* proofs, rather than at setup.
- **How many indexes a padded LSM design needs** in practice, and whether their keeps are affordable.
- **The ≈93% figure and the "≈30× static prover speedup"** in `introduction.tex:9` were not checked against the report itself. Only the repository was read.

# L4: incremental turn ≡ joined eval, mechanized against FlashProve 2's `eval`

- **Node:** L4 of `~/communication/agent-review/PLAN-FP2-DAG.md` (also design §9 R5, F1 §1.3).
- **Base:** FlashProve 2 0.20.0 at `c0b9013`, the copy `~/zk-inference/fp2-lean-L4`. Upstream is unmodified.
- **New file:** `KL/TurnEquiv.lean` (316 lines). It imports `KL.EvalRunTransformer`. No existing file was edited.
- **Status:**
  - The whole file is proved. It has no `sorry` and no new axioms: every theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.
  - It builds without warnings.

## 1. What is position-relative in `eval` (int_transformer, `KL/EvalTransformer.lean`)

Every position rule reads the **absolute** index t of the text:

| Rule | Where | Form |
|-|-|-|
| RoPE | `rotate angles t`, `RoPE.angles` | angle table at t (mod period) |
| Chunked mask | `Attention.mix` | `t₀ = t - t % N`, reads keys t₀..t |
| Blockwise softmax | `Softmax.weights` | rule applies iff `B.chunk ≤ t` |
| Temperature | `Attention.query`, `LogPosition.at t` | factor at `(t+o)/n` |
| First row | `Attention.key/value` | k, v = `firstK`/`firstV` iff `t = 0`, whatever the token |
| Saturation | `clampsCount t` | clamps count iff `0 < t` |

- The only other dependence on the text is `X.size` in `RoPE.angles`. `rotate` never reads it (upstream `RoPE.rotate_size`).
- Attention at t reads keys and values at positions ≤ t only. Upstream's `Transformer.causal` already proves this.
- The "start-token check" and the 32-alignment of R5 are **not** in `eval`. They belong to constraints, circuits and keys.

**Consequence:** if the turn is evaluated at absolute positions P, P+1, …, and the prefix's k, v rows are supplied below P, then equivalence holds **with no side condition**:
- no 32-alignment;
- no bound on P (≤ 8191 is not needed);
- it also holds when the mask chunk starts inside the prefix, which is read from the cache.

R5's alignment and length limits remain conditions of the *circuit/key* layer (B1, L1). They are not conditions of the semantics.

## 2. Definitions added (namespace `KL.Eval.Transformer`)

- `KV`: the k and v rows of one block, as functions of the absolute position.
- `blockKV E b X`: the rows that block `b` computes on its inputs `X`. Feed-forward blocks give `default`.
- `kvOf N text i`: the KV cache of a text after i layers, one entry per block of `(N.layers.take i).flatten`, read off the plain eval (`Network.step`).
- `placed P X`: the turn's rows at absolute positions, so that row t holds turn row t − P.
- `turnKeys`, `turnValues`: the cache below P, and the turn's own k, v at absolute positions from P.
- `attnTurn A W E P C X`: attention on a turn. It uses the same formulas as `Attention.apply`, with query, RoPE, temperature, mask and softmax at `P + i`, and keys/values from `turnKeys`/`turnValues`. It returns the turn's rows and the extended cache.
- `turnBlock`, `turnBlocks`: per-block and per-list steps, with saturation by absolute position (`clampsCount (P+i)`).
- **`evalTurn N P cache turn i`**: the first i layers on the turn's tokens, read against `cache`. It returns the turn's streams (local j means absolute P + j) and the extended cache.
- `turnTap`: the input of layer i at local j (cf. `Network.tapped`), with the final normalization's saturation at P + j.

## 3. Theorems proved

```lean
-- streams and new KV rows
theorem evalTurn_eq (N : Network scheme) (pre turn : List ℕ) (i : ℕ) :
    (∀ j, (evalTurn N pre.length (kvOf N pre i) turn i).1 j =
        N.streams (pre ++ turn) i (pre.length + j)) ∧
      (evalTurn N pre.length (kvOf N pre i) turn i).2 = kvOf N (pre ++ turn) i

-- outputs: every tap (activations, logits input, saturation) of every text ending in the turn
theorem tap_eq_turnTap (N) (greatest : ℕ) (pre turn : List ℕ) (i j : ℕ) (hj : j < turn.length) :
    N.tap greatest (pre ++ turn.take (j + 1)) i =
      turnTap N greatest pre.length (kvOf N pre i) turn i j

-- the run (logits, saturation bit, activations) on pre ++ turn[0..j]
theorem run_eq_turn (N) (greatest : ℕ) (pre turn : List ℕ) (j : ℕ) (hj : j < turn.length) :
    let L := N.layers.length
    (N.run greatest).logits (pre ++ turn.take (j + 1)) =
        scheme.logits N.ends (turnTap N greatest pre.length (kvOf N pre L) turn L j).1 ∧
      (N.run greatest).saturated (pre ++ turn.take (j + 1)) =
        (turnTap N greatest pre.length (kvOf N pre L) turn L j).2 ∧
      ∀ i, (N.run greatest).activation (pre ++ turn.take (j + 1)) i =
        scheme.activation (turnTap N greatest pre.length (kvOf N pre i) turn i j).1
```

**How to read them.**
- The cache that the turn is given is `kvOf N pre i`, which is **the same eval run on the prefix alone**.
- The returned cache is *equal* (`=`, as functions on all positions) to the joined text's cache. That covers both:
  - the prefix rows below P (`kvOf_prefix`, by causality);
  - the new rows from P on.
- So the theorem chains over turns. Turn t+1's cache input is turn t's output, and that output equals `kvOf` of the joined history.

**Supporting lemmas.**
- The general form `turnBlocks_eq` takes any cache that `Agree`s with the joined cache below P, and any turn state with `s' i = s (P+i)`.
- `kvOf_prefix`: the prefix's cache agrees with the joined cache below P. The proof uses upstream `Network.step_causal` and `Transformer.causal`.
- `applyTurn_eq`, `turnBlock_eq`: per-block equalities.

**Position 0 (supports design R3).**
- `blockKV_zero`: the cache row at position 0 is the same for every text, because it is `firstK`/`firstV` rotated at 0.
- So row 0 can always be taken from the weights and never exported.

## 4. Counterexample: request-relative turns

A **request-relative** turn would be the plain eval of `turn` alone (`N.streams turn`, positions from 0), even with the cache spliced in. It is **not** the joined eval when `P > 0`. Local position 0 of the turn is absolute position P.

- **Key and value.** `relative_key_zero` proves `A.key W a X 0 = A.key W a Y 0`: the key at relative 0 is `round(σ^k R_0 firstK)` whatever the token. In the joined text, position P > 0 has key `round(σ^k R_P W^k F_P)`. That depends on the token and on `R_P`. The value at relative 0 is likewise `firstV`.
- **The other rules.** RoPE (`R_j` vs `R_{P+j}`), the chunk start (`j - j%N` vs `(P+j) - (P+j)%N`), the blockwise rule (`B.chunk ≤ j`), the temperature `ν_j`, and `clampsCount 0 = false` all read j instead of P + j.

Each of these is a function of the position alone. Any weights for which they differ give a different reply. The theorem is therefore stated for the corrected, absolute-position semantics (`evalTurn`), as R5 requires.

## 5. Gaps and scope

- **The theorem is about `eval` only.** It does not claim that a circuit, key or description computes `evalTurn`. That is L1 (the `lean/KL` eval, keep and IOP extension), and R5's 32-alignment and ≤ 8191 limits live there.
- **The scheme is int_transformer** (`KL.Eval.Transformer.scheme`), as asked. The bf16, general and hybrid schemes are not covered. Hybrid and bf16 include Mamba/conv state, which needs a recurrent state cache instead of k, v rows. That is separate work.
- **`evalTurn` is a new definition beside `eval`.** It is not yet the semantics that F1's piggyback route would add to `Eval.IsValid…` (`ConstraintValues.history`). When that lands, the link is `run_eq_turn`, with the history field instantiated as `kvOf N pre L`.
- **The cache carries every block's rows, including position 0.** `blockKV_zero` shows that row 0 is text-independent, so dropping it from the export is sound. The variant that never stores it is not formalized.

## 6. Build

There is no `.lake` in upstream, so it was set up fresh in the copy:

```
cp -a ~/zk-inference/flashprove-v2-upstream/lean ~/zk-inference/fp2-lean-L4
cd ~/zk-inference/fp2-lean-L4
elan toolchain install leanprover/lean4:v4.33.1
lake exe cache get                                   # Mathlib 0df444a oleans
LEAN_NUM_THREADS=4 lake build KL.EvalRunTransformer  # 8742 jobs, 6m51s wall, this host
LEAN_NUM_THREADS=4 lake build KL.TurnEquiv           # Build completed successfully (8743 jobs)
lake env lean KL/TurnEquiv.lean                      # ~10 s, no errors, no warnings
```

`#print axioms` for `evalTurn_eq`, `tap_eq_turnTap`, `run_eq_turn`, `blockKV_zero` and `relative_key_zero` gives `[propext, Classical.choice, Quot.sound]`. The only build warning is upstream's own (`KL/EvalKit.lean:104`, exponent threshold). The ThinkPad was not used.

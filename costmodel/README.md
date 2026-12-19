# Cost model for KV-Prove on FlashProve 2 (lane CM)

Three kinds of statement live here. Each is labelled, and none is presented as another:

| label | what it is | where |
|---|---|---|
| **MODEL** | an analytical count of proof work in abstract unit costs; theorems are *about the model* | `lean/KVCost/Session.lean`, `model.py` |
| **MEASUREMENT** | wall times / sizes from the FP2 spike (toy, CPU) | `data/spike/`, `out/calibration.md` |
| **PROJECTION** | the model on unit costs fitted to FP2's *published* full-size rates plus *assumed* KV constants | `out/projection.md` |

Lesson carried over from `paper/CLAIMS.md` (S17, A17, I9): a `by decide` on calibrated model constants
was once presented as a machine-checked bound on the system ("80 GB wall"). Nothing here does that: the
Lean module never instantiates unit costs, and projections are printed as projections.

## The model (one session of N turns, turn t appends c_t tokens, prefix P_t = c_0 + … + c_{t-1})

| term | incremental (KV-Prove v1) turn t | re-prove turn t | post-hoc (once) |
|---|---|---|---|
| fixed per batch | F | F | F |
| token-local trace | a·c_t | a·P_{t+1} | a·P_N |
| attention (causal pairs) | b·(c_t·P_t + tri c_t) | b·tri P_{t+1} | b·tri P_N |
| KV export | e·c_t (e covers 2·L·d_kv entries) | — | — |
| KV read | f·P_t | — | — |
| per KV stack opened | g·t | — | — |
| verifier | V0 + v·t | V0 | V0 |

`tri n = n(n+1)/2`. Proved in Lean (Mathlib-free, core `grind`/`omega`, no `sorry`, standard axioms):
`attn_telescope`, `inc_eq_postHoc_add_tax`, `postHoc_le_inc`, `postHoc_lt_inc`, `reprove_turn_decomp`,
`reprove_session_decomp`, `inc_turn_lt_reprove`, `inc_turn_lt_reprove_iff`, `first_turn`,
`inc_session_lt_reprove`, `const_turn_crossover`, `const_session_crossover`, `trace_ratio_const`,
`reproveAttn_closed`, `attn_ratio_const_exact`, `attn_ratio_lower`, `attn_ratio_upper`,
`paper_attn_ratio_formula_wrong`, `kv_session_const`, `read_le_prefix_attn`, `ver_session_const`
(+ helpers `two_tri`, `tri_add`, `pre_succ`, `pre_cst`, `two_sumTo_id`).

**Correction to the paper draft §5 (`wt-paper2/paper2/main.tex`, "Ratios").** The attention ratio is
not Σt²/Σ(t−½) = (N+1)(2N+1)/(3N): re-proving turn t costs b(tc)²/2, so the ratio is
(N+1)(2N+1)/(6N) ≈ N/3, exactly bracketed by `attn_ratio_lower`/`attn_ratio_upper`
(within a factor 1 + 1/(2c)). At N = 1 the draft's formula gives 2 where the true ratio is 1
(`paper_attn_ratio_formula_wrong`). The trace ratio (N+1)/2 is right (`trace_ratio_const`).

## Run

```
python3 calibrate.py        # MEASUREMENT + fit -> out/calibration.{md,json}
python3 project.py          # PROJECTION        -> out/projection.{md,json}
python3 tests/test_model.py # model.py == Lean identities, numerically
cd lean && LEAN_NUM_THREADS=4 lake build
```

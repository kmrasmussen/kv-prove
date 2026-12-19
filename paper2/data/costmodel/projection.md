# PROJECTION: KV-Prove on FlashProve 2 at Maverick scale

**Label: PROJECTION.** The cost model (`costmodel/model.py` = `costmodel/lean/KVCost/Session.lean`) evaluated on unit costs FITTED to FlashProve 2's published full-size rates (`flashprove-v2-upstream@c0b9013 guide/performance.md` lines 71, 87, 97) and ASSUMED ranges for the KV terms (never measured at full size). KV-Prove itself has run only as a CPU toy. Units: H100-seconds of proving (wall seconds on one 8xH100 node = H100-s / 8).

## Assumptions

1. **Cross-session batching**: turns share full FP2 batches (F = 0, batch overhead amortised as in the published rates). v1 does *not* do this; a lone turn pays a whole batch.
2. **Trace a** per new token: low = 1K-key rate minus its attention (`a_short`); central/high = intercept of the long-key fit (`a_long`). Incremental programs for a c-token turn over a long key span do not exist; their per-token cost is bracketed, not known.
3. **Attention b** per causal pair: slope of 1/rate vs (l+1)/2 over keys 16K–256K (residuals below).
4. **KV export e, read f, stacks g, verifier v, bytes**: ASSUMED ranges (`kv_levels` docstring). low/central/high.
5. **Re-prove and post-hoc** are given two ways: the same model (a_long, b), and FP2's published per-key rates directly (padded = pays the whole key; packed = pays own tokens). No FP2 key exists past 256K (fastest) / 128K (hidden): 'no key'.
6. Full attention in all 48 layers, as FP2 proves it up to its keys (known-limits.md 18). Verifier base 0.3 s/proof (published, one core, 1K); past 8K published 0.3–2.2 s.
7. v1 caps a session at 8,191 positions (design R5); these sessions are 100K–200K tokens, so this is a projection for a full-size successor, not for v1.

## Spec `fastest` (Maverick)

Fitted: a_short = 2.585e-04, a_long = 7.272e-04 H100-s/token, b = 2.448e-08 H100-s/pair. Long-key fit residuals: 16K -4%, 32K +3%, 64K +3%, 128K +0%, 256K -3%; at short keys the same line is off by 1K +173%, 2K +140%, 4K +94%, 8K +35% (a regime change at 8K→16K), hence the a bracket.

### A: 100 turns x 1,000 tokens (100,000 tokens)

| per session, H100-hours | low | central | high |
|---|---|---|---|
| **incremental (KV-Prove)** | 0.043 | 0.069 | 1.4 |
| of which KV export / read / stacks (H100-**seconds**) | 0.258 / 0.012 / 5.0 | 2.9 / 0.121 / 49.5 | 18.2 / 1.2 / 4,950 |
| re-prove each turn (model) | 1.5 | 2.2 | 2.2 |
| post-hoc once (model) | 0.041 | 0.054 | 0.054 |
| re-prove each turn (FP2 rates, padded / packed) | 4.1 / 2.7 | | |
| post-hoc once (FP2 rates, padded / packed) | 0.085 / 0.065 | | |

| per turn, H100-s | turn 1 | turn 10 | turn 50 | turn 100 |
|---|---|---|---|---|
| incremental, central | 0.769 | 1.1 | 2.5 | 4.2 |
| incremental, low–high | 0.273–0.921 | 0.503–10.1 | 1.5–51.1 | 2.8–102 |
| re-prove (FP2 rates, padded) | 0.278 | 15.9 | 97.1 | 305 |

Verifier (model, one core): turn 100 0.795–10.2 s (central 2.3); session 54.8–525 s vs post-hoc 0.3–2.2 s once. Proof bytes beyond FP2 at turn 100: 5.1–102 MB (FP2 batch proof itself 23–47 MB).

Crossover vs re-proving (exact model criterion, Lean `inc_turn_lt_reprove_iff`): incremental turn strictly cheaper low: from turn 2, central: from turn 2, high: from turn 24. Closed-form sufficient bound (Lean `const_turn_crossover`, central): from turn 2; session (`const_session_crossover`): from 2 turns.

### B: 100 turns x 2,000 tokens (200,000 tokens)

| per session, H100-hours | low | central | high |
|---|---|---|---|
| **incremental (KV-Prove)** | 0.152 | 0.192 | 1.6 |
| of which KV export / read / stacks (H100-**seconds**) | 0.517 / 0.024 / 5.0 | 5.8 / 0.242 / 49.5 | 36.4 / 2.4 / 4,950 |
| re-prove each turn (model) | 5.3 | 6.6 | 6.6 |
| post-hoc once (model) | 0.150 | 0.176 | 0.176 |
| re-prove each turn (FP2 rates, padded / packed) | 13.6 / 9.0 | | |
| post-hoc once (FP2 rates, padded / packed) | 0.295 / 0.225 | | |

| per turn, H100-s | turn 1 | turn 10 | turn 50 | turn 100 |
|---|---|---|---|---|
| incremental, central | 1.6 | 2.5 | 6.9 | 12.3 |
| incremental, low–high | 0.571–1.9 | 1.5–11.8 | 5.4–55.7 | 10.4–111 |
| re-prove (FP2 rates, padded) | 0.642 | 35.8 | 305 | 1,061 |

Verifier (model, one core): turn 100 0.795–10.2 s (central 2.3); session 54.8–525 s vs post-hoc 0.3–2.2 s once. Proof bytes beyond FP2 at turn 100: 5.1–102 MB (FP2 batch proof itself 23–47 MB).

Crossover vs re-proving (exact model criterion, Lean `inc_turn_lt_reprove_iff`): incremental turn strictly cheaper low: from turn 2, central: from turn 2, high: from turn 2. Closed-form sufficient bound (Lean `const_turn_crossover`, central): from turn 2; session (`const_session_crossover`): from 2 turns.

### C: agent, 20,000-token first turn then 99 x 800 (99,200 tokens)

| per session, H100-hours | low | central | high |
|---|---|---|---|
| **incremental (KV-Prove)** | 0.042 | 0.068 | 1.4 |
| of which KV export / read / stacks (H100-**seconds**) | 0.256 / 0.014 / 5.0 | 2.9 / 0.143 / 49.5 | 18.0 / 1.4 / 4,950 |
| re-prove each turn (model) | 1.8 | 2.6 | 2.6 |
| post-hoc once (model) | 0.041 | 0.053 | 0.053 |
| re-prove each turn (FP2 rates, padded / packed) | 4.9 / 3.2 | | |
| post-hoc once (FP2 rates, padded / packed) | 0.085 / 0.064 | | |

| per turn, H100-s | turn 1 | turn 10 | turn 50 | turn 100 |
|---|---|---|---|---|
| incremental, central | 20.0 | 1.2 | 2.2 | 3.5 |
| incremental, low–high | 10.1–23.1 | 0.743–10.3 | 1.4–50.9 | 2.2–102 |
| re-prove (FP2 rates, padded) | 35.8 | 35.8 | 97.1 | 305 |

Verifier (model, one core): turn 100 0.795–10.2 s (central 2.3); session 54.8–525 s vs post-hoc 0.3–2.2 s once. Proof bytes beyond FP2 at turn 100: 5.1–102 MB (FP2 batch proof itself 23–47 MB).

Crossover vs re-proving (exact model criterion, Lean `inc_turn_lt_reprove_iff`): incremental turn strictly cheaper low: from turn 2, central: from turn 2, high: from turn 2.

## Spec `hidden` (Maverick)

Fitted: a_short = 3.390e-04, a_long = 1.010e-03 H100-s/token, b = 3.048e-08 H100-s/pair. Long-key fit residuals: 16K -4%, 32K +4%, 64K +3%, 128K -3%; at short keys the same line is off by 1K +189%, 4K +103%, 8K +47% (a regime change at 8K→16K), hence the a bracket.

### A: 100 turns x 1,000 tokens (100,000 tokens)

| per session, H100-hours | low | central | high |
|---|---|---|---|
| **incremental (KV-Prove)** | 0.053 | 0.085 | 1.5 |
| of which KV export / read / stacks (H100-**seconds**) | 0.339 / 0.015 / 5.0 | 4.0 / 0.151 / 49.5 | 25.2 / 1.5 / 4,950 |
| re-prove each turn (model) | 1.9 | 2.8 | 2.8 |
| post-hoc once (model) | 0.052 | 0.070 | 0.070 |
| re-prove each turn (FP2 rates, padded / packed) | 5.4 / 3.6 | | |
| post-hoc once (FP2 rates, padded / packed) | 0.113 / 0.087 | | |

| per turn, H100-s | turn 1 | turn 10 | turn 50 | turn 100 |
|---|---|---|---|---|
| incremental, central | 1.1 | 1.4 | 3.1 | 5.1 |
| incremental, low–high | 0.358–1.3 | 0.641–10.6 | 1.9–51.8 | 3.5–103 |
| re-prove (FP2 rates, padded) | 0.363 | 21.5 | 127 | 408 |

Verifier (model, one core): turn 100 0.795–10.2 s (central 2.3); session 54.8–525 s vs post-hoc 0.3–2.2 s once. Proof bytes beyond FP2 at turn 100: 5.1–102 MB (FP2 batch proof itself 23–47 MB).

Crossover vs re-proving (exact model criterion, Lean `inc_turn_lt_reprove_iff`): incremental turn strictly cheaper low: from turn 2, central: from turn 2, high: from turn 5. Closed-form sufficient bound (Lean `const_turn_crossover`, central): from turn 2; session (`const_session_crossover`): from 2 turns.

### B: 100 turns x 2,000 tokens (200,000 tokens)

| per session, H100-hours | low | central | high |
|---|---|---|---|
| **incremental (KV-Prove)** | 0.190 | 0.241 | 1.6 |
| of which KV export / read / stacks (H100-**seconds**) | 0.678 / 0.030 / 5.0 | 8.1 / 0.302 / 49.5 | 50.5 / 3.0 / 4,950 |
| re-prove each turn (model) | 6.7 | 8.6 | 8.6 |
| post-hoc once (model) | 0.188 | 0.225 | 0.225 |
| re-prove each turn (FP2 rates, padded / packed) | no key / no key | | |
| post-hoc once (FP2 rates, padded / packed) | no key / no key | | |

Re-proving has an FP2 key for only the first 65 of 100 turns; post-hoc has none past the largest key.

| per turn, H100-s | turn 1 | turn 10 | turn 50 | turn 100 |
|---|---|---|---|---|
| incremental, central | 2.2 | 3.3 | 8.6 | 15.2 |
| incremental, low–high | 0.746–2.6 | 1.9–12.7 | 6.8–57.6 | 12.9–114 |
| re-prove (FP2 rates, padded) | 2.2 | 47.7 | 408 | no key |

Verifier (model, one core): turn 100 0.795–10.2 s (central 2.3); session 54.8–525 s vs post-hoc 0.3–2.2 s once. Proof bytes beyond FP2 at turn 100: 5.1–102 MB (FP2 batch proof itself 23–47 MB).

Crossover vs re-proving (exact model criterion, Lean `inc_turn_lt_reprove_iff`): incremental turn strictly cheaper low: from turn 2, central: from turn 2, high: from turn 2. Closed-form sufficient bound (Lean `const_turn_crossover`, central): from turn 2; session (`const_session_crossover`): from 2 turns.

### C: agent, 20,000-token first turn then 99 x 800 (99,200 tokens)

| per session, H100-hours | low | central | high |
|---|---|---|---|
| **incremental (KV-Prove)** | 0.052 | 0.084 | 1.5 |
| of which KV export / read / stacks (H100-**seconds**) | 0.336 / 0.018 / 5.0 | 4.0 / 0.179 / 49.5 | 25.0 / 1.8 / 4,950 |
| re-prove each turn (model) | 2.3 | 3.4 | 3.4 |
| post-hoc once (model) | 0.051 | 0.069 | 0.069 |
| re-prove each turn (FP2 rates, padded / packed) | 6.5 / 4.3 | | |
| post-hoc once (FP2 rates, padded / packed) | 0.113 / 0.086 | | |

| per turn, H100-s | turn 1 | turn 10 | turn 50 | turn 100 |
|---|---|---|---|---|
| incremental, central | 27.1 | 1.6 | 2.8 | 4.2 |
| incremental, low–high | 12.9–31.3 | 0.936–10.7 | 1.8–51.5 | 2.8–102 |
| re-prove (FP2 rates, padded) | 47.7 | 47.7 | 127 | 408 |

Verifier (model, one core): turn 100 0.795–10.2 s (central 2.3); session 54.8–525 s vs post-hoc 0.3–2.2 s once. Proof bytes beyond FP2 at turn 100: 5.1–102 MB (FP2 batch proof itself 23–47 MB).

Crossover vs re-proving (exact model criterion, Lean `inc_turn_lt_reprove_iff`): incremental turn strictly cheaper low: from turn 2, central: from turn 2, high: from turn 2.


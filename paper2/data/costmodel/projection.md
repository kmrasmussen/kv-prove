# PROJECTION: KV-Prove on FlashProve 2 at Maverick scale (merged + batched design)

**Label: PROJECTION.** The cost MODEL (`costmodel/model.py` = `costmodel/lean/KVCost/{Session,Merged}.lean`) evaluated on unit costs FITTED to FlashProve 2's published full-size rates (`flashprove-v2-upstream@c0b9013 guide/performance.md` lines 71, 87, 97) and ASSUMED ranges for the KV terms, which nobody has measured at full size. KV-Prove itself has run only as a CPU toy, without merging.

Three regimes, by name: **post-hoc single-shot** (one FP2 proof of the whole session after it ends), **naive re-proving** (each turn re-proves the whole history with plain FP2), **incremental** (KV-Prove: each turn proves only its new tokens over committed KV blocks). The headline incremental design is the committed one (DESIGN-KV-LAYER-FP2.md §10): Bentley–Saxe merged KV blocks plus cross-session batching. Incremental without merging, and without batching, are **ablations**.

**TAX = incremental cumulative cost / post-hoc single-shot cumulative cost**, both in the same model units at the same constant level. Every cost is labelled **cumulative** (whole session) or **per turn**. Units: H100-seconds (s) or H100-hours (h) of proving; wall time on one 8xH100 node = H100-time / 8.

## Tax summary (PROJECTION): incremental cumulative / post-hoc single-shot cumulative

| spec | session | headline: merged, batched (low / central / high) | ablation: no merge, batched | ablation: no merge, one session per batch | naive re-proving / post-hoc single-shot |
|---|---|---|---|---|---|
| fastest | A | **1.01x / 1.20x / 4.26x** | 1.04x / 1.27x / 26.47x | 2.35x / 2.26x / 27.46x | 36.74x / 40.05x / 40.05x |
| fastest | B | **1.01x / 1.12x / 2.51x** | 1.01x / 1.09x / 8.86x | 1.84x / 1.80x / 9.56x | 35.43x / 37.65x / 37.65x |
| fastest | C | **1.01x / 1.20x / 4.32x** | 1.04x / 1.27x / 26.80x | 3.09x / 2.83x / 28.36x | 44.77x / 48.47x / 48.47x |
| hidden | A | **1.01x / 1.21x / 4.00x** | 1.03x / 1.21x / 20.64x | 2.39x / 2.22x / 21.65x | 36.87x / 40.48x / 40.48x |
| hidden | B | **1.01x / 1.12x / 2.49x** | 1.01x / 1.07x / 7.17x | 3.25x / 2.94x / 9.04x | 35.50x / 37.98x / 37.98x |
| hidden | C | **1.01x / 1.21x / 4.06x** | 1.03x / 1.21x / 20.90x | 3.18x / 2.79x / 22.48x | 44.92x / 48.95x / 48.95x |

Sessions: A: 100 turns x 1,000 tokens; B: 100 turns x 2,000 tokens; C: agent, 20,000-token first turn then 99 x 800.

## Assumptions

1. **Cross-session batching** (headline): turns of many sessions share full FP2 batches, so the fixed per-batch cost is amortised as in the published rates (F = 0). Ablation *one session per batch*: each batch also pays its filler slots, `f_alone` (8 slots up to 8K; the key's requests per proof past it), at the published rate.
2. **Merging** (headline): turn t opens popcount(t) <= floor(log2 t)+1 blocks; each complete aligned window of 2^j turns is merged once at h per row (Lean `Merged.lean`). Ablation *no merge*: turn t opens t blocks.
3. **Trace a** per new token: low = 1K-key rate minus its attention (`a_short`); central/high = intercept of the long-key fit (`a_long`). **Attention b**: long-key slope (keys 16K–256K, residuals within 4%).
4. **KV constants** (ASSUMED, `kv_levels`): export e = 0.01a / 0.04a / 0.25a; merge h = 1x / 2x / 3x e; read f = 0.1b / 1b / 10b; per block opened g = 0.001 / 0.01 / 1 H100-s; verifier v = 0.005 / 0.02 / 0.1 s per block or merge proof; bytes 0.05 / 0.3 / 1 MB per block opened, 0.13 / 1 / 3.3 MB per tie.
5. The tax uses the model's post-hoc single-shot (same a, b). For reference, post-hoc single-shot and naive re-proving are also given at FP2's published per-key rates (padded = pays its whole key; packed = pays its own tokens); no FP2 key exists past 256K (fastest) / 128K (hidden).
6. Full attention in all 48 layers (known-limits.md 18). v1's cap of 8,191 positions (R5) is exceeded: this projects a full-size successor of v1.

## Spec `fastest` (Maverick)

Fitted: a_short = 2.585e-04, a_long = 7.272e-04 H100-s/token, b = 2.448e-08 H100-s/pair. Long-key residuals: 16K -4%, 32K +3%, 64K +3%, 128K +0%, 256K -3%.

### A: 100 turns x 1,000 tokens (100,000 tokens, 100 turns)

**Cumulative** (whole session), H100-hours:

| regime | low | central | high |
|---|---|---|---|
| post-hoc single-shot | 0.041 | 0.054 | 0.054 |
| naive re-proving | 1.5 | 2.2 | 2.2 |
| **incremental (merged, batched): headline** | 0.042 | 0.065 | 0.231 |
| ablation: incremental, no merge, batched | 0.043 | 0.069 | 1.4 |
| ablation: incremental, no merge, one session per batch | 0.097 | 0.123 | 1.5 |
| reference: post-hoc single-shot at FP2 rates (padded / packed) | 0.085 / 0.065 | | |
| reference: naive re-proving at FP2 rates (padded / packed) | 4.1 / 2.7 | | |

**Tax** = incremental cumulative / post-hoc single-shot cumulative:

| design | low | central | high |
|---|---|---|---|
| **incremental (merged, batched): headline** | 1.01x | 1.20x | 4.26x |
| ablation: no merge, batched | 1.04x | 1.27x | 26.47x |
| ablation: no merge, one session per batch | 2.35x | 2.26x | 27.46x |
| for comparison: naive re-proving cumulative / post-hoc single-shot cumulative | 36.74x | 40.05x | 40.05x |

Headline incremental KV terms, **cumulative**, H100-s (export / read / blocks opened / merges): low 0.258 / 0.012 / 0.316 / 1.4; central 2.9 / 0.121 / 3.2 / 32.1; high 18.2 / 1.2 / 316 / 301.

**Per turn**, H100-s:

| regime | turn 1 | turn 10 | turn 50 | turn 100 |
|---|---|---|---|---|
| post-hoc single-shot | — | — | — | 195 (the whole session, once, after the last turn) |
| naive re-proving, central | 0.739 | 8.5 | 67.0 | 195 |
| naive re-proving at FP2 rates, padded | 0.278 | 15.9 | 97.1 | 305 |
| **incremental (merged, batched), central** | 0.769 | 1.1 | 2.1 | 3.6 |
| incremental (merged, batched), low–high | 0.273–0.921 | 0.501–4.2 | 1.5–6.2 | 2.7–10.6 |

Per turn, merged incremental is cheaper than naive re-proving: low from turn 2, central from turn 2, high from turn 3. Verifier (one core, model): per turn at most 0.360–1.5 s merged (no merge, turn 100: 0.795–10.2 s); cumulative 32.1–71.3 s vs post-hoc single-shot 0.3–2.2 s once. Proof bytes beyond FP2 per turn: at most 1.2–29.1 MB.

### B: 100 turns x 2,000 tokens (200,000 tokens, 100 turns)

**Cumulative** (whole session), H100-hours:

| regime | low | central | high |
|---|---|---|---|
| post-hoc single-shot | 0.150 | 0.176 | 0.176 |
| naive re-proving | 5.3 | 6.6 | 6.6 |
| **incremental (merged, batched): headline** | 0.151 | 0.197 | 0.442 |
| ablation: incremental, no merge, batched | 0.152 | 0.192 | 1.6 |
| ablation: incremental, no merge, one session per batch | 0.277 | 0.317 | 1.7 |
| reference: post-hoc single-shot at FP2 rates (padded / packed) | 0.295 / 0.225 | | |
| reference: naive re-proving at FP2 rates (padded / packed) | 13.6 / 9.0 | | |

**Tax** = incremental cumulative / post-hoc single-shot cumulative:

| design | low | central | high |
|---|---|---|---|
| **incremental (merged, batched): headline** | 1.01x | 1.12x | 2.51x |
| ablation: no merge, batched | 1.01x | 1.09x | 8.86x |
| ablation: no merge, one session per batch | 1.84x | 1.80x | 9.56x |
| for comparison: naive re-proving cumulative / post-hoc single-shot cumulative | 35.43x | 37.65x | 37.65x |

Headline incremental KV terms, **cumulative**, H100-s (export / read / blocks opened / merges): low 0.517 / 0.024 / 0.316 / 2.9; central 5.8 / 0.242 / 3.2 / 64.2; high 36.4 / 2.4 / 316 / 602.

**Per turn**, H100-s:

| regime | turn 1 | turn 10 | turn 50 | turn 100 |
|---|---|---|---|---|
| post-hoc single-shot | — | — | — | 635 (the whole session, once, after the last turn) |
| naive re-proving, central | 1.5 | 19.4 | 195 | 635 |
| naive re-proving at FP2 rates, padded | 0.642 | 35.8 | 305 | 1,061 |
| **incremental (merged, batched), central** | 1.6 | 2.7 | 6.6 | 12.0 |
| incremental (merged, batched), low–high | 0.571–1.9 | 1.5–6.9 | 5.4–11.9 | 10.3–22.2 |

Per turn, merged incremental is cheaper than naive re-proving: low from turn 2, central from turn 2, high from turn 3. Verifier (one core, model): per turn at most 0.360–1.5 s merged (no merge, turn 100: 0.795–10.2 s); cumulative 32.1–71.3 s vs post-hoc single-shot 0.3–2.2 s once. Proof bytes beyond FP2 per turn: at most 1.2–29.1 MB.

### C: agent, 20,000-token first turn then 99 x 800 (99,200 tokens, 100 turns)

**Cumulative** (whole session), H100-hours:

| regime | low | central | high |
|---|---|---|---|
| post-hoc single-shot | 0.041 | 0.053 | 0.053 |
| naive re-proving | 1.8 | 2.6 | 2.6 |
| **incremental (merged, batched): headline** | 0.041 | 0.064 | 0.231 |
| ablation: incremental, no merge, batched | 0.042 | 0.068 | 1.4 |
| ablation: incremental, no merge, one session per batch | 0.125 | 0.151 | 1.5 |
| reference: post-hoc single-shot at FP2 rates (padded / packed) | 0.085 / 0.064 | | |
| reference: naive re-proving at FP2 rates (padded / packed) | 4.9 / 3.2 | | |

**Tax** = incremental cumulative / post-hoc single-shot cumulative:

| design | low | central | high |
|---|---|---|---|
| **incremental (merged, batched): headline** | 1.01x | 1.20x | 4.32x |
| ablation: no merge, batched | 1.04x | 1.27x | 26.80x |
| ablation: no merge, one session per batch | 3.09x | 2.83x | 28.36x |
| for comparison: naive re-proving cumulative / post-hoc single-shot cumulative | 44.77x | 48.47x | 48.47x |

Headline incremental KV terms, **cumulative**, H100-s (export / read / blocks opened / merges): low 0.256 / 0.014 / 0.316 / 1.4; central 2.9 / 0.143 / 3.2 / 32.4; high 18.0 / 1.4 / 316 / 304.

**Per turn**, H100-s:

| regime | turn 1 | turn 10 | turn 50 | turn 100 |
|---|---|---|---|---|
| post-hoc single-shot | — | — | — | 193 (the whole session, once, after the last turn) |
| naive re-proving, central | 19.4 | 28.8 | 85.9 | 193 |
| naive re-proving at FP2 rates, padded | 35.8 | 35.8 | 97.1 | 305 |
| **incremental (merged, batched), central** | 20.0 | 1.2 | 1.9 | 2.9 |
| incremental (merged, batched), low–high | 10.1–23.1 | 0.740–4.1 | 1.4–5.8 | 2.2–9.3 |

Per turn, merged incremental is cheaper than naive re-proving: low from turn 2, central from turn 2, high from turn 2. Verifier (one core, model): per turn at most 0.360–1.5 s merged (no merge, turn 100: 0.795–10.2 s); cumulative 32.1–71.3 s vs post-hoc single-shot 0.3–2.2 s once. Proof bytes beyond FP2 per turn: at most 1.2–29.1 MB.

## Spec `hidden` (Maverick)

Fitted: a_short = 3.390e-04, a_long = 1.010e-03 H100-s/token, b = 3.048e-08 H100-s/pair. Long-key residuals: 16K -4%, 32K +4%, 64K +3%, 128K -3%.

### A: 100 turns x 1,000 tokens (100,000 tokens, 100 turns)

**Cumulative** (whole session), H100-hours:

| regime | low | central | high |
|---|---|---|---|
| post-hoc single-shot | 0.052 | 0.070 | 0.070 |
| naive re-proving | 1.9 | 2.8 | 2.8 |
| **incremental (merged, batched): headline** | 0.052 | 0.085 | 0.282 |
| ablation: incremental, no merge, batched | 0.053 | 0.085 | 1.5 |
| ablation: incremental, no merge, one session per batch | 0.124 | 0.156 | 1.5 |
| reference: post-hoc single-shot at FP2 rates (padded / packed) | 0.113 / 0.087 | | |
| reference: naive re-proving at FP2 rates (padded / packed) | 5.4 / 3.6 | | |

**Tax** = incremental cumulative / post-hoc single-shot cumulative:

| design | low | central | high |
|---|---|---|---|
| **incremental (merged, batched): headline** | 1.01x | 1.21x | 4.00x |
| ablation: no merge, batched | 1.03x | 1.21x | 20.64x |
| ablation: no merge, one session per batch | 2.39x | 2.22x | 21.65x |
| for comparison: naive re-proving cumulative / post-hoc single-shot cumulative | 36.87x | 40.48x | 40.48x |

Headline incremental KV terms, **cumulative**, H100-s (export / read / blocks opened / merges): low 0.339 / 0.015 / 0.316 / 1.9; central 4.0 / 0.151 / 3.2 / 44.6; high 25.2 / 1.5 / 316 / 418.

**Per turn**, H100-s:

| regime | turn 1 | turn 10 | turn 50 | turn 100 |
|---|---|---|---|---|
| post-hoc single-shot | — | — | — | 253 (the whole session, once, after the last turn) |
| naive re-proving, central | 1.0 | 11.6 | 88.6 | 253 |
| naive re-proving at FP2 rates, padded | 0.363 | 21.5 | 127 | 408 |
| **incremental (merged, batched), central** | 1.1 | 1.5 | 2.8 | 4.6 |
| incremental (merged, batched), low–high | 0.358–1.3 | 0.641–5.1 | 1.9–7.3 | 3.4–12.9 |

Per turn, merged incremental is cheaper than naive re-proving: low from turn 2, central from turn 2, high from turn 3. Verifier (one core, model): per turn at most 0.360–1.5 s merged (no merge, turn 100: 0.795–10.2 s); cumulative 32.1–71.3 s vs post-hoc single-shot 0.3–2.2 s once. Proof bytes beyond FP2 per turn: at most 1.2–29.1 MB.

### B: 100 turns x 2,000 tokens (200,000 tokens, 100 turns)

**Cumulative** (whole session), H100-hours:

| regime | low | central | high |
|---|---|---|---|
| post-hoc single-shot | 0.188 | 0.225 | 0.225 |
| naive re-proving | 6.7 | 8.6 | 8.6 |
| **incremental (merged, batched): headline** | 0.189 | 0.253 | 0.560 |
| ablation: incremental, no merge, batched | 0.190 | 0.241 | 1.6 |
| ablation: incremental, no merge, one session per batch | 0.611 | 0.663 | 2.0 |
| reference: post-hoc single-shot at FP2 rates (padded / packed) | no key / no key | | |
| reference: naive re-proving at FP2 rates (padded / packed) | no key / no key | | |

**Tax** = incremental cumulative / post-hoc single-shot cumulative:

| design | low | central | high |
|---|---|---|---|
| **incremental (merged, batched): headline** | 1.01x | 1.12x | 2.49x |
| ablation: no merge, batched | 1.01x | 1.07x | 7.17x |
| ablation: no merge, one session per batch | 3.25x | 2.94x | 9.04x |
| for comparison: naive re-proving cumulative / post-hoc single-shot cumulative | 35.50x | 37.98x | 37.98x |

Headline incremental KV terms, **cumulative**, H100-s (export / read / blocks opened / merges): low 0.678 / 0.030 / 0.316 / 3.7; central 8.1 / 0.302 / 3.2 / 89.2; high 50.5 / 3.0 / 316 / 836.

**Per turn**, H100-s:

| regime | turn 1 | turn 10 | turn 50 | turn 100 |
|---|---|---|---|---|
| post-hoc single-shot | — | — | — | 811 (the whole session, once, after the last turn) |
| naive re-proving, central | 2.1 | 26.3 | 253 | 811 |
| naive re-proving at FP2 rates, padded | 2.2 | 47.7 | 408 | no key |
| **incremental (merged, batched), central** | 2.2 | 3.6 | 8.5 | 15.2 |
| incremental (merged, batched), low–high | 0.746–2.6 | 1.9–8.7 | 6.7–14.6 | 12.9–27.8 |

Per turn, merged incremental is cheaper than naive re-proving: low from turn 2, central from turn 2, high from turn 3. Verifier (one core, model): per turn at most 0.360–1.5 s merged (no merge, turn 100: 0.795–10.2 s); cumulative 32.1–71.3 s vs post-hoc single-shot 0.3–2.2 s once. Proof bytes beyond FP2 per turn: at most 1.2–29.1 MB.

### C: agent, 20,000-token first turn then 99 x 800 (99,200 tokens, 100 turns)

**Cumulative** (whole session), H100-hours:

| regime | low | central | high |
|---|---|---|---|
| post-hoc single-shot | 0.051 | 0.069 | 0.069 |
| naive re-proving | 2.3 | 3.4 | 3.4 |
| **incremental (merged, batched): headline** | 0.052 | 0.084 | 0.282 |
| ablation: incremental, no merge, batched | 0.052 | 0.084 | 1.5 |
| ablation: incremental, no merge, one session per batch | 0.162 | 0.194 | 1.6 |
| reference: post-hoc single-shot at FP2 rates (padded / packed) | 0.113 / 0.086 | | |
| reference: naive re-proving at FP2 rates (padded / packed) | 6.5 / 4.3 | | |

**Tax** = incremental cumulative / post-hoc single-shot cumulative:

| design | low | central | high |
|---|---|---|---|
| **incremental (merged, batched): headline** | 1.01x | 1.21x | 4.06x |
| ablation: no merge, batched | 1.03x | 1.21x | 20.90x |
| ablation: no merge, one session per batch | 3.18x | 2.79x | 22.48x |
| for comparison: naive re-proving cumulative / post-hoc single-shot cumulative | 44.92x | 48.95x | 48.95x |

Headline incremental KV terms, **cumulative**, H100-s (export / read / blocks opened / merges): low 0.336 / 0.018 / 0.316 / 1.9; central 4.0 / 0.179 / 3.2 / 45.0; high 25.0 / 1.8 / 316 / 422.

**Per turn**, H100-s:

| regime | turn 1 | turn 10 | turn 50 | turn 100 |
|---|---|---|---|---|
| post-hoc single-shot | — | — | — | 250 (the whole session, once, after the last turn) |
| naive re-proving, central | 26.3 | 38.7 | 113 | 250 |
| naive re-proving at FP2 rates, padded | 47.7 | 47.7 | 127 | 408 |
| **incremental (merged, batched), central** | 27.1 | 1.6 | 2.4 | 3.7 |
| incremental (merged, batched), low–high | 12.9–31.3 | 0.935–4.9 | 1.7–6.7 | 2.7–11.1 |

Per turn, merged incremental is cheaper than naive re-proving: low from turn 2, central from turn 2, high from turn 2. Verifier (one core, model): per turn at most 0.360–1.5 s merged (no merge, turn 100: 0.795–10.2 s); cumulative 32.1–71.3 s vs post-hoc single-shot 0.3–2.2 s once. Proof bytes beyond FP2 per turn: at most 1.2–29.1 MB.


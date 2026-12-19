"""PROJECTION of per-turn and per-session proving cost at Maverick scale.

>>> Everything this script prints is a PROJECTION: the cost MODEL (model.py, the Lean
>>> module's definitions) evaluated on unit costs that are partly FITTED to FlashProve 2's
>>> PUBLISHED full-size rates and partly ASSUMED (KV export/read/stack costs, which nobody
>>> has measured at full size). It is not a measurement of KV-Prove, which exists only as a
>>> toy (calibrate.py). Do not quote a number from here without its label and assumptions.

Sources (flashprove-v2-upstream @ c0b9013, guide/performance.md):
  fastest rates per length key: lines 71 (1K-8K) and 87 (16K-256K), tokens/s per H100
  hidden (Maverick) rates: line 10 (1K prover alone, 2,900), 'Up to 8K' prose (2,820/1,890/1,300
    at 1K/4K/8K, shared slots), line 97 (16K-128K)
  requests per proof: lines 75, 91, 102; verifier 0.3 s (lines 9-10), 0.3-2.2 s past 8K
  Maverick shape: tests/drawn.py:43 (L=48, 8 KV heads x 128 => d_kv=1024)
"""
from __future__ import annotations

import json
from pathlib import Path

from model import (Units, inc_turn, inc_m_turn, kv_m_parts, kv_parts, kv_turn, merges_at, pop, pre, reprove_turn, tri,
                   ver_m_turn, ver_turn)

OUT = Path(__file__).resolve().parent / "out"
K = 1024
MAVERICK = dict(L=48, d_kv=8 * 128, heads=40, kv_heads=8, head_dim=128, d=5120)

# FP2 published, tokens/second per H100, per length key (full slots).
RATES = {
    "fastest": {1 * K: 3690, 2 * K: 3190, 4 * K: 2500, 8 * K: 1630, 16 * K: 1030, 32 * K: 915,
                64 * K: 675, 128 * K: 430, 256 * K: 247},
    "hidden": {1 * K: 2820, 4 * K: 1890, 8 * K: 1300, 16 * K: 761, 32 * K: 687, 64 * K: 515, 128 * K: 321},
}
# requests (slots) in one proof at each key; up to 8K a lone request still takes 8 slots
SLOTS_ALONE = {16 * K: 8, 32 * K: 4, 64 * K: 2, 128 * K: 1, 256 * K: 1}


def fit_ab(rates, min_key):
    """Relative-error least squares of 1/rate(l) = a + b*(l+1)/2 over keys >= min_key."""
    pts = [((k + 1) / 2, 1 / r) for k, r in rates.items() if k >= min_key]
    S00 = S01 = S11 = r0 = r1 = 0.0
    for x, y in pts:
        w = 1 / y ** 2
        S00 += w; S01 += w * x; S11 += w * x * x; r0 += w * y; r1 += w * x * y
    det = S00 * S11 - S01 * S01
    a, b = (r0 * S11 - S01 * r1) / det, (S00 * r1 - S01 * r0) / det
    resid = {k: (a + b * (k + 1) / 2) * r - 1 for k, r in rates.items()}
    return a, b, resid


def key_for(n, rates):
    for k in sorted(rates):
        if n <= k:
            return k
    return None


def fp2_request_cost(n, rates, packed):
    """H100-seconds for FP2 to prove one request of n tokens (published rates).
    padded: pays its key's whole slot (performance.md 'A longer request pays for its key's
    whole length'); packed: pays its own tokens at its key's rate. None if no key fits."""
    k = key_for(n, rates)
    if k is None:
        return None
    return (n if packed else k) / rates[k]


def units_for(spec):
    rates = RATES[spec]
    a_long, b_long, res_long = fit_ab(rates, 16 * K)
    a_short = 1 / rates[1 * K] - b_long * (K + 1) / 2
    return dict(a_short=a_short, a_long=a_long, b=b_long, resid_long=res_long)


def kv_levels(a, b):
    """ASSUMED ranges for the unmeasured KV constants (H100-seconds).

    export e per token (2*L*d_kv = 98,304 entries): KV is ~4% of a token's committed trace
      entries at Maverick scale (rough count), so e = 0.04a if an exported entry costs a trace
      entry; low 0.01a, high 0.25a (separate tie/PoW/commit flow at 6x per entry).
    read f per prefix token per turn: folding 98,304 entries is ~0.1 of one attention pair's
      ~1M multiply-adds (2*40 heads*128*48 layers*2); f = 0.1b*kappa, kappa in {1, 10, 100}
      entry-op equivalents.
    stacks g per stack per turn (batch head, Merkle openings): 0.001 / 0.01 / 1 H100-s; 1 s is a
      deliberate pessimist that shows the O(t) risk v2 merges address.
    verifier v per stack: 0.005 / 0.02 / 0.1 s on one core; bytes per stack opened 0.05/0.3/1 MB,
      tie proof per turn 0.13/1/3.3 MB (toy: 28 KB per stack read, 132 KB tie).
    merge h per merged row (re-commit + the C_m = C_a || C_b proof): 1x / 2x / 3x that level's e.
    """
    return {
        "low": dict(e=0.01 * a, h=0.01 * a, f=0.1 * b, g=0.001, v=0.005, stack_MB=0.05, tie_MB=0.13),
        "central": dict(e=0.04 * a, h=0.08 * a, f=1.0 * b, g=0.01, v=0.02, stack_MB=0.3, tie_MB=1.0),
        "high": dict(e=0.25 * a, h=0.75 * a, f=10.0 * b, g=1.0, v=0.1, stack_MB=1.0, tie_MB=3.3),
    }


SCENARIOS = {
    "A: 100 turns x 1,000 tokens": [1000] * 100,
    "B: 100 turns x 2,000 tokens": [2000] * 100,
    "C: agent, 20,000-token first turn then 99 x 800": [20000] + [800] * 99,
}



def f_alone(n, rates):
    """ASSUMED fixed cost of a batch carrying one session's request of n tokens alone: its filler
    slots (8 slots up to 8K, else the key's requests-in-a-proof) at the key's published rate."""
    k = key_for(n, rates)
    if k is None:
        return None
    slots = 8 if k <= 8 * K else SLOTS_ALONE[k]
    return (slots - 1) * k / rates[k]


LEVELS = ("low", "central", "high")


def project(spec, name, c):
    rates = RATES[spec]
    U = units_for(spec)
    N = len(c)
    out = {}
    for lvl in LEVELS:
        a = U["a_short"] if lvl == "low" else U["a_long"]
        kv = kv_levels(a, U["b"])[lvl]
        u = Units(F=0.0, a=a, b=U["b"], e=kv["e"], f=kv["f"], g=kv["g"], h=kv["h"])
        m_turns = [inc_m_turn(u, c, t) for t in range(N)]
        nm_turns = [inc_turn(u, c, t) for t in range(N)]
        alone = [inc_turn(u.but(F=f_alone(c[t], rates) or 0.0), c, t) for t in range(N)]
        rep_turns = [reprove_turn(u, c, t) for t in range(N)]
        ph = u.a * pre(c, N) + u.b * tri(pre(c, N))
        ph_alone = ph + (f_alone(pre(c, N), rates) or 0.0)
        parts = [kv_m_parts(u, c, t) for t in range(N)]
        cheaper = [inc_m_turn(u, c, t) < reprove_turn(u, c, t) for t in range(N)]
        out[lvl] = dict(
            units=dict(a=a, b=U["b"], e=kv["e"], f=kv["f"], g=kv["g"], h=kv["h"]),
            posthoc_cum=ph, posthoc_alone_cum=ph_alone,
            reprove_cum=sum(rep_turns), reprove_turns=rep_turns,
            inc_m_cum=sum(m_turns), inc_m_turns=m_turns,
            inc_nomerge_cum=sum(nm_turns), inc_alone_cum=sum(alone),
            kv_m_cum={k: sum(p[k] for p in parts) for k in ("export", "read", "stacks", "merge")},
            tax_m=sum(m_turns) / ph, tax_nomerge=sum(nm_turns) / ph, tax_alone=sum(alone) / ph_alone,
            tax_reprove=sum(rep_turns) / ph,
            first_cheaper_than_naive=next((t for t in range(N) if cheaper[t]), None),
            ver_m_turn_max=max(ver_m_turn(0.3, kv["v"], t) for t in range(N)),
            ver_m_cum=sum(ver_m_turn(0.3, kv["v"], t) for t in range(N)),
            ver_nomerge_turn_last=ver_turn(0.3, kv["v"], N - 1),
            bytes_m_turn_max_MB=max(kv["stack_MB"] * pop(t) + kv["tie_MB"] * (1 + merges_at(t)) for t in range(N)),
        )
    rep_fp2 = {p: [fp2_request_cost(pre(c, t + 1), rates, p == "packed") for t in range(N)] for p in ("padded", "packed")}
    ph_fp2 = {p: fp2_request_cost(pre(c, N), rates, p == "packed") for p in ("padded", "packed")}
    return dict(spec=spec, scenario=name, N=N, total_tokens=pre(c, N), fit=U, levels=out,
                reprove_fp2={p: (None if None in v else sum(v)) for p, v in rep_fp2.items()},
                reprove_fp2_turns=rep_fp2, posthoc_fp2=ph_fp2)


def fmt(x, unit=""):
    if x is None:
        return "no key"
    if x >= 100:
        return f"{x:,.0f}{unit}"
    if x >= 1:
        return f"{x:.1f}{unit}"
    return f"{x:.3f}{unit}"


def hh(x):
    return fmt(None if x is None else x / 3600)


def main():
    OUT.mkdir(exist_ok=True)
    allres = []
    md = ["# PROJECTION: KV-Prove on FlashProve 2 at Maverick scale (merged + batched design)", "",
          "**Label: PROJECTION.** The cost MODEL (`costmodel/model.py` = `costmodel/lean/KVCost/{Session,Merged}.lean`) "
          "evaluated on unit costs FITTED to FlashProve 2's published full-size rates "
          "(`flashprove-v2-upstream@c0b9013 guide/performance.md` lines 71, 87, 97) and ASSUMED ranges for the KV "
          "terms, which nobody has measured at full size. KV-Prove itself has run only as a CPU toy, without merging.", "",
          "Three regimes, by name: **post-hoc single-shot** (one FP2 proof of the whole session after it ends), "
          "**naive re-proving** (each turn re-proves the whole history with plain FP2), **incremental** (KV-Prove: "
          "each turn proves only its new tokens over committed KV blocks). The headline incremental design is the "
          "committed one (DESIGN-KV-LAYER-FP2.md §10): Bentley–Saxe merged KV blocks plus cross-session batching. "
          "Incremental without merging, and without batching, are **ablations**.", "",
          "**TAX = incremental cumulative cost / post-hoc single-shot cumulative cost**, both in the same model "
          "units at the same constant level. Every cost is labelled **cumulative** (whole session) or **per turn**. "
          "Units: H100-seconds (s) or H100-hours (h) of proving; wall time on one 8xH100 node = H100-time / 8.", "",
          "## Assumptions", "",
          "1. **Cross-session batching** (headline): turns of many sessions share full FP2 batches, so the fixed "
          "per-batch cost is amortised as in the published rates (F = 0). Ablation *one session per batch*: each "
          "batch also pays its filler slots, `f_alone` (8 slots up to 8K; the key's requests per proof past it), at "
          "the published rate.",
          "2. **Merging** (headline): turn t opens popcount(t) <= floor(log2 t)+1 blocks; each complete aligned "
          "window of 2^j turns is merged once at h per row (Lean `Merged.lean`). Ablation *no merge*: turn t opens t blocks.",
          "3. **Trace a** per new token: low = 1K-key rate minus its attention (`a_short`); central/high = intercept "
          "of the long-key fit (`a_long`). **Attention b**: long-key slope (keys 16K–256K, residuals within 4%).",
          "4. **KV constants** (ASSUMED, `kv_levels`): export e = 0.01a / 0.04a / 0.25a; merge h = 1x / 2x / 3x e; "
          "read f = 0.1b / 1b / 10b; per block opened g = 0.001 / 0.01 / 1 H100-s; verifier v = 0.005 / 0.02 / 0.1 s "
          "per block or merge proof; bytes 0.05 / 0.3 / 1 MB per block opened, 0.13 / 1 / 3.3 MB per tie.",
          "5. The tax uses the model's post-hoc single-shot (same a, b). For reference, post-hoc single-shot and "
          "naive re-proving are also given at FP2's published per-key rates (padded = pays its whole key; packed = "
          "pays its own tokens); no FP2 key exists past 256K (fastest) / 128K (hidden).",
          "6. Full attention in all 48 layers (known-limits.md 18). v1's cap of 8,191 positions (R5) is exceeded: "
          "this projects a full-size successor of v1.", ""]

    tax_rows = []
    for spec in ("fastest", "hidden"):
        U = units_for(spec)
        md += [f"## Spec `{spec}` (Maverick)", "",
               f"Fitted: a_short = {U['a_short']:.3e}, a_long = {U['a_long']:.3e} H100-s/token, b = {U['b']:.3e} "
               "H100-s/pair. Long-key residuals: " + ", ".join(
                   f"{k // K}K {v:+.0%}" for k, v in U["resid_long"].items() if k >= 16 * K) + ".", ""]
        for name, c in SCENARIOS.items():
            r = project(spec, name, c)
            allres.append(r)
            L = r["levels"]
            row = lambda label, key, f=hh: f"| {label} | " + " | ".join(f(L[l][key]) for l in LEVELS) + " |"
            tx = lambda label, key: f"| {label} | " + " | ".join(f"{L[l][key]:.2f}x" for l in LEVELS) + " |"
            md += [f"### {name} ({r['total_tokens']:,.0f} tokens, {r['N']} turns)", "",
                   "**Cumulative** (whole session), H100-hours:", "",
                   "| regime | low | central | high |", "|---|---|---|---|",
                   row("post-hoc single-shot", "posthoc_cum"),
                   row("naive re-proving", "reprove_cum"),
                   row("**incremental (merged, batched): headline**", "inc_m_cum"),
                   row("ablation: incremental, no merge, batched", "inc_nomerge_cum"),
                   row("ablation: incremental, no merge, one session per batch", "inc_alone_cum"),
                   f"| reference: post-hoc single-shot at FP2 rates (padded / packed) | "
                   f"{hh(r['posthoc_fp2']['padded'])} / {hh(r['posthoc_fp2']['packed'])} | | |",
                   f"| reference: naive re-proving at FP2 rates (padded / packed) | "
                   f"{hh(r['reprove_fp2']['padded'])} / {hh(r['reprove_fp2']['packed'])} | | |", "",
                   "**Tax** = incremental cumulative / post-hoc single-shot cumulative:", "",
                   "| design | low | central | high |", "|---|---|---|---|",
                   tx("**incremental (merged, batched): headline**", "tax_m"),
                   tx("ablation: no merge, batched", "tax_nomerge"),
                   tx("ablation: no merge, one session per batch", "tax_alone"),
                   tx("for comparison: naive re-proving cumulative / post-hoc single-shot cumulative", "tax_reprove"), "",
                   "Headline incremental KV terms, **cumulative**, H100-s (export / read / blocks opened / merges): " +
                   "; ".join(f"{l} " + " / ".join(fmt(L[l]["kv_m_cum"][k]) for k in ("export", "read", "stacks", "merge"))
                             for l in LEVELS) + ".", ""]
            ts = [0, 9, 49, len(c) - 1]
            md += ["**Per turn**, H100-s:", "",
                   "| regime | " + " | ".join(f"turn {t + 1}" for t in ts) + " |", "|---|" + "---|" * len(ts),
                   "| post-hoc single-shot | " + " | ".join("—" for t in ts[:-1]) +
                   f" | {fmt(L['central']['posthoc_cum'])} (the whole session, once, after the last turn) |",
                   "| naive re-proving, central | " + " | ".join(fmt(L["central"]["reprove_turns"][t]) for t in ts) + " |",
                   "| naive re-proving at FP2 rates, padded | " + " | ".join(fmt(r["reprove_fp2_turns"]["padded"][t]) for t in ts) + " |",
                   "| **incremental (merged, batched), central** | " + " | ".join(fmt(L["central"]["inc_m_turns"][t]) for t in ts) + " |",
                   "| incremental (merged, batched), low–high | " + " | ".join(
                       f"{fmt(L['low']['inc_m_turns'][t])}–{fmt(L['high']['inc_m_turns'][t])}" for t in ts) + " |", ""]
            fc = ", ".join(f"{l} from turn {L[l]['first_cheaper_than_naive'] + 1}" for l in LEVELS
                           if L[l]["first_cheaper_than_naive"] is not None)
            md += [f"Per turn, merged incremental is cheaper than naive re-proving: {fc}. Verifier (one core, model): "
                   f"per turn at most {fmt(L['low']['ver_m_turn_max'])}–{fmt(L['high']['ver_m_turn_max'])} s merged "
                   f"(no merge, turn {len(c)}: {fmt(L['low']['ver_nomerge_turn_last'])}–{fmt(L['high']['ver_nomerge_turn_last'])} s); "
                   f"cumulative {fmt(L['low']['ver_m_cum'])}–{fmt(L['high']['ver_m_cum'])} s vs post-hoc single-shot "
                   f"0.3–2.2 s once. Proof bytes beyond FP2 per turn: at most {fmt(L['low']['bytes_m_turn_max_MB'])}–"
                   f"{fmt(L['high']['bytes_m_turn_max_MB'])} MB.", ""]
            tax_rows.append((spec, name, [L[l]["tax_m"] for l in LEVELS], [L[l]["tax_nomerge"] for l in LEVELS],
                             [L[l]["tax_alone"] for l in LEVELS], [L[l]["tax_reprove"] for l in LEVELS]))
    summary = ["## Tax summary (PROJECTION): incremental cumulative / post-hoc single-shot cumulative", "",
               "| spec | session | headline: merged, batched (low / central / high) | ablation: no merge, batched | "
               "ablation: no merge, one session per batch | naive re-proving / post-hoc single-shot |",
               "|---|---|---|---|---|---|"]
    f3 = lambda v: " / ".join(f"{x:.2f}x" for x in v)
    summary += [f"| {s} | {n.split(':')[0]} | **{f3(m)}** | {f3(nm)} | {f3(al)} | {f3(rp)} |"
                for s, n, m, nm, al, rp in tax_rows]
    summary += ["", "Sessions: " + "; ".join(SCENARIOS) + ".", ""]
    i = md.index("## Assumptions")
    md = md[:i] + summary + md[i:]
    (OUT / "projection.md").write_text("\n".join(md) + "\n")

    def slim(r):
        r = json.loads(json.dumps(r))
        for l in r["levels"].values():
            for k in ("inc_m_turns", "reprove_turns"):
                l.pop(k)
        r.pop("reprove_fp2_turns")
        return r
    (OUT / "projection.json").write_text(json.dumps(
        {"label": "PROJECTION (model x fitted published FP2 rates x assumed KV constants)",
         "tax_definition": "incremental cumulative / post-hoc single-shot cumulative",
         "results": [slim(r) for r in allres]}, indent=1))
    print("\n".join(md))


if __name__ == "__main__":
    main()

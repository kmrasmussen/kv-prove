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

from model import Units, inc_turn, reprove_turn, kv_turn, kv_parts, pre, tri, ver_turn, crossover_turn, crossover_session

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
    """
    return {
        "low": dict(e=0.01 * a, f=0.1 * b, g=0.001, v=0.005, stack_MB=0.05, tie_MB=0.13),
        "central": dict(e=0.04 * a, f=1.0 * b, g=0.01, v=0.02, stack_MB=0.3, tie_MB=1.0),
        "high": dict(e=0.25 * a, f=10.0 * b, g=1.0, v=0.1, stack_MB=1.0, tie_MB=3.3),
    }


SCENARIOS = {
    "A: 100 turns x 1,000 tokens": [1000] * 100,
    "B: 100 turns x 2,000 tokens": [2000] * 100,
    "C: agent, 20,000-token first turn then 99 x 800": [20000] + [800] * 99,
}


def project(spec, name, c, F=0.0):
    rates = RATES[spec]
    U = units_for(spec)
    N = len(c)
    rows = {}
    for lvl_name in ("low", "central", "high"):
        a = U["a_short"] if lvl_name == "low" else U["a_long"]
        kv = kv_levels(a, U["b"])[lvl_name]
        u = Units(F=F, a=a, b=U["b"], e=kv["e"], f=kv["f"], g=kv["g"])
        inc = [inc_turn(u, c, t) for t in range(N)]
        kvp = [kv_parts(u, c, t) for t in range(N)]
        rep_model = [reprove_turn(u, c, t) for t in range(N)]
        cheaper = [kv_turn(u, c, t) < u.a * pre(c, t) + u.b * tri(pre(c, t)) for t in range(N)]
        rows[lvl_name] = dict(
            a=a, e=kv["e"], f=kv["f"], g=kv["g"],
            inc_turns=inc, inc_total=sum(inc),
            kv_total={k: sum(p[k] for p in kvp) for k in ("export", "read", "stacks")},
            reprove_model_total=sum(rep_model),
            posthoc_model=u.F + a * pre(c, N) + U["b"] * tri(pre(c, N)),
            # exact per-turn criterion, any c (Lean `inc_turn_lt_reprove_iff`)
            first_cheaper_turn=next((t for t in range(N) if cheaper[t]), None),
            all_later_cheaper=None if not any(cheaper) else all(cheaper[cheaper.index(True):]),
            # closed-form sufficient conditions, constant c only (Lean `const_turn_crossover`,
            # `const_session_crossover`)
            crossover_turn=crossover_turn(u, c[0]) if len(set(c)) == 1 else None,
            crossover_session=crossover_session(u, c[0]) if len(set(c)) == 1 else None,
            ver_turn_last=ver_turn(0.3, kv["v"], N - 1),
            ver_session=sum(ver_turn(0.3, kv["v"], t) for t in range(N)),
            bytes_turn_last_MB=kv["stack_MB"] * (N - 1) + kv["tie_MB"],
        )
    rep_fp2 = {}
    for packed in (False, True):
        per = [fp2_request_cost(pre(c, t + 1), rates, packed) for t in range(N)]
        rep_fp2["packed" if packed else "padded"] = dict(
            turns=per, total=None if None in per else sum(per),
            feasible_turns=sum(p is not None for p in per))
    post_fp2 = {p: fp2_request_cost(pre(c, N), rates, p == "packed") for p in ("padded", "packed")}
    return dict(spec=spec, scenario=name, c=c, total_tokens=pre(c, N), units=U, levels=rows,
                reprove_fp2=rep_fp2, posthoc_fp2=post_fp2)


def fmt(x, unit=""):
    if x is None:
        return "no key"
    if x >= 100:
        return f"{x:,.0f}{unit}"
    if x >= 1:
        return f"{x:.1f}{unit}"
    return f"{x:.3f}{unit}"


def main():
    OUT.mkdir(exist_ok=True)
    allres = []
    md = ["# PROJECTION: KV-Prove on FlashProve 2 at Maverick scale", "",
          "**Label: PROJECTION.** The cost model (`costmodel/model.py` = `costmodel/lean/KVCost/Session.lean`) "
          "evaluated on unit costs FITTED to FlashProve 2's published full-size rates "
          "(`flashprove-v2-upstream@c0b9013 guide/performance.md` lines 71, 87, 97) and ASSUMED ranges "
          "for the KV terms (never measured at full size). KV-Prove itself has run only as a CPU toy. "
          "Units: H100-seconds of proving (wall seconds on one 8xH100 node = H100-s / 8).", "",
          "## Assumptions", "",
          "1. **Cross-session batching**: turns share full FP2 batches (F = 0, batch overhead amortised "
          "as in the published rates). v1 does *not* do this; a lone turn pays a whole batch.",
          "2. **Trace a** per new token: low = 1K-key rate minus its attention (`a_short`); central/high = "
          "intercept of the long-key fit (`a_long`). Incremental programs for a c-token turn over a long "
          "key span do not exist; their per-token cost is bracketed, not known.",
          "3. **Attention b** per causal pair: slope of 1/rate vs (l+1)/2 over keys 16K–256K (residuals below).",
          "4. **KV export e, read f, stacks g, verifier v, bytes**: ASSUMED ranges (`kv_levels` docstring). "
          "low/central/high.",
          "5. **Re-prove and post-hoc** are given two ways: the same model (a_long, b), and FP2's published "
          "per-key rates directly (padded = pays the whole key; packed = pays own tokens). "
          "No FP2 key exists past 256K (fastest) / 128K (hidden): 'no key'.",
          "6. Full attention in all 48 layers, as FP2 proves it up to its keys (known-limits.md 18). "
          "Verifier base 0.3 s/proof (published, one core, 1K); past 8K published 0.3–2.2 s.",
          "7. v1 caps a session at 8,191 positions (design R5); these sessions are 100K–200K tokens, so this "
          "is a projection for a full-size successor, not for v1.", ""]
    for spec in ("fastest", "hidden"):
        U = units_for(spec)
        md += [f"## Spec `{spec}` (Maverick)", "",
               f"Fitted: a_short = {U['a_short']:.3e}, a_long = {U['a_long']:.3e} H100-s/token, "
               f"b = {U['b']:.3e} H100-s/pair. Long-key fit residuals: " +
               ", ".join(f"{k // K}K {v:+.0%}" for k, v in U["resid_long"].items() if k >= 16 * K) +
               "; at short keys the same line is off by " +
               ", ".join(f"{k // K}K {v:+.0%}" for k, v in U["resid_long"].items() if k < 16 * K) +
               " (a regime change at 8K→16K), hence the a bracket.", ""]
        for name, c in SCENARIOS.items():
            r = project(spec, name, c)
            allres.append(r)
            L = r["levels"]
            rf, pf = r["reprove_fp2"], r["posthoc_fp2"]
            md += [f"### {name} ({r['total_tokens']:,.0f} tokens)", "",
                   "| per session, H100-hours | low | central | high |", "|---|---|---|---|",
                   "| **incremental (KV-Prove)** | " + " | ".join(fmt(L[l]["inc_total"] / 3600) for l in L) + " |",
                   "| of which KV export / read / stacks (H100-**seconds**) | " + " | ".join(
                       " / ".join(fmt(L[l]["kv_total"][k]) for k in ("export", "read", "stacks")) for l in L) + " |",
                   "| re-prove each turn (model) | " + " | ".join(fmt(L[l]["reprove_model_total"] / 3600) for l in L) + " |",
                   "| post-hoc once (model) | " + " | ".join(fmt(L[l]["posthoc_model"] / 3600) for l in L) + " |",
                   f"| re-prove each turn (FP2 rates, padded / packed) | {fmt(rf['padded']['total'] and rf['padded']['total'] / 3600)} / {fmt(rf['packed']['total'] and rf['packed']['total'] / 3600)} | | |",
                   f"| post-hoc once (FP2 rates, padded / packed) | {fmt(pf['padded'] and pf['padded'] / 3600)} / {fmt(pf['packed'] and pf['packed'] / 3600)} | | |",
                   ""]
            if rf["padded"]["total"] is None:
                md.append(f"Re-proving has an FP2 key for only the first {rf['padded']['feasible_turns']} of "
                          f"{len(c)} turns; post-hoc has none past the largest key.")
                md.append("")
            ts = [0, 9, 49, len(c) - 1]
            md += ["| per turn, H100-s | " + " | ".join(f"turn {t + 1}" for t in ts) + " |",
                   "|---|" + "---|" * len(ts),
                   "| incremental, central | " + " | ".join(fmt(L["central"]["inc_turns"][t]) for t in ts) + " |",
                   "| incremental, low–high | " + " | ".join(
                       f"{fmt(L['low']['inc_turns'][t])}–{fmt(L['high']['inc_turns'][t])}" for t in ts) + " |",
                   "| re-prove (FP2 rates, padded) | " + " | ".join(fmt(rf["padded"]["turns"][t]) for t in ts) + " |",
                   ""]
            cen = L["central"]
            md += [f"Verifier (model, one core): turn {len(c)} {fmt(L['low']['ver_turn_last'])}–"
                   f"{fmt(L['high']['ver_turn_last'])} s (central {fmt(cen['ver_turn_last'])}); session "
                   f"{fmt(L['low']['ver_session'])}–{fmt(L['high']['ver_session'])} s vs post-hoc 0.3–2.2 s once. "
                   f"Proof bytes beyond FP2 at turn {len(c)}: {fmt(L['low']['bytes_turn_last_MB'])}–"
                   f"{fmt(L['high']['bytes_turn_last_MB'])} MB (FP2 batch proof itself 23–47 MB).", ""]
            cross = ", ".join(
                f"{l}: from turn {L[l]['first_cheaper_turn'] + 1}"
                + ("" if L[l]["all_later_cheaper"] else " (not every later turn)")
                for l in L if L[l]["first_cheaper_turn"] is not None)
            md += [f"Crossover vs re-proving (exact model criterion, Lean `inc_turn_lt_reprove_iff`): "
                   f"incremental turn strictly cheaper {cross}."]
            if cen["crossover_turn"] is not None:
                md[-1] += (f" Closed-form sufficient bound (Lean `const_turn_crossover`, central): from turn "
                           f"{cen['crossover_turn'] + 1}; session (`const_session_crossover`): from "
                           f"{cen['crossover_session']} turns.")
            md.append("")
    (OUT / "projection.md").write_text("\n".join(md) + "\n")

    def slim(r):
        r = json.loads(json.dumps(r))
        for l in r["levels"].values():
            l.pop("inc_turns")
        for v in r["reprove_fp2"].values():
            v.pop("turns")
        r.pop("c")
        return r
    (OUT / "projection.json").write_text(json.dumps(
        {"label": "PROJECTION (model x fitted published FP2 rates x assumed KV constants)",
         "results": [slim(r) for r in allres]}, indent=1))
    print("\n".join(md))


if __name__ == "__main__":
    main()

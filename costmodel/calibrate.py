"""Calibration harness: fit the cost model's constants on the FP2 spike's TOY logs.

Input (MEASUREMENT, copied read-only from the spike host, see data/spike/README.md):
  data/spike/s{1,2}/times.jsonl, data/spike/s{1,2}/session.json
Output: out/calibration.json and out/calibration.md

What the data can and cannot identify (stated, not hidden):
* Toy scale: L=4, k/v width 256 per layer, 2 cards x 2 slots x 64 positions, CPU prover
  (x86 ThinkPad, other jobs possibly running alongside). One session row per batch,
  the other three slots filler. Wall time is dominated by per-batch fixed work.
* Incremental turns: s1 t=1,2 (c=64), s2 t=1,2,3 (c=61). Re-prove ("plain"): turns 1, 2.
* With constant c, the prefix P_t, the stack count t-1 and the prefix-attention pairs
  c*P_t are collinear, so b*c, f and g/c are NOT separately identifiable: we fit one
  lumped slope rho = d(prove seconds)/d(P_t).
* Plain runs at two key lengths (64, 128) identify one lumped slope per position; trace
  and attention are not separable either.
"""
from __future__ import annotations

import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
DATA = HERE / "data" / "spike"
OUT = HERE / "out"

TOY = dict(L=4, d_kv=256, cards=2, slots_per_card=2, positions_per_slot=64)
KV_ENTRIES_PER_TOKEN = 2 * TOY["L"] * TOY["d_kv"]  # k and v, all layers
STACK_ENTRIES = TOY["cards"] * TOY["slots_per_card"] * TOY["positions_per_slot"] * KV_ENTRIES_PER_TOKEN


def load_session(sdir: Path):
    sess = json.loads((sdir / "session.json").read_text())
    shape = {}
    for name, st in sess["stacks"].items():
        m = re.search(r"turn (\d+), P (\d+), c (\d+)", st["description"])
        t, P, c = map(int, m.groups())
        shape[t] = (P, c)
    pts = []
    for line in (sdir / "times.jsonl").read_text().splitlines():
        r = json.loads(line)
        if r["what"] == "turn":
            P, c = shape[r["t"]]
            pts.append(dict(session=sdir.name, regime="inc", t=r["t"], P=P, c=c, prove=r["prove"],
                            commit_kv=r["commit_kv"], witness=r["witness"], proof=r["proof"], tie=r["tie"]))
        elif r["what"] == "plain":
            c = shape[1][1]
            n = r["t"] * c
            key = -(-n // 64) * 64
            pts.append(dict(session=sdir.name, regime="plain", t=r["t"], n=n, key=key, prove=r["prove"],
                            proof=r["proof"], verify=r["verify"]))
        elif r["what"] == "verify" and r.get("ok"):
            pts.append(dict(session=sdir.name, regime="verify", t=r["t"], seconds=r["seconds"]))
    return pts


def line_fit(xs, ys):
    """Least-squares y = A + B x (exact through two points)."""
    n = len(xs)
    mx, my = sum(xs) / n, sum(ys) / n
    sxx = sum((x - mx) ** 2 for x in xs)
    B = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sxx
    return my - B * mx, B


def pct(pred, meas):
    return 100.0 * (pred - meas) / meas


def main():
    pts = load_session(DATA / "s1") + load_session(DATA / "s2")
    inc = [p for p in pts if p["regime"] == "inc"]
    plain = [p for p in pts if p["regime"] == "plain"]
    ver = [p for p in pts if p["regime"] == "verify"]
    by = lambda S, **kw: [p for p in S if all(p[k] == v for k, v in kw.items())]

    res = {"label": "MEASUREMENT (toy, CPU) and FIT", "toy_shape": TOY, "points": pts, "experiments": []}

    # Experiment 1: fit on session s1, predict session s2 (replicate; same shapes, c 64 vs 61).
    A_inc, rho = line_fit([p["P"] for p in by(inc, session="s1")], [p["prove"] for p in by(inc, session="s1")])
    A_pl, kap = line_fit([p["key"] for p in by(plain, session="s1")], [p["prove"] for p in by(plain, session="s1")])
    preds = []
    for p in by(inc, session="s2"):
        preds.append(dict(what=f"s2 inc t{p['t']} (P={p['P']})", pred=A_inc + rho * p["P"], meas=p["prove"]))
    for p in by(plain, session="s2"):
        preds.append(dict(what=f"s2 plain t{p['t']} (key {p['key']})", pred=A_pl + kap * p["key"], meas=p["prove"]))
    for q in preds:
        q["err_pct"] = pct(q["pred"], q["meas"])
    res["experiments"].append(dict(
        name="fit s1 -> predict s2",
        fitted=dict(inc_intercept_s=A_inc, rho_s_per_prefix_token=rho, plain_intercept_s=A_pl,
                    kappa_s_per_key_position=kap),
        predictions=preds))

    # Experiment 2: fit on turns 1-2 of both sessions (pooled), predict turn 3 (s2).
    t12 = [p for p in inc if p["t"] <= 2]
    A2, rho2 = line_fit([p["P"] for p in t12], [p["prove"] for p in t12])
    t3 = by(inc, session="s2", t=3)[0]
    q = dict(what=f"s2 inc t3 (P={t3['P']})", pred=A2 + rho2 * t3["P"], meas=t3["prove"])
    q["err_pct"] = pct(q["pred"], q["meas"])
    res["experiments"].append(dict(name="fit turns 1-2 (s1+s2) -> predict turn 3",
                                   fitted=dict(inc_intercept_s=A2, rho_s_per_prefix_token=rho2),
                                   predictions=[q]))

    # Experiment 3: cross-regime. Model says turn 1 incremental = plain turn 1 + export.
    cross = []
    for s in ("s1", "s2"):
        i1, p1 = by(inc, session=s, t=1)[0], by(plain, session=s, t=1)[0]
        cross.append(dict(what=f"{s} inc t1 vs plain t1", inc=i1["prove"], plain=p1["prove"],
                          diff_pct=pct(i1["prove"], p1["prove"])))
        i2, p2 = by(inc, session=s, t=2)[0], by(plain, session=s, t=2)[0]
        cross.append(dict(what=f"{s} plain t2 - inc t2 (re-proved prefix minus KV, model: a*P + b*tri(P) - kv)",
                          seconds=p2["prove"] - i2["prove"]))
    res["cross_regime"] = cross

    # Unit constants that ARE separately measured at toy scale.
    ck = [p["commit_kv"] for p in inc]
    res["export"] = dict(
        commit_kv_seconds=ck, mean=sum(ck) / len(ck),
        stack_entries=STACK_ENTRIES,
        e_entry_s=(sum(ck) / len(ck)) / STACK_ENTRIES,
        note="commit+tie of one KV stack, timed outside the batch proof; the stack holds all 256 "
             "positions (vacant rows 0, R2), so this is per committed entry, not per real token")
    res["verifier"] = dict(seconds=[p["seconds"] for p in ver],
                           note="0.2-0.3 s at every turn t<=3, at 0.1 s resolution: per-stack growth v is "
                                "below resolution at toy scale (v < ~0.05 s/stack)")
    res["proof_bytes"] = dict(inc=[(p["session"], p["t"], p["proof"], p["tie"]) for p in inc],
                              plain=[(p["session"], p["t"], p["proof"]) for p in plain])
    res["identifiability"] = [
        "rho lumps b*c (prefix attention), f (read) and g/c (per stack): collinear when c is constant.",
        "kappa lumps trace and attention per key position; two key lengths only.",
        "Turn 3's increment (t2->t3) is %.1f s vs %.1f s for t1->t2 at equal dP: nonlinear in P, a "
        "per-stack term growing with t, or host noise; t>=4 and a second c are needed to tell." % (
            t3["prove"] - by(inc, session="s2", t=2)[0]["prove"],
            by(inc, session="s2", t=2)[0]["prove"] - by(inc, session="s2", t=1)[0]["prove"]),
        "The toy's wall time is dominated by fixed per-batch work (intercepts ~160 s); it does not "
        "constrain the full-size ratios e/a, f/b used in project.py.",
    ]

    OUT.mkdir(exist_ok=True)
    (OUT / "calibration.json").write_text(json.dumps(res, indent=1))
    md = ["# Calibration on the FP2 spike (toy, CPU) — MEASUREMENT + FIT", "",
          "Generated by `costmodel/calibrate.py` from `costmodel/data/spike/`. Wall-clock seconds of the "
          "batch proof (`prove`), toy shape L=4, d_kv=256, 4 slots x 64 positions.", ""]
    for ex in res["experiments"]:
        md += [f"## {ex['name']}", "", "Fitted: " + ", ".join(f"{k} = {v:.4g}" for k, v in ex["fitted"].items()), "",
               "| point | predicted s | measured s | error |", "|---|---|---|---|"]
        md += [f"| {q['what']} | {q['pred']:.1f} | {q['meas']:.1f} | {q['err_pct']:+.1f}% |" for q in ex["predictions"]]
        md.append("")
    md += ["## Cross-regime", ""]
    for c in cross:
        md.append("- " + c["what"] + ": " + (f"{c['inc']:.1f} vs {c['plain']:.1f} s ({c['diff_pct']:+.1f}%)"
                                            if "inc" in c else f"{c['seconds']:.1f} s"))
    md += ["", "## Separately measured", "",
           f"- KV export (commit + tie, outside the batch): {res['export']['mean']:.2f} s per stack of "
           f"{STACK_ENTRIES} entries = {res['export']['e_entry_s']:.2e} s/entry",
           f"- Verifier: {sorted(set(res['verifier']['seconds']))} s per turn; {res['verifier']['note']}",
           "- Tie proof per stack: ~132 KB; batch proof 1.95–2.02 MB, no monotone trend in t (t<=3)", "",
           "## What the data cannot identify", ""] + [f"- {x}" for x in res["identifiability"]]
    (OUT / "calibration.md").write_text("\n".join(md) + "\n")
    print("\n".join(md))


if __name__ == "__main__":
    main()

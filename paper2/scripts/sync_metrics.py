#!/usr/bin/env python3
"""Raw-log-to-LaTeX metrics for paper2 (KV-Prove on FlashProve 2).

Reads the committed raw logs in paper2/data/raw_logs/ (copied read-only from the proving host) and writes
  paper2/generated_metrics.json   every value with its source file:line, or the formula it is derived from
  paper2/generated_metrics.tex    one \\newcommand per value (letters-only names), with the source in a comment

No number in the paper's measurement sections is typed by hand: each is a macro from this file.

Usage:
  python3 scripts/sync_metrics.py          # write both files
  python3 scripts/sync_metrics.py --check  # also print the ledger
"""

import json
import re
import sys
from pathlib import Path

PAPER = Path(__file__).resolve().parent.parent
RAW = PAPER / "data" / "raw_logs" / "thinkpad_s2"
LEDGER = {}
WORDS = "Zero One Two Three Four Five Six Seven Eight Nine".split()


def rel(path):
    return path.relative_to(PAPER).as_posix()


def put(macro, value, unit, fmt, source=None, formula=None):
    assert re.fullmatch(r"m[A-Za-z]+", macro), macro
    assert macro not in LEDGER, macro
    LEDGER[macro] = {"value": value, "formatted": (fmt.format(value) if fmt else "") if not isinstance(value, str) else value,
                     "unit": unit, "source": source, "formula": formula}


def times():
    """times.jsonl: one JSON record per line, written by spike/session.py note()."""
    path = RAW / "times.jsonl"
    rows = [(n, json.loads(line)) for n, line in enumerate(path.read_text().splitlines(), 1) if line.strip()]
    src = lambda n: f"{rel(path)}:{n}"
    first_model = next((n, r) for n, r in rows if r["what"] == "commit model")
    put("mCommitModelFirst", first_model[1]["seconds"], "s", "{:.0f}", src(first_model[0]))
    inc, plain = {}, {}
    for n, r in rows:
        if r["what"] == "turn":
            t, w = r["t"], WORDS[r["t"]]
            inc[t] = r
            put(f"mIncProve{w}", r["prove"], "s", "{:.0f}", src(n))
            put(f"mIncWitness{w}", r["witness"], "s", "{:.0f}", src(n))
            put(f"mIncCommitKv{w}", r["commit_kv"], "s", "{:.1f}", src(n))
            put(f"mIncProof{w}", r["proof"] / 1e6, "MB", "{:.2f}", src(n), "bytes / 1e6")
            put(f"mIncProofBytes{w}", r["proof"], "B", "{:,}", src(n))
            put(f"mIncTie{w}", r["tie"] / 1e3, "kB", "{:.0f}", src(n), "bytes / 1e3")
        elif r["what"] == "verify" and r.get("ok"):
            put(f"mIncVerify{WORDS[r['t']]}", r["seconds"], "s", "{:.1f}", src(n))
        elif r["what"] == "plain":
            t, w = r["t"], WORDS[r["t"]]
            plain[t] = r
            put(f"mPlainProve{w}", r["prove"], "s", "{:.0f}", src(n))
            put(f"mPlainVerify{w}", r["verify"], "s", "{:.1f}", src(n))
            put(f"mPlainProof{w}", r["proof"] / 1e6, "MB", "{:.2f}", src(n), "bytes / 1e6")
            put(f"mPlainProofBytes{w}", r["proof"], "B", "{:,}", src(n))
    both = sorted(inc.keys() & plain.keys())
    put("mTurnsMeasured", len(inc), "turns", "{}", rel(path), "count of 'turn' records")
    put("mPlainMeasured", len(plain), "runs", "{}", rel(path), "count of 'plain' records")
    ci, cp = sum(inc[t]["prove"] for t in both), sum(plain[t]["prove"] for t in both)
    put("mIncCumBoth", ci, "s", "{:.0f}", None, f"sum of incremental prove over turns {both}")
    put("mPlainCumBoth", cp, "s", "{:.0f}", None, f"sum of plain prove over turns {both}")
    put("mCumRatioBoth", cp / ci, "x", "{:.2f}", None, "mPlainCumBoth / mIncCumBoth")
    # plain FP2 on the joined text of turns 1..2 is a post-hoc single-shot proof of the 2-turn session
    put("mTaxMeasTwo", ci / plain[2]["prove"], "x", "{:.2f}", None, "mIncCumBoth / mPlainProveTwo (cumulative incremental over post-hoc single-shot, N=2)")
    put("mTaxGapTwo", ci - plain[2]["prove"], "s", "{:.0f}", None, "mIncCumBoth - mPlainProveTwo")
    # End to end: each regime's prover work per turn, with the same accounting. A plain run is one prover call
    # that computes its own witness; an incremental turn is a witness pass, the KV commitment's setup and tie,
    # and the batch proof. The model's one-time setup is the same for all regimes and left out.
    e2e = {t: inc[t]["witness"] + inc[t]["commit_kv"] + inc[t]["prove"] for t in both}
    for t in both:
        put(f"mIncEtoE{WORDS[t]}", e2e[t], "s", "{:.0f}", None, f"turn {t}: witness + commit_kv + prove")
    ce = sum(e2e.values())
    put("mIncEtoECumBoth", ce, "s", "{:.0f}", None, f"sum of end-to-end incremental over turns {both}")
    put("mTaxEtoETwo", ce / plain[2]["prove"], "x", "{:.2f}", None, "mIncEtoECumBoth / mPlainProveTwo")
    put("mNaiveOverIncEtoE", cp / ce, "x", "{:.2f}", None, "mPlainCumBoth / mIncEtoECumBoth")
    # three regimes at N = 2, cumulative bytes and the latency before the action of turn 2
    bi = sum(inc[t]["proof"] + inc[t]["tie"] for t in both) / 1e6
    put("mIncBytesCumTwo", bi, "MB", "{:.2f}", None, "sum over turns 1-2 of batch + tie bytes / 1e6")
    put("mNaiveBytesCumTwo", sum(plain[t]["proof"] for t in both) / 1e6, "MB", "{:.2f}", None, "sum over turns 1-2 of plain bytes / 1e6")
    put("mIncLatTwo", inc[2]["witness"] + inc[2]["commit_kv"] + inc[2]["prove"], "s", "{:.0f}", None, "turn 2: witness + commit_kv + prove")
    put("mNaiveLatTwo", plain[2]["prove"], "s", "{:.0f}", None, "plain turn 2 prove")
    tampers = [(n, r) for n, r in rows if r["what"] == "tamper"]
    put("mTampersRun", len(tampers), "tests", "{}", rel(path), "count of 'tamper' records")
    put("mTampersRejected", sum(r["rejected"] for _, r in tampers), "tests", "{}", rel(path), "count with rejected=true")
    for n, r in tampers:
        name = "".join(WORDS[int(c)] if c.isdigit() else c.capitalize() for c in re.split(r"[-]|(\d)", r["kind"]) if c)
        put(f"mTamper{name}", "rejected" if r["rejected"] else "ACCEPTED", "", "{}", src(n))


def compares():
    for t in (1, 2):
        path = RAW / f"compare{t}.txt"
        lines = path.read_text().splitlines()
        n, last = len(lines), lines[-1]
        m = re.fullmatch(r"compared (\d+) tensors: (ALL BIT-EQUAL|NOT EQUAL)", last)
        assert m, last
        put(f"mCompareCount{WORDS[t]}", int(m.group(1)), "tensors", "{}", f"{rel(path)}:{n}")
        put(f"mCompareResult{WORDS[t]}", "all bit-equal" if m.group(2) == "ALL BIT-EQUAL" else "not equal", "", "{}", f"{rel(path)}:{n}")
        sg = [(i, x) for i, x in enumerate(lines, 1) if x.startswith("head/safeguard logits")]
        if sg:
            i, x = sg[0]
            put(f"mCompareSafeguard{WORDS[t]}", "equal" if x.split(":")[1].split()[0].lower() == "equal" else "differs", "", "{}", f"{rel(path)}:{i}")


COST = PAPER / "data" / "costmodel"


def calibration():
    path = COST / "calibration.json"
    d = json.loads(path.read_text())
    exp = next(x for x in d["experiments"] if x["name"] == "fit s1 -> predict s2")
    f = exp["fitted"]
    src = lambda k: f"{rel(path)}#experiments['fit s1 -> predict s2'].{k}"
    put("mCalIncIntercept", f["inc_intercept_s"], "s", "{:.0f}", src("fitted.inc_intercept_s"))
    put("mCalRho", f["rho_s_per_prefix_token"], "s/token", "{:.2f}", src("fitted.rho_s_per_prefix_token"))
    put("mCalPlainIntercept", f["plain_intercept_s"], "s", "{:.0f}", src("fitted.plain_intercept_s"))
    put("mCalKappa", f["kappa_s_per_key_position"], "s/position", "{:.2f}", src("fitted.kappa_s_per_key_position"))
    names = {"s2 inc t1 (P=0)": "IncOne", "s2 inc t2 (P=61)": "IncTwo", "s2 inc t3 (P=122)": "IncThree",
             "s2 plain t1 (key 64)": "PlainOne", "s2 plain t2 (key 128)": "PlainTwo"}
    for i, x in enumerate(exp["predictions"]):
        w = names[x["what"]]
        put(f"mCalPred{w}", x["pred"], "s", "{:.0f}", src(f"predictions[{i}].pred"))
        put(f"mCalErr{w}", x["err_pct"], "%", "{:+.1f}", src(f"predictions[{i}].err_pct"))


def projection():
    """PROJECTION macros: mP<Spec><Session><Level><Quantity>, Spec in {Fast, Hid}, Session in {A, B, C}."""
    path = COST / "projection.json"
    d = json.loads(path.read_text())
    fx = lambda x: "{:.2f}".format(x) if x < 10 else "{:.1f}".format(x)
    hrs = lambda x: x / 3600
    hf = lambda x: "{:.3f}".format(x) if x < 0.1 else ("{:.2f}".format(x) if x < 10 else "{:.1f}".format(x))
    for i, r in enumerate(d["results"]):
        sp = {"fastest": "Fast", "hidden": "Hid"}[r["spec"]]
        S = r["scenario"][0]
        src = lambda k: f"{rel(path)}#results[{i}].{k}"
        for lvl, L in (("low", "Low"), ("central", "Central"), ("high", "High")):
            v = r["levels"][lvl]
            k = f"mP{sp}{S}{L}"
            for q, key in (("Post", "posthoc_cum"), ("Re", "reprove_cum"), ("IncM", "inc_m_cum"),
                           ("IncNoMerge", "inc_nomerge_cum"), ("IncAlone", "inc_alone_cum")):
                put(k + q, hrs(v[key]), "H100-h", None, src(f"levels.{lvl}.{key}"), "H100-s / 3600")
                LEDGER[k + q]["formatted"] = hf(hrs(v[key]))
            for q, key in (("TaxM", "tax_m"), ("TaxNoMerge", "tax_nomerge"), ("TaxAlone", "tax_alone"), ("TaxRe", "tax_reprove")):
                put(k + q, v[key], "x", None, src(f"levels.{lvl}.{key}"))
                LEDGER[k + q]["formatted"] = fx(v[key])
            put(k + "Cross", v["first_cheaper_than_naive"] + 1, "turn", "{}", src(f"levels.{lvl}.first_cheaper_than_naive"), "0-indexed + 1")
            put(k + "VerMax", v["ver_m_turn_max"], "s", "{:.2f}", src(f"levels.{lvl}.ver_m_turn_max"))
            put(k + "VerNoMerge", v["ver_nomerge_turn_last"], "s", "{:.2f}", src(f"levels.{lvl}.ver_nomerge_turn_last"))
            put(k + "BytesMax", v["bytes_m_turn_max_MB"], "MB", "{:.1f}", src(f"levels.{lvl}.bytes_m_turn_max_MB"))
        for q, key, fmt in (("ReFP", "reprove_fp2", "{:.1f}"), ("PostFP", "posthoc_fp2", "{:.3f}")):
            x = r[key]["padded"]
            put(f"mP{sp}{S}{q}", "no key" if x is None else hrs(x), "H100-h", fmt, src(f"{key}.padded"), "H100-s / 3600; null = no FP2 key that long")


def main():
    times()
    compares()
    calibration()
    projection()
    (PAPER / "generated_metrics.json").write_text(json.dumps(LEDGER, indent=1) + "\n")
    out = ["% AUTO-GENERATED by paper2/scripts/sync_metrics.py from paper2/data/raw_logs/. Do not edit by hand.", ""]
    for macro, r in LEDGER.items():
        origin = r["source"] or f"derived({r['formula']})"
        out.append(f"\\newcommand{{\\{macro}}}{{{r['formatted']}}}% [{r['unit']}] <- {origin}")
    (PAPER / "generated_metrics.tex").write_text("\n".join(out) + "\n")
    if "--check" in sys.argv:
        for macro, r in LEDGER.items():
            print(f"{macro:28} {r['formatted']:>14} {r['unit']:8} {r['source'] or 'derived: ' + r['formula']}")


if __name__ == "__main__":
    main()

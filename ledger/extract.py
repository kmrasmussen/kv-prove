#!/usr/bin/env python3
"""KV-Prove evidence ledger: derive metrics.json and CLAIMS.md from raw files only.

Stdlib only. Reads nothing outside ledger/raw/ (snapshotted by ledger/snapshot.py)
and docs/project/{VERDICT,SKEPTIC}-2026-12-19.md (for the verbatim limits).
Writes ledger/metrics.json and ledger/CLAIMS.md. Output is deterministic: running
it twice gives byte-identical files.

Every number in CLAIMS.md is rendered from a metrics.json record by fmt(); a
final audit (audit_claims) fails the run if CLAIMS.md holds a number that is not
the rendering of some record, outside verbatim quotes and code spans.

Vocabulary (docs/project/CONTEXT-FOR-AGENTS.md section 1): the three regimes are
named, never numbered: "post-hoc single-shot", "naive re-proving", "incremental".
Every record says per_turn or cumulative, and measured, planning-proxy, model or
projection.
"""
import json
import os
import re
import statistics
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
RAW = os.path.join(HERE, "raw")

POSTHOC, NAIVE, INC = "post-hoc single-shot", "naive re-proving", "incremental"
SEC_TOY = "toy ~12-bit, uncertified"


# --------------------------------------------------------------------------- io
def rel(path):
    return os.path.relpath(path, ROOT)


def raw(p):
    return os.path.join(RAW, p)


def jsonl(p):
    """[(line_number, record)] of a jsonl file under raw/."""
    out = []
    with open(raw(p)) as f:
        for i, line in enumerate(f, 1):
            line = line.strip()
            if line:
                out.append((i, json.loads(line)))
    return out


def text(p):
    with open(raw(p)) as f:
        return f.read()


def grep_line(p, pattern):
    """(line_number, match) of the first line of raw file p matching pattern."""
    rx = re.compile(pattern)
    with open(raw(p)) as f:
        for i, line in enumerate(f, 1):
            m = rx.search(line)
            if m:
                return i, m
    raise SystemExit(f"{p}: no line matches {pattern!r}")


def src(p, loc):
    return {"file": "ledger/raw/" + p, "at": loc}


# ---------------------------------------------------------------------- records
METRICS = {}

FIELDS = ("name", "value", "unit", "regime", "scope", "kind", "n", "keys", "security",
          "build", "host", "contended", "source")


def rec(id_, name, value, unit, *, regime, scope, kind, n, ctx, source, computed=None, notes=None):
    assert id_ not in METRICS, id_
    assert scope in ("per_turn", "cumulative", "per_run", "per_batch", "count"), scope
    assert kind in ("measured", "planning-proxy", "model", "projection", "diagnosis"), kind
    r = {
        "id": id_, "name": name, "value": value, "unit": unit, "regime": regime,
        "scope": scope, "kind": kind, "n": n,
        "keys": ctx["keys"], "security": ctx["security"], "build": ctx["build"],
        "host": ctx["host"], "contended": ctx["contended"], "source": source,
    }
    if computed:
        r["computed"] = computed
    if notes:
        r["notes"] = notes
    METRICS[id_] = r
    return value


def derive(id_, name, value, unit, inputs, formula, *, regime, scope, kind=None, notes=None, ctx=None):
    """A number computed from other records; inherits their labels (and refuses mixes)."""
    ins = [METRICS[i] for i in inputs]
    kinds = {m["kind"] for m in ins}
    kind = kind or (kinds.pop() if len(kinds) == 1 else None)
    assert kind, f"{id_}: inputs mix kinds {kinds}"
    if ctx is None:
        builds = sorted({m["build"] for m in ins})
        hosts = sorted({m["host"] for m in ins})
        keys = sorted({str(m["keys"]) for m in ins})
        ctx = {
            "keys": keys[0] if len(keys) == 1 else "mixed: " + ", ".join(keys),
            "security": ins[0]["security"],
            "build": builds[0] if len(builds) == 1 else "MIXED: " + " | ".join(builds),
            "host": hosts[0] if len(hosts) == 1 else "MIXED: " + " | ".join(hosts),
            "contended": any(bool(m["contended"]) for m in ins),
        }
    n = min((m["n"] for m in ins if isinstance(m["n"], int)), default=None)
    return rec(id_, name, value, unit, regime=regime, scope=scope, kind=kind, n=n, ctx=ctx,
               source={"derived_from": list(inputs)}, computed=formula, notes=notes)


def r2(x):
    return round(x, 2)


def r1(x):
    return round(x, 1)


# ------------------------------------------------------------------- H100 run 1
H = "h100-s1/"


def h100():
    # Build provenance, from the run's own log and records.
    ln, m = grep_line(H + "lanes/s1.log", r"manifest: series (\S+) source (\S+) (\S+)")
    series_name = m.group(1).split("/")[-1]
    _, m2 = grep_line(H + "lanes/s1.log", r"run (\d+) success (\S+) ([0-9a-f]{40})")
    run_id, kv_commit = m2.group(1), m2.group(3)[:12]
    rows = {}
    for g in ("gNa", "gN1", "gI1"):
        rows[g] = jsonl(H + f"s1/{g}/series.jsonl")
    pre = jsonl(H + "s1/gNa/series.prepatch.jsonl")
    shas = {r["prover_sha256"] for g in rows.values() for _, r in g} | {r["prover_sha256"] for _, r in pre}
    runs = {r["run_id"] for g in rows.values() for _, r in g} | {r["run_id"] for _, r in pre}
    assert runs == {run_id}, runs  # one CI build for every H100 row: no mixed builds
    assert len(shas) == 1, shas
    sha = shas.pop()
    for g in rows.values():
        for _, r in g:
            assert r["keys"].startswith("real"), r["keys"]
            assert r["mock"] is False
    configs = {r["config"] for g in rows.values() for _, r in g}
    assert len(configs) == 1, configs
    cfg = configs.pop()
    C = int(re.search(r"C=(\d+)", cfg).group(1))
    ctx = {"keys": "real", "security": SEC_TOY,
           "build": f"CI run {run_id} (series {series_name}, source {m.group(2)} {m.group(3)}, kv-prove {kv_commit}; prover sha256 {sha[:16]})",
           "host": "H100 pod", "contended": True}
    note_c = ("n = 1; other lanes ran on the same pod's CPUs at the same time (see h100.load.*); "
              "toy spec, config '" + cfg + "'")

    # Contention evidence: host load seen in every times.jsonl row, and GPU overlap.
    loads = []
    for g in ("gNa", "gN1", "gI1"):
        for _, r in jsonl(H + f"s1/{g}/times.jsonl"):
            if isinstance(r.get("load"), (int, float)):
                loads.append(r["load"])
    _, nproc_m = grep_line(H + "lanes/s1.log", r"^(\d+)$")
    nproc = int(nproc_m.group(1))
    rec("h100.nproc", "CPU cores on the H100 pod", nproc, "cores", regime=None, scope="per_run",
        kind="measured", n=1, ctx=ctx, source=src(H + "lanes/s1.log", "line with nproc output"))
    rec("h100.load.min", "lowest 1-min load average in any H100 times.jsonl row", r1(min(loads)), "load",
        regime=None, scope="per_run", kind="measured", n=len(loads), ctx=ctx,
        source=src(H + "s1/{gNa,gN1,gI1}/times.jsonl", "key 'load', all rows"))
    rec("h100.load.max", "highest 1-min load average in any H100 times.jsonl row", r1(max(loads)), "load",
        regime=None, scope="per_run", kind="measured", n=len(loads), ctx=ctx,
        source=src(H + "s1/{gNa,gN1,gI1}/times.jsonl", "key 'load', all rows"))
    busy = [r for _, r in jsonl(H + "lanes/gpu-busy.jsonl")]
    ev = []
    for r in busy:
        ev.append((r["start"], 1))
        # 'seconds' is rounded to 0.01 s, so a call that starts right as another
        # ends can appear to overlap it by up to half a rounding step.
        ev.append((r["start"] + r["seconds"] - 0.005, -1))
    cur = peak = 0
    for _, d in sorted(ev, key=lambda e: (e[0], e[1])):
        cur += d
        peak = max(peak, cur)
    rec("h100.gpu.max_concurrent_calls", "most GPU calls in flight at once (gpu-busy.jsonl intervals)", peak,
        "calls", regime=None, scope="per_run", kind="measured", n=len(busy), ctx=ctx,
        source=src(H + "lanes/gpu-busy.jsonl", "keys 'start','seconds', all rows"),
        notes="1 means the GPU lock serialized every GPU call across lanes; CPU work still overlapped. "
              "Interval ends are taken 0.005 s early: 'seconds' is rounded to 0.01 s")
    rec("h100.gpu.waited_max_s", "longest wait for the GPU lock", r1(max(r["waited"] for r in busy)), "s",
        regime=None, scope="per_run", kind="measured", n=len(busy), ctx=ctx,
        source=src(H + "lanes/gpu-busy.jsonl", "key 'waited', all rows"))

    # --- naive re-proving, one session per request (gNa), t = 1..127
    gna = {}
    for ln, r in rows["gNa"]:
        t = r["t"]
        assert r["k"] == 1 and r["regime"] == "naive"
        if not r["ok"]:
            continue
        gna[t] = ln
        s = lambda k: src(H + "s1/gNa/series.jsonl", f"line {ln}, key '{k}'")
        pid = f"h100.naive.k1.t{t}"
        rec(pid + ".prove_s", f"naive re-proving, 1 session, turn {t}: GPU prove time", r["prove_s"], "s",
            regime=NAIVE, scope="per_turn", kind="measured", n=1, ctx=ctx, source=s("prove_s"), notes=note_c)
        rec(pid + ".verify_s", f"naive re-proving, 1 session, turn {t}: client verify time", r["verify_s"], "s",
            regime=NAIVE, scope="per_turn", kind="measured", n=1, ctx=ctx, source=s("verify_s"), notes=note_c)
        rec(pid + ".proof_bytes", f"naive re-proving, 1 session, turn {t}: proof size", r["proof_bytes"], "bytes",
            regime=NAIVE, scope="per_turn", kind="measured", n=1, ctx=ctx, source=s("proof_bytes"))
    ts = sorted(gna)
    # The same config's planner dry-check rows give positions = C * t for plain requests;
    # check that relation on the raw dry-check table before using it.
    for _, d in jsonl("drycheck/results.jsonl"):
        if d["kind"] == "plain" and not d.get("error"):
            assert d["positions"] == d["C"] * d["t"], d
    rec("h100.config.C", "positions per turn in the H100 config", C, "positions", regime=None, scope="per_turn",
        kind="measured", n=1, ctx=ctx, source=src(H + "s1/gNa/series.jsonl", "key 'config' (all rows)"))
    cs = {r.get("c") for g in ("gNa",) for _, r in jsonl(H + f"s1/{g}/times.jsonl") if r.get("what") == "gpu plain"}
    assert len(cs) == 1
    c_text = cs.pop()
    rec("h100.config.c", "text tokens per turn in the H100 config", c_text, "tokens", regime=None,
        scope="per_turn", kind="measured", n=1, ctx=ctx,
        source=src(H + "s1/gNa/times.jsonl", "key 'c' of 'gpu plain' rows"))
    tmax = ts[-1]
    derive(f"h100.naive.k1.t{tmax}.positions", f"positions proved by naive re-proving at turn {tmax}", C * tmax,
           "positions", ["h100.config.C"], f"C x t = {C} x {tmax} (relation checked on drycheck/results.jsonl plain rows)",
           regime=NAIVE, scope="per_turn")
    derive(f"h100.naive.k1.t{tmax}.text_tokens", f"text tokens in the history at turn {tmax}", c_text * tmax,
           "tokens", ["h100.config.c"], f"c x t = {c_text} x {tmax}", regime=NAIVE, scope="per_turn")
    # prepatch rep (an earlier pass of the same lane; only t = 1 completed)
    for ln, r in pre:
        if r["ok"]:
            s = lambda k: src(H + "s1/gNa/series.prepatch.jsonl", f"line {ln}, key '{k}'")
            pid = f"h100.naive.k1.t{r['t']}.rep0"
            rec(pid + ".prove_s", f"naive re-proving, 1 session, turn {r['t']}, earlier rep: GPU prove time",
                r["prove_s"], "s", regime=NAIVE, scope="per_turn", kind="measured", n=1, ctx=ctx,
                source=s("prove_s"), notes=note_c)
            rec(pid + ".verify_s", f"naive re-proving, 1 session, turn {r['t']}, earlier rep: client verify time",
                r["verify_s"], "s", regime=NAIVE, scope="per_turn", kind="measured", n=1, ctx=ctx,
                source=s("verify_s"), notes=note_c)
    rec("h100.naive.k1.prepatch.failed_rows", "earlier naive 1-session pass: rows that did not complete",
        sum(1 for _, r in pre if not r["ok"]), "rows", regime=NAIVE, scope="count", kind="measured", n=1,
        ctx=ctx, source=src(H + "s1/gNa/series.prepatch.jsonl", "key 'ok' false"))
    rec("h100.naive.k1.rows_ok", "naive 1-session rows that completed and were accepted", len(ts), "rows",
        regime=NAIVE, scope="count", kind="measured", n=1, ctx=ctx,
        source=src(H + "s1/gNa/series.jsonl", "key 'ok' true"))

    a, b = f"h100.naive.k1.t{ts[0]}", f"h100.naive.k1.t{tmax}"
    derive("cmp.naive_flat.prove_ratio", f"naive GPU prove time, turn {tmax} / turn {ts[0]}",
           r2(METRICS[b + ".prove_s"]["value"] / METRICS[a + ".prove_s"]["value"]), "x",
           [a + ".prove_s", b + ".prove_s"], "prove(t_max) / prove(t1)", regime=NAIVE, scope="per_turn")
    pv = [METRICS[f"h100.naive.k1.t{t}.prove_s"]["value"] for t in ts]
    derive("cmp.naive_flat.prove_min", "naive GPU prove time, smallest over all turns", min(pv), "s",
           [f"h100.naive.k1.t{t}.prove_s" for t in ts], "min over t", regime=NAIVE, scope="per_turn")
    derive("cmp.naive_flat.prove_max", "naive GPU prove time, largest over all turns", max(pv), "s",
           [f"h100.naive.k1.t{t}.prove_s" for t in ts], "max over t", regime=NAIVE, scope="per_turn")
    # least-squares slope of prove time against t
    mx, my = statistics.fmean(ts), statistics.fmean(pv)
    slope = sum((x - mx) * (y - my) for x, y in zip(ts, pv)) / sum((x - mx) ** 2 for x in ts)
    derive("cmp.naive_flat.prove_slope_ms_per_turn", "naive GPU prove time: least-squares slope against t",
           round(slope * 1000, 1), "ms/turn", [f"h100.naive.k1.t{t}.prove_s" for t in ts],
           "OLS slope of prove_s on t over all accepted rows, x1000", regime=NAIVE, scope="per_turn")
    derive("cmp.naive_growth.proof_ratio", f"naive proof size, turn {tmax} / turn {ts[0]}",
           r2(METRICS[b + ".proof_bytes"]["value"] / METRICS[a + ".proof_bytes"]["value"]), "x",
           [a + ".proof_bytes", b + ".proof_bytes"], "proof(t_max) / proof(t1)", regime=NAIVE, scope="per_turn")
    derive("cmp.naive_growth.verify_ratio", f"naive verify time, turn {tmax} / turn {ts[0]} (same pass)",
           r2(METRICS[b + ".verify_s"]["value"] / METRICS[a + ".verify_s"]["value"]), "x",
           [a + ".verify_s", b + ".verify_s"], "verify(t_max) / verify(t1)", regime=NAIVE, scope="per_turn")
    if f"{a}.rep0.verify_s" in METRICS:
        derive("cmp.naive_growth.verify_ratio_vs_rep0", f"naive verify time, turn {tmax} / turn 1 of the earlier pass",
               r2(METRICS[b + ".verify_s"]["value"] / METRICS[a + ".rep0.verify_s"]["value"]), "x",
               [a + ".rep0.verify_s", b + ".verify_s"], "verify(t_max) / verify(t1, earlier pass)",
               regime=NAIVE, scope="per_turn",
               notes="the turn-1 verify time is itself n = 1 and differs between the two passes")
    vsmall = [t for t in ts if t <= 16]
    vv = [METRICS[f"h100.naive.k1.t{t}.verify_s"]["value"] for t in vsmall]
    derive("cmp.naive_growth.verify_min_t1_16", "naive verify time, smallest over turns 1-16", min(vv), "s",
           [f"h100.naive.k1.t{t}.verify_s" for t in vsmall], "min over t <= 16", regime=NAIVE, scope="per_turn")
    derive("cmp.naive_growth.verify_max_t1_16", "naive verify time, largest over turns 1-16", max(vv), "s",
           [f"h100.naive.k1.t{t}.verify_s" for t in vsmall], "max over t <= 16", regime=NAIVE, scope="per_turn")

    # naive planning on the pod's CPU (provider side), t = 1..8 from times.jsonl, larger t from lane logs
    for ln, r in jsonl(H + "s1/gNa/times.jsonl"):
        if r["what"] == "plan" and r.get("side") == "provider" and r["run"].startswith("plain"):
            t = int(r["run"][5:])
            rec(f"h100.naive.k1.t{t}.plan_provider_s", f"naive, turn {t}: provider CPU planning time",
                r["seconds"], "s", regime=NAIVE, scope="per_turn", kind="measured", n=1, ctx=ctx,
                source=src(H + "s1/gNa/times.jsonl", f"line {ln}, key 'seconds'"),
                notes="several plans ran in parallel on a loaded CPU; not a timing of the plan alone")

    # --- naive re-proving, 4 sessions per batch (gN1)
    each = {}
    for ln, r in jsonl(H + "s1/gN1/times.jsonl"):
        if r["what"] == "gpu batch plain verify":
            each[r["t"]] = (ln, r)
    gn1 = {}
    for ln, r in rows["gN1"]:
        t = r["t"]
        assert r["k"] == 4 and r["regime"] == "naive"
        gn1[t] = r
        s = lambda k: src(H + "s1/gN1/series.jsonl", f"line {ln}, key '{k}'")
        pid = f"h100.naive.k4.t{t}"
        rec(pid + ".prove_s", f"naive re-proving, 4-session batch, turn {t}: GPU prove time", r["prove_s"], "s",
            regime=NAIVE, scope="per_turn", kind="measured", n=1, ctx=ctx, source=s("prove_s"), notes=note_c)
        rec(pid + ".verify_s", f"naive re-proving, 4-session batch, turn {t}: verify time, all 4 clients",
            r["verify_s"], "s", regime=NAIVE, scope="per_turn", kind="measured", n=1, ctx=ctx,
            source=s("verify_s"), notes=note_c)
        rec(pid + ".proof_bytes", f"naive re-proving, 4-session batch, turn {t}: proof size", r["proof_bytes"],
            "bytes", regime=NAIVE, scope="per_turn", kind="measured", n=1, ctx=ctx, source=s("proof_bytes"))
        eln, er = each[t]
        nacc = sum(1 for c in er["each"] if c["ok"])
        rec(pid + ".clients_accept", f"naive 4-session batch, turn {t}: clients that accept", nacc, "of 4",
            regime=NAIVE, scope="count", kind="measured", n=1, ctx=ctx,
            source=src(H + "s1/gN1/times.jsonl", f"line {eln}, key 'each[].ok'"))
    vl = [each[t] for t in sorted(each)]
    rec("h100.naive.k4.client_verdicts_yes", "naive 4-session batches t = 1..8: client verdicts YES on the H100",
        sum(1 for _, er in vl for c in er["each"] if c["ok"]), "verdicts", regime=NAIVE, scope="count", kind="measured",
        n=1, ctx=ctx, source=src(H + "s1/gN1/times.jsonl", "lines " + ",".join(str(l) for l, _ in vl) + ", key 'each[].ok'"))
    rec("h100.naive.k4.client_verdicts_total", "naive 4-session batches t = 1..8: client verdicts on the H100",
        sum(len(er["each"]) for _, er in vl), "verdicts", regime=NAIVE, scope="count", kind="measured",
        n=1, ctx=ctx, source=src(H + "s1/gN1/times.jsonl", "lines " + ",".join(str(l) for l, _ in vl) + ", key 'each[]'"))
    for ln, r in jsonl(H + "s1/gN1/times.jsonl"):
        if r["what"] == "gpu batch plain" and r["t"] == 1 and r["prove"] != gn1[1]["prove_s"]:
            rec("h100.naive.k4.t1.rep0.prove_s", "naive 4-session batch, turn 1, earlier rep: GPU prove time",
                r["prove"], "s", regime=NAIVE, scope="per_turn", kind="measured", n=1, ctx=ctx,
                source=src(H + "s1/gN1/times.jsonl", f"line {ln}, key 'prove'"),
                notes="this earlier rep has no verify row")

    # --- incremental, 4 sessions per batch (gI1)
    per_client = {}
    for ln, r in jsonl(H + "s1/gI1/times.jsonl"):
        if r["what"] == "verify batch":
            per_client.setdefault(r["b"], []).append((ln, r))
    roots = {r["b"]: (ln, r) for ln, r in jsonl(H + "s1/gI1/times.jsonl") if r["what"] == "gpu batch roots"}
    gi1 = {}
    for ln, r in rows["gI1"]:
        t = r["t"]
        assert r["k"] == 4 and r["regime"] == "incremental"
        gi1[t] = r
        s = lambda k: src(H + "s1/gI1/series.jsonl", f"line {ln}, key '{k}'")
        pid = f"h100.inc.k4.b{t}"
        for key, nm, unit, extra in (
            ("prove_s", "GPU prove time (batch proof)", "s", None),
            ("kv_setup_tie_s", "GPU KV stack setup and tie, 4 stacks", "s", None),
            ("witness_s", "CPU witness pass", "s", "runs on the pod's CPU, which other lanes shared"),
            ("verify_s", "verify time, all 4 clients", "s", None),
            ("proof_bytes", "batch proof size", "bytes", None),
            ("tie_bytes", "tie size", "bytes", None),
        ):
            rec(f"{pid}.{key}", f"incremental, 4-session batch b{t}: {nm}", r[key], unit, regime=INC,
                scope="per_turn", kind="measured", n=1, ctx=ctx, source=s(key),
                notes=(note_c + ("; " + extra if extra else "")) if unit == "s" else None)
        cl = per_client.get(t, [])
        rec(pid + ".clients_accept", f"incremental b{t}: clients that accept", sum(1 for _, c in cl if c["ok"]),
            "of 4", regime=INC, scope="count", kind="measured", n=1, ctx=ctx,
            source=src(H + "s1/gI1/times.jsonl", "lines " + ",".join(str(l) for l, _ in cl) + ", key 'ok'"))
        rln, rr = roots[t]
        rec(pid + ".gpu_roots_equal_cpu", f"incremental b{t}: GPU roots equal the CPU's (1 = yes)",
            int(rr["root_equal"]), "bool", regime=INC, scope="count", kind="measured", n=1, ctx=ctx,
            source=src(H + "s1/gI1/times.jsonl", f"line {rln}, key 'root_equal'"))
        for cln, c in cl:
            cid = f"{pid}.{c['client']}"
            rec(cid + ".verify_s", f"incremental b{t}, {c['client']}: whole client check", c["seconds"], "s",
                regime=INC, scope="per_turn", kind="measured", n=1, ctx=ctx,
                source=src(H + "s1/gI1/times.jsonl", f"line {cln}, key 'seconds'"), notes=note_c)
            rec(cid + ".foreign_ties_s", f"incremental b{t}, {c['client']}: verifying the other sessions' ties",
                c["foreign_ties"], "s", regime=INC, scope="per_turn", kind="measured", n=1, ctx=ctx,
                source=src(H + "s1/gI1/times.jsonl", f"line {cln}, key 'foreign_ties'"), notes=note_c)
            rec(cid + ".foreign_stacks", f"incremental b{t}, {c['client']}: other sessions' stacks it checks",
                c["others"], "stacks", regime=INC, scope="count", kind="measured", n=1, ctx=ctx,
                source=src(H + "s1/gI1/times.jsonl", f"line {cln}, key 'others'"))
    for ln, r in jsonl(H + "s1/gI1/times.jsonl"):
        if r["what"] == "commit model":
            b = r["run"]
            rec(f"h100.inc.k4.{b}.cpu_model_commit_s",
                f"incremental {b}: CPU model commit ({'reused' if r['reused'] else 'fresh'})", r["seconds"], "s",
                regime=INC, scope="per_turn", kind="measured", n=1, ctx=ctx,
                source=src(H + "s1/gI1/times.jsonl", f"line {ln}, key 'seconds'"), notes=note_c)
    bs = sorted(gi1)
    b1, bl = bs[0], bs[-1]
    b4 = 4 if 4 in gi1 else bl
    for lo, hi, tag in ((b1, b4, "b1_b4"), (b1, bl, "b1_blast")):
        if tag == "b1_blast" and hi == b4:
            continue
        derive(f"cmp.inc.{tag}.proof_ratio", f"incremental proof size, b{hi} / b{lo}",
               r2(gi1[hi]["proof_bytes"] / gi1[lo]["proof_bytes"]), "x",
               [f"h100.inc.k4.b{lo}.proof_bytes", f"h100.inc.k4.b{hi}.proof_bytes"], "proof(b_hi)/proof(b_lo)",
               regime=INC, scope="per_turn")
        derive(f"cmp.inc.{tag}.verify_ratio", f"incremental all-client verify, b{hi} / b{lo}",
               r2(gi1[hi]["verify_s"] / gi1[lo]["verify_s"]), "x",
               [f"h100.inc.k4.b{lo}.verify_s", f"h100.inc.k4.b{hi}.verify_s"], "verify(b_hi)/verify(b_lo)",
               regime=INC, scope="per_turn")
    # share of each client's check spent on other sessions' ties, at the last batch
    cl = per_client[bl]
    tot = sum(c["seconds"] for _, c in cl)
    ft = sum(c["foreign_ties"] for _, c in cl)
    derive(f"cmp.inc.b{bl}.foreign_ties_share", f"incremental b{bl}: share of client check time spent on other sessions' ties",
           r2(ft / tot), "fraction", [f"h100.inc.k4.b{bl}.{c['client']}.foreign_ties_s" for _, c in cl]
           + [f"h100.inc.k4.b{bl}.{c['client']}.verify_s" for _, c in cl],
           "sum(foreign_ties) / sum(seconds) over the 4 clients", regime=INC, scope="per_turn")
    # CPU witness pass
    wids = [f"h100.inc.k4.b{t}.witness_s" for t in bs]
    wv = [gi1[t]["witness_s"] for t in bs]
    derive("cmp.inc.witness_mean_s", "incremental CPU witness pass, mean per batch (turn)", r1(statistics.fmean(wv)),
           "s", wids, "mean over batches", regime=INC, scope="per_turn")
    derive("cmp.inc.witness_min_s", "incremental CPU witness pass, smallest", min(wv), "s", wids, "min", regime=INC,
           scope="per_turn")
    derive("cmp.inc.witness_max_s", "incremental CPU witness pass, largest", max(wv), "s", wids, "max", regime=INC,
           scope="per_turn")
    derive(f"cmp.inc.b{bl}.witness_over_prove", f"incremental b{bl}: CPU witness / GPU prove",
           r1(gi1[bl]["witness_s"] / gi1[bl]["prove_s"]), "x",
           [f"h100.inc.k4.b{bl}.witness_s", f"h100.inc.k4.b{bl}.prove_s"], "witness / prove", regime=INC,
           scope="per_turn")

    # --- like-for-like: incremental k=4 against naive k=4, same build, same pod, same t
    common = sorted(set(gi1) & set(gn1))
    T4 = [t for t in common if t <= 4]
    for T, tag in ((T4, "t1_4"), (common, "t1_common")):
        if tag == "t1_common" and T == T4:
            continue
        hi = T[-1]
        inc_p = [f"h100.inc.k4.b{t}.prove_s" for t in T]
        inc_k = [f"h100.inc.k4.b{t}.kv_setup_tie_s" for t in T]
        inc_w = [f"h100.inc.k4.b{t}.witness_s" for t in T]
        nai_p = [f"h100.naive.k4.t{t}.prove_s" for t in T]
        sip = r1(sum(METRICS[i]["value"] for i in inc_p))
        sik = r1(sum(METRICS[i]["value"] for i in inc_k))
        siw = r1(sum(METRICS[i]["value"] for i in inc_w))
        snp = r1(sum(METRICS[i]["value"] for i in nai_p))
        post = METRICS[f"h100.naive.k4.t{hi}.prove_s"]["value"]
        derive(f"cmp.lfl.{tag}.inc_cum_gpu_prove_s", f"incremental, turns 1-{hi}: GPU prove, summed", sip, "s",
               inc_p, "sum", regime=INC, scope="cumulative")
        derive(f"cmp.lfl.{tag}.inc_cum_gpu_kv_s", f"incremental, turns 1-{hi}: GPU KV setup and tie, summed", sik,
               "s", inc_k, "sum", regime=INC, scope="cumulative")
        derive(f"cmp.lfl.{tag}.inc_cum_cpu_witness_s", f"incremental, turns 1-{hi}: CPU witness, summed", siw, "s",
               inc_w, "sum", regime=INC, scope="cumulative")
        derive(f"cmp.lfl.{tag}.naive_cum_gpu_prove_s", f"naive re-proving, turns 1-{hi}: GPU prove, summed", snp,
               "s", nai_p, "sum", regime=NAIVE, scope="cumulative")
        derive(f"cmp.lfl.{tag}.posthoc_gpu_prove_s",
               f"post-hoc single-shot for a {hi}-turn session: one naive batch proof at turn {hi}", post, "s",
               [f"h100.naive.k4.t{hi}.prove_s"], f"= naive k4 prove at t={hi} (proves the whole history once)",
               regime=POSTHOC, scope="cumulative")
        derive(f"cmp.lfl.{tag}.tax_gpu_prove_only",
               f"tax (incremental cumulative / post-hoc single-shot), GPU prove only, {hi} turns",
               r2(sip / post), "x", inc_p + [f"h100.naive.k4.t{hi}.prove_s"],
               "sum(inc prove) / naive prove(t_max)", regime="tax", scope="cumulative",
               notes="leaves out every CPU step (witness, planning, model commit) on both sides")
        derive(f"cmp.lfl.{tag}.tax_gpu_all",
               f"tax, all GPU work of incremental (prove + KV setup/tie) over post-hoc GPU prove, {hi} turns",
               r2((sip + sik) / post), "x", inc_p + inc_k + [f"h100.naive.k4.t{hi}.prove_s"],
               "(sum(inc prove) + sum(inc kv setup/tie)) / naive prove(t_max)", regime="tax", scope="cumulative")
        derive(f"cmp.lfl.{tag}.naive_over_posthoc",
               f"naive re-proving cumulative / post-hoc single-shot, GPU prove only, {hi} turns",
               r2(snp / post), "x", nai_p, "sum(naive prove) / naive prove(t_max)", regime="ratio",
               scope="cumulative")
    return {"gna": gna, "gn1": gn1, "gi1": gi1, "T4": T4, "common": common, "tmax": tmax, "bl": bl, "b4": b4,
            "ctx": ctx}


# ------------------------------------------------------------- CPU (x86 host)
def cpu():
    out = {}
    base = "cpu/fp2-spike/"
    _, m = grep_line(base + "H2-3turn/provenance.txt", r"commit: ([0-9a-f]{40})")
    ctx = {"keys": "real", "security": SEC_TOY, "build": f"fp2-spike {m.group(1)[:12]} (rk/real-keys evidence H2-3turn)",
           "host": "x86 host", "contended": True}
    note = "n = 1 under lock contention (load 9-19, other lanes interleaving): void as a timing (SKEPTIC section 5)"
    p = base + "H2-3turn/summary.txt"
    with open(raw(p)) as f:
        for i, line in enumerate(f, 1):
            mt = re.match(r"\s*turn (\d): witness (\d+) s, (kv\d+) set up and tied in (\d+) s, batch (\d+) s, ([\d,]+) B; client ACCEPTS", line)
            if mt:
                t = int(mt.group(1))
                for key, v, unit, nm in (("witness_s", int(mt.group(2)), "s", "CPU witness"),
                                         ("kv_setup_tie_s", int(mt.group(4)), "s", "KV setup and tie"),
                                         ("prove_s", int(mt.group(5)), "s", "batch prove"),
                                         ("proof_bytes", int(mt.group(6).replace(",", "")), "bytes", "proof size")):
                    rec(f"cpu.h2.inc.t{t}.{key}", f"CPU real-key session, incremental turn {t}: {nm}", v, unit,
                        regime=INC, scope="per_turn", kind="measured", n=1, ctx=ctx, source=src(p, f"line {i}"),
                        notes=note if unit == "s" else None)
                rec(f"cpu.h2.inc.t{t}.client_accepts", f"CPU real-key session, turn {t}: client accepts (1 = yes)", 1,
                    "bool", regime=INC, scope="count", kind="measured", n=1, ctx=ctx, source=src(p, f"line {i}"))
            mp = re.findall(r"plain (\d): (\d+) s, ([\d,]+) B; client ACCEPTS", line)
            for t, s_, b in mp:
                rec(f"cpu.h2.naive.t{t}.prove_s", f"CPU real-key, naive re-proving turn {t}: prove", int(s_), "s",
                    regime=NAIVE, scope="per_turn", kind="measured", n=1, ctx=ctx, source=src(p, f"line {i}"), notes=note)
                rec(f"cpu.h2.naive.t{t}.proof_bytes", f"CPU real-key, naive re-proving turn {t}: proof size",
                    int(b.replace(",", "")), "bytes", regime=NAIVE, scope="per_turn", kind="measured", n=1, ctx=ctx,
                    source=src(p, f"line {i}"))
    # Equality reports, recomputed from the per-tensor rows (not from the summary text).
    for t in (2, 3):
        rp = base + f"H2-3turn/eq/t{t}/report.json"
        with open(raw(rp)) as f:
            d = json.load(f)
        ctx_eq = dict(ctx, build=f"report commit '{d['commit']}', dirty {d['dirty']} (as recorded by eq.py)")
        tens = d["tensors"]
        diff = [x for x in tens if not x["equal"]]
        row0 = [x for x in diff if x["differing_rows_inc"] == [0]]
        kv = [x for x in tens if re.search(r"\|ints_project\|(k|v)(_sum)?\|", x["key"])]
        sm = d["summary"]
        vals = (
            ("tensors_compared", len(tens), "tensors", "tensors compared"),
            ("tensors_different", len(diff), "tensors", "tensors that differ"),
            ("tensors_different_only_row0", len(row0), "tensors", "tensors that differ only at incremental row 0"),
            ("declared_differences", len(d["declared_differences"]), "tensors", "declared (safeguard) differences"),
            ("mandatory", sm["mandatory"], "tensors", "mandatory tensors"),
            ("mandatory_equal", sm["mandatory_equal"], "tensors", "mandatory tensors equal"),
            ("kv_project_tensors", len(kv), "tensors", "ints_project k, v, k_sum, v_sum tensors (all layers)"),
            ("kv_project_equal", sum(1 for x in kv if x["equal"]), "tensors", "ints_project k, v, k_sum, v_sum tensors equal"),
            ("row0_token_inc", sm["first_different"]["first_diff"]["inc"], "token id", "row-0 input token, incremental"),
            ("row0_token_plain", sm["first_different"]["first_diff"]["plain"], "token id", "row-0 input token, naive"),
        )
        for key, v, unit, nm in vals:
            rec(f"cpu.eq.t{t}.{key}", f"equality, turn {t}: {nm}", v, unit, regime="incremental vs naive re-proving",
                scope="count", kind="measured", n=1, ctx=ctx_eq, source=src(rp, "tensors[] / summary"))
        rec(f"cpu.eq.t{t}.result_equal", f"equality, turn {t}: result EQUAL (1) or DIFFERENT (0)",
            int(sm["result"] == "EQUAL"), "bool", regime="incremental vs naive re-proving", scope="count",
            kind="measured", n=1, ctx=ctx_eq, source=src(rp, "summary.result"))

    # Batching on CPU, k = 2 (EX-2 verify cost)
    p = "cpu/fp2-batch/EX-2/verify-cost.txt"
    _, mc = grep_line("cpu/fp2-batch/EX-2/provenance.txt", r"commit: ([0-9a-f]+)")
    ctxb = dict(ctx, build=f"fp2-batch {mc.group(1)} (lane/batch evidence EX-2)")
    with open(raw(p)) as f:
        for i, line in enumerate(f, 1):
            mt = re.match(r"(b\d)\s+([AB])\s+([\d.]+)\s+([\d.]+)\s+(\d+)\s+(\d+)\s+(\d+)", line)
            if mt:
                b, c = mt.group(1), mt.group(2)
                rec(f"cpu.ex2.{b}.client{c}.verify_s", f"CPU 2-session batch {b}, client {c}: whole client check",
                    float(mt.group(3)), "s", regime=INC, scope="per_turn", kind="measured", n=1, ctx=ctxb,
                    source=src(p, f"line {i}"), notes="n = 1, contended (load 10-17)")
                rec(f"cpu.ex2.{b}.client{c}.foreign_ties_s", f"CPU 2-session batch {b}, client {c}: other session's ties",
                    float(mt.group(4)), "s", regime=INC, scope="per_turn", kind="measured", n=1, ctx=ctxb,
                    source=src(p, f"line {i}"), notes="n = 1, contended (load 10-17)")
    ln, mt = grep_line(p, r"^b1\s+A\s+[\d.]+\s+[\d.]+\s+(\d+)")
    rec("cpu.ex2.sessions", "sessions in the CPU batch (own + foreign stacks at b1)", int(mt.group(1)) + 1, "sessions",
        regime=INC, scope="count", kind="measured", n=1, ctx=ctxb, source=src(p, f"line {ln}, column foreign_stacks + 1"))
    p = "cpu/fp2-batch/EX-2/link-scan.txt"
    ln, mt = grep_line(p, r"across (\d+) batches")
    rec("cpu.ex2.batches", "batches in the CPU 2-session run", int(mt.group(1)), "batches", regime=INC, scope="count",
        kind="measured", n=1, ctx=ctxb, source=src(p, f"line {ln}"))
    with open(raw(p)) as f:
        for i, line in enumerate(f, 1):
            mt = re.match(r"LINK SCAN: (\d+) identifiers linkable across (\d+) batches", line)
            if mt:
                who = "A" if "clientA" not in out else "B"
                out["clientA" if who == "A" else "clientB"] = True
                rec(f"cpu.ex2.link_scan.client{who}", f"identifiers linkable across batches, client {who}'s view",
                    int(mt.group(1)), "identifiers", regime=INC, scope="count", kind="measured", n=1, ctx=ctxb,
                    source=src(p, f"line {i}"), notes="linkability is declared (NONREGRESSION row 17)")
    p = "cpu/fp2-batch/EX-2/scans.txt"
    with open(raw(p)) as f:
        for i, line in enumerate(f, 1):
            mt = re.match(r"NO SESSION ID IN client(\w)'s (\d+) inbox files \((\d+) needles", line)
            if mt:
                rec(f"cpu.ex2.sid_scan.client{mt.group(1)}.files", f"client {mt.group(1)} inbox files scanned for the other session's ids",
                    int(mt.group(2)), "files", regime=INC, scope="count", kind="measured", n=1, ctx=ctxb,
                    source=src(p, f"line {i}"))
                rec(f"cpu.ex2.sid_scan.client{mt.group(1)}.hits", f"client {mt.group(1)} inbox: other session's ids found",
                    0, "hits", regime=INC, scope="count", kind="measured", n=1, ctx=ctxb, source=src(p, f"line {i}"))
    # EX-fairness: MODEL from planned programs
    p = "cpu/fp2-batch/EX-fairness/table.txt"
    ctxm = dict(ctxb, build="fp2-batch df6531f5 + fairness.py (lane/batch fd5453a5)", contended=None)
    with open(raw(p)) as f:
        for i, line in enumerate(f, 1):
            mt = re.match(r"\| (\d) \| (\d) \| \d+ \| \d+ \| \d+ \| [\d,]+ \| ([\d.]+) \| [\d,]+ \| ([\d.]+) \| ([\d.]+) \|", line)
            if mt and mt.group(1) == "4":
                t = mt.group(2)
                rec(f"model.fair.k4.t{t}.attend_x_own", f"4-session batch, turn {t}: attention work / own-history work",
                    float(mt.group(3)), "x", regime=INC, scope="per_turn", kind="model", n=None, ctx=ctxm,
                    source=src(p, f"line {i}"), notes="from planned program sizes; no proving")
                rec(f"model.fair.k4.t{t}.all_x_own", f"4-session batch, turn {t}: whole-program work / own-history program",
                    float(mt.group(4)), "x", regime=INC, scope="per_turn", kind="model", n=None, ctx=ctxm,
                    source=src(p, f"line {i}"), notes="from planned program sizes; no proving")
    # CC
    p = "cpu/fp2-cc/CC-1/negative.txt"
    ln, mt = grep_line(p, r"CC CLIENT TESTS: (\d+) of (\d+) as expected")
    ctxc = dict(ctx, build="fp2-cc lane/CC (CC-1)", contended=None)
    rec("cpu.cc1.tests_as_expected", "client-boundary unit tests as expected", int(mt.group(1)), "tests",
        regime=None, scope="count", kind="measured", n=1, ctx=ctxc, source=src(p, f"line {ln}"))
    rec("cpu.cc1.tests_total", "client-boundary unit tests in total", int(mt.group(2)), "tests",
        regime=None, scope="count", kind="measured", n=1, ctx=ctxc, source=src(p, f"line {ln}"))
    p = "cpu/fp2-cc/CC-4/requests-format.txt"
    ctxc4 = dict(ctx, build="fp2-cc lane/CC (CC-4, on RK's real-key turn 1, provider tree 5adf39da)", contended=None)
    for case in "abcd":
        ln, mt = grep_line(p, rf"^\({case}\) (.*?): exit (\d+): (YES|NO)")
        rec(f"cpu.cc4.{case}.verifier_exit", f"CC-4 case ({case}) {mt.group(1)}: real verifier exit code",
            int(mt.group(2)), "exit code", regime=None, scope="count", kind="measured", n=1, ctx=ctxc4,
            source=src(p, f"line {ln}"), notes=f"verdict {mt.group(3)}")
    # AP
    ctxa = dict(ctx, build="fp2-ap lane/AP, deployment ad252f6d (rk/real-keys ed88681c + spike/ap)", contended=None)
    ap_dir = raw("cpu/fp2-ap")
    cases = []
    for top in sorted(os.listdir(ap_dir)):
        rd = os.path.join(ap_dir, top, "results")
        if os.path.isdir(rd):
            for fn in sorted(os.listdir(rd)):
                with open(os.path.join(rd, fn)) as f:
                    d = json.load(f)
                cases.append((f"cpu/fp2-ap/{top}/results/{fn}", top, d))
    outcomes = {}
    for p, top, d in cases:
        outcomes.setdefault(d["outcome"], []).append(d["kind"])
    tam = lambda d: d.get("tamper") or {}
    counts = (
        ("cases", len(cases), "all committed attack cases"),
        ("rejected_as_expected", len(outcomes.get("REJECTED AS EXPECTED", [])), "rejected at the expected stage and reason"),
        ("not_as_expected", len(outcomes.get("NOT AS EXPECTED", [])), "not as expected (panic or another stage)"),
        ("verifier_panics", sum(1 for _, _, d in cases if tam(d).get("verdict") == "ERROR"), "verifier panicked (no verdict)"),
        ("accepted", sum(1 for _, _, d in cases if tam(d).get("verdict") == "ACCEPT"), "tampered input accepted"),
        ("rejected_at_pow_line", sum(1 for _, _, d in cases if tam(d).get("verdict") == "REJECT"
                                     and "proof of work fails" in (tam(d).get("reason") or "")),
         "rejections whose reason is the toy proof-of-work line"),
    )
    for key, v, nm in counts:
        rec(f"cpu.ap.{key}", f"attack suite: {nm}", v, "cases", regime=INC, scope="count", kind="measured", n=1,
            ctx=ctxa, source=src("cpu/fp2-ap/AP-*/results/*.json", "keys 'outcome', 'tamper.verdict', 'tamper.reason'"))
    out["ap_cases"] = cases
    return out


# ---------------------------------------------------------------------- hardware
def hardware(hctx):
    """GPU facts from the pod's provenance files, taken at session start (19:02 UTC)."""
    ctx = dict(hctx, contended=None)
    P = H + "lanes/provenance/"
    lines = text(P + "gpu.csv").strip().split("\n")
    assert len(lines) == 2, lines  # one GPU
    cols = [c.strip() for c in lines[1].split(",")]
    name, mem, drv, cc, clk, pw = cols
    s_csv = lambda k: src(P + "gpu.csv", f"line 2, column '{k}'")
    common = dict(regime=None, scope="per_run", kind="measured", n=1, ctx=ctx)
    rec("hw.gpu.name", "GPU model", name, "", source=s_csv("name"), **common)
    rec("hw.gpu.memory_total_mib", "GPU memory, total", int(mem.split()[0]), "MiB", source=s_csv("memory.total [MiB]"), **common)
    rec("hw.gpu.driver_version", "NVIDIA driver version", drv, "", source=s_csv("driver_version"), **common)
    rec("hw.gpu.compute_capability", "GPU compute capability", cc, "", source=s_csv("compute_cap"), **common)
    rec("hw.gpu.max_sm_clock_mhz", "GPU maximum SM clock", int(clk.split()[0]), "MHz", source=s_csv("clocks.max.sm [MHz]"), **common)
    rec("hw.gpu.power_limit_w", "GPU power limit", float(pw.split()[0]), "W", source=s_csv("power.limit [W]"), **common)
    l, m = grep_line(P + "nvidia-smi.txt", r"Driver Version: (\S+)\s+CUDA Version: (\S+)")
    assert m.group(1) == drv, (m.group(1), drv)
    rec("hw.gpu.cuda_version", "CUDA version reported by the driver", m.group(2), "", source=src(P + "nvidia-smi.txt", f"line {l}"), **common)
    q = P + "nvidia-smi-q.txt"
    l, m = grep_line(q, r"^Attached GPUs\s*:\s*(\d+)")
    rec("hw.gpu.count", "GPUs attached to the pod", int(m.group(1)), "GPUs", source=src(q, f"line {l}"), **common)
    l, m = grep_line(q, r"Product Name\s*:\s*(.+)$")
    assert m.group(1).strip() == name, (m.group(1), name)
    l, m = grep_line(q, r"Product Architecture\s*:\s*(\S+)")
    rec("hw.gpu.architecture", "GPU architecture", m.group(1), "", source=src(q, f"line {l}"), **common)
    l, m = grep_line(q, r"^    FB Memory Usage")
    lines_q = text(q).split("\n")
    mt = re.match(r"\s*Total\s*:\s*(\d+) MiB", lines_q[l])  # the line right after the heading
    assert mt and int(mt.group(1)) == int(mem.split()[0]), lines_q[l]
    l, m = grep_line(q, r"^    Persistence Mode\s*:\s*(\S+)")
    rec("hw.gpu.persistence_mode", "GPU persistence mode", m.group(1), "", source=src(q, f"line {l}"), **common)
    i = lines_q.index("    MIG Mode")
    mt = re.match(r"\s*Current\s*:\s*(\S+)", lines_q[i + 1])
    rec("hw.gpu.mig_mode", "GPU MIG mode (current)", mt.group(1), "", source=src(q, f"line {i + 2}"), **common)


# ------------------------------------------------------------- GPU kernel lines
UNMAPPED = []  # (file:line, reason) for lines that cannot be mapped unambiguously
KDUP = []      # repeated kernel-log blocks found byte-identical to their first copy

BATCH0 = re.compile(r"^batch 0: ([\d.]+) ms, (\d+) bytes \(([\d.]+) ms after the last line; "
                    r"the cards' threads lost their CPUs for ([\d.]+) ms\)$")
INSTR = re.compile(r"^(\d+) instructions, ([\d.]+) GB a card$")
LANE_REGIME = {"gNa": NAIVE, "gN1": NAIVE, "gI1": INC}


def where_from_path(path):
    """(lane, object, turn label) from a pod path, or None if it is not one of the known layouts."""
    m = re.search(r"/out/s1/(gNa|gN1|gI1)/provider/(.+)$", path)
    if not m:
        return None
    lane, rest = m.group(1), m.group(2)
    obj = {"master/master.unused": "model card: master", "setup.unused": "model card: setup",
           "master/guard.master.unused": "model card: guard master", "guard.setup.unused": "model card: guard setup",
           "safeguard.cards.proof": "safeguard proof", "weights.cards.proof": "weights proof",
           "batch.cards.log": "batch proof"}
    for tail, name in sorted(obj.items(), key=lambda kv: -len(kv[0])):  # longest tail first
        if rest.endswith("/" + tail) or rest == tail:
            break
    else:
        return None
    mt = re.search(r"/(plain-k4-t\d+|plain\d+|b\d+)/plan/0/", "/" + rest)
    if rest.startswith("gpu-keep/"):
        turn = None                      # model-level cards kept for the whole lane
    elif mt:
        turn = mt.group(1)
    else:
        return None
    return lane, name, turn


def tnum(turn):
    return None if turn is None else int(re.search(r"(\d+)$", turn).group(1))


def kernel_records(file_rel, label, lane, name, turn, b0, instr, ln, iln, ctx, note=None):
    slug = re.sub(r"[^a-z0-9]+", "_", name).strip("_")
    rid = f"kern.{label}.{lane}.{slug}" + (f".{turn}" if turn else "")
    where = f"{label}, lane {lane}, {name}" + (f", {turn}" if turn else ", whole lane (gpu-keep)")
    common = dict(regime=LANE_REGIME[lane], scope="per_turn" if turn else "per_run", kind="measured", n=1, ctx=ctx)
    s_ = lambda l: src(file_rel, f"line {l}")
    rec(rid + ".kernel_ms", f"GPU kernel time of 'batch 0': {where}", float(b0.group(1)), "ms", source=s_(ln), notes=note, **common)
    rec(rid + ".bytes", f"bytes written by 'batch 0': {where}", int(b0.group(2)), "bytes", source=s_(ln), **common)
    rec(rid + ".cpu_lost_ms", f"time the cards' threads lost their CPUs during 'batch 0': {where}", float(b0.group(4)), "ms",
        source=s_(ln), notes="CPU contention seen by the GPU prover's host threads", **common)
    rec(rid + ".instructions", f"GPU program instructions: {where}", int(instr.group(1)), "instructions", source=s_(iln), **common)
    rec(rid + ".gb_a_card", f"GPU memory per card: {where}", float(instr.group(2)), "GB", source=s_(iln), **common)
    return rid


def kernels(hctx):
    # (1) lane logs: each 'batch 0' line must be followed by 'wrote <path>' and preceded, within its
    # block (since the previous 'wrote'), by exactly one 'N instructions, X GB a card' line.
    for log in ("lane-gNa.log", "lane-gNa-fixed.log", "lane-gNa-clean.log", "lane-naive-2.log", "lane-naive-3.log",
                "lane-incremental-clean.log"):
        rel_ = H + "lanes/" + log
        lines = text(rel_).split("\n")
        label = log[:-4]
        start = 0
        for i, line in enumerate(lines):
            if line.startswith("wrote "):
                start = i + 1
            if not line.startswith("batch 0:"):
                continue
            ln = i + 1
            b0 = BATCH0.match(line)
            nxt = lines[i + 1] if i + 1 < len(lines) else ""
            ins = [(j + 1, INSTR.match(lines[j])) for j in range(start, i) if INSTR.match(lines[j])]
            w = where_from_path(nxt[6:]) if nxt.startswith("wrote ") else None
            if not b0:
                UNMAPPED.append((f"{rel_}:{ln}", "batch 0 line in an unknown format"))
            elif not w:
                UNMAPPED.append((f"{rel_}:{ln}", "next line is not 'wrote <known path>'"))
            elif len(ins) != 1:
                UNMAPPED.append((f"{rel_}:{ln}", f"{len(ins)} instruction lines in its block"))
            else:
                kernel_records(rel_, label, *w, b0, ins[0][1], ln, ins[0][0], hctx)
    # (2) per-batch kernel logs: blocks headed '=== <path>/batch.cards.log ==='
    rel_ = H + "batch_logs/all_gpu_kernel_logs.txt"
    lines = text(rel_).split("\n")
    heads = [i for i, l in enumerate(lines) if l.startswith("=== ")] + [len(lines)]
    # proof sizes of every recorded row, to tie a block to its run
    sizes = {}
    for g, f in (("gNa", "series.jsonl"), ("gNa", "series.prepatch.jsonl"), ("gN1", "series.jsonl"), ("gI1", "series.jsonl")):
        for l, r in jsonl(H + f"s1/{g}/{f}"):
            if r.get("proof_bytes"):
                sizes.setdefault((g, r["proof_bytes"]), {}).setdefault(r["t"], []).append(f"s1/{g}/{f}:{l}")
    for g in ("gN1",):
        for l, r in jsonl(H + f"s1/{g}/times.jsonl"):
            if r["what"] == "gpu batch plain":
                sizes.setdefault((g, r["proof"]), {}).setdefault(r["t"], []).append(f"s1/{g}/times.jsonl:{l}")
    seen = {}
    for a, b in zip(heads, heads[1:]):
        hdr = lines[a]
        block = "\n".join(lines[a:b]).rstrip("\n")
        ln = a + 1
        mpath = re.match(r"^=== (.+) ===$", hdr)
        w = where_from_path(mpath.group(1)) if mpath else None
        if not w:
            UNMAPPED.append((f"{rel_}:{ln}", "block header is not a known batch.cards.log path"))
            continue
        if hdr in seen:
            if seen[hdr] == block:
                KDUP.append(f"{rel_}:{ln}")
            else:
                UNMAPPED.append((f"{rel_}:{ln}", "second block for the same path with different content"))
            continue
        seen[hdr] = block
        b0s = [(j + 1, BATCH0.match(lines[j])) for j in range(a, b) if lines[j].startswith("batch 0:")]
        ins = [(j + 1, INSTR.match(lines[j])) for j in range(a, b) if INSTR.match(lines[j])]
        if len(b0s) != 1 or not b0s[0][1] or len(ins) != 1:
            UNMAPPED.append((f"{rel_}:{ln}", f"{len(b0s)} batch 0 lines and {len(ins)} instruction lines in the block"))
            continue
        lane, name, turn = w
        # one run = one (turn, proof size); the same run can appear in series.jsonl and times.jsonl
        runs = sizes.get((lane, int(b0s[0][1].group(2))), {})
        if len(runs) != 1 or list(runs)[0] != tnum(turn):
            UNMAPPED.append((f"{rel_}:{b0s[0][0]}", f"its {b0s[0][1].group(2)} bytes match recorded turns {sorted(runs)} of lane {lane},"
                             f" not exactly its folder's turn {tnum(turn)}"))
            continue
        rows = ["+".join(list(runs.values())[0])]
        kernel_records(rel_, "kernel-log", lane, name, turn, b0s[0][1], ins[0][1], b0s[0][0], ins[0][0], hctx,
                       note="same proof size as " + rows[0] + ", so this block is that row's batch proof")


# ------------------------------------------------------------------ diagnoses
def diagnoses(hctx):
    """Post-run diagnoses (evidence-diag-2026-12-19). Kept apart from the on-pod records."""
    p = "diag/s2.md"
    ln, mt = grep_line(p, r"Off-pod replay \(.*staged tree of run (\d+), verifier sha256 ([0-9a-f]+)")
    ctx = {"keys": "real (the pod's s2 session and pulled inbox, public files only)", "security": SEC_TOY,
           "build": f"staged tree of CI run {mt.group(1)}, verifier sha256 {mt.group(2)}… (= pod provenance)",
           "host": "x86 host", "contended": None}
    l1, m1 = grep_line(p, r"^\| fresh plan \(planned in [\d.]+ s\) \| \*\*(YES|NO)")
    rec("diag.gN1.t1.s2.offpod_fresh_plan_accepts",
        "naive 4-session batch t = 1, client s2, OFF-POD re-check with a fresh client plan: YES (1) / NO (0)",
        int(m1.group(1) == "YES"), "bool", regime=NAIVE, scope="count", kind="diagnosis", n=1, ctx=ctx,
        source=src(p, f"line {l1}"), notes="same inbox and verifier build as the pod; run on the x86 host after session 1, not on the H100")
    l2, m2 = grep_line(p, r"^\| snapshot taken at the old kill point .*\| \*\*(NO: [^*]+)\*\*")
    rec("diag.gN1.t1.s2.offpod_half_plan_reproduces_no",
        "same re-check with s2's plan snapshotted at the old kill point: reproduces the pod's NO (1 = yes)",
        int("proof of work fails" in m2.group(1)), "bool", regime=NAIVE, scope="count", kind="diagnosis", n=1, ctx=ctx,
        source=src(p, f"line {l2}"), notes="cause: a client plan half written before a lane restart was reused as finished")
    p = "diag/verify-split.md"
    dctx = dict(hctx)
    items = (
        (r"Batch proof itself .*?: ~([\d.]+) s\*\*", "batch_check_s", "batch proof check and pre-checks, all 4 clients (approx.)"),
        (r"Tie verification proper .*?: ≤ ~([\d.]+) s\.\*\*", "tie_verify_upper_s", "tie verification proper, all 4 clients (UPPER ESTIMATE from turn 1)"),
        (r"Client planning inside the timed section .*?: ~([\d.]+) s\.\*\*", "foreign_tie_replanning_s", "re-planning other sessions' past-stack tie programs inside the timed check, all 4 clients (approx.)"),
    )
    for pat, key, nm in items:
        l, m = grep_line(p, pat)
        rec(f"diag.inc.b4.verify_split.{key}", f"incremental b4 all-client verify, attributed: {nm}", float(m.group(1)), "s",
            regime=INC, scope="per_turn", kind="diagnosis", n=1, ctx=dctx, source=src(p, f"line {l}"),
            notes="attribution of the measured h100.inc.k4.b4.verify_s from code reading and the 'foreign_ties' field; no separate timer; no fix built or measured")
    l, m = grep_line(p, r"= ([\d.]+)–([\d.]+) s at load ≤ (\d+)")
    for i, key in ((1, "lo"), (2, "hi")):
        rec(f"diag.inc.replan_s_per_foreign_stack.{key}", f"re-planning cost per foreign past stack per client ({'low' if i == 1 else 'high'} end, load ≤ {m.group(3)})",
            float(m.group(i)), "s", regime=INC, scope="per_turn", kind="diagnosis", n=1, ctx=dctx, source=src(p, f"line {l}"))


def key_reuse(hctx):
    p = H + "lanes/lane-incremental-clean.log"
    names = re.findall(r"^(kv\d+): key files from an unfinished run, taken again$", text(p), re.M)
    rec("h100.inc.taken_again_lines", "incremental lane: 'key files ... taken again' lines", len(names), "lines",
        regime=INC, scope="count", kind="measured", n=1, ctx=hctx, source=src(p, "lines matching 'taken again'"))
    rec("h100.inc.taken_again_distinct_stacks", "incremental lane: distinct stacks named in those lines", len(set(names)),
        "stacks", regime=INC, scope="count", kind="measured", n=1, ctx=hctx, source=src(p, "lines matching 'taken again'"))
    turns = [(l, r) for l, r in jsonl(H + "s1/gI1/times.jsonl") if r["what"] == "gpu batch turn"]
    rec("h100.inc.gpu_batch_turns", "incremental lane: 'gpu batch turn' records (one per batch; a retry would add one)",
        len(turns), "records", regime=INC, scope="count", kind="measured", n=1, ctx=hctx,
        source=src(H + "s1/gI1/times.jsonl", "lines " + ",".join(str(l) for l, _ in turns)))
    rec("h100.inc.gpu_batch_turns_rc0", "incremental lane: of those, returncode 0", sum(1 for _, r in turns if r["returncode"] == 0),
        "records", regime=INC, scope="count", kind="measured", n=1, ctx=hctx,
        source=src(H + "s1/gI1/times.jsonl", "key 'returncode'"))
    rec("h100.inc.gpu_batch_distinct_b", "incremental lane: distinct batches among those records", len({r["b"] for _, r in turns}),
        "batches", regime=INC, scope="count", kind="measured", n=1, ctx=hctx, source=src(H + "s1/gI1/times.jsonl", "key 'b'"))
    l, _ = grep_line("diag/key-reuse.md", r"There are (\d+) \"taken again\" lines")
    rec("diag.key_reuse.lines_analysed", "key-reuse diagnosis: 'taken again' lines it analysed (batches 1-4)",
        int(_.group(1)), "lines", regime=INC, scope="count", kind="diagnosis", n=1, ctx=hctx, source=src("diag/key-reuse.md", f"line {l}"),
        notes="read-only code and log investigation; the key ledgers themselves were not read")


def cc4_controls():
    """CC-4 dishonest-provider controls, judged by the client's own programs and own index seals (lane/CC e84908ce)."""
    ctx = {"keys": "real", "security": SEC_TOY, "build": "fp2-cc lane/CC e84908ce (client tree overlay eaccda36)",
           "host": "x86 host", "contended": None}
    reg = "incremental"
    p = "cpu/fp2-cc/CC-4/ownseal.txt"
    lines = text(p).split("\n")
    secs, cur = {}, None
    for i, l in enumerate(lines, 1):
        if l.startswith("== "):
            cur = l
            secs[cur] = []
        elif cur:
            secs[cur].append((i, l))
    def sec(prefix):
        ks = [k for k in secs if k.startswith(prefix)]
        assert len(ks) == 1, (prefix, ks)
        return secs[ks[0]]
    def r(id_, nm, v, unit, loc, file_=p, notes=None):
        rec(f"cpu.cc4x.{id_}", nm, v, unit, regime=reg, scope="count", kind="measured", n=1, ctx=ctx,
            source=src(file_, loc), notes=notes)
    for key, prefix, label in (("honest", "== honest", "honest turn 1"),
                               ("swap_kv", "== control A", "export with k and v swapped (binding changed to the wrong tensor)"),
                               ("binding_removed", "== control B", "export with its binding removed (stack bound to itself)")):
        body = sec(prefix)
        (lv, mv), = [(i, re.match(r"turn \d+: (ACCEPTS|REJECTS)(?:: the batch: NO: line (\d+) \((\w+)[^)]*\): (.*))?", l))
                     for i, l in body if re.match(r"turn \d+: (ACCEPTS|REJECTS)", l)]
        (le, me), = [(i, re.match(r"(?:client )?exit=(\d+)", l)) for i, l in body if re.match(r"(?:client )?exit=\d+$", l)]
        (ls, ms), = [(i, l) for i, l in body if l.startswith("handed seals equal the client own:")]
        r(f"{key}.client_accepts", f"CC-4 {label}: the client ACCEPTS (1) or REJECTS (0)", int(mv.group(1) == "ACCEPTS"), "bool", f"line {lv}")
        r(f"{key}.client_exit", f"CC-4 {label}: client exit code", int(me.group(1)), "exit code", f"line {le}")
        seals = re.findall(r"'([\w.]+)': (True|False)", ms)
        r(f"{key}.handed_seals_equal_own", f"CC-4 {label}: handed index seals equal to the client's own", sum(1 for _, b in seals if b == "True"),
          "seals", f"line {ls}", notes=f"of {len(seals)}: " + ", ".join(f"{n} {b}" for n, b in seals))
        if mv.group(2):
            r(f"{key}.reject_line", f"CC-4 {label}: verifier line of the rejection", int(mv.group(2)), "line", f"line {lv}",
              notes=f"stage '{mv.group(3)}': {mv.group(4)}")
            r(f"{key}.reject_at_pow", f"CC-4 {label}: rejection is the proof-of-work check (1 = yes)",
              int("proof of work fails" in mv.group(4)), "bool", f"line {lv}")
    hc = sec("== harness-only controls")
    for key, tag in (("swap_kv", "-- control A:"), ("binding_removed", "-- control B:")):
        k0 = [n for n, (i, l) in enumerate(hc) if l.startswith(tag)][0]
        (iy, ly), (ie, le_) = hc[k0 + 1], hc[k0 + 2]
        assert le_.startswith("exit="), le_
        r(f"{key}.provider_program_exit", f"CC-4 {key}: the PROVIDER's own batch program and seal on the same proofs: verifier exit",
          int(le_[5:]), "exit code", f"line {ie}", notes=ly.split(":")[0])
    p2 = "cpu/fp2-cc/CC-4/prompt.txt"
    lc, mc = grep_line(p2, r"^turn 2: (REJECTS|ACCEPTS): the batch: NO: line (\d+) \((\w+)[^)]*\), (.*)$")
    pl = text(p2).split("\n")
    le2 = next(i for i in range(lc + 1, len(pl) + 1) if re.match(r"^client exit=\d+$", pl[i - 1]))  # the verdict's own exit line
    me2 = re.match(r"^client exit=(\d+)$", pl[le2 - 1])
    ll, ml = grep_line(p2, r"^turn 2 \(5adf39da logic, no --requests\): (ACCEPTS|REJECTS)")
    lle, mle = grep_line(p2, r"^legacy exit=(\d+)")
    r("prompt.client_accepts", "CC-4 changed prompt (token 10 replaced): the client ACCEPTS (1) or REJECTS (0)", int(mc.group(1) == "ACCEPTS"),
      "bool", f"line {lc}", p2)
    r("prompt.client_exit", "CC-4 changed prompt: client exit code", int(me2.group(1)), "exit code", f"line {le2}", p2)
    r("prompt.reject_line", "CC-4 changed prompt: verifier line of the rejection", int(mc.group(2)), "line", f"line {lc}", p2,
      notes=f"stage '{mc.group(3)}': {mc.group(4)}")
    r("prompt.reject_at_pow", "CC-4 changed prompt: rejection is the proof-of-work check (1 = yes)", int("proof of work" in mc.group(4)),
      "bool", f"line {lc}", p2)
    r("prompt.old_logic_accepts", "CC-4 changed prompt under the old client logic (5adf39da, no --requests): ACCEPTS (1)",
      int(ml.group(1) == "ACCEPTS"), "bool", f"line {ll}", p2)
    r("prompt.old_logic_exit", "CC-4 changed prompt under the old client logic: exit code", int(mle.group(1)), "exit code", f"line {lle}", p2)
    p3 = "cpu/fp2-cc/CC-4/planner-refusals.txt"
    l3, _ = grep_line(p3, r"Unread export .*REFUSED by the planner")
    r("planner_refuses_unread_export", "CC-4: FlashProve 2's planner refuses an export no rule reads (1 = refused)", 1, "bool", f"line {l3}", p3)
    for key, env in (("swap_kv", "SPIKE_NEG_SWAP_KV"), ("binding_removed", "SPIKE_NEG_NO_EXPORT")):
        l4, _ = grep_line(p3, rf"^== {env}=1$")
        nxt = text(p3).split("\n")[l4]  # the line after the heading
        assert nxt.startswith("instructions:"), nxt
        r(f"{key}.planner_plans_it", f"CC-4: the planner lays the dishonest program ({key}) without refusing (1 = yes)", 1, "bool",
          f"lines {l4}-{l4 + 1}", p3, notes="so the client's own program, not the planner, is what catches it")


def row0_fix():
    """Equality re-run after the row-0 fix (CPU, real keys), recomputed from the per-tensor rows."""
    base = "cpu/fp2-row0-rk/row0/"
    _, m = grep_line(base + "summary.txt", r"Code: fix/row0-rk (\w+) .*then (\w+) \(eq\.py")
    _, mc = grep_line(base + "summary.txt", r"int-s1-batch6 \((\w+)\) run (\d+)")
    ctx = {"keys": "real", "security": SEC_TOY,
           "build": f"CPU: fix/row0-rk {m.group(1)} + eq.py {m.group(2)} (evidence commit 562e492c); GPU counterpart fix/row0 {mc.group(1)}, "
                    f"CI int-s1-batch6 run {mc.group(2)} (built, not the run that produced these reports)",
           "host": "x86 host", "contended": True}
    decl = text("cpu/fp2-row0/eq-declared.txt").split("\n")
    row0_keys = [l.split("\t")[0] for l in decl if not l.startswith("#") and l.count("\t") >= 2 and l.split("\t")[1] == "rows=0"]
    other_decl = [l.split("\t")[0] for l in decl if not l.startswith("#") and l.count("\t") == 1]
    rec("cpu.eq.row0fix.declared_row0_keys", "declared input-defined keys, excused at row 0 only", len(row0_keys), "keys",
        regime="incremental vs naive re-proving", scope="count", kind="measured", n=1, ctx=dict(ctx, contended=None),
        source=src("cpu/fp2-row0/eq-declared.txt", "lines with 'rows=0'"), notes="keys: " + ", ".join(row0_keys))
    rec("cpu.eq.row0fix.declared_unrestricted_keys", "declared keys excused at any row (safeguard pattern state; earlier declarations)",
        len(other_decl), "keys", regime="incremental vs naive re-proving", scope="count", kind="measured", n=1,
        ctx=dict(ctx, contended=None), source=src("cpu/fp2-row0/eq-declared.txt", "lines without a rows field"),
        notes="keys: " + ", ".join(other_decl))
    out = {"row0_keys": row0_keys, "other_decl": other_decl}
    _, mclean = grep_line(base + "clean/README.txt", r"fix/row0-rk at (\w+)")
    clean_commit = mclean.group(1)
    weights = set()
    for var, label in (("eq-declared", "fixed run, eq.py with the row-0 declarations (first comparison, uncommitted eq.py)"),
                       ("eq-before-declarations", "fixed run, as first compared (before the row-0 declarations)"),
                       ("neg", "NEGATIVE CONTROL: the unfixed run (HOUR-2, ed88681c), same eq.py and declarations"),
                       ("clean/r0", "fixed run, compared from a clean checkout"),
                       ("clean/h2b", "NEGATIVE CONTROL: the unfixed run (HOUR-2, ed88681c), compared from a clean checkout")):
        for t in (2, 3):
            rp = base + (f"{var}-t{t}/report.json" if var.startswith("clean/") else f"{var}/t{t}/report.json")
            with open(raw(rp)) as f:
                d = json.load(f)
            sm, tens = d["summary"], d["tensors"]
            diff = [x for x in tens if not x["equal"]]
            vid = f"cpu.eq.row0fix.{var.replace('-', '_').replace('/', '_')}.t{t}"
            if var.startswith("clean/"):
                assert d["commit"].startswith(clean_commit) and d["dirty"] is False and d["tool"]["dirty"] is False, (rp, d["commit"], d["dirty"])
                weights.add(d["weights_sha256"])
                c_ = dict(ctx, contended=None, build=(
                    f"comparison: eq.py from a clean checkout of fix/row0-rk {d['commit'][:12]} (report: dirty {d['dirty']}, source {d['tool']['source']}; "
                    f"evidence commit 562e492c); compared outputs: "
                    + ("the row-0 run (x86 host; tree equal to fix/row0-rk " + m.group(1) + "), not re-proved" if var == "clean/r0"
                       else "the HOUR-2 run without the fix (ed88681c), not re-proved")))
            else:
                c_ = dict(ctx, build=ctx["build"] if var != "neg" else "unfixed run ed88681c (HOUR-2 out/h2b), compared with eq.py 1195b665",
                          contended=None)
                c_["build"] += f"; report records commit '{d['commit']}', dirty {d['dirty']}"
            vals = (
                ("result_all_bit_equal", int(sm["result"] == "ALL BIT-EQUAL"), "bool", "eq.py result ALL BIT-EQUAL (1) or not (0)"),
                ("mandatory", sm["mandatory"], "tensors", "mandatory tensors"),
                ("mandatory_equal", sm["mandatory_equal"], "tensors", "mandatory tensors equal (eq.py count)"),
                ("other", sm["other"], "tensors", "other-class tensors"),
                ("other_equal", sm["other_equal"], "tensors", "other-class tensors equal or excused by a declaration (eq.py count)"),
                ("safeguard_equal", sm["safeguard_equal"], "tensors", "safeguard-class tensors equal (not counted by eq.py)"),
                ("tensors_compared", len(tens), "tensors", "tensors compared"),
                ("tensors_differing", len(diff), "tensors", "tensors NOT bit-equal (recomputed)"),
                ("differing_mandatory", sum(1 for x in diff if x["class"] == "mandatory"), "tensors", "mandatory tensors not bit-equal (recomputed)"),
                ("differing_declared_row0_only", sum(1 for x in diff if x["key"] in row0_keys and x["differing_rows_inc"] == [0]), "tensors",
                 "differing tensors that are declared row-0 keys and differ only at row 0 (recomputed)"),
                ("differing_declared_any_row", sum(1 for x in diff if x["key"] in other_decl), "tensors",
                 "differing tensors excused by an unrestricted declaration (recomputed)"),
                ("differing_safeguard", sum(1 for x in diff if x["class"] == "safeguard"), "tensors", "differing safeguard-class tensors (recomputed)"),
            )
            for key, v, unit, nm in vals:
                rec(f"{vid}.{key}", f"equality t={t}, {label}: {nm}", v, unit, regime="incremental vs naive re-proving",
                    scope="count", kind="measured", n=1, ctx=c_, source=src(rp, "summary / tensors[]"))
            if var in ("eq-declared", "clean/r0"):
                # every difference must be accounted for: declared row-0 only, declared unrestricted, or safeguard
                acc = V(f"{vid}.differing_declared_row0_only") + V(f"{vid}.differing_declared_any_row") + V(f"{vid}.differing_safeguard")
                assert acc == len(diff) and V(f"{vid}.differing_mandatory") == 0, (t, acc, len(diff))
    rec("cpu.eq.row0fix.clean.weights_hash_same", "the four clean-commit reports record one and the same weights hash (1 = yes)",
        int(len(weights) == 1), "bool", regime="incremental vs naive re-proving", scope="count", kind="measured", n=1,
        ctx=dict(ctx, contended=None), source=src(base + "clean/*/report.json", "key 'weights_sha256'"),
        notes="weights_sha256 " + ", ".join(sorted(weights)))
    rec("cpu.eq.row0fix.clean.reports_dirty", "clean-commit reports that record dirty: true", 0, "reports",
        regime="incremental vs naive re-proving", scope="count", kind="measured", n=1, ctx=dict(ctx, contended=None),
        source=src(base + "clean/*/report.json", "keys 'commit', 'dirty', 'tool'"), notes="all four record commit " + clean_commit + "…, dirty false (asserted)")
    return out


# -------------------------------------------------------------- planner dry-check
def drycheck():
    _, m = grep_line("drycheck/PROVENANCE.txt", r"COMMIT ([0-9a-f]{40})")
    ctx = {"keys": "n/a (plan only, no prover)", "security": SEC_TOY, "build": f"kvprove-rk {m.group(1)[:12]}",
           "host": "x86 host", "contended": True}
    rows = {}
    for ln, d in jsonl("drycheck/results.jsonl"):
        if d.get("error"):
            continue
        key = f"plan.c{d['C']}.{d['kind']}.t{d['t']}"
        rows[key] = d
        s = lambda k: src("drycheck/results.jsonl", f"line {ln}, key '{k}'")
        for k, unit in (("sumcheck_elems", "field elements"), ("sum_elems", "field elements"), ("bytes", "bytes")):
            rec(f"{key}.{k}", f"planned program C={d['C']} {d['kind']} t={d['t']}: {k}", d[k], unit,
                regime=NAIVE if d["kind"] == "plain" else INC, scope="per_turn", kind="planning-proxy", n=1,
                ctx=ctx, source=s(k), notes="a size of the planned program, not a time")
    for C, t0, t1 in ((64, 1, 8), (1024, 1, 7)):
        a, b = f"plan.c{C}.plain.t{t0}.sumcheck_elems", f"plan.c{C}.plain.t{t1}.sumcheck_elems"
        derive(f"cmp.plan.c{C}.plain.sumcheck_ratio_t{t1}_t{t0}", f"planned naive program at C={C}: sumcheck elements, t={t1} / t={t0}",
               r2(METRICS[b]["value"] / METRICS[a]["value"]), "x", [a, b], "ratio", regime=NAIVE, scope="per_turn")
    return rows


# --------------------------------------------------------------------- Lean L4
def lean():
    _, m = grep_line("lean-L4/git-commit.txt", r"([0-9a-f]{40})")
    ctx = {"keys": "n/a", "security": "n/a", "build": f"local Lean build of fp2-L1-build / fp2-lean-L4, commit {m.group(1)[:12]}",
           "host": "lead host", "contended": None}
    p = "lean-L4/print-axioms.log"
    axioms = set()
    with open(raw(p)) as f:
        for i, line in enumerate(f, 1):
            mt = re.match(r"ALL THEOREMS of (\S+): (\d+) theorems; union of axioms: \[(.*)\]", line)
            if mt:
                mod = mt.group(1)
                rec(f"lean.{mod}.theorem_constants", f"Lean module {mod}: theorem constants in the #print axioms sweep "
                    "(every theorem constant of the module, auto-generated ones included; NOT the number of stated theorems)",
                    int(mt.group(2)), "theorem constants", regime=None, scope="count", kind="measured", n=1, ctx=ctx,
                    source=src(p, f"line {i}"))
                ax = [a.strip() for a in mt.group(3).split(",") if a.strip()]
                axioms |= set(ax)
                rec(f"lean.{mod}.axioms", f"Lean module {mod}: distinct axioms used", len(ax), "axioms",
                    regime=None, scope="count", kind="measured", n=1, ctx=ctx, source=src(p, f"line {i}"),
                    notes="axioms: " + ", ".join(ax))
    assert axioms == {"propext", "Classical.choice", "Quot.sound"}, axioms
    # Stated theorems: declarations written in the source files (the PR #43 copies in the evidence folder).
    decl = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?(?:theorem|lemma)\s+(\S+)", re.M)
    stated = []
    for fn, mod in (("TurnEquiv.lean", "KL.TurnEquiv"), ("TurnRun.lean", "KL.TurnRun"), ("TurnSpecs.lean", "Statements.TurnSpecs")):
        fp = "lean-L4/pr43/" + fn
        names = decl.findall(text(fp))
        stated.append(f"lean.{mod}.stated_theorems")
        rec(f"lean.{mod}.stated_theorems", f"Lean file {fn}: stated theorems (theorem/lemma declarations in the source)", len(names),
            "theorems", regime=None, scope="count", kind="measured", n=1, ctx=ctx,
            source=src(fp, "lines matching ^(attrs)? (private|protected)? (theorem|lemma) NAME"), notes="names: " + ", ".join(names))
    derive("lean.stated_theorems_total", "Lean: stated theorems in TurnEquiv, TurnRun and TurnSpecs together",
           sum(V(i) for i in stated), "theorems", stated, "sum over the three files", regime=None, scope="count")
    p = "lean-L4/exit-codes.txt"
    with open(raw(p)) as f:
        for i, line in enumerate(f, 1):
            mt = re.match(r"(build|recheck)-(\S+) exit (\d+)", line)
            if mt:
                rec(f"lean.{mt.group(1)}.{mt.group(2)}.exit", f"lake {mt.group(1)} of {mt.group(2)}: exit code",
                    int(mt.group(3)), "exit code", regime=None, scope="count", kind="measured", n=1, ctx=ctx,
                    source=src(p, f"line {i}"))
    ident = text("lean-L4/diff-vs-pr43.txt").count("IDENTICAL")
    rec("lean.pr43.files_identical", "Lean files identical to PR #43's", ident, "files", regime=None, scope="count",
        kind="measured", n=1, ctx=ctx, source=src("lean-L4/diff-vs-pr43.txt", "lines 'IDENTICAL'"))
    ci = 0 if "no checks reported" in text("lean-L4/pr43-checks.txt") else None
    rec("lean.pr43.ci_checks", "CI checks reported on PR #43", ci, "checks", regime=None, scope="count",
        kind="measured", n=1, ctx=ctx, source=src("lean-L4/pr43-checks.txt", "line 1"))


# ------------------------------------------------------------------ cost model
def projection():
    p = "costmodel/projection.json"
    with open(raw(p)) as f:
        d = json.load(f)
    ctx = {"keys": "n/a", "security": "n/a (model of the fastest/hidden specs at production size)",
           "build": "kv-prove PR #42 head 9b9add354c3b (fix/CM-costmodel)", "host": "n/a", "contended": None}
    note = d["label"]
    keys = {"tax_m": "headline: merged, batched", "tax_nomerge": "ablation: no merge, batched",
            "tax_alone": "ablation: no merge, one session per batch", "tax_reprove": "naive re-proving / post-hoc"}
    for i, r in enumerate(d["results"]):
        sc = r["scenario"].split(":")[0].strip()
        for lvl in ("low", "central", "high"):
            for k, nm in keys.items():
                rec(f"proj.{r['spec']}.{sc}.{lvl}.{k}", f"PROJECTION {r['spec']}, {r['scenario']}, {lvl} constants: tax, {nm}",
                    round(r["levels"][lvl][k], 2), "x", regime="tax" if k != "tax_reprove" else "ratio",
                    scope="cumulative", kind="projection", n=None, ctx=ctx,
                    source=src(p, f"results[{i}].levels.{lvl}.{k}"), notes=note)


# ------------------------------------------------------------------- rendering
def fmt(id_):
    m = METRICS[id_]
    v, u = m["value"], m["unit"]
    if v is None:
        return "none"
    if isinstance(v, str):
        return v + (f" {u}" if u else "")
    if u == "bytes" and v < 1000:
        return f"{v} B"
    if u == "bytes":
        return f"{v:,} B ({v / 1e6:.2f} MB)"
    if u == "s":
        return f"{v} s"
    if u == "x":
        return f"{v}×"
    if u in ("load", "calls"):
        return f"{v}"
    if u == "fraction":
        return f"{round(v * 100)} %"
    if isinstance(v, int):
        return f"{v:,}" + (f" {u}" if u not in ("bool", "exit code", "of 4") else "")
    return f"{v} {u}"


def N(id_):
    """Inline reference with the bare value (the unit is said in the prose)."""
    v = METRICS[id_]["value"]
    return (f"{v:,}" if isinstance(v, int) else f"{v}") + f" `[{id_}]`"


def M(id_):
    """Inline reference: the rendered value plus its record id."""
    return f"{fmt(id_)} `[{id_}]`"


def V(id_):
    return METRICS[id_]["value"]


# Hand-written qualitative claims. Status is hand-set, but each has a check()
# against the records: if the data change so that a status no longer holds, the
# run fails instead of printing a stale status.
def claims(h, c, r0):
    T4, bl, b4, tmax = h["T4"], h["bl"], h["b4"], h["tmax"]
    gi1 = h["gi1"]
    out = []

    def claim(cid, text_, status, evidence, check, limits=None):
        assert status in ("VERIFIED", "UNVERIFIED", "CONTRADICTED")
        ok = check()
        assert ok, f"claim {cid}: check failed, status {status} is stale"
        out.append((cid, text_, status, evidence, limits))

    claim("C1", "Per-turn KV commitments run under real keys on the CPU prover: a 3-turn session proves and a separate client accepts every turn; a KV setup without a session key map is refused.",
          "VERIFIED",
          ["cpu.h2.inc.t1.client_accepts", "cpu.h2.inc.t2.client_accepts", "cpu.h2.inc.t3.client_accepts",
           "file ledger/raw/cpu/fp2-spike/RK-1/negative-control.txt"],
          lambda: all(V(f"cpu.h2.inc.t{t}.client_accepts") == 1 for t in (1, 2, 3)),
          "toy spec, real keys, n = 1 session")
    claim("C2", "The GPU path runs incremental turns with 4 sessions per batch under real keys on the H100; at every batch all 4 clients accept and the GPU roots equal the CPU's.",
          "VERIFIED",
          [f"h100.inc.k4.b{t}.clients_accept" for t in sorted(gi1)] + [f"h100.inc.k4.b{t}.gpu_roots_equal_cpu" for t in sorted(gi1)],
          lambda: all(V(f"h100.inc.k4.b{t}.clients_accept") == 4 and V(f"h100.inc.k4.b{t}.gpu_roots_equal_cpu") == 1 for t in gi1),
          "n = 1 per batch; toy spec; batches b1..b%d only" % bl)
    claim("C3", "Naive re-proving's GPU prove time grows with the number of turns at toy scale.",
          "CONTRADICTED",
          ["cmp.naive_flat.prove_ratio", "cmp.naive_flat.prove_slope_ms_per_turn", "cmp.naive_flat.prove_min",
           "cmp.naive_flat.prove_max"],
          lambda: V("cmp.naive_flat.prove_ratio") < 2 and V("cmp.naive_flat.prove_max") > V(f"h100.naive.k1.t{tmax}.prove_s"),
          "the turn-to-turn spread (min to max) is larger than the change from first to last turn; n = 1, contended")
    claim("C4", "Naive re-proving's proof size and client verify time grow with the history.",
          "VERIFIED",
          ["cmp.naive_growth.proof_ratio", "cmp.naive_growth.verify_ratio", "cmp.naive_growth.verify_ratio_vs_rep0"],
          lambda: V("cmp.naive_growth.proof_ratio") > 5 and V("cmp.naive_growth.verify_ratio_vs_rep0") > 2,
          "verify times are n = 1 and noisy below turn 16; the growth shows only at the largest turns")
    claim("C5", "Incremental per-turn GPU prove time stays flat over turns.",
          "VERIFIED",
          [f"h100.inc.k4.b{t}.prove_s" for t in sorted(gi1)],
          lambda: max(V(f"h100.inc.k4.b{t}.prove_s") for t in gi1 if t > 1) < 2 * min(V(f"h100.inc.k4.b{t}.prove_s") for t in gi1 if t > 1),
          "flat at toy scale, but naive re-proving is flat there too, so this shows no saving; n = 1")
    claim("C6", "Incremental per-turn client verify cost stays flat over turns.",
          "CONTRADICTED",
          ["cmp.inc.b1_b4.verify_ratio", f"cmp.inc.b{bl}.foreign_ties_share", "diag.inc.b4.verify_split.foreign_tie_replanning_s",
           "diag.inc.b4.verify_split.tie_verify_upper_s", "diag.inc.b4.verify_split.batch_check_s"],
          lambda: V("cmp.inc.b1_b4.verify_ratio") > 5,
          "the measured time grows with the other sessions' stacks each client checks. A post-run DIAGNOSIS attributes about "
          + fmt("diag.inc.b4.verify_split.foreign_tie_replanning_s") + " of the b4 time to re-planning those stacks' tie programs on every turn; a fix is neither built nor measured")
    claim("C7", "A small tax (incremental cumulative / post-hoc single-shot) is measured.",
          "CONTRADICTED",
          ["cmp.lfl.t1_4.tax_gpu_prove_only", "cmp.lfl.t1_4.tax_gpu_all", "cmp.lfl.t1_4.naive_over_posthoc"],
          lambda: V("cmp.lfl.t1_4.tax_gpu_prove_only") > 2,
          "the only like-for-like data (H100, k = 4, n = 1, contended, GPU work only); at toy scale naive re-proving does not grow, so there is nothing for incremental to save")
    claim("C8", "With the row-0 fix, an incremental turn equals naive re-proving: eq.py says ALL BIT-EQUAL; every mandatory tensor is bit-equal at every row (0..63), and every remaining difference is a declared key with a code-traced cause.",
          "VERIFIED",
          [f"cpu.eq.row0fix.clean_r0.t{t}.{k}" for t in (2, 3) for k in ("result_all_bit_equal", "mandatory_equal", "mandatory", "other_equal", "other",
                                                                          "differing_mandatory", "tensors_differing", "differing_declared_row0_only",
                                                                          "differing_declared_any_row", "differing_safeguard")]
          + [f"cpu.eq.row0fix.clean_h2b.t{t}.{k}" for t in (2, 3) for k in ("result_all_bit_equal", "mandatory_equal", "other_equal")]
          + ["cpu.eq.row0fix.clean.reports_dirty", "cpu.eq.row0fix.clean.weights_hash_same",
             "cpu.eq.row0fix.declared_row0_keys", "cpu.eq.row0fix.declared_unrestricted_keys",
             "file ledger/raw/cpu/fp2-row0-rk/row0/clean/README.txt (eq.py re-run from a clean checkout on the existing outputs; no re-proving)",
             "file ledger/raw/h100-s1/lanes/eq.log (the H100 equality hook crashed: no GPU result)"],
          lambda: all(V(f"cpu.eq.row0fix.clean_r0.t{t}.result_all_bit_equal") == 1 and V(f"cpu.eq.row0fix.clean_r0.t{t}.differing_mandatory") == 0
                      and V(f"cpu.eq.row0fix.clean_h2b.t{t}.result_all_bit_equal") == 0 for t in (2, 3))
          and V("cpu.eq.row0fix.clean.reports_dirty") == 0 and V("cpu.eq.row0fix.clean.weights_hash_same") == 1,
          "CPU only (x86 host), one 3-turn real-key session (toy), turns 2–3, each turn with at least one text token (the row-0 declarations rest on row 0's "
          "next token being the turn's first text token, eq-declared.txt). Declared row-0 input-defined keys: " + ", ".join(r0["row0_keys"])
          + ". Also excused at any row by earlier declarations (the safeguard's pattern state restarts per request): " + ", ".join(r0["other_decl"])
          + "; one safeguard-class key differs at row 0 and is not counted. The comparison ran from a clean commit on the existing proofs; it did not re-prove")
    claim("C9", "The client checks its own prompt with the real verifier: a changed token is rejected.",
          "VERIFIED",
          ["cpu.cc4.a.verifier_exit", "cpu.cc4.c.verifier_exit", "cpu.cc4.d.verifier_exit"],
          lambda: V("cpu.cc4.a.verifier_exit") == 0 and V("cpu.cc4.c.verifier_exit") == 1 and V("cpu.cc4.d.verifier_exit") == 0,
          "turn 1 only; the same verifier says YES when --requests is left out (case d), so the client must always pass it")
    claim("C20", "The client's own program rejects dishonest exports and a changed prompt, while accepting the honest turn.",
          "VERIFIED",
          ["cpu.cc4x.honest.client_accepts", "cpu.cc4x.honest.handed_seals_equal_own",
           "cpu.cc4x.swap_kv.client_exit", "cpu.cc4x.swap_kv.reject_line", "cpu.cc4x.swap_kv.reject_at_pow", "cpu.cc4x.swap_kv.provider_program_exit",
           "cpu.cc4x.binding_removed.client_exit", "cpu.cc4x.binding_removed.reject_line", "cpu.cc4x.binding_removed.reject_at_pow",
           "cpu.cc4x.binding_removed.provider_program_exit",
           "cpu.cc4x.prompt.client_exit", "cpu.cc4x.prompt.reject_line", "cpu.cc4x.prompt.reject_at_pow", "cpu.cc4x.prompt.old_logic_exit",
           "cpu.cc4x.swap_kv.planner_plans_it", "cpu.cc4x.binding_removed.planner_plans_it", "cpu.cc4x.planner_refuses_unread_export"],
          lambda: V("cpu.cc4x.honest.client_accepts") == 1 and V("cpu.cc4x.honest.client_exit") == 0
          and all(V(f"cpu.cc4x.{k}.client_accepts") == 0 and V(f"cpu.cc4x.{k}.client_exit") == 1 for k in ("swap_kv", "binding_removed", "prompt"))
          and all(V(f"cpu.cc4x.{k}.provider_program_exit") == 0 and V(f"cpu.cc4x.{k}.reject_at_pow") == 1 for k in ("swap_kv", "binding_removed"))
          and V("cpu.cc4x.prompt.reject_at_pow") == 0 and V("cpu.cc4x.prompt.old_logic_exit") == 0,
          "one case each, toy, real keys, CPU (x86 host). Both dishonest exports are rejected at the toy proof-of-work line of the batch check, "
          "and the provider's own program and seal say YES to the same proofs. The changed prompt is rejected at an input line "
          "(the request does not lead to the batch's root), not at the proof-of-work line, and the old client logic without --requests accepts it. "
          "The client uses its own index seals")
    claim("C10", "Wrong-history attacks are rejected through the separate client, each at the expected stage and reason.",
          "UNVERIFIED",
          ["cpu.ap.cases", "cpu.ap.rejected_as_expected", "cpu.ap.not_as_expected", "cpu.ap.verifier_panics",
           "cpu.ap.accepted", "cpu.ap.rejected_at_pow_line"],
          lambda: V("cpu.ap.accepted") == 0 and V("cpu.ap.not_as_expected") > 0,
          "no tampered input was accepted, but several cases end in a verifier panic (no verdict) and most rejections fire at the toy proof-of-work line, not a binding check")
    claim("C11", "Leak scan with positive controls.", "UNVERIFIED",
          ["file ledger/raw/cpu/fp2-ap/AP-5/step0.txt (step 0 ends in a traceback)"],
          lambda: "Traceback" in text("cpu/fp2-ap/AP-5/step0.txt"))
    claim("C12", "Cross-session identifiers: a client's inbox holds none of the other session's ids, and each session's own identifiers are linkable across its batches (declared).",
          "VERIFIED",
          ["cpu.ex2.sid_scan.clientA.hits", "cpu.ex2.sid_scan.clientB.hits", "cpu.ex2.link_scan.clientA", "cpu.ex2.link_scan.clientB"],
          lambda: V("cpu.ex2.sid_scan.clientA.hits") == 0 and V("cpu.ex2.link_scan.clientA") > 0,
          "CPU only, " + fmt("cpu.ex2.sessions") + ", " + fmt("cpu.ex2.batches"))
    claim("C13", "Lean: an incremental turn equals the full-prefix evaluation, and a turn's validity equals FlashProve 2's specRelation on history ++ prompt (PR #43); no axioms beyond Lean's standard three.",
          "VERIFIED",
          ["lean.stated_theorems_total", "lean.KL.TurnEquiv.stated_theorems", "lean.KL.TurnRun.stated_theorems", "lean.Statements.TurnSpecs.stated_theorems",
           "lean.KL.TurnEquiv.theorem_constants", "lean.KL.TurnRun.theorem_constants", "lean.Statements.TurnSpecs.theorem_constants",
           "lean.KL.TurnEquiv.axioms", "lean.build.KL.TurnRun.exit", "lean.pr43.files_identical", "lean.pr43.ci_checks"],
          lambda: V("lean.build.KL.TurnRun.exit") == 0 and V("lean.KL.TurnEquiv.axioms") == 3,
          "built locally on the lead host; PR #43 has no CI checks")
    claim("C14", "Lean: committed KV equals true KV across a session.", "UNVERIFIED", ["no file (SKEPTIC section 7)"],
          lambda: True)
    claim("C15", "The headline projected tax (merged, batched) is achievable with what is built.", "UNVERIFIED",
          ["proj.fastest.A.central.tax_m", "proj.fastest.A.high.tax_m", "proj.fastest.A.central.tax_nomerge",
           "proj.fastest.A.high.tax_nomerge"],
          lambda: V("proj.fastest.A.high.tax_nomerge") > 10,
          "merging (Bentley–Saxe) is not built; without it the quoted projection is the no-merge column")
    claim("C16", "Results hold at production security.", "CONTRADICTED", ["every H100 and CPU record: security '" + SEC_TOY + "'"],
          lambda: all(m["security"] in (SEC_TOY, "n/a") or m["kind"] == "projection" for m in METRICS.values()))
    claim("C17", "H100 GPU timings did not overlap each other.", "VERIFIED",
          ["h100.gpu.max_concurrent_calls", "h100.load.min", "h100.load.max", "h100.nproc"],
          lambda: V("h100.gpu.max_concurrent_calls") == 1,
          "the GPU lock serialized GPU calls, but CPU-side steps (witness, planning, verify) ran under heavy shared load")
    claim("C18", "Key reuse in the H100 incremental lane is SAFE: the 'key files from an unfinished run, taken again' line marks files made by prepare and first booked by the GPU, not a second use of key tails.",
          "VERIFIED",
          ["file ledger/raw/diag/key-reuse.md (verdict SAFE, by code and logs)", "diag.key_reuse.lines_analysed",
           "h100.inc.taken_again_lines", "h100.inc.taken_again_distinct_stacks", "h100.inc.gpu_batch_turns",
           "h100.inc.gpu_batch_turns_rc0", "h100.inc.gpu_batch_distinct_b"],
          lambda: "SAFE for this run" in text("diag/key-reuse.md")
          and V("h100.inc.taken_again_lines") == V("h100.inc.taken_again_distinct_stacks")
          and V("h100.inc.gpu_batch_turns") == V("h100.inc.gpu_batch_turns_rc0") == V("h100.inc.gpu_batch_distinct_b"),
          "verified by code and logs only: ledger files not read; the pod is stopped. The diagnosis covers batches 1-4 ("
          + fmt("diag.key_reuse.lines_analysed") + "); the later lines in this snapshot pass the same mechanical checks (each line names a new stack, one batch-turn record per batch, all with returncode 0) but were not in its scope")
    claim("C19", "The provider's naive 4-session batch proofs (t = 1..8) are valid for every client.",
          "VERIFIED",
          ["h100.naive.k4.client_verdicts_yes", "h100.naive.k4.client_verdicts_total",
           "diag.gN1.t1.s2.offpod_fresh_plan_accepts", "diag.gN1.t1.s2.offpod_half_plan_reproduces_no"],
          lambda: V("h100.naive.k4.client_verdicts_total") - V("h100.naive.k4.client_verdicts_yes") == 1
          and V("diag.gN1.t1.s2.offpod_fresh_plan_accepts") == 1 and V("diag.gN1.t1.s2.offpod_half_plan_reproduces_no") == 1,
          "on the H100 the record is " + fmt("h100.naive.k4.client_verdicts_yes") + " of " + fmt("h100.naive.k4.client_verdicts_total")
          + " YES; the one NO (turn 1, client s2) is a restart artifact (a half-written client plan reused), and the YES for it is an OFF-POD re-check on the x86 host, not an H100 result")
    return out


def verbatim(path, heading):
    """The section under an exact heading line, verbatim, up to the next heading of the same or higher level."""
    with open(os.path.join(ROOT, path)) as f:
        lines = f.read().split("\n")
    level = len(heading) - len(heading.lstrip("#"))
    i = lines.index(heading)
    body = []
    for line in lines[i + 1:]:
        mt = re.match(r"(#+) ", line)
        if mt and len(mt.group(1)) <= level:
            break
        body.append(line)
    while body and not body[0].strip():
        body.pop(0)
    while body and not body[-1].strip():
        body.pop()
    return body


LIMITS = [
    ("docs/project/VERDICT-2026-12-19.md", "# What is unknown"),
    ("docs/project/VERDICT-2026-12-19.md", "# Conditions to keep CONTINUE"),
    ("docs/project/SKEPTIC-2026-12-19.md", "## Top 3 risks toward STOP"),
    ("docs/project/SKEPTIC-2026-12-19.md", "## Evidence needed by Monday for the core claim"),
]


def render(h, c, cl):
    gna, gn1, gi1 = h["gna"], h["gn1"], h["gi1"]
    T4, common, tmax, bl = h["T4"], h["common"], h["tmax"], h["bl"]
    L = []
    w = L.append
    w("# KV-Prove evidence ledger: CLAIMS")
    w("")
    w("Generated by `python3 ledger/extract.py` from `ledger/raw/` (snapshotted by `ledger/snapshot.py`, sources and sha256 in `ledger/raw/SOURCES.json`). **Do not edit by hand.** Every number below is rendered from a record in `ledger/metrics.json`; the record id follows it in backticks, and its source file and line are in that record.")
    w("")
    w("## How to read this")
    w("")
    w("- Three regimes, always by name: **post-hoc single-shot** (prove the whole session once, at the end), **naive re-proving** (each turn re-proves the whole history; FlashProve 2 today), **incremental** (KV-Prove). Never numbered.")
    w("- Every record says per turn or cumulative, and measured, planning-proxy, model, projection or **diagnosis** (a post-run attribution of a measured time or verdict to its causes; not an on-pod timer, not a measured fix). Only *measured* numbers may be headlines.")
    w("- **All H100 numbers are n = 1 per point, toy spec, real keys, about 12-bit toy security, UNCERTIFIED, and contended**: other lanes shared the pod's CPUs (" + M("h100.nproc") + ", 1-min load " + fmt("h100.load.min") + " to " + fmt("h100.load.max") + "). GPU calls themselves never overlapped (at most " + M("h100.gpu.max_concurrent_calls") + " in flight). One build for every H100 row: `" + METRICS["h100.naive.k1.t1.prove_s"]["build"] + "`.")
    w(f"- **H100 hardware** (pod provenance files at session start): {N('hw.gpu.count')} × {M('hw.gpu.name')}, architecture {M('hw.gpu.architecture')}, compute capability {M('hw.gpu.compute_capability')}, {M('hw.gpu.memory_total_mib')}, driver {M('hw.gpu.driver_version')}, CUDA {M('hw.gpu.cuda_version')}, max SM clock {M('hw.gpu.max_sm_clock_mhz')}, power limit {M('hw.gpu.power_limit_w')}, persistence mode {M('hw.gpu.persistence_mode')}, MIG {M('hw.gpu.mig_mode')}. Per-device identifiers (serial number, UUID, PDI) are scrubbed.")
    w("- All CPU (x86 host) timings were taken under lock contention and are void as timings; they are listed for completeness, not for comparison.")
    w("")
    w("## The honest comparisons (H100 session 1)")
    w("")
    w(f"### Naive re-proving, one session per request, turns 1 to {tmax}")
    w("")
    w("| turn | positions | GPU prove | proof size | client verify |")
    w("|-|-|-|-|-|")
    Cpos = V("h100.config.C")
    for t in sorted(gna):
        w(f"| {t} | {t * Cpos:,} | {fmt(f'h100.naive.k1.t{t}.prove_s')} | {fmt(f'h100.naive.k1.t{t}.proof_bytes')} | {fmt(f'h100.naive.k1.t{t}.verify_s')} |")
    w("")
    w(f"Positions are turn × C with C = {M('h100.config.C')} per turn, of which {M('h100.config.c')} are text; at turn {tmax} that is {N(f'h100.naive.k1.t{tmax}.positions')} positions, {N(f'h100.naive.k1.t{tmax}.text_tokens')} of them text tokens.")
    w("")
    argmin = min(gna, key=lambda t: V(f"h100.naive.k1.t{t}.prove_s"))
    w(f"- **GPU prove time is flat.** Turn 1 {M('h100.naive.k1.t1.prove_s')}, turn {tmax} {M(f'h100.naive.k1.t{tmax}.prove_s')}: a ratio of {M('cmp.naive_flat.prove_ratio')}. The spread across turns, {M('cmp.naive_flat.prove_min')} (at turn {argmin}, unexplained) to {M('cmp.naive_flat.prove_max')}, is larger than that change. Least-squares slope: {M('cmp.naive_flat.prove_slope_ms_per_turn')}. An earlier pass of the same lane gave {M('h100.naive.k1.t1.rep0.prove_s')} at turn 1.")
    w(f"- **Proof size and verify time grow.** Proof size grows {M('cmp.naive_growth.proof_ratio')} by turn {tmax}. Verify time grows {M('cmp.naive_growth.verify_ratio')} against turn 1 of the same pass, or {M('cmp.naive_growth.verify_ratio_vs_rep0')} against turn 1 of the earlier pass ({M('h100.naive.k1.t1.rep0.verify_s')}); turn-1 verify is itself n = 1 noise. Up to turn 16 verify ranges {M('cmp.naive_growth.verify_min_t1_16')} to {M('cmp.naive_growth.verify_max_t1_16')} with no trend.")
    w(f"- CPU planning for naive re-proving (provider side, contended) rises from {M('h100.naive.k1.t1.plan_provider_s')} at turn 1 to {M(f'h100.naive.k1.t{tmax}.plan_provider_s')} at turn {tmax}.")
    w(f"- The earlier pass of this lane failed {M('h100.naive.k1.prepatch.failed_rows')} of its turns before completing; the table uses the later pass ({M('h100.naive.k1.rows_ok')} accepted).")
    w("")
    w(f"### Incremental, 4 sessions per batch, batches b1 to b{bl}")
    w("")
    w("| batch | GPU prove | GPU KV setup + tie | CPU witness | proof size | verify, all 4 clients | clients accept |")
    w("|-|-|-|-|-|-|-|")
    for t in sorted(gi1):
        p = f"h100.inc.k4.b{t}"
        w(f"| b{t} | {fmt(p + '.prove_s')} | {fmt(p + '.kv_setup_tie_s')} | {fmt(p + '.witness_s')} | {fmt(p + '.proof_bytes')} | {fmt(p + '.verify_s')} | {fmt(p + '.clients_accept')} of 4 |")
    w("")
    w(f"- **Proof size is nearly flat:** b1 to b4 {M('h100.inc.k4.b1.proof_bytes')} → {M('h100.inc.k4.b4.proof_bytes')}, ratio {M('cmp.inc.b1_b4.proof_ratio')}.")
    w(f"- **Client verify grows, and this counts against us:** all-client verify b1 to b4 {M('h100.inc.k4.b1.verify_s')} → {M('h100.inc.k4.b4.verify_s')}, ratio {M('cmp.inc.b1_b4.verify_ratio')}" + (f"; to b{bl}: {M(f'h100.inc.k4.b{bl}.verify_s')}, ratio {M('cmp.inc.b1_blast.verify_ratio')}" if f"cmp.inc.b1_blast.verify_ratio" in METRICS else "") + f". At b{bl}, {M(f'cmp.inc.b{bl}.foreign_ties_share')} of the clients' check time goes to verifying the *other* sessions' ties (each client checks {N(f'h100.inc.k4.b{bl}.client1.foreign_stacks')} other sessions' stacks). It is a cost of cross-session batching, and it grows with turns × sessions. DIAGNOSIS (after the run, not a separate timer): of the measured b4 time, about {M('diag.inc.b4.verify_split.foreign_tie_replanning_s')} is the client re-planning each other session's past-stack tie program on every turn ({M('diag.inc.replan_s_per_foreign_stack.lo')} to {M('diag.inc.replan_s_per_foreign_stack.hi')} per stack per client), at most {M('diag.inc.b4.verify_split.tie_verify_upper_s')} is tie verification proper (upper estimate), and about {M('diag.inc.b4.verify_split.batch_check_s')} is the batch proof check. A fix (caching those programs) is neither built nor measured; the measured verify time stands.")
    w(f"- **The CPU witness pass dominates the incremental turn:** {M('cmp.inc.witness_mean_s')} per batch on average (range {M('cmp.inc.witness_min_s')} to {M('cmp.inc.witness_max_s')}), {M(f'cmp.inc.b{bl}.witness_over_prove')} the GPU prove time at b{bl}. Contended CPU.")
    w(f"- Model commit on the CPU: {M('h100.inc.k4.b1.cpu_model_commit_s')} fresh at b1, then reused ({M('h100.inc.k4.b2.cpu_model_commit_s')} at b2).")
    w("")
    w("### Like for like: incremental against naive re-proving, both 4 sessions per batch, same build, same pod, turns 1 to 4")
    w("")
    w("| turn | naive: GPU prove | incremental: GPU prove | naive: proof | incremental: proof | naive: verify, all clients | incremental: verify, all clients | naive: clients accept |")
    w("|-|-|-|-|-|-|-|-|")
    for t in T4:
        w(f"| {t} | {fmt(f'h100.naive.k4.t{t}.prove_s')} | {fmt(f'h100.inc.k4.b{t}.prove_s')} | {fmt(f'h100.naive.k4.t{t}.proof_bytes')} | {fmt(f'h100.inc.k4.b{t}.proof_bytes')} | {fmt(f'h100.naive.k4.t{t}.verify_s')} | {fmt(f'h100.inc.k4.b{t}.verify_s')} | {fmt(f'h100.naive.k4.t{t}.clients_accept')} of 4 |")
    w("")
    w(f"- At turn 1 one naive client (s2) said NO on the pod. On-pod record over turns 1 to 8: {N('h100.naive.k4.client_verdicts_yes')} of {N('h100.naive.k4.client_verdicts_total')} client verdicts YES. DIAGNOSIS (after the run): a restart artifact, s2's client plan half written by the killed first process and reused; an off-pod re-check on the x86 host with a fresh plan says YES {N('diag.gN1.t1.s2.offpod_fresh_plan_accepts')}, and the half plan reproduces the pod's NO {N('diag.gN1.t1.s2.offpod_half_plan_reproduces_no')}. So the record is {N('h100.naive.k4.client_verdicts_yes')} on-pod YES plus {N('diag.gN1.t1.s2.offpod_fresh_plan_accepts')} off-pod YES, not {N('h100.naive.k4.client_verdicts_total')} of {N('h100.naive.k4.client_verdicts_total')} on the H100.")
    w(f"- An earlier naive turn-1 batch proved in {M('h100.naive.k4.t1.rep0.prove_s')} (no verify row), so two runs of the same point differ by about 2×.")
    w(f"- Cumulative over turns 1 to 4, GPU only: incremental prove {M('cmp.lfl.t1_4.inc_cum_gpu_prove_s')} plus GPU KV setup/tie {M('cmp.lfl.t1_4.inc_cum_gpu_kv_s')}; naive re-proving prove {M('cmp.lfl.t1_4.naive_cum_gpu_prove_s')}; post-hoc single-shot (one naive batch proof at turn 4) {M('cmp.lfl.t1_4.posthoc_gpu_prove_s')}.")
    w(f"- **Tax (incremental cumulative / post-hoc single-shot) on this data: {M('cmp.lfl.t1_4.tax_gpu_prove_only')} counting GPU prove only, {M('cmp.lfl.t1_4.tax_gpu_all')} counting all incremental GPU work.** Naive re-proving cumulative over post-hoc single-shot: {M('cmp.lfl.t1_4.naive_over_posthoc')}. CPU work is left out of both sides. The incremental CPU witness alone adds {M('cmp.lfl.t1_4.inc_cum_cpu_witness_s')} over turns 1 to 4. These are n = 1, contended numbers at toy scale, where naive re-proving does not grow: they cannot support a small-tax claim, and they are not a measurement of the tax at scale.")
    if "cmp.lfl.t1_common.tax_gpu_prove_only" in METRICS:
        hi = common[-1]
        w(f"- **The tax is unstable on this data.** Over turns 1 to {hi} instead of 1 to 4 it becomes {M('cmp.lfl.t1_common.tax_gpu_prove_only')} (GPU prove only) and {M('cmp.lfl.t1_common.tax_gpu_all')} (all GPU), because the post-hoc single-shot denominator is one n = 1 point ({M(f'h100.naive.k4.t{hi}.prove_s')} at turn {hi} against {M('h100.naive.k4.t4.prove_s')} at turn 4). Neither value is a measurement of the tax.")
    w("")
    w("### GPU kernel time inside each batch proof (H100 session 1)")
    w("")
    w("From the provider's per-batch kernel logs (`batch 0:` lines). Each block is tied to its series row by proof size. 'CPU lost' is the time the GPU prover's host threads lost their CPUs during the kernel: contention, measured.")
    w("")
    w("| lane, turn | kernel | CPU lost | instructions | GB a card | GPU prove (series) |")
    w("|-|-|-|-|-|-|")
    order = []
    for mid in METRICS:
        mt = re.match(r"kern\.kernel-log\.(\w+)\.batch_proof\.(plain-k4-t|plain|b)(\d+)\.kernel_ms$", mid)
        if mt:
            order.append(({"gNa": 0, "gN1": 1, "gI1": 2}[mt.group(1)], int(mt.group(3)), mid[:-len(".kernel_ms")], mt.group(1)))
    for _, t, base, lane in sorted(order):
        sid = {"gNa": f"h100.naive.k1.t{t}.prove_s", "gN1": f"h100.naive.k4.t{t}.prove_s", "gI1": f"h100.inc.k4.b{t}.prove_s"}[lane]
        nm = {"gNa": "naive, 1 session", "gN1": "naive, 4 sessions", "gI1": "incremental, 4 sessions"}[lane]
        w(f"| {nm}, {'b' if lane == 'gI1' else 't'}{t} | {fmt(base + '.kernel_ms')} | {fmt(base + '.cpu_lost_ms')} | {fmt(base + '.instructions')} | {fmt(base + '.gb_a_card')} | {fmt(sid)} |")
    w("")
    w("The kernel itself is a small part of each GPU prove time in the series, and the host threads lost their CPUs for long stretches on a contended pod. Over the naive 1-session rows, CPU-lost time and GPU prove time correlate with r = " + N("cmp.kernel.gNa.corr_cpu_lost_vs_prove") + " (an association, not a measured cause). The fast outliers, such as turn 32, are rows where the threads lost almost no CPU. The one-time model and proof cards of each lane run are in `metrics.json` under `kern.lane-*`. Lines that could not be mapped unambiguously are listed under `kernel_lines.unmapped` in metrics.json (" + str(len(UNMAPPED)) + " in this snapshot), and repeated identical blocks under `kernel_lines.duplicate_blocks_identical`.")
    w("")
    w("## Other measured evidence")
    w("")
    w(f"- **CPU real-key 3-turn session (x86 host; timings void, contended):** incremental turns proved in {M('cpu.h2.inc.t1.prove_s')}, {M('cpu.h2.inc.t2.prove_s')}, {M('cpu.h2.inc.t3.prove_s')}; naive re-proving turn 2 {M('cpu.h2.naive.t2.prove_s')}, turn 3 {M('cpu.h2.naive.t3.prove_s')}. The client accepted every turn.")
    w(f"- **Equality (same session, recomputed from the per-tensor rows):** DIFFERENT at turn 2 and turn 3. At turn 2: {N('cpu.eq.t2.tensors_different')} of {N('cpu.eq.t2.tensors_compared')} compared tensors differ, {N('cpu.eq.t2.tensors_different_only_row0')} of them only at incremental row 0, plus {N('cpu.eq.t2.declared_differences')} declared safeguard tensors. Mandatory tensors equal: {N('cpu.eq.t2.mandatory_equal')} of {N('cpu.eq.t2.mandatory')}. The k and v projections (`ints_project` k, v and their sums, all layers): {N('cpu.eq.t2.kv_project_equal')} of {N('cpu.eq.t2.kv_project_tensors')} equal. Row 0's input token id is {N('cpu.eq.t2.row0_token_inc')} (incremental) against {N('cpu.eq.t2.row0_token_plain')} (naive). At turn 3: {N('cpu.eq.t3.tensors_different_only_row0')} tensors differ only at row 0; row-0 token id {N('cpu.eq.t3.row0_token_inc')} against {N('cpu.eq.t3.row0_token_plain')}. The report records `commit: unknown`, `dirty: true`. The H100 equality hook crashed, so session 1 has no equality result.")
    w(f"- **Equality after the row-0 fix (CPU, real keys, one 3-turn session, turns 2–3; compared from a clean commit, no re-proving):** eq.py says ALL BIT-EQUAL at t2 ({N('cpu.eq.row0fix.clean_r0.t2.result_all_bit_equal')}) and t3 ({N('cpu.eq.row0fix.clean_r0.t3.result_all_bit_equal')}). Mandatory: {N('cpu.eq.row0fix.clean_r0.t2.mandatory_equal')} of {N('cpu.eq.row0fix.clean_r0.t2.mandatory')} equal at t2, {N('cpu.eq.row0fix.clean_r0.t3.mandatory_equal')} of {N('cpu.eq.row0fix.clean_r0.t3.mandatory')} at t3; recomputed, {N('cpu.eq.row0fix.clean_r0.t2.differing_mandatory')} mandatory tensors differ. Other class: {N('cpu.eq.row0fix.clean_r0.t2.other_equal')} of {N('cpu.eq.row0fix.clean_r0.t2.other')} equal or excused. Still not bit-equal at t2: {N('cpu.eq.row0fix.clean_r0.t2.tensors_differing')} tensors, namely {N('cpu.eq.row0fix.clean_r0.t2.differing_declared_row0_only')} declared row-0 keys differing only at row 0, {N('cpu.eq.row0fix.clean_r0.t2.differing_declared_any_row')} safeguard pattern-state keys declared earlier, and {N('cpu.eq.row0fix.clean_r0.t2.differing_safeguard')} safeguard-class key (not counted). Negative control, the unfixed run under the same clean eq.py: DIFFERENT, mandatory {N('cpu.eq.row0fix.clean_h2b.t2.mandatory_equal')} of {N('cpu.eq.row0fix.clean_h2b.t2.mandatory')} equal and other {N('cpu.eq.row0fix.clean_h2b.t2.other_equal')} of {N('cpu.eq.row0fix.clean_h2b.t2.other')} at t2, the same at t3 ({N('cpu.eq.row0fix.clean_h2b.t3.mandatory_equal')}, {N('cpu.eq.row0fix.clean_h2b.t3.other_equal')}). All four reports record a clean commit (dirty reports: {N('cpu.eq.row0fix.clean.reports_dirty')}) and one weights hash ({N('cpu.eq.row0fix.clean.weights_hash_same')}).")
    w(f"- **CPU batch ({M('cpu.ex2.sessions')}, contended):** client check b1 {M('cpu.ex2.b1.clientA.verify_s')} / {M('cpu.ex2.b1.clientB.verify_s')}, b2 {M('cpu.ex2.b2.clientA.verify_s')} / {M('cpu.ex2.b2.clientB.verify_s')}; foreign ties b2 {M('cpu.ex2.b2.clientA.foreign_ties_s')} / {M('cpu.ex2.b2.clientB.foreign_ties_s')}.")
    w(f"- **Batching cost, MODEL from planned programs (not times):** at 4 sessions and turn 8, attention work is {M('model.fair.k4.t8.attend_x_own')} own-history work, and the whole program {M('model.fair.k4.t8.all_x_own')}.")
    w(f"- **Planner dry-check (planning proxies, not timings):** planned naive program sumcheck elements grow {M('cmp.plan.c64.plain.sumcheck_ratio_t8_t1')} from turn 1 to 8 at C = 64, and {M('cmp.plan.c1024.plain.sumcheck_ratio_t7_t1')} from turn 1 to 7 at C = 1,024.")
    w(f"- **Client boundary:** {N('cpu.cc1.tests_as_expected')} of {N('cpu.cc1.tests_total')} unit tests as expected. Real verifier on the client's own prompt: exit {M('cpu.cc4.a.verifier_exit')} (YES); one token changed: exit {M('cpu.cc4.c.verifier_exit')} (NO, does not lead to the batch's root); without `--requests`: exit {M('cpu.cc4.d.verifier_exit')} (YES; the caveat).")
    w(f"- **Client's own program against a dishonest provider (CC-4, CPU, real keys, one case each):** honest turn accepted (exit {N('cpu.cc4x.honest.client_exit')}; handed seals equal the client's own: {N('cpu.cc4x.honest.handed_seals_equal_own')}). k↔v-swapped export: client REJECTS, exit {N('cpu.cc4x.swap_kv.client_exit')}, line {N('cpu.cc4x.swap_kv.reject_line')} (proof of work fails); the provider's own program says YES, exit {N('cpu.cc4x.swap_kv.provider_program_exit')}. Binding-removed export: client REJECTS, exit {N('cpu.cc4x.binding_removed.client_exit')}, line {N('cpu.cc4x.binding_removed.reject_line')}; provider's program YES, exit {N('cpu.cc4x.binding_removed.provider_program_exit')}. The planner lays both dishonest programs without refusing; it refuses only an export no rule reads. Changed prompt: client REJECTS, exit {N('cpu.cc4x.prompt.client_exit')}, at line {N('cpu.cc4x.prompt.reject_line')} (request 0 does not lead to the batch's root); the old client logic without `--requests` accepts it, exit {N('cpu.cc4x.prompt.old_logic_exit')}.")
    w(f"- **Attack suite (AP, real keys, x86 host):** {N('cpu.ap.cases')} committed cases: {N('cpu.ap.rejected_as_expected')} rejected as expected, {N('cpu.ap.not_as_expected')} not as expected, of which {N('cpu.ap.verifier_panics')} are verifier panics (no verdict). Accepted: {N('cpu.ap.accepted')}. Of all rejections, {N('cpu.ap.rejected_at_pow_line')} fire at the toy proof-of-work line rather than a binding check.")
    w(f"- **Lean (local build, lead host):** stated theorems, counted in the source files: {M('lean.stated_theorems_total')} in all, namely `KL/TurnEquiv.lean` {N('lean.KL.TurnEquiv.stated_theorems')}, `KL/TurnRun.lean` {N('lean.KL.TurnRun.stated_theorems')}, `Statements/TurnSpecs.lean` {N('lean.Statements.TurnSpecs.stated_theorems')}. A separate count, theorem constants in the `#print axioms` sweep, includes auto-generated constants: {N('lean.KL.TurnEquiv.theorem_constants')} + {N('lean.KL.TurnRun.theorem_constants')} + {N('lean.Statements.TurnSpecs.theorem_constants')}; it is not a theorem count. All use {M('lean.KL.TurnEquiv.axioms')} (propext, Classical.choice, Quot.sound). Files identical to PR #43's: {N('lean.pr43.files_identical')}. CI checks on PR #43: {N('lean.pr43.ci_checks')}.")
    w("")
    w("## Projection (PR #42 cost model; NOT a measurement)")
    w("")
    w("Tax = incremental cumulative / post-hoc single-shot cumulative, low / central / high constants. KV constants are assumed. **Merging is not built**, so the headline column is not reachable with what exists.")
    w("")
    w("| spec, scenario | headline: merged, batched | no merge, batched | no merge, one session per batch | naive re-proving / post-hoc |")
    w("|-|-|-|-|-|")
    seen = []
    for mid in METRICS:
        mt = re.match(r"proj\.(\w+)\.(\w+)\.low\.tax_m$", mid)
        if mt:
            seen.append((mt.group(1), mt.group(2)))
    for spec, sc in seen:
        cells = []
        for k in ("tax_m", "tax_nomerge", "tax_alone", "tax_reprove"):
            cells.append(" / ".join(fmt(f"proj.{spec}.{sc}.{l}.{k}") for l in ("low", "central", "high")))
        w(f"| {spec}, scenario {sc} `[proj.{spec}.{sc}.*]` | " + " | ".join(cells) + " |")
    w("")
    w("## Claims")
    w("")
    for cid, t_, status, ev, lim in cl:
        w(f"### {cid}. {t_}")
        w("")
        w(f"**{status}.**" + (f" Limit: {lim}." if lim else ""))
        w("")
        w("Evidence: " + "; ".join(
            (f"{fmt(e)} `[{e}]`" if e in METRICS else e) for e in ev) + ".")
        w("")
    w("## Open limits (verbatim from the 2026-12-19 verdict and skeptic report)")
    w("")
    for path, head in LIMITS:
        w(f"From `{path}`, section \"{head.lstrip('# ')}\":")
        w("")
        for line in verbatim(path, head):
            w("> " + line if line else ">")
        w("")
    return "\n".join(L) + "\n"


# ------------------------------------------------------------------------ audit
NUM = re.compile(r"(?<![\w.])\d+(?:,\d{3})*(?:\.\d+)?")


def audit_claims(md):
    """Every number in CLAIMS.md (outside verbatim quotes, code spans and headings'
    claim labels) must be the rendering of some metrics.json record."""
    allowed = set()
    for mid in METRICS:
        allowed.update(NUM.findall(fmt(mid)))
        v = METRICS[mid]["value"]
        if isinstance(v, (int, float)) and not isinstance(v, bool):
            allowed.update(NUM.findall(f"{v:,}" if isinstance(v, int) else f"{v}"))
    # structural integers used in prose and table keys: turn/batch indices and k, all of
    # which are record coordinates (t, b, k) of rendered records.
    for mid in METRICS:
        for mt in re.finditer(r"\.(?:t|b|k|c)(\d+)", mid):
            allowed.add(mt.group(1))
    allowed.update({f"{V('h100.config.C') * t:,}" for t in range(1, 200)})  # positions column = C x t
    bad = []
    for i, line in enumerate(md.split("\n"), 1):
        if line.startswith(">"):
            continue
        body = re.sub(r"`[^`]*`", "", line)
        body = re.sub(r"^### C\d+\.", "", body)
        body = body.replace("2026-12-19", "")
        body = re.sub(r"#\d+", "", body)  # PR numbers are identifiers, not quantities
        for n in NUM.findall(body):
            if n not in allowed:
                bad.append((i, n, line[:120]))
    return bad


def check_raw_manifest():
    """Every file under raw/ must be listed in raw/SOURCES.json with a matching sha256, and every
    listed file must exist: no stray file (e.g. left by an aborted snapshot) can enter a count."""
    import hashlib
    with open(raw("SOURCES.json")) as f:
        man = {m["copy"]: m["copy_sha256"] for m in json.load(f)["files"]}
    found = set()
    for d, _, fs in os.walk(RAW):
        for fn in fs:
            rp = os.path.relpath(os.path.join(d, fn), RAW)
            if rp != "SOURCES.json":
                found.add(rp)
    stray, missing = sorted(found - set(man)), sorted(set(man) - found)
    assert not stray and not missing, f"raw/ does not match SOURCES.json: stray {stray}, missing {missing}"
    for rp, sha in man.items():
        with open(raw(rp), "rb") as f:
            assert hashlib.sha256(f.read()).hexdigest() == sha, f"{rp}: sha256 differs from SOURCES.json"


def main():
    check_raw_manifest()
    h = h100()
    diagnoses(h["ctx"])
    kernels(h["ctx"])
    hardware(h["ctx"])
    xs, ys, ids = [], [], []
    for t in sorted(h["gna"]):
        k = f"kern.kernel-log.gNa.batch_proof.plain{t}.cpu_lost_ms"
        if k in METRICS:
            xs.append(V(k)); ys.append(V(f"h100.naive.k1.t{t}.prove_s")); ids += [k, f"h100.naive.k1.t{t}.prove_s"]
    derive("cmp.kernel.gNa.corr_cpu_lost_vs_prove", "naive 1-session rows: Pearson correlation of kernel CPU-lost time with GPU prove time",
           r2(statistics.correlation(xs, ys)), "r", ids, "Pearson r over the rows with a kernel block",
           regime=NAIVE, scope="per_turn", notes="an association on n = 1 rows, not a measured cause")
    key_reuse(h["ctx"])
    c = cpu()
    r0 = row0_fix()
    cc4_controls()
    drycheck()
    lean()
    projection()
    cl = claims(h, c, r0)
    md = render(h, c, cl)
    bad = audit_claims(md)
    if bad:
        for b in bad[:30]:
            print("UNSOURCED NUMBER", b, file=sys.stderr)
        raise SystemExit(f"{len(bad)} numbers in CLAIMS.md are not renderings of metrics.json records")
    # a number in a record must be a plain JSON value
    out = {
        "schema": "kvprove-ledger/1",
        "generator": "ledger/extract.py",
        "inputs": "ledger/raw/ (see ledger/raw/SOURCES.json) and docs/project/{VERDICT,SKEPTIC}-2026-12-19.md",
        "vocabulary": {
            "regime": [POSTHOC, NAIVE, INC, "tax", "ratio", "incremental vs naive re-proving", None],
            "scope": ["per_turn", "cumulative", "per_run", "per_batch", "count"],
            "kind": ["measured", "planning-proxy", "model", "projection", "diagnosis"],
            "diagnosis": "an attribution of a MEASURED time or verdict to its causes, written after the run from code reading and the measured fields (or an off-pod re-check); not a separate on-pod timer, and not a measurement of any fix",
            "host": ["H100 pod", "x86 host", "lead host", "n/a"],
            "computed": "present on derived records: the formula; source.derived_from lists the input record ids",
        },
        "kernel_lines": {"unmapped": [{"where": w_, "reason": r_} for w_, r_ in UNMAPPED],
                         "duplicate_blocks_identical": KDUP},
        "claims": [{"id": cid, "claim": t_, "status": st, "evidence": ev, "limit": lim} for cid, t_, st, ev, lim in cl],
        "metrics": [METRICS[k] for k in sorted(METRICS)],
    }
    with open(os.path.join(HERE, "metrics.json"), "w") as f:
        json.dump(out, f, indent=1, sort_keys=True, ensure_ascii=False)
        f.write("\n")
    with open(os.path.join(HERE, "CLAIMS.md"), "w") as f:
        f.write(md)
    print(f"{len(METRICS)} records, {len(cl)} claims; CLAIMS.md audit: every number sourced")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Pod-readiness gate: the verdict. READY only if every check below passed; otherwise NOT READY with the reasons.

    report.py GATE_DIR SERIES_DIR POD_SCRIPT      writes GATE_DIR/report/gate-report.{json,md}; exit 0 READY, 1 NOT READY

Inputs (written by run-gate.sh and the session script): harness.jsonl (the gate's own steps), out/ of the GPU-mode
rehearsal (verdicts.txt, steps.jsonl, s1.log), the rows in g*/series.jsonl, and calls.jsonl (every GPU prover call the
rehearsal made, as mock_prove.py judged it). Rules:
  - every harness step that says FAIL fails the gate;
  - the rehearsal must end by itself with exit 0 and reach its summary ("done; verdicts:");
  - every GPU prover call must be VALID for the binary it names (its own usage text, words, paths); a call run on the CPU
    prover must succeed;
  - every row of turn/plain t <= GATE_EXEC_MAX_T must be ok (the client ACCEPTS the CPU-made proof); a row above it may fail
    only with the gate's own "not executed" stop (exit 97);
  - each verdict line of the script must be a known kind; an unknown line fails the gate (a human classifies it first).
"""
import json
import os
import re
import sys
from pathlib import Path

gate, series, script = Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3]
kv = Path(os.environ.get("GATE_KV", "/dev/shm/kv"))  # the real path: root may not follow the /dev/shm/kv symlink
out = kv / "out"
maxt = int(os.environ.get("GATE_EXEC_MAX_T", "1"))
checks = []  # (name, status, detail); status PASS | FAIL | NOTE | MOCK


def add(name, status, detail):
    checks.append({"check": name, "status": status, "detail": detail})


def lines(p):
    return [json.loads(x) for x in open(p) if x.strip()] if Path(p).exists() else []


harness = lines(gate / "harness.jsonl")
for h in harness:
    add(f"gate: {h['step']}", h["status"] if h["status"] in ("PASS", "FAIL") else "NOTE", h["detail"])
reached_session = any(h["step"] == "session" for h in harness)

if reached_session:
    rc = (gate / "session.rc").read_text().strip() if (gate / "session.rc").exists() else "?"
    log = (out / "s1.log").read_text(errors="replace") if (out / "s1.log").exists() else ""
    done = "done; verdicts:" in log
    add("rehearsal: ran to its end", "PASS" if rc == "0" and done else "FAIL",
        f"exit {rc}; {'reached' if done else 'did NOT reach'} the summary" + ("" if rc == "0" else
        "; last lines: " + " | ".join(log.strip().splitlines()[-3:])))
    for s in lines(out / "steps.jsonl"):
        add(f"rehearsal step {s['step']}", "PASS" if s["exit"] == 0 else "FAIL", f"exit {s['exit']}, {s['seconds']} s")

    calls = lines(gate / "calls.jsonl")
    by = {}
    for c in calls:
        by.setdefault(c["result"], []).append(c)
    for c in by.get("INVALID", []):
        add("GPU call invalid", "FAIL", f"{c['binary']} {' '.join(c['words'][:2])}: {'; '.join(c['problems'])}")
    for c in by.get("EXECUTED-FAILED", []):
        add("GPU call failed on the CPU stand-in", "FAIL", f"{c['binary']} {c['words'][0]} exit {c['cpu_exit']}")
    keys = sorted({("test keys" if c.get("test_keys") else "real keys") + (" + --session-keys" if c.get("session_keys") else "") for c in calls if "options" in c})
    opts = sorted({o for c in calls for o in c.get("options", [])})
    add("GPU calls", "PASS" if calls and not by.get("INVALID") and not by.get("EXECUTED-FAILED") else "FAIL",
        f"{len(calls)} calls: {len(by.get('EXECUTED-OK', []))} run on the CPU prover with the same arguments (t <= {maxt}), "
        f"{len(by.get('VALID-NOT-EXECUTED', []))} checked only, {len(by.get('INVALID', []))} invalid; keys: {', '.join(keys) or '-'}; "
        f"options used: {' '.join('--' + o for o in opts)}" + ("" if calls else " (no GPU call was made: nothing of the GPU path was exercised)"))
    dropped = sorted({d for c in calls for d in c.get("dropped_for_cpu", [])})
    if dropped:
        add("CPU stand-in", "NOTE", f"GPU-only options left out on the CPU prover: {' '.join('--' + d for d in dropped)}")

    rows = []
    for f in sorted({*kv.glob("g*/series.jsonl"), *kv.glob("fp2/out/*/g*/series.jsonl")}):  # older and newer pod layouts
        rows += [{**r, "folder": f.parent.name} for r in lines(f)]
    for r in rows:
        name = f"row {r['folder']} {r['regime']} t{r['t']}"
        err = (r.get("error") or "")
        if r["t"] <= maxt:
            add(name, "PASS" if r["ok"] else "FAIL", "client ACCEPTS the CPU-made proof of the exact GPU call set" if r["ok"]
                else f"not ok: {err[-300:] or 'client REJECTS'}")
        elif not r["ok"] and ("exit 97" in err or "GATE-MOCK" in err):
            add(name, "MOCK", "GPU call arguments valid; not executed (gate budget)")
        elif r["ok"]:
            add(name, "PASS", "ok")
        else:
            add(name, "FAIL", f"failed before the gate's stop: {err[-300:]}")
    for regime in ("naive", "incremental"):
        if reached_session and not any(r["regime"] == regime for r in rows):
            add(f"{regime} lane", "FAIL", "no row at all: the lane never reached its first GPU call")

    known = [
        (r"^session 1 run", "NOTE"), (r"^DRY RUN: .*passed", "PASS"), (r"^session 1 ", "NOTE"),
        (r"^A: NOT RUN", "NOTE"), (r"^A t\d: NO-GO \(no comparison reached", "MOCK"),
        (r"^B: SKIPPED in test-key mode", "NOTE"), (r"^B: incremental lane ran under real keys", "NOTE"),
        (r"^DRY RUN \(GPU mocked\): .*passed", "PASS"), (r"^DRY RUN .*FAILED", "FAIL"),
        (r"^PLANNING: ", "FAIL"), (r"^ROOT CHECK: ", "NOTE"),
        (r"^EQ: ", "MOCK"),  # in the rehearsal the GPU proofs are CPU-made or absent: an EQ line here says nothing of the GPU
        (r"^STOP: ", "FAIL"),
    ]
    for v in (out / "verdicts.txt").read_text().splitlines() if (out / "verdicts.txt").exists() else []:
        status = next((s for pat, s in known if re.search(pat, v)), "FAIL")
        add("script verdict", status, v + ("" if status != "FAIL" or v.startswith("STOP") else "  (unknown verdict kind: classify it in fp2-ext/gate/report.py)"))

ready = bool(checks) and reached_session and not any(c["status"] == "FAIL" for c in checks)
verdict = "READY" if ready else "NOT READY"
reasons = [f"{c['check']}: {c['detail']}" for c in checks if c["status"] == "FAIL"]
if not reached_session and not reasons:
    reasons = ["the GPU-mode rehearsal did not run"]
run_url = f"{os.environ.get('GITHUB_SERVER_URL', 'https://github.com')}/{os.environ.get('GITHUB_REPOSITORY', '')}/actions/runs/{os.environ.get('GITHUB_RUN_ID', '')}"
build = json.loads((gate / "build.json").read_text()) if (gate / "build.json").exists() else {}
result = {"verdict": verdict, "series": str(series), "pod_script": script, "build_run": build.get("run"), "series_tree": build.get("tree"),
          "gate_run": run_url, "kv_prove_commit": os.environ.get("GITHUB_SHA"), "pod_ref": os.environ.get("GATE_POD_REF"),
          "keys": os.environ.get("GATE_KEYS", "test"), "exec_max_t": maxt, "reasons": reasons, "checks": checks}
rep = gate / "report"
rep.mkdir(parents=True, exist_ok=True)
(rep / "gate-report.json").write_text(json.dumps(result, indent=1))
icon = {"PASS": "pass", "FAIL": "**FAIL**", "NOTE": "note", "MOCK": "mock"}
md = [f"# Pod-readiness gate: **{verdict}**", "",
      f"- series `{series.name}` (tree `{(build.get('tree') or '?')[:12]}`), build run `{build.get('run')}`",
      f"- pod script `{script}` from `{os.environ.get('GATE_POD_REF', '?')}`; keys `{result['keys']}`; GPU calls run on the CPU prover for t <= {maxt}",
      f"- gate run {run_url} at kv-prove `{(os.environ.get('GITHUB_SHA') or '?')[:12]}`", ""]
if reasons:
    md += ["## Why NOT READY", ""] + [f"- {r}" for r in reasons] + [""]
md += ["## Checks", "", "| check | status | detail |", "|-|-|-|"]
md += [f"| {c['check']} | {icon[c['status']]} | {c['detail'].replace('|', '/')[:600]} |" for c in checks]
md += ["", "**mock** = GPU-only work: the call's arguments were checked against the real binary, but nothing ran on a GPU. "
       "No row or timing here is a GPU result: rows of t <= GATE_EXEC_MAX_T were proved by the CPU prover.", ""]
(rep / "gate-report.md").write_text("\n".join(md))
print("\n".join(md))
sys.exit(0 if ready else 1)

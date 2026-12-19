#!/usr/bin/env python3
"""EQ for session 1 (lead's decision (a)): per-layer tensors from CPU replay passes on the pod's spare cores, on exactly
the inputs the GPU runs used, compared by the EQ lane's spike/eq.py. Label: "CPU replay tensors; GPU proofs verified".

    python3 eqhook.py GI GN T...      GI = incremental lane folder, GN = naive lane folder (same tree), turns T
For each T, in parallel: plain T's precomputed plan (nonce-free) is copied from GN into GI's session folder; the CPU
proves incremental turn T's batch (its plan, rows and the witness-key commitments of every stack, as the witness pass
made them) and plain T's, both with --model --replay; then `spike/eq.py compare --out GI --t T`. Exit 0 iff every T is
ALL BIT-EQUAL. Rows: GI/eq.jsonl. Run from the tree root with the venv on PATH.
"""
import json
import os
import shutil
import subprocess
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

ROOT = Path.cwd()
HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(ROOT / "spike")]
import session as S  # noqa: E402

os.environ["S1_TREE"] = str(ROOT)
S.PROVER = HERE / "prove-free.sh"


def one(gi, gn, t):
    gi, gn = Path(gi), Path(gn)
    start = time.time()
    provider, client = S.Provider(gi), S.Client(gi)
    nonce = client.state()["nonce"]
    home = provider.home / provider.sid(nonce)
    nonce_n = S.Client(gn).state()["nonce"]
    src = S.Provider(gn).home / S.Provider(gn).sid(nonce_n) / f"plain{t}"
    if not (home / f"plain{t}/plan/0/batch.cpu.proof").exists():
        if not (home / f"plain{t}").exists():
            shutil.copytree(src, home / f"plain{t}", symlinks=True, ignore=shutil.ignore_patterns("cards*", "*.cards*"))
        plain = home / f"plain{t}/plan"
        provider.commit_model(plain)
        provider.prove(plain, {}, check=False)
    inc = home / f"t{t}/plan"
    pre = gi / "pre-turns.json"  # names from the precompute (the provider's own state fills only as the GPU turns land)
    stacks = json.loads(pre.read_text())["turns"] if pre.exists() else provider.state(nonce)["stacks"]
    names = [stacks[str(j)]["name"] for j in range(1, t + 1)]
    entries = {x: provider.witness_keys(nonce, x) if hasattr(provider, "witness_keys") else
               (provider.keys / provider.sid(nonce) / "witness" / f"{x}.copy.key", provider.keys / provider.sid(nonce) / "witness" / f"{x}.first.key")
               for x in names}
    if not (inc / f"0/cpu/public/{names[-1]}.names").exists():  # a final plan: the CPU's model and witness-key stacks here
        provider.commit_model(inc)
        for x in names:
            provider.commit_kv(inc, x, entries[x], check=False)
    provider.prove(inc, entries, check=False)
    turns = [] if (gi / "turns.json").exists() else ["--turns", str(ROOT / "spike/turns/legacy.json")]
    done = subprocess.run([sys.executable, str(ROOT / "spike/eq.py"), "compare", "--out", str(gi), "--t", str(t), *turns,
                           "--report", str(gi / "eq" / f"t{t}")], cwd=ROOT, capture_output=True, text=True)
    last = (done.stdout.strip().splitlines() or [""])[-1]
    row = {"t": t, "exit": done.returncode, "verdict": {0: "ALL BIT-EQUAL", 1: "DIFFERENT", 2: "INCOMPLETE"}.get(done.returncode, "?"),
           "last": last, "label": "CPU replay tensors; GPU proofs verified", "seconds": round(time.time() - start, 1)}
    with open(gi / "eq.jsonl", "a") as f:
        f.write(json.dumps(row) + "\n")
    print(f"EQ t{t}: {row['verdict']} | {last}", flush=True)
    return done.returncode


if __name__ == "__main__":
    gi, gn, *ts = sys.argv[1:]
    with ProcessPoolExecutor(max_workers=int(os.environ.get("S1_EQ_WORKERS", "8"))) as pool:
        codes = list(pool.map(one, [gi] * len(ts), [gn] * len(ts), [int(t) for t in ts]))
    sys.exit(0 if codes and all(c == 0 for c in codes) else 1)

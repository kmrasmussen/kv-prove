#!/usr/bin/env python3
"""H100 session 1, the verdict series: naive re-proving vs the incremental session on the GPU, FT-0 "c64" configuration.

Stock toy, SPIKE_C = 64 (a turn = 64 rows of a slot): naive turn t = plain FlashProve 2 on the joined text of turns
1..t at Key(length = 64 t); incremental turn t = the session's turn t (kv<t> set up and tied, batch reads kv1..kv<t-1>).
Both through spike/b2/gpu_session.py (B2b), unchanged, with the GPU prover's TESTING build under --test-keys: DEV /
TEST KEYS, timing only (real keys on the GPU need RK-11). The CPU witness pass of a turn is timed apart (witness, cpu_side).

    python3 series.py preplan OUT T...      plain T's provider and client programs, in parallel (CPU only)
    python3 series.py run OUT REP ORDER     ORDER = interleaved list like "n1,i1,n2,i2,..." (n = naive, i = incremental)
    python3 series.py summary OUT...        the table, from OUT/series.jsonl of each OUT

Run from the FlashProve 2 tree (cwd = tree root). Rows: OUT/series.jsonl, one JSON object per run, with provenance.
Gate: the file $S1_GATE (if set) is read before each incremental turn; if it holds "stop", incremental turns stop.
"""
import fcntl
import hashlib
import json
import os
import subprocess
import sys
import time
from pathlib import Path

KEYS = os.environ.get("S1_KEYS", "test")  # test: B2b driver, TESTING build, --test-keys; real: int/s1-drv driver, --evidence
if KEYS == "test":
    os.environ["SPIKE_TEST_KEYS"] = "1"  # read by spike/session.py at import: the CPU side under test keys too
ROOT = Path.cwd()
sys.path[:0] = [str(ROOT / "spike" / "b2"), str(ROOT / "spike"), str(Path(__file__).resolve().parent)]
import gpu_session as G  # noqa: E402
import session as S  # noqa: E402

if KEYS == "test":
    G.GPU = ROOT / os.environ.get("FP2_GPU_TEST_PROVER", "build-testing/prove")
    G.OPTIONS = [*G.OPTIONS, "--test-keys"]
    G.BY = "cards-test"
else:
    G.GPU = ROOT / os.environ.get("FP2_GPU_PROVER", "build/prove")
assert S.C == 64 and (KEYS != "test" or S.TEST_KEYS), (S.C, KEYS)

# Batched measurement (design section 10): K sessions per batch in every regime, K >= 2; K = 1 is the ablation row.
# K >= 2 goes through the batching lanes' GPU drivers, modules in the tree, by this interface:
#   S1_BATCH_TURN  (default spike/b2/gpu_multi.py): init(out, k): k sessions, one request slot each (toy: k <= 4);
#                  turn(out, t, k) -> bool: ONE batch proving turn t of all k sessions on the GPU, then every client's check
#   S1_BATCH_PLAIN (default spike/b2/gpu_plain.py): plain(out, t, k) -> bool: ONE batch of k plain requests (session j's
#                  joined text 1..t), then every client's check
#   optional in either: prepare(out, T, k): all CPU planning for turns/plains 1..T, started at the session's start on the
#                  pod's cores (the GPU calls wait for what they need)
#   OUT/times.jsonl: {"what": "gpu batch turn"|"gpu batch plain", "t", "k", "prove", "kv_setup_tie", "witness", "proof"},
#                  {"what": "gpu batch verify"|"gpu batch plain verify", "t", "k", "seconds", "ok"}
K = int(os.environ.get("S1_K", "1"))
MOCK = os.environ.get("S1_MOCK_GPU") == "1"
AHEAD = os.environ.get("S1_PLANNED_AHEAD") == "1"  # pod-session1.sh plans every k = 1 run at the start, in parallel  # the gate's dry run: everything but the GPU calls
BT = BP = None
if K > 1:
    import importlib.util

    def module(env, default):
        path = ROOT / os.environ.get(env, default)
        if not path.exists():
            sys.exit(f"the batch driver {path.relative_to(ROOT)} ({env}) is not in this tree")
        spec = importlib.util.spec_from_file_location(path.stem, path)
        m = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(m)
        return m

    BT, BP = module("S1_BATCH_TURN", "spike/b2/gpu_multi.py"), module("S1_BATCH_PLAIN", "spike/b2/gpu_plain.py")
    missing = [f"{m.__name__}.{f}" for m, fs in ((BT, ("init", "turn")), (BP, ("plain",))) for f in fs if not hasattr(m, f)]
    if missing:
        sys.exit(f"the batch drivers lack {missing}")

# One GPU, one prover at a time: every GPU call of every lane takes this lock; its hold times are the GPU-busy log.
GPU_LOCK = os.environ.get("S1_GPU_LOCK", "/tmp/s1-gpu.lock")
BUSY = os.environ.get("S1_GPU_BUSY")


def gpu_locked(f, label):
    def wrapped(*a, **k):
        with open(GPU_LOCK, "a") as fh:
            waited = time.time()
            fcntl.flock(fh, fcntl.LOCK_EX)
            start = time.time()
            try:
                return f(*a, **k)
            finally:
                if BUSY:
                    with open(BUSY, "a") as b:
                        b.write(json.dumps({"what": label, "lane": os.environ.get("S1_LANE"), "waited": round(start - waited, 2),
                                            "start": start, "seconds": round(time.time() - start, 2)}) + "\n")
    return wrapped


G.gpu = gpu_locked(G.gpu, "gpu call")
G.GpuProvider.gpu_model = gpu_locked(G.GpuProvider.gpu_model, "gpu model commit")


def smi():
    q = "name,driver_version,temperature.gpu,power.draw,clocks.sm,clocks.mem,memory.used,utilization.gpu"
    try:
        done = subprocess.run(["nvidia-smi", f"--query-gpu={q}", "--format=csv,noheader"], capture_output=True, text=True)
    except FileNotFoundError:
        return "no nvidia-smi (dry run)"
    return done.stdout.strip() or done.stderr.strip()[:200]


def provenance():
    sha = lambda p: hashlib.sha256((ROOT / p).read_bytes()).hexdigest()
    return {"run_id": os.environ.get("S1_RUN"), "prover": str(G.GPU.relative_to(ROOT)), "prover_sha256": sha(G.GPU.relative_to(ROOT)),
            "cpu_prove_sha256": sha("cpu/prove"), "keys": ("test (dev): --test-keys, TESTING build" if KEYS == "test" else "real: --evidence, per-stack session keys (RK-11)"), "config": "FT-0 c64: stock toy, C=64, slots 4",
            "host": os.uname().nodename, "nproc": os.cpu_count()}


def planning_failed(out):
    """pod-session1.sh plan_all marks a folder whose planner failed (.plan-failed): its plans will not come."""
    return (Path(out) / ".plan-failed").exists()


def preplan_one(out, t):
    out = Path(out)
    provider, client = S.Provider(out), S.Client(out)  # planning is the CPU provider's (the GPU's subclass adds nothing)
    tokens = [5, *(x for j in range(1, t) for x in S.text(j)), *S.prompt(t)[1:]]
    start = time.time()
    import inspect
    if "nonce" in inspect.signature(provider.plan).parameters:  # int/s1 tree: a provider's runs live under the session id
        provider.plan(client.state()["nonce"], f"plain{t}", tokens, S.C * t, None)
    else:  # gpu/B2b tree
        provider.plan(f"plain{t}", tokens, S.C * t, None)
    client.programs(f"plain{t}", S.C * t, None)
    (out / f".preplanned-{t}").write_text(f"{time.time() - start:.1f}\n")
    return t, time.time() - start


def fresh(args, logs, limit):
    """Each job in its own fresh interpreter (python3 -I, never a fork of this one: FlashProve 2's write guard, own.py,
    counts the files a process made, so a forked planner may not finish another's folder), at most `limit` at once."""
    running, failed = [], []
    for words, log in zip(args, logs):
        while len(running) >= limit:
            for p in running[:]:
                if p.poll() is not None:
                    running.remove(p)
                    p.returncode and failed.append(" ".join(map(str, p.args[-2:])))
            time.sleep(0.5)
        running.append(subprocess.Popen([sys.executable, "-I", *map(str, words)], cwd=ROOT, stdout=open(log, "w"), stderr=subprocess.STDOUT))
    for p in running:
        p.wait()
        p.returncode and failed.append(" ".join(map(str, p.args[-2:])))
    return failed


def preplan(out, ts):
    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    S.Client(out), S.Provider(out)  # the client's nonce and the provider's keys, created once, before the planners
    S.Provider(out).weights()
    me = Path(__file__).resolve()
    failed = fresh([[me, "plan-one", out, t] for t in ts], [out / f"plan-one-{t}.log" for t in ts],
                   int(os.environ.get("S1_PLAN_WORKERS", "4")))
    for t in ts:
        print(f"preplanned plain {t}: {(out / f'.preplanned-{t}').read_text().strip() if (out / f'.preplanned-{t}').exists() else 'FAILED'} s", flush=True)
    if failed:
        sys.exit(f"planners failed: {failed}")


def new_records(out, before):
    lines = (out / "times.jsonl").read_text().splitlines() if (out / "times.jsonl").exists() else []
    return [json.loads(x) for x in lines[before:]], len(lines)


def run(out, rep, order):
    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    base = provenance()
    gate = os.environ.get("S1_GATE")
    seen = new_records(out, 0)[1]
    between = os.environ.get("S1_BETWEEN")
    for item in order.split(","):
        kind, t = item[0], int(item[1:])
        if between:  # test A's GPU half, once its CPU half is done (never overlapping the series' GPU work)
            subprocess.run([between])
        if kind == "i" and gate and Path(gate).exists() and Path(gate).read_text().strip() == "stop":
            print(f"incremental t{t}: stopped by gate (test A failed)", flush=True)
            continue
        if kind == "n" and K == 1:
            marker = out / f".preplanned-{t}"
            for _ in range(7200):  # planned ahead on the pod's cores: wait for it (never plan the same folder twice)
                if marker.exists() or planning_failed(out) or not (AHEAD or (out / ".preplanning").exists()):
                    break
                time.sleep(1)
        before_smi, start = smi(), time.time()
        try:
            ready = out / (f".preplanned-{t}" if kind == "n" else f".final-{t}")
            if K == 1 and AHEAD and (kind == "n" or KEYS == "real") and not ready.exists() and planning_failed(out):
                sys.exit(f"{out.name}: a planner failed (.plan-failed; see out/plan-*.log), so {ready.name} will not come")
            if MOCK:  # the gate: the item's plans must be ready; no GPU
                if K == 1 and AHEAD and (kind == "n" or KEYS == "real"):
                    for _ in range(7200):  # stops at once when a planner of this folder failed
                        if ready.exists() or planning_failed(out):
                            break
                        time.sleep(1)
                    if not ready.exists() and planning_failed(out):
                        sys.exit(f"{out.name}: a planner failed (.plan-failed; see out/plan-*.log), so {ready.name} will not come")
                ok = K > 1 or ready.exists() or kind == "i"
            elif BT is not None:  # K sessions in one batch
                if not (out / ".batch-init").exists():
                    (BP if kind == "n" else BT).init(out, K)  # each driver lays out its own folder's sessions
                    (out / ".batch-init").touch()
                ok = BP.plain(out, t, K) if kind == "n" else BT.turn(out, t, K)
            elif kind == "i" and KEYS == "real" and AHEAD:
                import preturns  # planned ahead on the pod's cores; record and root checks, else fallback
                ok = preturns.gpu(out, t)
            else:
                ok = (G.plain if kind == "n" else G.turn)(out, t)
            error = None
        except SystemExit as e:  # S.run exits on a failed prover call
            ok, error = False, str(e)[-1500:]
        wall = time.time() - start
        records, seen = new_records(out, seen)
        what = {"n": ("gpu plain", "gpu plain verify"), "i": ("gpu turn", "gpu verify")}[kind]
        if BT is not None:
            what = tuple(x.replace("gpu ", "gpu batch ") for x in what)
        main = next((r for r in records if r.get("what") == what[0] and r.get("t") == t), {})
        verify = next((r for r in records if r.get("what") == what[1] and r.get("t") == t), {})
        plans = [r for r in records if r.get("what") == "plan"]
        model = [r for r in records if r.get("what") == "gpu commit model"]
        row = {"regime": "naive" if kind == "n" else "incremental", "t": t, "k": K, "rep": rep, "ok": bool(ok), "error": error, "mock": MOCK,
               "prove_s": main.get("prove"), "kv_setup_tie_s": main.get("kv_setup_tie"), "witness_s": main.get("witness"),
               "cpu_side_s": main.get("cpu_side"), "verify_s": verify.get("seconds"), "proof_bytes": main.get("proof"),
               "tie_bytes": main.get("tie"), "plan_s": {r["side"]: r["seconds"] for r in plans},
               "gpu_model_commit_s": [m["seconds"] for m in model], "wall_s": round(wall, 1),
               "load_before": (main.get("before") or {}).get("load"), "load_after": (main.get("after") or {}).get("load"),
               "smi_before": before_smi, "smi_after": smi(), "at": time.strftime("%FT%TZ", time.gmtime()), **base}
        with open(out / "series.jsonl", "a") as f:
            f.write(json.dumps(row) + "\n")
        print(f"ROW {row['regime']} t{t} rep{rep}: ok {ok}, prove {row['prove_s']} s, kv {row['kv_setup_tie_s']}, "
              f"witness {row['witness_s']}, verify {row['verify_s']}, proof {row['proof_bytes']} B, wall {wall:.0f} s", flush=True)
        if not ok and kind == "i":
            print("incremental failed: later turns need it; stopping incremental turns of this rep", flush=True)
            order = ",".join(x for x in order.split(",") if x[0] != "i")
            gate = str(out / ".gate-local")
            Path(gate).write_text("stop")


def summary(outs):
    rows = [json.loads(x) for o in outs if (Path(o) / "series.jsonl").exists() for x in open(Path(o) / "series.jsonl")]
    rows = [r for r in rows if r["ok"]]
    for k in sorted({r.get("k", 1) for r in rows}):
        print(f"\n## k = {k} sessions per batch" + (" (ablation: one session per batch)" if k == 1 else "") + "; seconds per batch, per session = / k")
        table([r for r in rows if r.get("k", 1) == k], k)


def table(rows, k):
    by = {}
    for r in rows:
        by.setdefault((r["regime"], r["t"]), []).append(r)
    mean = lambda xs: sum(xs) / len(xs) if xs else float("nan")
    naive = {t: mean([r["prove_s"] for r in by.get(("naive", t), [])]) for t in range(1, 9)}
    inc = {t: mean([r["prove_s"] + (r["kv_setup_tie_s"] or 0) for r in by.get(("incremental", t), [])]) for t in range(1, 9)}
    wit = {t: mean([r["witness_s"] for r in by.get(("incremental", t), [])]) for t in range(1, 9)}
    n = lambda k, t: len(by.get((k, t), []))
    print(("DEV / TEST KEYS (TESTING build, --test-keys): timing only." if KEYS == "test" else "Real keys (--evidence).")
          + " GPU seconds = prover wall time incl. process start and CUDA set-up.")
    print("| t | naive: plain t (s) | n | cum. naive | incremental: kv setup+tie + batch (s) | n | cum. incremental | witness CPU (s) |")
    print("|-|-|-|-|-|-|-|-|")
    cn = ci = 0.0
    for t in range(1, 9):
        cn += naive[t]
        ci += inc[t]
        print(f"| {t} | {naive[t]:.1f} | {n('naive', t)} | {cn:.1f} | {inc[t]:.1f} | {n('incremental', t)} | {ci:.1f} | {wit[t]:.1f} |")
    post = naive[8]
    print(f"\npost-hoc single-shot for the 8-turn session = plain 8: {post:.1f} s")
    print(f"incremental total (8 turns): {ci:.1f} s; tax vs post-hoc = {ci - post:+.1f} s ({ci / post:.2f}x)")
    print(f"naive total (8 turns): {cn:.1f} s; naive / incremental = {cn / ci:.2f}x")
    print(f"per session (k = {k}): incremental {ci / k:.1f} s, naive {cn / k:.1f} s, post-hoc {post / k:.1f} s")


if __name__ == "__main__":
    task, *rest = sys.argv[1:]
    if task == "preplan":
        out = Path(rest[0]).resolve()
        out.mkdir(parents=True, exist_ok=True)
        (out / ".preplanning").touch()
        try:
            preplan(out, [int(x) for x in rest[1:]])
        finally:
            (out / ".preplanning").unlink(missing_ok=True)
    elif task == "prepare":  # K >= 2, at the session's start: the drivers' own CPU planning
        out, turns = Path(rest[0]).resolve(), int(rest[1])
        out.mkdir(parents=True, exist_ok=True)
        plain = rest[2:] == ["plain"]
        m = BP if plain else BT
        if m is not None and not (out / ".batch-init").exists():
            m.init(out, K)
            (out / ".batch-init").touch()
        if plain and hasattr(BP, "preplain"):  # one fresh process per t (own.py: never a fork), all at once
            driver = ROOT / os.environ.get("S1_BATCH_PLAIN", "spike/b2/gpu_plain.py")
            failed = fresh([[driver, "preplain", out, t, K] for t in range(1, turns + 1)],
                           [out / f"preplain-{t}.log" for t in range(1, turns + 1)], turns)
            if failed:
                sys.exit(f"plain planners failed: {failed}")
        elif not plain and hasattr(BT, "prepare"):
            BT.prepare(out, turns, K)
    elif task == "plan-one":  # one plain plan (provider and client), in this fresh process
        print(preplan_one(rest[0], int(rest[1])), flush=True)
    elif task == "run":
        run(rest[0], int(rest[1]), rest[2])
    elif task == "summary":
        summary(rest)
    else:
        sys.exit(__doc__)

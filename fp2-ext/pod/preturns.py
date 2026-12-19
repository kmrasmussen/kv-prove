#!/usr/bin/env python3
"""Incremental turns (k = 1, real keys, int/s1-drv's spike/b2/gpu_session.py) with their CPU half planned on the pod's
cores while the GPU proves, so the GPU never waits for a turn's planning.

Turn t's plan embeds turn t-1's root (the kv record's description chains on it), and the root comes from turn t-1's rows,
so planning is a chain. It is cut in three:
    skel OUT T...    the plans of turns 2..T with a placeholder for the earlier roots (same shapes, same stack names: names
                     come from the nonce), in parallel. Turn 1 needs no root: its plan is final at once.
    chain OUT T      serial, short per turn: on turn 1's plan, then the skeletons: the CPU's model (once), the earlier
                     stacks' rows, the witness pass (turn t's k and v), the rows written, the CPU's own commitment (witness
                     keys), the stack's real key files, and its root on the CPU under copies of the real key bytes (a
                     scratch ledger: the real files are booked by the GPU alone) -> OUT/pre-turns.json
    final OUT t      turn t's real plan once roots 1..t-1 are in pre-turns.json, its rows copied in from the chain, and the
                     client's own programs for it; marks OUT/.final-<t>
    gpu OUT t        on the GPU: waits for .final-<t>, checks the kv record, commits the stack under its real keys and checks
                     the GPU's root against the CPU's, proves the batch, hands over; the client checks. On a difference the
                     later turns run as gpu_session's turn (fallback: planned and witnessed then), flagged in pre-turns.json.
That rows and roots do not depend on the description string is checked, not assumed: by the GPU root check of every turn.
Run from the FlashProve 2 tree root, the venv on PATH.
"""
import hashlib
import json
import os
import shutil
import sys
import time
import subprocess
from pathlib import Path

ROOT = Path.cwd()
sys.path[:0] = [str(ROOT / "spike" / "b2"), str(ROOT / "spike")]
import gpu_session as G  # noqa: E402
import session as S  # noqa: E402

PLACEHOLDER = "00" * 32


def digest_of(record):
    return hashlib.sha256(json.dumps(record, sort_keys=True).encode()).hexdigest()


def load(out):
    p = Path(out) / "pre-turns.json"
    return json.loads(p.read_text()) if p.exists() else {"turns": {}, "fallback_from": None}


def store(out, pre):
    p = Path(out) / "pre-turns.json"
    tmp = p.with_suffix(".tmp")
    tmp.write_text(json.dumps(pre, indent=1))
    tmp.replace(p)  # readers in other processes never see half a file


def wait_for(path, what, limit=7200):
    """Waits for a planner's marker; stops at once when a planner of the folder failed (pod-session1.sh: .plan-failed)."""
    for _ in range(limit):
        if Path(path).exists():
            return
        if (Path(path).parent / ".plan-failed").exists():
            sys.exit(f"gave up waiting for {what}: a planner of {Path(path).parent.name} failed (.plan-failed)")
        time.sleep(1)
    sys.exit(f"gave up waiting for {what}")


def session(out):
    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    client = S.Client(out)
    provider = G.GpuProvider(out)
    return out, provider, client, client.state()["nonce"]


def stacks_of(nonce, roots):
    """The stacks of turns 1..len(roots) as session_record reads them, from the roots (real or placeholder)."""
    stacks = {}
    for j, root in enumerate(roots, 1):
        stacks[str(j)] = {"name": S.stack_name(nonce, j), "description": S.description(nonce, j, stacks.get(str(j - 1))), "root": root}
    return stacks


def chain_plan(provider, nonce, t):
    return provider.home / provider.sid(nonce) / ("t1" if t == 1 else f"skel{t}") / "plan"


# --- skel -----------------------------------------------------------------------------------------------------------------

def skel_one(out, t):
    out, provider, client, nonce = session(out)
    start = time.time()
    if t == 1:
        kv, _ = S.session_record(nonce, {}, 1)
        provider.plan(nonce, "t1", S.prompt(1), S.C, kv)
    else:
        kv, _ = S.session_record(nonce, stacks_of(nonce, [PLACEHOLDER] * (t - 1)), t)
        provider.plan(nonce, f"skel{t}", S.prompt(t), S.C, kv)
    (out / f".skel-{t}").write_text(f"{time.time() - start:.1f}\n")
    return t, time.time() - start


def skel(out, ts):
    """Each turn's plan in its own fresh process (python3 -I; own.py's guard forbids a forked planner), all at once."""
    out, provider, client, nonce = session(out)  # nonce, keys and base weights exist before the planners start
    provider.weights()
    me = Path(__file__).resolve()
    procs = [(t, subprocess.Popen([sys.executable, "-I", str(me), "skel-one", str(out), str(t)], cwd=ROOT,
                                  stdout=open(out / f"skel-{t}.log", "w"), stderr=subprocess.STDOUT)) for t in ts]
    failed = [t for t, p in procs if p.wait()]
    for t in ts:
        print(f"skeleton plan t{t}: {(out / f'.skel-{t}').read_text().strip() if (out / f'.skel-{t}').exists() else 'FAILED'} s", flush=True)
    if failed:
        sys.exit(f"skeleton planners failed: turns {failed}")


# --- chain ----------------------------------------------------------------------------------------------------------------

class RootKeep(S.Provider):
    """The CPU provider with a keep of its own (plan/0/cpu-root): the stack under copies of its real keys."""

    def keep(self, plan):
        return plan / "0/cpu-root"


def cpu_root(provider, nonce, plan, name, keys):
    root_keep = plan / "0/cpu-root"
    if root_keep.exists():
        (root_keep / ".scratch").touch()
        shutil.rmtree(root_keep)
    shutil.copytree(plan / "0/cpu", root_keep)
    at = provider.keys / provider.sid(nonce) / "root-scratch" / name
    at.mkdir(parents=True, exist_ok=True)
    try:
        copies = []
        for path in keys:
            own = at / path.name
            own.unlink(missing_ok=True)
            shutil.copyfile(path, own)
            os.chmod(own, 0o600)
            copies.append(own)
        _, seconds = RootKeep(provider.out).commit_kv(plan, name, tuple(copies), check=False)
        return (root_keep / f"public/{name}.names").read_bytes()[4:].hex(), seconds
    finally:  # the copies hold the real key bytes under fresh ledgers: gone once the root is read (also on failure)
        for folder in (at, root_keep):
            if folder.exists():
                (folder / ".scratch").touch()
                shutil.rmtree(folder, ignore_errors=True)


def bring(provider, nonce, plan, t):
    """The earlier stacks' rows and CPU commitments, from the chain's plans (as Provider.bring_past from t<j>/plan)."""
    for j in range(1, t):
        name, source = S.stack_name(nonce, j), chain_plan(provider, nonce, j)
        shutil.copytree(source / f"0/weights/{name}", plan / f"0/weights/{name}", dirs_exist_ok=True)
        for path, own in zip(provider.cpu.kv_files(source, name), provider.cpu.kv_files(plan, name)):
            own.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy(path, own)


def chain(out, turns):
    out, provider, client, nonce = session(out)
    pre = load(out)
    roots = []
    for t in range(1, turns + 1):
        start = time.time()
        wait_for(out / f".skel-{t}", f"turn {t}'s plan")
        plan, name = chain_plan(provider, nonce, t), S.stack_name(nonce, t)
        provider.cpu.commit_model(plan)
        bring(provider, nonce, plan, t)
        shadow = {S.stack_name(nonce, j): provider.witness_keys(nonce, S.stack_name(nonce, j)) for j in range(1, t)}
        witness = provider.cpu.witness(nonce, plan, name, shadow)
        S.write_kv(plan, name)
        provider.cpu.commit_kv(plan, name, provider.witness_keys(nonce, name), check=False)
        keys = provider.stack_keys(nonce, name, new=not (provider.keys / provider.sid(nonce) / f"{name}.copy.key").exists())
        root, root_seconds = cpu_root(provider, nonce, plan, name, keys)
        roots.append(root)
        kv, _ = S.session_record(nonce, stacks_of(nonce, roots[:-1]), t)
        pre["turns"][str(t)] = {"name": name, "kv": digest_of(kv), "cpu_root": root, "witness_s": round(witness, 1),
                                "cpu_root_s": round(root_seconds, 1), "chain_s": round(time.time() - start, 1)}
        store(out, pre)
        print(f"chain t{t}: {name} root {root[:16]}… in {time.time() - start:.0f} s (witness {witness:.0f} s)", flush=True)


# --- final ----------------------------------------------------------------------------------------------------------------

def final(out, t):
    out, provider, client, nonce = session(out)
    start = time.time()
    wait_for(out / ".skel-1", "turn 1's plan (and the base weights)")  # never plan a folder skel is planning
    wait_for(out / f".skel-{t}", f"turn {t}'s skeleton")
    for j in range(1, t):  # roots 1..t-1
        while str(j) not in load(out)["turns"]:
            time.sleep(1)
    pre = load(out)
    roots = [pre["turns"][str(j)]["cpu_root"] for j in range(1, t)]
    kv, _ = S.session_record(nonce, stacks_of(nonce, roots), t)
    plan = provider.plan(nonce, f"t{t}", S.prompt(t), S.C, kv)  # turn 1: the chain's own plan, planned already
    client.programs(f"t{t}", S.C, kv)
    while str(t) not in load(out)["turns"]:  # this turn's own rows
        time.sleep(1)
    if t > 1:
        for j in range(1, t + 1):
            name = S.stack_name(nonce, j)
            shutil.copytree(chain_plan(provider, nonce, j) / f"0/weights/{name}", plan / f"0/weights/{name}", dirs_exist_ok=True)
    (out / f".final-{t}").write_text(f"{time.time() - start:.1f}\n")
    print(f"final t{t}: planned (provider and client) in {time.time() - start:.0f} s", flush=True)


# --- gpu ------------------------------------------------------------------------------------------------------------------

def wipe_after(provider, client, nonce, t, turns):
    for j in range(t + 1, turns + 1):
        for home in (provider.home / provider.sid(nonce) / f"t{j}", client.home / "programs" / f"t{j}"):
            if (home / "plan").exists():
                (home / "plan" / ".scratch").touch()
                shutil.rmtree(home / "plan")


def gpu(out, t):
    out, provider, client, nonce = session(out)
    pre = load(out)
    if pre["fallback_from"] is None:
        wait_for(out / f".final-{t}", f"turn {t}'s final plan")
        pre = load(out)
    entry = pre["turns"].get(str(t))
    s = provider.state(nonce)
    kv, full = S.session_record(nonce, s["stacks"], t)
    if pre["fallback_from"] is not None or not entry or entry["kv"] != digest_of(kv):
        if pre["fallback_from"] is None:
            pre["fallback_from"], pre["fallback_reason"] = t, ("no chain entry" if not entry else "kv record differs")
            store(out, pre)
            wipe_after(provider, client, nonce, t - 1, max(map(int, pre["turns"])) if pre["turns"] else t)
        print(f"turn {t}: fallback ({pre['fallback_reason']}, from turn {pre['fallback_from']})", flush=True)
        return G.turn(out, t)
    name = kv["export"]
    plan = provider.plan(nonce, f"t{t}", S.prompt(t), S.C, kv)
    provider.gpu_model(plan)
    provider.gpu_past(nonce, plan, t, s)
    keys = provider.real_keys(nonce, name, s)
    real = provider.past(nonce, s, t)
    tie, kv_seconds = provider.gpu_kv(plan, name, keys)
    root = (provider.keep(plan) / f"public/{name}.names").read_bytes()[4:].hex()
    equal = root == entry["cpu_root"]
    pre = load(out)
    pre["turns"][str(t)] |= {"gpu_root": root, "root_equal": equal}
    print(f"turn {t}: GPU root {'EQUALS' if equal else 'DIFFERS FROM'} the CPU's ({root[:16]}… vs {entry['cpu_root'][:16]}…)", flush=True)
    if not equal and pre["fallback_from"] is None:
        pre["fallback_from"], pre["fallback_reason"] = t + 1, f"turn {t}: GPU root differs from the CPU root"
        wipe_after(provider, client, nonce, t, max(map(int, pre["turns"])))
    store(out, pre)
    before = S.others()
    done, seconds = provider.gpu_prove(plan, real | {name: keys})
    after = S.others()
    s["stacks"][str(t)] = {"name": name, "description": full, "root": root}
    provider.save(nonce, s)
    proof = plan / "0" / f"batch.{G.BY}.proof"
    G.note(out, what="gpu turn", t=t, c=S.TEXT, witness=entry["witness_s"], cpu_side=None, planned_ahead=True,
           kv_setup_tie=round(kv_seconds, 1), prove=round(seconds, 1), proof=proof.stat().st_size, tie=tie.stat().st_size,
           before=before, after=after, keys="real", evidence=True, replay=False, root_equal=equal)
    inbox = provider.hand_over(plan, client.home / "inbox" / f"t{t}", [name])
    ok, said, vs = client.turn(t, inbox)
    G.note(out, what="gpu verify", t=t, seconds=round(vs, 1), ok=ok)
    print(f"gpu turn {t}: client {'ACCEPTS' if ok else 'REJECTS'} ({said}) in {vs:.1f} s", flush=True)
    return ok


if __name__ == "__main__":
    task, out, *rest = sys.argv[1:]
    if task == "skel-one":
        print(skel_one(out, int(rest[0])), flush=True)
    elif task == "skel":
        skel(out, [int(x) for x in rest])
    elif task == "chain":
        chain(out, int(rest[0]))
    elif task == "final":
        final(out, int(rest[0]))
    elif task == "gpu":
        sys.exit(0 if gpu(out, int(rest[0])) else 1)
    else:
        sys.exit(__doc__)

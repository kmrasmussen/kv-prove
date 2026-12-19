#!/usr/bin/env python3
"""Incremental turns with their CPU half done off the pod (int/s1 tree, real keys, spike/b2/gpu_session.py of int/s1-drv).

A turn of gpu_session.GpuProvider.turn has a CPU half (plan, the CPU's model and past stacks, the witness pass, the CPU's
own commitment of the new stack under witness keys, the stack's real key files) and a GPU half (model, past stacks and
the new stack under its real keys, the batch). Turn t+1's plan reads turn t's root, which the GPU makes. Off the pod we
compute that root on the CPU instead: the same programs and rows under copies of the stack's real key bytes (a scratch
ledger in a keep of its own, so the real key files are booked by the GPU alone). If the GPU's root equals the CPU's,
every later plan made off the pod is the one the pod would plan, and the pod only proves.

    python3 preturns.py pre OUT T              off the pod: CPU halves of turns 1..T, the CPU roots, the client's programs
                                               -> OUT/pre-turns.json (per turn: name, kv record digest, CPU root, seconds)
    python3 preturns.py gpu OUT t              on the pod: turn t's GPU half and the client's check; before using turn t's
                                               precomputed plan it checks the kv record; after the stack's GPU commit it
                                               checks the root. On a difference: the precomputed turns after t are wiped,
                                               OUT/pre-turns.json records it, and those turns run as gpu_session's turn.
Run from the FlashProve 2 tree root (int/s1 + int/s1-drv), PATH with the pod's venv.
"""
import hashlib
import json
import os
import shutil
import sys
import time
from pathlib import Path

ROOT = Path.cwd()
sys.path[:0] = [str(ROOT / "spike" / "b2"), str(ROOT / "spike")]
import gpu_session as G  # noqa: E402
import session as S  # noqa: E402


def digest_of(record):
    return hashlib.sha256(json.dumps(record, sort_keys=True).encode()).hexdigest()


def pre_path(out):
    return Path(out) / "pre-turns.json"


def load(out):
    p = pre_path(out)
    return json.loads(p.read_text()) if p.exists() else {"turns": {}, "fallback_from": None}


def store(out, pre):
    pre_path(out).write_text(json.dumps(pre, indent=1))


class RootKeep(S.Provider):
    """The CPU provider with a keep of its own (plan/0/cpu-root), for the stack's commitment under copies of its real keys."""

    def keep(self, plan):
        return plan / "0/cpu-root"


def scratch_copies(keys, at):
    """Copies of the stack's key files (same key bytes, a fresh ledger), owner-only, one link each, as the prover checks."""
    at.mkdir(parents=True, exist_ok=True)
    out = []
    for path in keys:
        own = at / path.name
        own.unlink(missing_ok=True)
        shutil.copyfile(path, own)
        os.chmod(own, 0o600)
        out.append(own)
    return tuple(out)


def cpu_root(provider, plan, name, keys):
    """The stack's root as the CPU makes it under the real key bytes: the CPU keep's files copied (the model's setups),
    then first table, copy and tie, as commit_kv makes them; the root from its public names file."""
    root_keep = plan / "0/cpu-root"
    if root_keep.exists():
        (root_keep / ".scratch").touch()
        shutil.rmtree(root_keep)
    shutil.copytree(plan / "0/cpu", root_keep)  # real copies: the prover writes ledgers in a keep
    other = RootKeep(provider.out)
    copies = scratch_copies(keys, provider.keys / provider.sid(provider.nonce_) / "root-scratch" / name)
    _, seconds = other.commit_kv(plan, name, copies, check=False)
    return (root_keep / f"public/{name}.names").read_bytes()[4:].hex(), seconds


def pre(out, turns):
    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    provider, client = G.GpuProvider(out), S.Client(out)
    nonce = client.state()["nonce"]
    provider.nonce_ = nonce
    pre = load(out)
    s = {"stacks": {}}  # the precomputed session's stacks (CPU roots); never the provider's own state file
    for t in range(1, turns + 1):
        start = time.time()
        kv, full = S.session_record(nonce, s["stacks"], t)
        name = kv["export"]
        plan = provider.plan(nonce, f"t{t}", S.prompt(t), S.C, kv)
        provider.cpu.commit_model(plan)
        real = provider.cpu.bring_past(nonce, plan, t, s)
        shadow = {x: provider.witness_keys(nonce, x) for x in real}
        witness = provider.cpu.witness(nonce, plan, name, shadow)
        S.write_kv(plan, name)
        provider.cpu.commit_kv(plan, name, provider.witness_keys(nonce, name), check=False)
        keys = provider.stack_keys(nonce, name, new=not (provider.keys / provider.sid(nonce) / f"{name}.copy.key").exists())
        root, root_seconds = cpu_root(provider, plan, name, keys)
        client.programs(f"t{t}", S.C, kv)  # the client's own programs, from the same public record
        s["stacks"][str(t)] = {"name": name, "description": full, "root": root}
        pre["turns"][str(t)] = {"name": name, "kv": digest_of(kv), "cpu_root": root, "witness_s": round(witness, 1),
                                "cpu_root_s": round(root_seconds, 1), "seconds": round(time.time() - start, 1)}
        store(out, pre)
        print(f"pre turn {t}: {name} root {root[:16]}… in {time.time() - start:.0f} s (witness {witness:.0f} s)", flush=True)


def wipe_after(provider, client, nonce, t, turns):
    """Precomputed plans of turns after t are no longer the pod's: removed, so gpu_session's turn plans them afresh."""
    for j in range(t + 1, turns + 1):
        for home in (provider.home / provider.sid(nonce) / f"t{j}", client.home / "programs" / f"t{j}"):
            plan = home / "plan"
            if plan.exists():
                (plan / ".scratch").touch()
                shutil.rmtree(plan)


def gpu(out, t):
    """Turn t on the pod. Returns ok (the client's verdict)."""
    out = Path(out).resolve()
    provider, client = G.GpuProvider(out), S.Client(out)
    nonce = client.state()["nonce"]
    pre = load(out)
    entry = pre["turns"].get(str(t))
    s = provider.state(nonce)
    kv, full = S.session_record(nonce, s["stacks"], t)
    if pre["fallback_from"] is not None or not entry or entry["kv"] != digest_of(kv):
        if pre["fallback_from"] is None:
            pre["fallback_from"] = t
            pre["fallback_reason"] = "no precomputed turn" if not entry else "kv record differs from the precomputed one"
            store(out, pre)
            wipe_after(provider, client, nonce, t - 1, len(pre["turns"]))
        print(f"turn {t}: pipeline fallback ({pre['fallback_reason']}, from turn {pre['fallback_from']})", flush=True)
        return G.turn(out, t)
    name = kv["export"]
    plan = provider.plan(nonce, f"t{t}", S.prompt(t), S.C, kv)  # precomputed: returns at once
    provider.gpu_model(plan)
    provider.gpu_past(nonce, plan, t, s)
    keys = provider.real_keys(nonce, name, s)  # made off the pod: "taken again"
    real = provider.past(nonce, s, t)
    tie, kv_seconds = provider.gpu_kv(plan, name, keys)
    root = (provider.keep(plan) / f"public/{name}.names").read_bytes()[4:].hex()
    equal = root == entry["cpu_root"]
    entry["gpu_root"], entry["root_equal"] = root, equal
    print(f"turn {t}: GPU root {'EQUALS' if equal else 'DIFFERS FROM'} the CPU's ({root[:16]}… vs {entry['cpu_root'][:16]}…)", flush=True)
    if not equal and pre["fallback_from"] is None:
        pre["fallback_from"], pre["fallback_reason"] = t + 1, f"turn {t}: GPU root differs from the CPU root"
        wipe_after(provider, client, nonce, t, len(pre["turns"]))
    store(out, pre)
    before = S.others()
    done, seconds = provider.gpu_prove(plan, real | {name: keys})
    after = S.others()
    s["stacks"][str(t)] = {"name": name, "description": full, "root": root}
    provider.save(nonce, s)
    proof = plan / "0" / f"batch.{G.BY}.proof"
    G.note(out, what="gpu turn", t=t, c=S.TEXT, witness=entry["witness_s"], cpu_side=None, precomputed=True,
           kv_setup_tie=round(kv_seconds, 1), prove=round(seconds, 1), proof=proof.stat().st_size, tie=tie.stat().st_size,
           before=before, after=after, keys="real", evidence=True, replay=False, root_equal=equal)
    inbox = provider.hand_over(plan, client.home / "inbox" / f"t{t}", [name])
    ok, said, vs = client.turn(t, inbox)
    G.note(out, what="gpu verify", t=t, seconds=round(vs, 1), ok=ok)
    print(f"gpu turn {t}: client {'ACCEPTS' if ok else 'REJECTS'} ({said}) in {vs:.1f} s", flush=True)
    return ok


if __name__ == "__main__":
    task, out, n = sys.argv[1], sys.argv[2], int(sys.argv[3])
    if task == "pre":
        pre(out, n)
    elif task == "gpu":
        sys.exit(0 if gpu(out, n) else 1)
    else:
        sys.exit(__doc__)

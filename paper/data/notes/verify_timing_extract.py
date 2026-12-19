#!/usr/bin/env python3
"""E0: per-turn cp_verify timing breakdown for the run40 8-turn chain.

Reads only committed files:
  paper/data/raw_logs/h100_run40/run40_results.json
  paper/data/raw_logs/h100_run40/logs/verify_*.log

Prints a Markdown table per phase (B: B=1, C: B=8). Columns:
  wall    harness wall time around the cp_verify subprocess (run40.py `verify_wall_s`)
  key/leaf/request  the three stage timers printed by cp_verify (`---- stage X ---- n thread(s), s`)
  gap     wall - max(key, leaf, request): work outside every in-process timer
          (process start, reading files, KVPRV001 checkpoint load + BLAKE2b re-hash)
  G/A/H   sum of the per-sub-proof "read: sub-proof ..." seconds inside the request stage
          (G = lookup/matrix blocks, A = attention blocks incl. prefix-MLE evaluation, H = head)
  kv_in   size of the -kv-in checkpoint this verify loaded (56 B header + 2*L*P*dkv*2 B)

Usage: python3 paper/data/notes/verify_timing_extract.py
"""
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1] / "raw_logs" / "h100_run40"
L, DKV = 32, 1024  # Llama-8B shape used in run40 (32 layers, 8 KV heads x 128)


def ckpt_bytes(P: int) -> int:
    return 0 if P == 0 else 56 + 2 * L * P * DKV * 2


def parse(path: Path) -> dict:
    t = path.read_text()

    def g(p):
        m = re.search(p, t)
        return float(m.group(1)) if m else float("nan")

    fam = {"G": 0.0, "A": 0.0, "H": 0.0}
    for f, s in re.findall(r"read: sub-proof ([A-Z])_?\d*:.*?([0-9.]+) s\n", t):
        fam[f] = fam.get(f, 0.0) + float(s)
    d = dict(
        wall=g(r"# wall_s=([0-9.]+)"),
        key=g(r"stage key ---- \d+ thread\(s\), ([0-9.]+)"),
        leaf=g(r"stage leaf ---- \d+ thread\(s\), ([0-9.]+)"),
        req=g(r"stage request ---- \d+ thread\(s\), ([0-9.]+)"),
        **fam,
    )
    d["gap"] = d["wall"] - max(d["key"], d["leaf"], d["req"])
    d["kvin"] = "-kv-in" in t.splitlines()[0]
    d["kvout"] = "-kv-out-hash" in t.splitlines()[0]
    return d


def main() -> None:
    res = json.loads((ROOT / "run40_results.json").read_text())
    for phase, title in (("phase_b", "Phase B (B=1)"), ("phase_c", "Phase C (B=8)")):
        print(f"\n### {title}\n")
        print("| turn | P | kv_in MiB | proof MiB | log | wall s | key s | leaf s | request s | gap s | G s | A s | H s | -kv-in | -kv-out-hash |")
        print("|---:|---:|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|:-:|:-:|")
        for label, rec in res[phase].items():
            if "pos_offset" not in rec or "verify" not in rec:
                print(f"| ({label}: no completed verify record; keys {sorted(rec)[:6]}...) |")
                continue
            P = int(rec["pos_offset"])
            for f in sorted((ROOT / "logs").glob(f"verify_{label}*.log")):
                d = parse(f)
                print(
                    f"| {rec['turn']} | {P} | {ckpt_bytes(P) / 2**20:.0f} | {rec['proof_mib']:.2f} | `{f.name}` | "
                    f"{d['wall']:.3f} | {d['key']:.3f} | {d['leaf']:.3f} | {d['req']:.3f} | {d['gap']:.3f} | "
                    f"{d['G']:.3f} | {d['A']:.3f} | {d['H']:.3f} | {'y' if d['kvin'] else 'n'} | {'y' if d['kvout'] else 'n'} |"
                )


if __name__ == "__main__":
    main()

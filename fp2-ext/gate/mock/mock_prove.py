#!/usr/bin/env python3
"""Pod-readiness gate: stands in for the GPU prover (build/prove, build-testing/prove) on a machine without a GPU.

    mock_prove.py REAL_BINARY PROGRAM PROOF [--option [value]]...

sitecustomize.py sends every GPU prover call that the pod session's Python makes here, with the real binary's path first.
For each call it:
  1. checks the words as the real binary's main() parses them (prover/main.cpp): PROGRAM and PROOF, then only options,
     each with one value or none;
  2. checks every option name against THAT binary's own usage text (printed by the real binary itself, run with no
     arguments). This is stricter than the binary on a toy, which skips the check (doorsOpen()), so an option a binary
     lacks, such as --session-keys on a build without RK-11, is caught here instead of being ignored on the pod;
  3. checks the inputs exist (PROGRAM, --weights, --requests, --index's parent, --keep's parent) and that no output file
     is there already (the prover refuses that);
  4. if the call may run here (GATE_EXEC_MAX_T: turn or plain t at most that, and not a kernel-equality call with
     --dump/--trace), runs the SAME argument set on the run's CPU prover (cpu/prove), so the files the session reads next
     exist and the client checks real proofs. Options the CPU prover does not know (GPU-only, e.g. --gpus) are dropped
     and logged.
  Otherwise it exits 97 with "GATE-MOCK: ... not executed", which the drivers see as a failed prover call.
Every call is one JSON line in $GATE_LOG. This never claims a GPU result: kernel-equality calls are never run on the CPU.
"""
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path

SKIPPED = 97
INVALID = 2  # the real binary's WRONG_CALL


def usage_of(real):
    """The real binary's usage text: `prove` with no arguments prints it and exits 2 (argc < 3). Cached per binary."""
    cache = Path(os.environ.get("GATE_DIR", "/tmp")) / f"usage.{Path(real).parent.name}.txt"
    if not cache.exists():
        done = subprocess.run([real], capture_output=True, text=True)
        text = done.stdout + done.stderr
        if "usage: prove" not in text:
            raise SystemExit(f"GATE-MOCK: {real} printed no usage text (exit {done.returncode}): {text[-500:]}")
        cache.write_text(text)
    return cache.read_text()


def known(name, usage):
    """As checkOptions(): --NAME occurs in the usage text, not followed by a letter or '-'."""
    for m in re.finditer(re.escape("--" + name), usage):
        after = usage[m.end(): m.end() + 1]
        if not (after.isalpha() or after == "-"):
            return True
    return False


def parse(words):
    """prover/main.cpp main(): argv[1] PROGRAM, argv[2] PROOF, then options; a value is taken if the next word is no option."""
    if len(words) < 2:
        return None, None, None, "fewer than PROGRAM PROOF"
    program, proof, options, i = words[0], words[1], [], 2
    while i < len(words):
        if not words[i].startswith("--"):
            return None, None, None, f"word {i + 1} ({words[i]!r}) is not an option (the binary prints its usage and exits 2)"
        name = words[i][2:]
        if i + 1 < len(words) and not words[i + 1].startswith("--"):
            options.append((name, words[i + 1]))
            i += 2
        else:
            options.append((name, None))
            i += 1
    return program, proof, options, None


def cpu_options(tree):
    """The options the CPU prover reads, from its source in the tree (fp2-source artifact)."""
    names = set()
    for f in (tree / "cpu").glob("*.cpp"):
        names |= set(re.findall(r'"--([a-z0-9-]+)"', f.read_text(errors="replace")))
    return names


def turn_of(path):
    m = re.search(r"/(?:plain|t)(\d+)/", str(path))
    return int(m.group(1)) if m else None


def main():
    real, words = sys.argv[1], sys.argv[2:]
    cwd = Path.cwd()
    tree = Path(real).resolve().parents[1]
    record = {"at": time.strftime("%FT%TZ", time.gmtime()), "binary": str(Path(real).relative_to(tree)), "cwd": str(cwd),
              "words": words, "problems": [], "executed": False}
    program, proof, options, error = parse(words)
    if error:
        record["problems"].append(error)
    else:
        usage = usage_of(real)
        names = [n for n, _ in options]
        record["options"] = names
        for name in names:
            if not known(name, usage):
                record["problems"].append(f"--{name} is not in {record['binary']}'s usage text (this binary does not have it)")
        if len(set(names)) != len(names):
            record["problems"].append(f"an option is given twice: {names}")
        values = dict(options)
        if "second" in values and "keep" not in values:
            record["problems"].append("--second needs --keep")
        p = lambda x: (cwd / x) if not os.path.isabs(x) else Path(x)
        if not p(program).is_file():
            record["problems"].append(f"PROGRAM {program} is not a file")
        for name, kind in (("weights", "dir"), ("requests", "path"), ("session-keys", "file")):
            if name in values and values[name] is not None and not (p(values[name]).is_dir() if kind == "dir" else p(values[name]).exists()):
                record["problems"].append(f"--{name} {values[name]} does not exist")
        for name in ("keep", "index", "second"):
            if name in values and values[name] is not None and not p(values[name]).parent.is_dir():
                record["problems"].append(f"--{name} {values[name]}: its parent folder does not exist")
        outputs = [proof, *(values[n] for n in ("receipts", "openings", "layout", "trace", "last-sums") if values.get(n))]
        for out in outputs:
            q = p(out)
            if q.is_file() and q.stat().st_size and not os.environ.get("PROVE_REPLACES"):
                record["problems"].append(f"output {out} is there already (the prover refuses it)")
        record["test_keys"] = "test-keys" in values
        record["session_keys"] = values.get("session-keys")
        record["t"] = turn_of(p(program))
        record["kernel_test"] = "dump" in values or "trace" in values
    log = os.environ.get("GATE_LOG")
    if record["problems"]:
        record["result"] = "INVALID"
        print(f"GATE-MOCK: INVALID GPU prover call ({record['binary']}): " + "; ".join(record["problems"]), flush=True)
        if log:
            with open(log, "a") as f:
                f.write(json.dumps(record) + "\n")
        return INVALID

    most = int(os.environ.get("GATE_EXEC_MAX_T", "1"))
    t = record["t"]
    if record["kernel_test"] or t is None or t > most:
        why = "a kernel-equality call (GPU only)" if record["kernel_test"] else f"turn {t} > GATE_EXEC_MAX_T={most}"
        record["result"] = "VALID-NOT-EXECUTED"
        record["why"] = why
        print(f"GATE-MOCK: argument set valid for {record['binary']}; not executed: {why}", flush=True)
        if log:
            with open(log, "a") as f:
                f.write(json.dumps(record) + "\n")
        return SKIPPED

    cpu_known = cpu_options(tree)
    kept, dropped = [], []
    for name, value in options:
        if name in cpu_known:
            kept += [f"--{name}"] + ([] if name in ("test-keys", "check") or value is None else [value])
        else:
            dropped.append(name)
    words_cpu = [str(tree / "cpu/prove"), program, proof, *kept]
    record["cpu_words"] = words_cpu[1:]
    record["dropped_for_cpu"] = dropped
    print(f"GATE-MOCK: argument set valid for {record['binary']}; running it on the CPU prover (dropped GPU-only: {dropped})", flush=True)
    start = time.time()
    stamp = os.environ.get("PROVE_STAMP")
    lock = ["flock", "/tmp/kvprove-prove.lock", "sh", "-c",
            'if [ -n "$PROVE_STAMP" ]; then date +%s.%N > "$PROVE_STAMP"; fi; exec nice -n 10 "$0" "$@"'] if stamp else []
    done = subprocess.run([*lock, *words_cpu])
    record.update(executed=True, cpu_exit=done.returncode, cpu_seconds=round(time.time() - start, 1),
                  result="EXECUTED-OK" if done.returncode == 0 else "EXECUTED-FAILED")
    if log:
        with open(log, "a") as f:
            f.write(json.dumps(record) + "\n")
    return done.returncode


if __name__ == "__main__":
    sys.exit(main())

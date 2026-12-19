#!/usr/bin/env python3
"""Copy the small raw evidence files into ledger/raw/ (stdlib only).

This is the ONLY ledger script that reads outside the repository. It is run by
hand on the lead host, once, when the evidence changes. extract.py never reads
outside ledger/ and docs/project/, so the ledger reproduces from the repo alone.

Rules (from the ledger brief):
  * small files only (times/series jsonl, summary tables, verdict files); the
    total stays under 5 MB;
  * never a key file (refused by name and by content check below);
  * host identifiers are scrubbed (container hostname, home paths), and every
    scrub is recorded in raw/SOURCES.json next to the sha256 of the original.

Usage: python3 ledger/snapshot.py   (from the repo root or anywhere)
"""
import hashlib
import json
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
RAW = os.path.join(HERE, "raw")
ZK = os.path.expanduser("~/zk-inference")

POD = os.path.join(ZK, "pod-pull-2026-12-19")
MIRROR = os.path.join(ZK, "h100_fp2_s1")

# Host identifiers to scrub. The pod's container hostname is found in the pod's
# own provenance file, so it is not typed here.
def pod_hostname():
    with open(os.path.join(POD, "lanes/provenance/host.txt")) as f:
        for line in f:
            if line.startswith("Linux "):
                return line.split()[1]
    raise SystemExit("no pod hostname in host.txt")


SCRUBS = None  # filled in main()


def scrub(data: bytes):
    applied = []
    text = data.decode("utf-8")
    for pat, rep, label in SCRUBS:
        new, n = re.subn(pat, rep, text)
        if n:
            applied.append({"rule": label, "count": n})
        text = new
    return text.encode("utf-8"), applied


KEYLIKE = re.compile(r"(\.key$|keys/|\.map$|secret)", re.I)


def put(dst, data, origin, scrubbed=True):
    if KEYLIKE.search(dst) or KEYLIKE.search(origin.get("path", "")):
        raise SystemExit(f"refusing key-like file {dst}")
    orig_sha = hashlib.sha256(data).hexdigest()
    applied = []
    if scrubbed:
        data, applied = scrub(data)
    path = os.path.join(RAW, dst)
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "wb") as f:
        f.write(data)
    origin = dict(origin)
    origin.update(
        {
            "copy": dst,
            "origin_sha256": orig_sha,
            "copy_sha256": hashlib.sha256(data).hexdigest(),
            "bytes": len(data),
            "scrubs": applied,
        }
    )
    return origin


def read(path):
    with open(path, "rb") as f:
        return f.read()


def git_show(repo, rev, path):
    sha = subprocess.check_output(["git", "-C", repo, "rev-parse", rev], text=True).strip()
    data = subprocess.check_output(["git", "-C", repo, "show", f"{sha}:{path}"])
    return data, sha


def git_ls(repo, rev, prefix):
    out = subprocess.check_output(
        ["git", "-C", repo, "ls-tree", "-r", "--name-only", rev, "--", prefix], text=True
    )
    return [l for l in out.splitlines() if l]


def main():
    global SCRUBS
    host = pod_hostname()
    SCRUBS = [
        (re.escape(host), "<h100-pod>", "pod container hostname -> <h100-pod>"),
        (r"/home/[^/\s]+", "~", "home path -> ~"),
        (r"\b(?:\d{1,3}\.){3}\d{1,3}\b", "<ip>", "IPv4 address -> <ip>"),
        # per-device GPU identifiers (nvidia-smi -q): identify the physical card, not the model
        (r"(?m)^(\s*Serial Number\s*:\s*)(?!N/A)\S+", r"\g<1><scrubbed>", "GPU serial number -> <scrubbed>"),
        (r"GPU-[0-9a-fA-F]{8}-[0-9a-fA-F-]{27}", "GPU-<scrubbed>", "GPU UUID -> GPU-<scrubbed>"),
        (r"(?m)^(\s*GPU PDI\s*:\s*)0x[0-9a-fA-F]+", r"\g<1><scrubbed>", "GPU PDI -> <scrubbed>"),
    ]
    # Host names are not written in the repo: they come from a local file
    # (one "regex<TAB>replacement" per line), kept outside the repository.
    local = os.path.join(ZK, "ledger-scrub.local")
    if os.path.exists(local):
        with open(local) as f:
            for line in f:
                if line.strip() and not line.startswith("#"):
                    pat, rep = line.rstrip("\n").split("\t")
                    SCRUBS.append((pat, rep, "local host-name rule -> " + rep))
    manifest = []
    # Rebuild raw/ from scratch: a file left from an earlier or aborted snapshot must not survive.
    import shutil
    if os.path.isdir(RAW):
        shutil.rmtree(RAW)

    # ---- H100 session 1: the pod pull, cross-checked against Gemini's mirror.
    h100 = [
        "s1/gNa/times.jsonl", "s1/gNa/series.jsonl", "s1/gNa/series.prepatch.jsonl",
        "s1/gN1/times.jsonl", "s1/gN1/series.jsonl",
        "s1/gI1/times.jsonl", "s1/gI1/series.jsonl",
    ]
    lanes = [
        "gpu-busy.jsonl", "steps.jsonl", "verdicts.txt", "s1.log", "eq.log",
        "lane-gNa-clean.log", "lane-gNa-t16.log", "lane-scale.log",
        "lane-incremental-clean.log", "lane-naive-3.log",
        "lane-gNa.log", "lane-gNa-fixed.log", "lane-naive-2.log",
        "provenance/binaries.sha256", "provenance/gpu.csv",
        "provenance/nvidia-smi.txt", "provenance/nvidia-smi-q.txt",
    ]
    mirror_check = []
    for rel in h100 + ["lanes/" + l for l in lanes]:
        src = os.path.join(POD, rel)
        data = read(src)
        source = "pod-pull-2026-12-19"
        mrel = rel.replace("lanes/", "out/") if rel.startswith("lanes/") else rel
        mpath = os.path.join(MIRROR, mrel)
        if os.path.exists(mpath):
            mdata = read(mpath)
            entry = {"file": rel, "mirror": "h100_fp2_s1/" + mrel, "identical": mdata == data}
            if mdata != data:
                # The session was still running when the two copies were taken. The
                # only accepted difference is that one copy is a byte prefix of the
                # other (an append-only log seen later); then the longer one is used.
                if mdata.startswith(data):
                    entry["relation"] = "pod-pull is a byte prefix of the mirror; mirror used"
                    data, source = mdata, "h100_fp2_s1 (Gemini mirror)"
                elif data.startswith(mdata):
                    entry["relation"] = "mirror is a byte prefix of the pod-pull; pod-pull used"
                else:
                    raise SystemExit(f"pod-pull and mirror DISAGREE on {rel}")
            mirror_check.append(entry)
        else:
            mirror_check.append({"file": rel, "mirror": None, "identical": None})
        manifest.append(put("h100-s1/" + rel, data, {"source": source, "path": rel}))

    # ---- per-batch GPU kernel logs: only in Gemini's mirror (no pod-pull copy to cross-check)
    rel = "batch_logs/all_gpu_kernel_logs.txt"
    manifest.append(put("h100-s1/" + rel, read(os.path.join(MIRROR, rel)),
                        {"source": "h100_fp2_s1 (Gemini mirror; no pod-pull copy)", "path": rel}))

    # ---- planner dry-check (planning proxies, not timings)
    for rel in ["table.tsv", "results.jsonl", "PROVENANCE.txt"]:
        manifest.append(put("drycheck/" + rel, read(os.path.join(ZK, "evidence-drycheck", rel)),
                            {"source": "evidence-drycheck", "path": rel}))

    # ---- Lean L4
    for rel in ["git-commit.txt", "exit-codes.txt", "pr43-checks.txt", "diff-vs-pr43.txt", "print-axioms.log",
                "pr43/TurnEquiv.lean", "pr43/TurnRun.lean", "pr43/TurnSpecs.lean"]:
        manifest.append(put("lean-L4/" + rel, read(os.path.join(ZK, "evidence-lean-L4", rel)),
                            {"source": "evidence-lean-L4", "path": rel}))

    # ---- CPU evidence on branches (committed files only)
    branch_files = [
        ("fp2-spike", "2b6d5675", [  # rk/real-keys, pinned
            "docs/spike/evidence/H2-3turn/summary.txt",
            "docs/spike/evidence/H2-3turn/provenance.txt",
            "docs/spike/evidence/H2-3turn/eq/t2/report.json",
            "docs/spike/evidence/H2-3turn/eq/t3/report.json",
            "docs/spike/evidence/RK-1/negative-control.txt",
            "docs/spike/evidence/RK-1/provenance.txt",
        ]),
        ("fp2-batch", "fd5453a5", [  # lane/batch, pinned
            "docs/spike/evidence/EX-1/checked-negatives.txt",
            "docs/spike/evidence/EX-2/verify-cost.txt",
            "docs/spike/evidence/EX-2/link-scan.txt",
            "docs/spike/evidence/EX-2/scans.txt",
            "docs/spike/evidence/EX-2/provenance.txt",
            "docs/spike/evidence/EX-2/linkage-declaration.txt",
            "docs/spike/evidence/EX-fairness/table.txt",
            "docs/spike/evidence/EX-fairness/README.md",
        ]),
        ("fp2-cc", "e84908ce", [  # lane/CC, pinned (CC-1 and requests-format.txt unchanged since 0cca4d84)
            "docs/spike/evidence/CC-1/negative.txt",
            "docs/spike/evidence/CC-4/requests-format.txt",
            "docs/spike/evidence/CC-4/ownseal.txt",
            "docs/spike/evidence/CC-4/no-export.txt",
            "docs/spike/evidence/CC-4/planner-refusals.txt",
            "docs/spike/evidence/CC-4/prompt.txt",
        ]),
        ("fp2-ap", "ed6897cd", [  # lane/AP, pinned (5d501706 exists, not yet taken in)
                               "docs/spike/evidence/AP-4/findings.txt",
                               "docs/spike/evidence/AP-1/provenance.txt",
                               "docs/spike/evidence/AP-5/step0.txt"]
         + [p for p in git_ls(os.path.join(ZK, "fp2-ap"), "ed6897cd", "docs/spike/evidence")
            if "/results/" in p and p.endswith(".json")]),
    ]
    # row-0 fix: equality re-run (CPU, real keys) and its declarations
    ev = "docs/spike/evidence/row0/"
    # fix/row0-rk pinned at 562e492c (the earlier evidence commit e74b2e2d was rewritten to 971d2d6e;
    # 562e492c adds the clean-commit re-comparison under row0/clean/)
    branch_files.append(("fp2-row0-rk", "562e492c", [
        ev + f"{d}/{t}/report.json" for d in ("eq-declared", "neg", "eq-before-declarations") for t in ("t2", "t3")
    ] + [ev + f"clean/{r}-{t}/report.json" for r in ("r0", "h2b") for t in ("t2", "t3")]
      + [ev + f for f in ("summary.txt", "provenance.txt", "declared-rows-check.txt", "clean/README.txt")]))
    branch_files.append(("fp2-row0", "c7e33b86", ["spike/eq-declared.txt"]))
    for repo, branch, paths in branch_files:
        for p in paths:
            data, sha = git_show(os.path.join(ZK, repo), branch, p)
            dst = f"cpu/{repo}/" + p.replace("docs/spike/evidence/", "").replace("spike/", "")
            names = {"fp2-spike": "rk/real-keys", "fp2-batch": "lane/batch", "fp2-cc": "lane/CC", "fp2-ap": "lane/AP",
                     "fp2-row0-rk": "fix/row0-rk", "fp2-row0": "fix/row0"}
            manifest.append(put(dst, data, {"source": f"{repo} {names.get(repo, '')} @ {branch} (pinned)", "commit": sha, "path": p}))

    # ---- diagnoses written after session 1 (lead's request, 2026-12-19 21:10)
    for rel in ["s2.md", "verify-split.md", "key-reuse.md"]:
        manifest.append(put("diag/" + rel, read(os.path.join(ZK, "evidence-diag-2026-12-19", rel)),
                            {"source": "evidence-diag-2026-12-19", "path": rel}))

    # ---- cost model projection (PR #42 head)
    pr42 = "9b9add354c3b6fe80627d08561a1e722f7f9adef"
    data, sha = git_show(os.path.join(ZK, "wt-project"), pr42, "costmodel/out/projection.json")
    manifest.append(put("costmodel/projection.json", data,
                        {"source": "kmrasmussen/kv-prove PR #42 (fix/CM-costmodel)", "commit": sha,
                         "path": "costmodel/out/projection.json"}))

    total = sum(m["bytes"] for m in manifest)
    if total > 5_000_000:
        raise SystemExit(f"raw/ would be {total} bytes, over 5 MB")
    out = {"total_bytes": total, "mirror_check": mirror_check, "files": manifest}
    with open(os.path.join(RAW, "SOURCES.json"), "w") as f:
        json.dump(out, f, indent=1, sort_keys=True)
        f.write("\n")
    print(f"{len(manifest)} files, {total} bytes; mirror identical: "
          f"{sum(1 for m in mirror_check if m['identical'])}/{sum(1 for m in mirror_check if m['mirror'])}")


if __name__ == "__main__":
    sys.exit(main())

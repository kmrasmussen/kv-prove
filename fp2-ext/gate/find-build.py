#!/usr/bin/env python3
"""Pod-readiness gate: the build-fp2-gpu.yml run whose artifacts are this patch series, or none.

    find-build.py SERIES_DIR [RUN_ID]      prints JSON: {"run": ID or null, "tree": ..., "checked": [...], "reason": ...}

A run matches when it succeeded, its artifacts have not expired, it has every artifact the pod needs (fp2-gpu-release,
fp2-gpu-testing, fp2-cpu, fp2-source, fp2-python, manifest), and its MANIFEST.json's series tree is SERIES_DIR/SERIES'
tree= (the patched tree, so a run from any branch with the same series counts). The newest match wins. With RUN_ID, only
that run is checked. Needs GH_TOKEN (actions: read) and curl; repository from GITHUB_REPOSITORY or kmrasmussen/kv-prove.
"""
import io
import json
import os
import subprocess
import sys
import zipfile
from pathlib import Path

REPO = os.environ.get("GITHUB_REPOSITORY", "kmrasmussen/kv-prove")
NEEDED = {"fp2-gpu-release", "fp2-gpu-testing", "fp2-cpu", "fp2-source", "fp2-python", "manifest"}


def api(path, raw=False):
    words = ["curl", "-fsSL", "-H", f"Authorization: Bearer {os.environ['GH_TOKEN']}", "-H", "Accept: application/vnd.github+json"]
    out = subprocess.run([*words, path if path.startswith("https:") else f"https://api.github.com/repos/{REPO}/{path}"],
                         capture_output=True, check=True).stdout
    return out if raw else json.loads(out)


def check(run_id, tree):
    run = api(f"actions/runs/{run_id}")
    row = {"run": run_id, "branch": run["head_branch"], "sha": run["head_sha"][:12], "conclusion": run["conclusion"]}
    if run["conclusion"] != "success":
        return {**row, "match": False, "why": f"conclusion {run['conclusion']}"}
    arts = {a["name"]: a for a in api(f"actions/runs/{run_id}/artifacts?per_page=100")["artifacts"]}
    if missing := NEEDED - set(arts):
        return {**row, "match": False, "why": f"lacks {sorted(missing)}"}
    if expired := [n for n in NEEDED if arts[n]["expired"]]:
        return {**row, "match": False, "why": f"expired {sorted(expired)}"}
    z = zipfile.ZipFile(io.BytesIO(api(arts["manifest"]["archive_download_url"], raw=True)))
    m = json.loads(z.read("MANIFEST.json"))
    got = m["series"]["tree"]
    row["series_dir"], row["tree"] = m.get("series_dir"), got[:12]
    return {**row, "match": got == tree, "why": "" if got == tree else f"tree {got[:12]} is another series"}


def main():
    series = Path(sys.argv[1])
    fields = dict(line.split("=", 1) for line in (series / "SERIES").read_text().split() if "=" in line)
    tree = fields["tree"]
    checked = []
    if len(sys.argv) > 2 and sys.argv[2]:
        ids = [int(sys.argv[2])]
    else:
        runs = api("actions/workflows/build-fp2-gpu.yml/runs?status=success&per_page=30")["workflow_runs"]
        ids = [r["id"] for r in runs]
    for run_id in ids:
        row = check(run_id, tree)
        checked.append(row)
        if row["match"]:
            print(json.dumps({"run": run_id, "tree": tree, "series": str(series), "checked": checked}))
            return
    print(json.dumps({"run": None, "tree": tree, "series": str(series), "checked": checked,
                      "reason": f"no successful build-fp2-gpu.yml run with all pod artifacts for tree {tree[:12]} ({series})"}))


if __name__ == "__main__":
    main()

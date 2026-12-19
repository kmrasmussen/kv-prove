#!/usr/bin/env python3
"""CI: writes the run's MANIFEST.json and ALL-SHA256SUMS from the downloaded build artifacts.

    python3 fp2-ext/ci/manifest.py ARTIFACTS_DIR SERIES_DIR OUT_DIR

ARTIFACTS_DIR holds one folder per artifact (as actions/download-artifact lays them), each with SHA256SUMS,
BUILD-INFO.json, NAME.tar.gz and NAME.files.sha256. Every SHA256SUMS is checked first. The manifest records the
upstream commit, the patch series (its SERIES lines and each patch's sha256), the run, and per artifact its files'
sha256, the sha256 of every file inside its tarball, and its BUILD-INFO (compiler versions and flags).
"""
import hashlib, json, os, sys
from pathlib import Path


def sha256(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def sums(p: Path) -> dict:
    out = {}
    for line in p.read_text().splitlines():
        digest, name = line.split(maxsplit=1)
        out[name.lstrip("*")] = digest
    return out


def main(arts: Path, series: Path, out: Path) -> None:
    out.mkdir(parents=True, exist_ok=True)
    manifest = {
        "schema": "kv-prove/fp2-ext/manifest/1",
        "series_dir": os.environ.get("SERIES_DIR", str(series)),
        "series": dict(l.split("=", 1) for l in (series / "SERIES").read_text().splitlines() if "=" in l),
        "patches": sums(series / "SHA256SUMS"),
        "run": {k: os.environ.get(v) for k, v in {
            "repository": "GITHUB_REPOSITORY", "run_id": "GITHUB_RUN_ID", "run_attempt": "GITHUB_RUN_ATTEMPT",
            "kv_prove_commit": "GITHUB_SHA", "kv_prove_ref": "GITHUB_REF", "workflow": "GITHUB_WORKFLOW"}.items()},
        "artifacts": {},
    }
    all_lines = []
    for d in sorted(p for p in arts.iterdir() if p.is_dir()):
        listed = sums(d / "SHA256SUMS")
        for name, digest in listed.items():
            got = sha256(d / name)
            if got != digest:
                sys.exit(f"{d.name}/{name}: sha256 {got}, SHA256SUMS says {digest}")
            all_lines.append(f"{digest}  {d.name}/{name}")
        all_lines.append(f"{sha256(d / 'SHA256SUMS')}  {d.name}/SHA256SUMS")
        inner = next(d.glob("*.files.sha256"))
        manifest["artifacts"][d.name] = {
            "files": listed,
            # binaries listed one by one; a big tree (the source) by count, its list being in NAME.files.sha256
            **({"tarball_contents": c} if len(c := sums(inner)) <= 500 else {"tarball_file_count": len(c)}),
            "build_info": json.loads((d / "BUILD-INFO.json").read_text()),
        }
    (out / "MANIFEST.json").write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n")
    (out / "ALL-SHA256SUMS").write_text("\n".join(all_lines) + "\n")
    (out / "SHA256SUMS").write_text(f"{sha256(out / 'MANIFEST.json')}  MANIFEST.json\n{sha256(out / 'ALL-SHA256SUMS')}  ALL-SHA256SUMS\n")
    print((out / "MANIFEST.json").read_text())


if __name__ == "__main__":
    if len(sys.argv) != 4:
        sys.exit(__doc__)
    main(Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3]))

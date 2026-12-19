#!/usr/bin/env bash
# Pod side: downloads a build-fp2-gpu.yml run's artifacts, checks every checksum, and lays out a ready tree. No builds.
#   fp2-ext/ci/fetch-artifacts.sh RUN_ID [DEST]          (DEST defaults to ./fp2-run-RUN_ID)
# Needs: curl, python3, sha256sum, tar; and a GitHub token that may read kmrasmussen/kv-prove's Actions artifacts
# (artifact downloads need one even on a public repo): GH_TOKEN or GITHUB_TOKEN, or else an authenticated `gh`.
# Result:
#   DEST/artifacts/NAME/...   the artifacts as downloaded (each NAME.tar.gz, NAME.files.sha256, BUILD-INFO.json, SHA256SUMS)
#   DEST/manifest/            MANIFEST.json, ALL-SHA256SUMS
#   DEST/fp2/                 the patched FlashProve 2 source with all binaries in place:
#                             build/prove (release), build-testing/prove (TESTING=1), cpu/prove,
#                             client/target/release/road, verifier/target/release/verifier, proved/out/fv (+ programs),
#                             pod/requirements-pod.txt: the Python lock, installed and imported in CI from wheels alone:
#                               pip install --require-hashes --only-binary=:all: -r pod/requirements-pod.txt
# Checks: each artifact's SHA256SUMS; the manifest's ALL-SHA256SUMS; every file inside each tarball against
# NAME.files.sha256 after unpacking; that the artifacts are exactly those the manifest lists; and that every
# artifact was built from the same patched tree. Any mismatch ends with exit 1 and "FAILED".
# Do not run `start.py build`, `make` or `build.sh` in DEST/fp2: the C++/CUDA object files are not shipped, so make
# would rebuild. Call the binaries directly. (The Rust programs carry their .from files, so build.sh would not rebuild.)
set -euo pipefail
REPO=kmrasmussen/kv-prove
RUN=${1:?usage: fetch-artifacts.sh RUN_ID [DEST]}
DEST=${2:-fp2-run-$RUN}
TOKEN=${GH_TOKEN:-${GITHUB_TOKEN:-}}
[ -n "$TOKEN" ] || TOKEN=$(gh auth token 2> /dev/null) || { echo "FAILED: set GH_TOKEN (or log in with gh)" >&2; exit 1; }
fail() { echo "FAILED: $*" >&2; exit 1; }
api() { curl -fsSL -H "Authorization: Bearer $TOKEN" -H "Accept: application/vnd.github+json" "$@"; }

mkdir -p "$DEST/artifacts" "$DEST/manifest"
DEST=$(cd "$DEST" && pwd)
api "https://api.github.com/repos/$REPO/actions/runs/$RUN" > "$DEST/run.json"
python3 -c 'import json,sys; r=json.load(open(sys.argv[1])); print("run", r["id"], r["status"], r["conclusion"], r["head_branch"], r["head_sha"]); sys.exit(0 if r["conclusion"]=="success" else 1)' "$DEST/run.json" \
  || fail "run $RUN did not succeed"
api "https://api.github.com/repos/$REPO/actions/runs/$RUN/artifacts?per_page=100" > "$DEST/artifacts.json"
while read -r name url expired; do
  [ "$expired" = False ] || fail "artifact $name has expired"
  echo "download $name"
  api -o "$DEST/$name.zip" "$url"
  if [ "$name" = manifest ]; then to=$DEST/manifest; else to=$DEST/artifacts/$name; fi
  rm -rf "$to"; mkdir -p "$to"; python3 -m zipfile -e "$DEST/$name.zip" "$to"; rm "$DEST/$name.zip"
done < <(python3 -c 'import json,sys; [print(a["name"], a["archive_download_url"], a["expired"]) for a in json.load(open(sys.argv[1]))["artifacts"]]' "$DEST/artifacts.json")

cd "$DEST/manifest" && sha256sum --quiet -c SHA256SUMS || fail "manifest SHA256SUMS"
cd "$DEST/artifacts"
for d in */; do (cd "$d" && sha256sum --quiet -c SHA256SUMS) || fail "${d%/} SHA256SUMS"; done
sha256sum --quiet -c "$DEST/manifest/ALL-SHA256SUMS" || fail "ALL-SHA256SUMS"
python3 - "$DEST" << 'EOF' || fail "manifest does not match the artifacts"
import json, sys, pathlib
d = pathlib.Path(sys.argv[1]); m = json.loads((d / "manifest/MANIFEST.json").read_text())
have = sorted(p.name for p in (d / "artifacts").iterdir() if p.is_dir())
assert have == sorted(m["artifacts"]), (have, sorted(m["artifacts"]))
trees = {a["build_info"].get("fp2_tree") for a in m["artifacts"].values()}
assert trees == {m["series"]["tree"]}, (trees, m["series"]["tree"])
print("manifest: upstream", m["series"]["upstream"], "series", m["series_dir"], "source", m["series"]["source_branch"],
      m["series"]["source_commit"][:12], "tree", m["series"]["tree"][:12], "kv-prove", m["run"]["kv_prove_commit"][:12])
EOF

rm -rf "$DEST/fp2"; mkdir -p "$DEST/fp2"
tar -xzf fp2-source/fp2-source.tar.gz -C "$DEST/fp2"
for d in */; do
  n=${d%/}; [ "$n" = fp2-source ] && continue
  tar -xzf "$n/$n.tar.gz" -C "$DEST/fp2"
done
for d in */; do (cd "$DEST/fp2" && sha256sum --quiet -c "$DEST/artifacts/${d%/}/${d%/}.files.sha256") || fail "unpacked ${d%/}"; done
echo "OK: run $RUN verified; tree at $DEST/fp2"
for f in build/prove build-testing/prove cpu/prove client/target/release/road verifier/target/release/verifier proved/out/fv pod/requirements-pod.txt; do
  [ -e "$DEST/fp2/$f" ] && ls -l "$DEST/fp2/$f" || echo "(not in this run: $f)"
done

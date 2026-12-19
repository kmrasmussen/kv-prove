#!/usr/bin/env bash
# H100 session 1: FlashProve 2 GPU bring-up for KV-Prove (B2b attention over past KV). Runs ON THE POD, as root.
# Builds NOTHING. Every binary comes from one CI run of .github/workflows/build-fp2-gpu.yml (branch ci/fp2-gpu-build),
# pushed here by fp2-ext/pod/push-to-pod.sh from the lead host. No GitHub token is ever on the pod.
#
#   bash /dev/shm/kv/pod-session1.sh RUN_ID            full session (pod)
#   S1_DRYRUN=1 bash pod-session1.sh RUN_ID            x86 host: every step that needs no GPU (no nvidia-smi, no GPU prover)
#
# Expects (put there by push-to-pod.sh):
#   /dev/shm/kv/run.json, artifacts.json      the CI run's API records (run id, head sha, conclusion)
#   /dev/shm/kv/artifacts/NAME/...            each artifact: NAME.tar.gz, NAME.files.sha256, BUILD-INFO.json, SHA256SUMS
#   /dev/shm/kv/manifest/                     MANIFEST.json, ALL-SHA256SUMS, SHA256SUMS
#   /dev/shm/kv/k3.tar, k3.tar.sha256, k3.provenance.json
#                                             test A's CPU half, precomputed on the x86 host (host-precompute.sh): the
#                                             3-turn toy session under test keys (CPU outputs replay/LINE.ROLE, batch.cpu.proof)
# Produces /dev/shm/out-s1.tgz (pull it with fp2-ext/pod/pull-results.sh), and /dev/shm/kv/out/ with:
#   s1.log (everything), steps.jsonl (wall seconds per step), verdicts.txt (one line per test), provenance/
#
# Tests (docs: fp2-ext/pod/RUNBOOK.md section 4 for expected outputs and go/no-go):
#   A  kernel equality vs the CPU, test keys, turns 1..3: spike/b2/gpu_session.py kernel
#   B  2-turn session under REAL keys with GPU session keys (RK-11): runs only if this run's GPU prover has
#      --session-keys and the driver passes it; else SKIPPED with the reason
#   C  plain FlashProve 2 on the GPU: naive re-proving (plain 1, plain 2) = post-hoc single-shot for N = 2 (plain 2)
set -uo pipefail
export LC_ALL=C

RUN=${1:?usage: pod-session1.sh RUN_ID}
KV=${S1_ROOT:-/dev/shm/kv}
DRY=${S1_DRYRUN:-0}
OUT=$KV/out
TREE=$KV/fp2
VENV=${S1_VENV:-$KV/venv}
PY=${S1_PYTHON:-python3.12}
mkdir -p "$OUT/provenance"
exec > >(tee -a "$OUT/s1.log") 2>&1

say() { echo "[$(date -u +%H:%M:%S)] $*"; }
die() { say "FAILED: $*"; echo "STOP: $*" >> "$OUT/verdicts.txt"; finish; exit 1; }
verdict() { say "VERDICT $*"; echo "$*" >> "$OUT/verdicts.txt"; }
step() {  # step NAME CMD...: runs CMD, records wall seconds and exit code in steps.jsonl
  local name=$1; shift; local t0 rc; t0=$(date +%s.%N)
  say "--- $name: $*"
  "$@"; rc=$?
  printf '{"step": "%s", "seconds": %.1f, "exit": %d, "at": "%s"}\n' "$name" "$(awk -v a="$t0" -v b="$(date +%s.%N)" 'BEGIN{print b-a}')" "$rc" "$(date -u +%FT%TZ)" >> "$OUT/steps.jsonl"
  say "--- $name: exit $rc"
  return $rc
}
finish() {
  say "packing /dev/shm/out-s1.tgz"
  ( cd /dev/shm && tar czf out-s1.tgz \
      kv/out kv/run.json kv/manifest kv/k3.provenance.json \
      $(cd /dev/shm && ls kv/artifacts/*/BUILD-INFO.json kv/k3/times.jsonl kv/g2/times.jsonl 2> /dev/null) \
      $(cd /dev/shm && ls -d kv/k3/provider/*/t*/plan/0/dump/log kv/k3/provider/*/t*/plan/0/dump/trace 2> /dev/null) \
      $(cd /dev/shm && ls kv/g2/provider/*/*/plan/0/batch.cards.log 2> /dev/null) ) \
    && ls -l /dev/shm/out-s1.tgz && sha256sum /dev/shm/out-s1.tgz
}

say "H100 session 1, run $RUN, dry run: $DRY, root $KV"
echo "session 1 run $RUN dry=$DRY started $(date -u +%FT%TZ)" > "$OUT/verdicts.txt"

# 0. Provenance and preflight (a no-go here costs minutes, not the hour) -------------------------------------------------
{
  date -u +%FT%TZ; uname -a; cat /etc/os-release 2> /dev/null | grep -E '^(PRETTY_NAME|VERSION_ID)='
  ldd --version | head -1; nproc; free -g; df -h /dev/shm /
  command -v "$PY" && "$PY" --version
} > "$OUT/provenance/host.txt" 2>&1
cat "$OUT/provenance/host.txt"
glibc=$(ldd --version | head -1 | grep -oE '[0-9]+\.[0-9]+$')
[ "$(printf '%s\n2.38\n' "$glibc" | sort -V | head -1)" = 2.38 ] \
  || die "glibc $glibc < 2.38: the CI binaries need GLIBC_2.38 and GLIBCXX_3.4.32 (Ubuntu 24.04 image). Stop the pod and rent with a 24.04 image"
command -v "$PY" > /dev/null || die "$PY not found: the pod's Python lock is for Python 3.12 (Ubuntu 24.04 has it: apt-get install -y python3.12-venv)"
if [ "$DRY" != 1 ]; then
  nvidia-smi > "$OUT/provenance/nvidia-smi.txt" 2>&1 || die "nvidia-smi failed: no GPU visible"
  nvidia-smi -q > "$OUT/provenance/nvidia-smi-q.txt" 2>&1
  nvidia-smi --query-gpu=name,memory.total,driver_version,compute_cap,clocks.max.sm,power.limit --format=csv > "$OUT/provenance/gpu.csv"
  cat "$OUT/provenance/gpu.csv"
  grep -q 'H100' "$OUT/provenance/gpu.csv" || say "WARNING: not an H100; results are not session-1 results"
  drv=$(nvidia-smi --query-gpu=driver_version --format=csv,noheader | head -1)
  [ "$(printf '%s\n580\n' "${drv%%.*}" | sort -n | head -1)" = 580 ] || die "driver $drv < 580: CUDA 13 binaries need driver 580 or newer"
fi

# 1. The CI run's artifacts: checksums, manifest, one patched tree --------------------------------------------------------
verify() {
  set -e
  python3 - "$KV/run.json" "$RUN" << 'EOF'
import json, sys
r = json.load(open(sys.argv[1]))
assert str(r["id"]) == sys.argv[2], f"run.json is run {r['id']}, not {sys.argv[2]}"
assert r["conclusion"] == "success", f"run {r['id']} conclusion {r['conclusion']}"
print("run", r["id"], r["conclusion"], r["head_branch"], r["head_sha"])
EOF
  (cd "$KV/manifest" && sha256sum --quiet -c SHA256SUMS)
  for d in "$KV"/artifacts/*/; do (cd "$d" && sha256sum --quiet -c SHA256SUMS); done
  (cd "$KV/artifacts" && sha256sum --quiet -c "$KV/manifest/ALL-SHA256SUMS")
  python3 - "$KV" "$DRY" << 'EOF'
import json, sys, pathlib
d = pathlib.Path(sys.argv[1]); m = json.loads((d / "manifest/MANIFEST.json").read_text())
have = sorted(p.name for p in (d / "artifacts").iterdir() if p.is_dir())
assert have == sorted(m["artifacts"]), (have, sorted(m["artifacts"]))
trees = {a["build_info"].get("fp2_tree") for a in m["artifacts"].values()}
assert trees == {m["series"]["tree"]}, (trees, m["series"]["tree"])
kp = d / "k3.provenance.json"
k3 = json.loads(kp.read_text()) if kp.exists() or sys.argv[2] != "1" else {"fp2_tree": m["series"]["tree"]}  # dry run before pack
assert k3["fp2_tree"] == m["series"]["tree"], f"k3 was made from tree {k3['fp2_tree']}, this run is {m['series']['tree']}"
print("manifest: series", m["series_dir"], "source", m["series"]["source_branch"], m["series"]["source_commit"][:12],
      "tree", m["series"]["tree"][:12], "kv-prove", m["run"]["kv_prove_commit"][:12], "| k3 from the same tree")
EOF
  if [ ! -d "$TREE" ]; then
    mkdir -p "$TREE"
    tar -xzf "$KV/artifacts/fp2-source/fp2-source.tar.gz" -C "$TREE"
    for d in "$KV"/artifacts/*/; do n=$(basename "$d"); [ "$n" = fp2-source ] || tar -xzf "$d/$n.tar.gz" -C "$TREE"; done
  fi
  for d in "$KV"/artifacts/*/; do n=$(basename "$d"); (cd "$TREE" && sha256sum --quiet -c "$d/$n.files.sha256"); done
  (cd "$TREE" && sha256sum build/prove build-testing/prove cpu/prove client/target/release/road verifier/target/release/verifier proved/out/fv) \
    | tee "$OUT/provenance/binaries.sha256"
  cp "$KV/manifest/MANIFEST.json" "$OUT/provenance/"
  echo "OK: run artifacts verified"
}
step verify-artifacts verify || die "artifact verification"

k3() {
  set -e
  if [ "$DRY" = 1 ] && [ ! -f "$KV/k3.tar" ]; then echo "dry run: k3.tar not packed yet; checking $KV/k3 as it stands"; ls -d "$KV"/k3/provider/*/t*/plan/0 2> /dev/null; return 0; fi
  (cd "$KV" && sha256sum -c k3.tar.sha256)
  [ -d "$KV/k3" ] || tar -xf "$KV/k3.tar" -C "$KV"
  for t in 1 2 3; do
    ls "$KV"/k3/provider/*/t$t/plan/0/batch.cpu.proof > /dev/null
    [ -d "$(ls -d "$KV"/k3/provider/*/t$t/plan/0/replay | head -1)" ]
  done
  echo "OK: k3 (CPU test-key session, turns 1..3) in place"
}
step k3-precomputed k3 || die "precomputed k3 missing or corrupt"

# 2. Python: the CI-checked lock, wheels only -----------------------------------------------------------------------------
python_env() {
  set -e
  local lock=$TREE/pod/requirements-pod.txt
  [ -f "$lock" ] || { echo "no $lock: this CI run has no fp2-python artifact (needs run >= 50507502225)"; return 1; }
  [ -x "$VENV/bin/python" ] || "$PY" -m venv "$VENV"
  "$VENV/bin/pip" install -q --no-cache-dir --require-hashes --only-binary=:all: -r "$lock"
  "$VENV/bin/python" -c "import numpy, torch; print('python ok: numpy', numpy.__version__, 'torch', torch.__version__)"
  "$VENV/bin/pip" freeze > "$OUT/provenance/pip-freeze.txt"
}
step python-env python_env || die "Python environment"
export PATH=$VENV/bin:$PATH

# The GPU prover's CUDA 13 libraries: the image's /usr/local/cuda/lib64 (RUNPATH), else the lock's nvidia wheels.
libs() {
  if ldd "$TREE/build/prove" | grep -E 'libcublasLt|libcupti' | grep -q 'not found'; then
    LD_LIBRARY_PATH=$(find "$VENV" \( -name 'libcublasLt.so.13*' -o -name 'libcupti.so.13*' \) -printf '%h\n' | sort -u | paste -sd:)${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}
    export LD_LIBRARY_PATH; echo "CUDA libraries from the lock's wheels: $LD_LIBRARY_PATH"
  fi
  ldd "$TREE/build/prove" | tee "$OUT/provenance/ldd-build-prove.txt"
  local missing; missing=$(ldd "$TREE/build/prove" | grep 'not found' | awk '{print $1}' | tr '\n' ' ')
  if [ "$DRY" = 1 ]; then missing=${missing//libcuda.so.1/}; fi  # no driver on the x86 host
  [ -z "${missing// /}" ] || { echo "unresolved: $missing"; return 1; }
  "$TREE/build/prove" --help > "$OUT/provenance/prove-help.txt" 2>&1 || [ "$DRY" = 1 ]
}
libs || die "GPU prover's libraries"   # not a step(): it exports LD_LIBRARY_PATH into this shell
cd "$TREE"
export FP2_GPUS=1 FP2_GPU_PROVER=build/prove FP2_GPU_TEST_PROVER=build-testing/prove

if [ "$DRY" = 1 ]; then
  # What the dry run can show without a GPU: the driver loads with this tree and this Python; test A's inputs are complete.
  step dry-driver-import python3 -c "import sys; sys.argv=['x']; sys.path.insert(0,'spike/b2'); import gpu_session; print('driver imports ok:', gpu_session.GPU)"
  verdict "DRY RUN: verify, k3, python, libraries passed; GPU tests A/B/C not run (no GPU)"
  finish; exit 0
fi

# 3. Test A: kernel equality vs the CPU (test keys; a correctness test, its seconds are not results) ----------------------
for t in 1 2 3; do
  step "A-kernel-t$t" python3 spike/b2/gpu_session.py kernel "$KV/k3" "$t" 2>&1 | tee "$OUT/A-t$t.log"
  line=$(grep "gpu kernel test, turn $t: .* attention outputs" "$OUT/A-t$t.log" | tail -1)
  case "$line" in
    *"ALL EQUAL; proof SAME"*) verdict "A t$t: GO (outputs ALL EQUAL, proof SAME) | $line" ;;
    *"ALL EQUAL; proof differs"*) verdict "A t$t: GO-KERNEL (outputs equal; proof differs: expected before RK-11, kv key slot) | $line" ;;
    "") verdict "A t$t: NO-GO (prover did not reach the comparison; see A-t$t.log)" ;;
    *) verdict "A t$t: NO-GO (outputs differ; dumps kept) | $line" ;;
  esac
done

# 4. Test B: 2-turn session under real keys with GPU session keys (RK-11) -------------------------------------------------
if grep -q -- '--session-keys' "$OUT/provenance/prove-help.txt" && grep -q -- '--session-keys' spike/b2/gpu_session.py; then
  for t in 1 2; do
    step "B-turn-t$t" python3 spike/b2/gpu_session.py turn "$KV/g2" "$t" 2>&1 | tee "$OUT/B-t$t.log"
    if grep -q "gpu turn $t: client ACCEPTS" "$OUT/B-t$t.log"; then verdict "B t$t: GO (client ACCEPTS, real keys, no replay)"
    else verdict "B t$t: NO-GO | $(grep "gpu turn $t: client" "$OUT/B-t$t.log" | tail -1)"; break; fi
  done
  grep -c -- --replay "$KV"/g2/provider/*/t2/plan/0/batch.cards.log >> "$OUT/B-replay-count.txt" 2> /dev/null
else
  verdict "B: SKIPPED: this run's GPU prover has no --session-keys (RK-11 not in series $(python3 -c "import json;print(json.load(open('$KV/manifest/MANIFEST.json'))['series_dir'])")); a real-key session would draw kv salts from the weights key slot (R1 not met)"
fi

# 5. Test C: plain FlashProve 2 on the GPU, real model keys: naive re-proving and post-hoc single-shot (N = 2) ------------
for t in 1 2; do
  step "C-plain-t$t" python3 spike/b2/gpu_session.py plain "$KV/g2" "$t" 2>&1 | tee "$OUT/C-plain-t$t.log"
  if grep -q "gpu plain $t: client ACCEPTS" "$OUT/C-plain-t$t.log"; then
    verdict "C plain $t: GO | $(grep "gpu plain $t: proved" "$OUT/C-plain-t$t.log" | tail -1)"
  else verdict "C plain $t: NO-GO | $(grep -E "gpu plain $t: client|exit [0-9]+" "$OUT/C-plain-t$t.log" | tail -1)"; fi
done
step C-table python3 spike/b2/gpu_session.py table "$KV/g2" 2>&1 | tee "$OUT/C-table.md"
grep '"gpu plain"' "$KV/g2/times.jsonl" > "$OUT/C-plain-times.jsonl" 2> /dev/null

nvidia-smi --query-gpu=name,temperature.gpu,power.draw,clocks.sm --format=csv > "$OUT/provenance/gpu-after.csv" 2>&1
say "done; verdicts:"; cat "$OUT/verdicts.txt"
finish

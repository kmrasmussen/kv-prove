#!/usr/bin/env bash
# OFF THE POD (x86 Ubuntu 24.04 with python3.12: a CI runner, or a host): everything CPU-bound that session 1 can prepare
# before the GPU is rented, so the pod's GPU starts within minutes of ssh. Runs as an ordinary user, at the pod's paths.
#
#   S1_ROOT=/home/tester/kv precompute.sh RUN_DIR        RUN_DIR = fetch-artifacts.sh's DEST for the session's CI run
#
# Env: S1_KEYS test|real (default test; real for the int/s1 build), S1_REPS (1|2, default 2), S1_PRE_K3=1 to also prepare test
#      A's CPU half (test keys, B2b tree only; about 30-60 min on 4 cores), S1_PLAN_WORKERS (default nproc).
# Writes into S1_ROOT (push these to the pod's /dev/shm/kv with push-to-pod.sh PRE=S1_ROOT):
#   venv.tar.gz + .sha256   the CI Python lock installed (wheels only) into S1_ROOT/venv; the pod unpacks, no pip
#   pre-s1.tar + .sha256    gN1, gN2: plans of plain 1..8 (naive lane); with S1_KEYS=real gI1, gI2: incremental turns'
#                           CPU halves, CPU roots and client programs (preturns.py); k3 if asked
#   pre-s1.json             tree, run, keys, contents, seconds per part (provenance)
# Incremental turns t >= 2 chain on kv<t-1>'s root: here the CPU's root under the same key bytes stands in for the GPU's;
# the pod checks them equal at each turn (preturns.py gpu) and falls back to planning on the pod if not.
set -euo pipefail
export LC_ALL=C
RUN_DIR=$(cd "${1:?usage: precompute.sh RUN_DIR}" && pwd)
KV=${S1_ROOT:-/home/tester/kv}
KEYS=${S1_KEYS:-test}; REPS=${S1_REPS:-3}; export S1_K=${S1_K:-4}
HERE=$(cd "$(dirname "$0")" && pwd)
[ "$(id -u)" != 0 ] || { echo "run as an ordinary user"; exit 1; }
mkdir -p "$KV"
log() { echo "[$(date -u +%H:%M:%S)] $*"; }
declare -A secs
timed() { local n=$1; shift; local t0; t0=$(date +%s); "$@"; secs[$n]=$(( $(date +%s) - t0 )); log "$n: ${secs[$n]} s"; }

# The run's tree at the pod's path (same bytes as the pod will unpack: fetch-artifacts.sh verified them)
[ -d "$KV/fp2" ] || cp -a "$RUN_DIR/fp2" "$KV/fp2"
cp -a "$RUN_DIR/manifest" "$KV/"
tree=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["series"]["tree"])' "$KV/manifest/MANIFEST.json")
run=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["run"]["run_id"])' "$KV/manifest/MANIFEST.json")
log "run $run tree $tree keys $KEYS reps $REPS root $KV"

venv() {
  rm -rf "$KV/venv"
  python3.12 -m venv "$KV/venv"
  "$KV/venv/bin/pip" install -q --no-cache-dir --require-hashes --only-binary=:all: -r "$KV/fp2/pod/requirements-pod.txt"
  "$KV/venv/bin/python" -c "import numpy, torch; print('venv ok: numpy', numpy.__version__, 'torch', torch.__version__)"
  (cd "$KV" && tar -czf venv.tar.gz venv && sha256sum venv.tar.gz > venv.tar.gz.sha256)
}
timed venv venv
export PATH=$KV/venv/bin:$PATH S1_KEYS=$KEYS S1_PLAN_WORKERS=${S1_PLAN_WORKERS:-$(nproc)} S1_RUN=$run
cd "$KV/fp2"

contents=()
T=${S1_TURNS:-8}
J=${S1_JOBS:-3}; fail=0   # parallel planners (about 2.7 GB each)
bg() { local log=$1; shift; while [ "$(jobs -rp | wc -l)" -ge "$J" ]; do wait -n || fail=1; done; "$@" > "$log" 2>&1 & }
t0=$(date +%s)
# Batched (k >= 2, the measurement): per rep an incremental folder gI<rep> (the batch driver's turn precompute) and a
# naive folder gN<rep> (its k-request plain plans), all in parallel
if [ "$S1_K" -gt 1 ]; then
  for rep in $(seq 1 "$REPS"); do
    bg "$KV/pre-gI$rep.log" env S1_PRE_WHAT=turns python3 "$HERE/series.py" pre "$KV/gI$rep" "$T"
    bg "$KV/pre-gN$rep.log" env S1_PRE_WHAT=plain python3 "$HERE/series.py" pre "$KV/gN$rep" 8
    contents+=("gI$rep" "gN$rep")
  done
fi
# k = 1: the ablation folders gIa, gNa (or, with S1_K=1, the reps themselves)
if [ "$S1_K" -gt 1 ]; then one=(a); else one=($(seq 1 "$REPS")); fi
for r in "${one[@]}"; do
  if [ "$KEYS" = real ]; then bg "$KV/pre-gI$r.log" env S1_K=1 python3 "$HERE/preturns.py" pre "$KV/gI$r" "$T"; contents+=("gI$r"); fi
  bg "$KV/pre-gN$r.log" env S1_K=1 python3 "$HERE/series.py" preplan "$KV/gN$r" $(seq 1 8); contents+=("gN$r")
done
while [ "$(jobs -rp | wc -l)" -gt 0 ]; do wait -n || fail=1; done
[ "$fail" = 0 ] || { tail -30 "$KV"/pre-g*.log; echo "precompute failed (logs above; batch driver interface: series.py header)"; exit 1; }
secs[plans_and_turns]=$(( $(date +%s) - t0 )); log "plans and turns: ${secs[plans_and_turns]} s"
grep -h '^pre turn\|^preplanned' "$KV"/pre-g*.log || true
if [ "${S1_PRE_K3:-0}" = 1 ]; then
  k3() { for t in 1 2 3; do SPIKE_TEST_KEYS=1 python3 spike/session.py turn "$KV/k3" "$t"; done; }
  timed k3 k3
  contents+=(k3)
fi

cd "$KV"
tar -cf pre-s1.tar "${contents[@]}"
sha256sum pre-s1.tar > pre-s1.tar.sha256
python3 - "$KV/pre-s1.json" "$tree" "$run" "$KEYS" "${contents[*]}" "$(for k in "${!secs[@]}"; do printf '%s=%s ' "$k" "${secs[$k]}"; done)" << 'PY'
import json, platform, sys, time
out, tree, run, keys, contents, secs = sys.argv[1:7]
json.dump({"fp2_tree": tree, "run_id": run, "keys": keys, "contents": contents.split(),
           "seconds": dict(x.split("=") for x in secs.split()), "made": time.strftime("%FT%TZ", time.gmtime()),
           "host": platform.node(), "machine": platform.machine(), "nproc": __import__("os").cpu_count()}, open(out, "w"), indent=1)
PY
ls -l venv.tar.gz pre-s1.tar; cat pre-s1.json
log "PRECOMPUTE OK"

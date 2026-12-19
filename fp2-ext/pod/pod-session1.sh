#!/usr/bin/env bash
# H100 session 1, simple form (owner): rsync the CI build and the venv tarball; plan everything on the pod's cores at the
# start, in parallel; the GPU proves everything (k sessions a batch in every regime, n reps, plus the k = 1 ablation); the
# clients check; results tarred every 2 minutes. Runs ON THE POD as user tester (never root: pod-root-setup.sh does the
# root part). Builds NOTHING.
#
#   bash /dev/shm/kv/pod-session1.sh RUN_ID                  the session (S1_K=4 S1_REPS=3 S1_TURNS=8 S1_KEYS=real by default)
#   S1_DRYRUN=1 S1_TURNS=2 S1_REPS=1 bash pod-session1.sh RUN_ID   the gate: every CPU step for real, GPU calls mocked
#
# Expects in /dev/shm/kv (push-to-pod.sh): run.json, artifacts/, manifest/ of one build-fp2-gpu.yml run, venv.tar.gz(.sha256)
# of s1-venv.yml, and these scripts. Out: /dev/shm/kv/out (s1.log, verdicts.txt, steps.jsonl, rows, summary.md, gpu-busy,
# provenance/) and /dev/shm/out-s1.tgz.
set -uo pipefail
export LC_ALL=C

RUN=${1:?usage: pod-session1.sh RUN_ID}
KV=${S1_ROOT:-/dev/shm/kv}
DRY=${S1_DRYRUN:-0}
REPS=${S1_REPS:-3}
export S1_K=${S1_K:-4}   # sessions per batch in every regime (toy: 2 cards x 2 slots, so at most 4); 1 = ablation only
OUT=${S1_OUT:-$KV/out}
GR=${S1_GR:-$KV/fp2/out/s1}   # the sessions' folders (under the tree's out/: own.py)
TREE=$KV/fp2
VENV=${S1_VENV:-$KV/venv}
PY=${S1_PYTHON:-python3.12}
HERE=$(cd "$(dirname "$0")" && pwd)
export S1_RUN=$RUN
mkdir -p "$OUT/provenance"
exec > >(tee -a "$OUT/s1.log") 2>&1

say() { echo "[$(date -u +%H:%M:%S)] $*"; }
verdict() { say "VERDICT $*"; echo "$*" >> "$OUT/verdicts.txt"; }
step() {
  local name=$1; shift; local t0 rc; t0=$(date +%s.%N)
  say "--- $name: $*"
  "$@"; rc=$?
  printf '{"step": "%s", "seconds": %.1f, "exit": %d, "at": "%s"}\n' "$name" "$(awk -v a="$t0" -v b="$(date +%s.%N)" 'BEGIN{print b-a}')" "$rc" "$(date -u +%FT%TZ)" >> "$OUT/steps.jsonl"
  say "--- $name: exit $rc"
  return $rc
}
finish() {  # /dev/shm/out-s1.tgz (data only, so a noexec /dev/shm is fine), paths relative to the root's parent
  local up base; up=$(dirname "$KV"); base=$(basename "$KV")
  say "packing /dev/shm/out-s1.tgz"
  ( cd "$up" && tar czf /dev/shm/out-s1.tgz --ignore-failed-read "${OUT#$up/}" "$base/run.json" "$base/manifest" \
      $(ls "$base"/artifacts/*/BUILD-INFO.json "${GR#$up/}"/g*/times.jsonl "${GR#$up/}"/g*/series.jsonl "${GR#$up/}"/g*/eq.jsonl \
           "${GR#$up/}"/g*/pre-turns.json "${GR#$up/}"/g*/*.log 2> /dev/null) ) \
    && ls -l /dev/shm/out-s1.tgz && sha256sum /dev/shm/out-s1.tgz
}
die() { say "FAILED: $*"; echo "STOP: $*" >> "$OUT/verdicts.txt"; finish; exit 1; }

[ "$(id -u)" != 0 ] || die "run as the ordinary user (pod-root-setup.sh makes 'tester'), never as root"
trap 'rc=$?; echo "[$(date -u +%H:%M:%S)] pod-session1.sh exits $rc (last command: $BASH_COMMAND)"' EXIT
say "H100 session 1, run $RUN, dry run $DRY, reps $REPS, root $KV, user $(id -un)"
echo "session 1 run $RUN dry=$DRY started $(date -u +%FT%TZ)" >> "$OUT/verdicts.txt"

# 0. Preflight and provenance ---------------------------------------------------------------------------------------------
{ date -u +%FT%TZ; uname -a; grep -E '^(PRETTY_NAME|VERSION_ID)=' /etc/os-release; ldd --version | sed -n 1p; nproc; free -g; df -h /dev/shm /
  command -v "$PY" && "$PY" --version; } > "$OUT/provenance/host.txt" 2>&1
cat "$OUT/provenance/host.txt"
glibc=$(ldd --version | sed -n 1p | grep -oE '[0-9]+\.[0-9]+$')
[ "$(printf '%s\n2.38\n' "$glibc" | sort -V | sed -n 1p)" = 2.38 ] || die "glibc $glibc < 2.38 (CI binaries need GLIBC_2.38, GLIBCXX_3.4.32: Ubuntu 24.04)"
command -v "$PY" > /dev/null || die "$PY not found"
if [ "$DRY" != 1 ]; then
  nvidia-smi > "$OUT/provenance/nvidia-smi.txt" 2>&1 || die "nvidia-smi failed: no GPU visible"
  nvidia-smi -q > "$OUT/provenance/nvidia-smi-q.txt" 2>&1
  nvidia-smi --query-gpu=name,memory.total,driver_version,compute_cap,clocks.max.sm,power.limit --format=csv | tee "$OUT/provenance/gpu.csv"
  drv=$(nvidia-smi --query-gpu=driver_version --format=csv,noheader | sed -n 1p)
  [ "${drv%%.*}" -ge 580 ] || die "driver $drv < 580"
fi

# 1. The run's artifacts ----------------------------------------------------------------------------------------------------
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
  python3 - "$KV" << 'EOF'
import json, sys, pathlib
d = pathlib.Path(sys.argv[1]); m = json.loads((d / "manifest/MANIFEST.json").read_text())
have = sorted(p.name for p in (d / "artifacts").iterdir() if p.is_dir())
assert have == sorted(m["artifacts"]), (have, sorted(m["artifacts"]))
trees = {a["build_info"].get("fp2_tree") for a in m["artifacts"].values()}
assert trees == {m["series"]["tree"]}, (trees, m["series"]["tree"])
kp = d / "k3.provenance.json"
if kp.exists():
    assert json.loads(kp.read_text())["fp2_tree"] == m["series"]["tree"], "pushed k3 is from another tree"
print("manifest: series", m["series_dir"], "source", m["series"]["source_branch"], m["series"]["source_commit"][:12],
      "tree", m["series"]["tree"][:12], "kv-prove", m["run"]["kv_prove_commit"][:12])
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

# 2. Python ---------------------------------------------------------------------------------------------------------------
python_env() {
  set -e
  if [ ! -x "$VENV/bin/python" ] && [ -f "$KV/venv.tar.gz" ]; then   # precompute.sh: built on ubuntu-24.04/py3.12 at this path
    (cd "$KV" && sha256sum -c venv.tar.gz.sha256 && tar -xzf venv.tar.gz)
  fi
  if [ -x "$VENV/bin/python" ] && "$VENV/bin/python" -c "import numpy, torch" 2> /dev/null; then
    "$VENV/bin/python" -c "import numpy, torch; print('python ok (venv tarball): numpy', numpy.__version__, 'torch', torch.__version__)"
    "$VENV/bin/pip" freeze > "$OUT/provenance/pip-freeze.txt"; return 0
  fi
  echo "no usable venv tarball: pip install on the pod (measured 1m51s on the H100 pod)"
  local lock=$TREE/pod/requirements-pod.txt
  [ -f "$lock" ] || { echo "no $lock (this run has no fp2-python artifact)"; return 1; }
  [ -x "$VENV/bin/python" ] || "$PY" -m venv "$VENV"
  "$VENV/bin/pip" install -q --no-cache-dir --require-hashes --only-binary=:all: -r "$lock"
  "$VENV/bin/python" -c "import numpy, torch; print('python ok: numpy', numpy.__version__, 'torch', torch.__version__)"
  "$VENV/bin/pip" freeze > "$OUT/provenance/pip-freeze.txt"
}
step python-env python_env || die "Python environment"
export PATH=$VENV/bin:$PATH

# 3. The GPU prover's CUDA 13 libraries: the image's (RUNPATH /usr/local/cuda/lib64, ldconfig), else the hash-pinned CUDA 13
#    wheels of the tree's run/writer.txt (the CI lock's torch wheels carry CUDA 12 libraries, .so.12: no use here)
libs() {
  # the driver's own libcuda before an image's CUDA forward-compat copy (ld.so.conf may list .../compat first)
  if [ "$DRY" != 1 ] && [ -e /usr/lib/x86_64-linux-gnu/libcuda.so.1 ]; then
    export LD_LIBRARY_PATH=/usr/lib/x86_64-linux-gnu${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}
  fi
  if ldd "$TREE/build/prove" | grep -E 'libcublasLt|libcupti' | grep -q 'not found'; then
    grep -E '^nvidia_(cublas|cuda_cupti)==' "$TREE/run/writer.txt" > "$KV/cu13-req.txt"
    pip install -q --no-deps --require-hashes --only-binary=:all: --target "$KV/cu13" -r "$KV/cu13-req.txt"
    LD_LIBRARY_PATH=$(find "$KV/cu13" \( -name 'libcublasLt.so.13*' -o -name 'libcupti.so.13*' \) -printf '%h\n' | sort -u | paste -sd:)${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}
    export LD_LIBRARY_PATH; echo "CUDA 13 libraries from writer.txt's wheels: $LD_LIBRARY_PATH"
  fi
  ldd "$TREE/build/prove" | tee "$OUT/provenance/ldd-build-prove.txt"
  local missing; missing=$(ldd "$TREE/build/prove" | grep 'not found' | awk '{print $1}' | tr '\n' ' ')
  if [ "$DRY" = 1 ] && [[ " $missing " == *" libcuda.so.1 "* ]]; then   # no driver on a CI runner: only libcuda may be missing
    echo "dry run: libcuda.so.1 not found (no NVIDIA driver here); tolerated in a dry run only"; missing=${missing//libcuda.so.1/}
  fi
  [ -z "${missing// /}" ] || { echo "unresolved: $missing"; return 1; }
  "$TREE/build/prove" --help > "$OUT/provenance/prove-help.txt" 2>&1   # exits 2 after printing its usage
  grep -q '^usage: prove' "$OUT/provenance/prove-help.txt" || [ "$DRY" = 1 ]
}
libs || die "GPU prover's libraries"
cd "$TREE"
export FP2_GPUS=1 FP2_GPU_PROVER=build/prove FP2_GPU_TEST_PROVER=build-testing/prove

# 4. Settings -------------------------------------------------------------------------------------------------------------
# The sessions' folders lie under the tree's out/: FlashProve 2's write guard (own.py) lets its programs replace files
# only there (or in a folder they began); a planner's second stage rewrites proof.jsonl, which is refused elsewhere.
mkdir -p "$GR"
KEYS=${S1_KEYS:-real}; TURNS=${S1_TURNS:-8}; K=$S1_K
export S1_PLANNED_AHEAD=1 S1_KEYS=$KEYS S1_GPU_LOCK=$OUT/gpu.lock S1_GPU_BUSY=$OUT/gpu-busy.jsonl S1_PLAN_WORKERS=${S1_PLAN_WORKERS:-16}
[ "$DRY" = 1 ] && export S1_MOCK_GPU=1   # the gate: all CPU work for real, every GPU call mocked
if [ "$KEYS" = real ] && [ -z "${S1_EQ_CMD+x}" ] && [ "$DRY" != 1 ]; then
  # EQ (decision (a)): CPU replay tensors of the k = 1 runs (eq.py compares one session's turn with its plain run)
  if [ "$K" -gt 1 ]; then eqi=$GR/gIa eqn=$GR/gNa; else eqi=$GR/gI1 eqn=$GR/gN1; fi
  S1_EQ_CMD="python3 $HERE/eqhook.py $eqi $eqn $(seq -s' ' 1 $(( TURNS < 8 ? TURNS : 8 )))"
fi
# Folders: batched reps gN<rep>/gI<rep> at k = K; the ablation gNa/gIa at k = 1 (with K = 1 the reps are k = 1 themselves)
if [ "$K" -gt 1 ]; then ones=(a); [ "${S1_ABLATION:-1}" = 1 ] || ones=(); else ones=($(seq 1 "$REPS")); fi

# Results leave continuously: a tarball every 2 minutes
( while sleep 120; do finish > /dev/null 2>&1; done ) & TARLOOP=$!
T0=$(date +%s)

# 5. ALL CPU planning, now, in parallel on the pod's cores; the GPU lanes start at once and wait only for what they need --
plan_all() {  # a failed planner marks its folder (.plan-failed) at once: the lanes stop waiting for its plans
  local pids=()
  for r in "${ones[@]}"; do   # k = 1: plain shapes 1..8; the incremental chain (skeletons, chain, finals)
    { S1_K=1 python3 "$HERE/series.py" preplan "$GR/gN$r" $(seq 1 8) > "$OUT/plan-gN$r.log" 2>&1 || { touch "$GR/gN$r/.plan-failed"; false; }; } & pids+=($!)
    if [ "$KEYS" = real ]; then
      { python3 "$HERE/preturns.py" skel "$GR/gI$r" $(seq 1 "$TURNS") > "$OUT/plan-gI$r-skel.log" 2>&1 || { touch "$GR/gI$r/.plan-failed"; false; }; } & pids+=($!)
      { python3 "$HERE/preturns.py" chain "$GR/gI$r" "$TURNS" > "$OUT/plan-gI$r-chain.log" 2>&1 || { touch "$GR/gI$r/.plan-failed"; false; }; } & pids+=($!)
      for t in $(seq 1 "$TURNS"); do { python3 "$HERE/preturns.py" final "$GR/gI$r" "$t" > "$OUT/plan-gI$r-final$t.log" 2>&1 || { touch "$GR/gI$r/.plan-failed"; false; }; } & pids+=($!); done
    fi
  done
  if [ "$K" -gt 1 ]; then     # k = K: the batch drivers' own planning, if they offer it
    for rep in $(seq 1 "$REPS"); do
      { python3 "$HERE/series.py" prepare "$GR/gN$rep" 8 plain > "$OUT/plan-gN$rep.log" 2>&1 || { touch "$GR/gN$rep/.plan-failed"; false; }; } & pids+=($!)
      { python3 "$HERE/series.py" prepare "$GR/gI$rep" "$TURNS" > "$OUT/plan-gI$rep.log" 2>&1 || { touch "$GR/gI$rep/.plan-failed"; false; }; } & pids+=($!)
    done
  fi
  local fail=0; for p in "${pids[@]}"; do wait "$p" || fail=1; done
  return $fail
}
# Race #2 (dry run and pod): the planners of one folder start together, and each made the folder's provider on its own:
# S.Provider(out) creates keys/model/{weights,master}.key with O_EXCL (FileExistsError for every planner but the first),
# and Provider.weights() wipes and rebuilds base/weights while other planners hard-link from it (own.py: "is a link, has
# a second name ..., so it stays"). So every folder's model keys and base weights are made here, ONCE, in one process,
# before any planner starts; the planners then only find them (series.py preplan already did so for its own folders).
init_once() {
  local dirs=() r
  for r in "${ones[@]}"; do dirs+=("$GR/gN$r" "$GR/gI$r"); done
  if [ "$K" -gt 1 ]; then for r in $(seq 1 "$REPS"); do dirs+=("$GR/gN$r" "$GR/gI$r"); done; fi
  python3 -I - "$TREE" "${dirs[@]}" << 'EOF'
import sys
from pathlib import Path
sys.path[:0] = [str(Path(sys.argv[1]) / "spike")]
import session as S  # noqa: E402
for d in sys.argv[2:]:
    out = Path(d).resolve()
    out.mkdir(parents=True, exist_ok=True)
    S.Client(out)  # the folder's default client and its nonce (eqhook and the planners read it), made once
    provider = S.Provider(out)  # keys/model/weights.key, master.key: made once, never overwritten
    weights = provider.weights()  # base/weights
    print(f"init {out.name}: model keys {sorted(p.name for p in (provider.keys / 'model').iterdir())}, base weights {weights.relative_to(out)}")
EOF
}
step init-once init_once || die "initializing the folders' model keys and base weights before the planners"

plan_all & PLAN=$!
say "planning started on $(nproc) cores (k = $K, reps $REPS, turns $TURNS, keys $KEYS)"

# 6. The GPU lanes: naive and incremental in parallel under one GPU lock; the k = 1 ablation after the batched reps -------
naive_lane() {
  for rep in $(seq 1 "$REPS"); do
    [ "$rep" = 1 ] && order=$(seq -s, -f 'n%g' 1 8) || order=$(seq -s, -f 'n%g' 8 -1 1)
    S1_LANE=naive python3 "$HERE/series.py" run "$GR/gN$rep" "$rep" "$order"
  done
}
incremental_lane() {
  for rep in $(seq 1 "$REPS"); do
    S1_LANE=incremental python3 "$HERE/series.py" run "$GR/gI$rep" "$rep" "$(seq -s, -f 'i%g' 1 "$TURNS")"
  done
}
ablation_lane() {
  [ "$K" -gt 1 ] && [ "${S1_ABLATION:-1}" = 1 ] || return 0
  S1_K=1 S1_LANE=ablation python3 "$HERE/series.py" run "$GR/gNa" 1 "$(seq -s, -f 'n%g' 1 8)"
  S1_K=1 S1_LANE=ablation python3 "$HERE/series.py" run "$GR/gIa" 1 "$(seq -s, -f 'i%g' 1 "$TURNS")"
}
if [ -n "${S1_EQ_CMD:-}" ]; then bash -c "$S1_EQ_CMD" > "$OUT/eq.log" 2>&1 & EQ=$!; say "EQ started: $S1_EQ_CMD"; fi
naive_lane > "$OUT/lane-naive.log" 2>&1 & NL=$!
incremental_lane > "$OUT/lane-incremental.log" 2>&1 & IL=$!
wait $NL; nrc=$?; say "naive lane done (exit $nrc)"
wait $IL; irc=$?; say "incremental lane done (exit $irc)"
ablation_lane > "$OUT/lane-ablation.log" 2>&1; arc=$?; say "ablation lane done (exit $arc)"
wait $PLAN; prc=$?; say "planning done (exit $prc)"; [ $prc = 0 ] || verdict "PLANNING: a planner failed (out/plan-*.log)"
# Reports below never decide the exit (set -o pipefail: a report pipe may end with a non-zero status, e.g. grep finding nothing)
{ grep -h '^ROW' "$OUT"/lane-*.log > "$OUT/rows.txt"; cat "$OUT/rows.txt"; } || true
{ grep -h 'GPU root\|fallback' "$OUT"/lane-*.log | sed -n 1,3p > "$OUT/root-check.txt"; } || true
while read -r l; do verdict "ROOT CHECK: $l"; done < "$OUT/root-check.txt" || true
if [ -n "${EQ:-}" ]; then
  wait "$EQ"; rc=$?
  if [ $rc = 0 ]; then verdict "EQ: ALL BIT-EQUAL (CPU replay tensors; GPU proofs verified)"
  else verdict "EQ: not all equal or incomplete, exit $rc (CPU replay tensors; GPU proofs verified): $( { grep '^EQ t' "$OUT/eq.log" | tr '\n' ';'; } || true)"; fi
fi

# 7. Summary (report only) -----------------------------------------------------------------------------------------------
{ python3 "$HERE/series.py" summary $(ls -d "$GR"/gN* "$GR"/gI* 2> /dev/null) > "$OUT/summary.md" 2>&1; cat "$OUT/summary.md"; } || true
{ python3 - "$OUT/gpu-busy.jsonl" "$T0" >> "$OUT/summary.md" 2>&1 << 'PY'
import json, os, sys, time
rows = [json.loads(x) for x in open(sys.argv[1])] if os.path.exists(sys.argv[1]) else []
busy = sum(r["seconds"] for r in rows); wall = time.time() - float(sys.argv[2])
first = min((r["start"] for r in rows), default=None)
print(f"GPU busy {busy / 60:.1f} min of {wall / 60:.1f} min since planning began ({100 * busy / max(wall, 1):.0f}%); {len(rows)} GPU calls; "
      f"first GPU call {((first - float(sys.argv[2])) / 60 if first else float('nan')):.1f} min after planning began")
PY
} || true
for f in "$GR"/g*/series.jsonl; do [ -f "$f" ] && cp "$f" "$OUT/series-$(basename "$(dirname "$f")").jsonl"; done || true
for f in "$GR"/g*/pre-turns.json; do [ -f "$f" ] && cp "$f" "$OUT/pre-turns-$(basename "$(dirname "$f")").json"; done || true
rows=$(awk 'END{print NR}' "$OUT/rows.txt" 2> /dev/null || echo 0)
good=0; [ $prc = 0 ] && [ $nrc = 0 ] && [ $irc = 0 ] && [ $arc = 0 ] && [ "$rows" -gt 0 ] && good=1
if [ "$DRY" = 1 ]; then
  verdict "DRY RUN (GPU mocked, k = $K): planning $prc, lanes naive $nrc incremental $irc ablation $arc, rows $rows: $([ $good = 1 ] && echo passed || echo FAILED)"
else
  nvidia-smi --query-gpu=name,temperature.gpu,power.draw,clocks.sm --format=csv > "$OUT/provenance/gpu-after.csv" 2>&1 || true
fi
kill "$TARLOOP" 2> /dev/null || true
say "done; verdicts:"; cat "$OUT/verdicts.txt" || true
finish || true
[ $good = 1 ] && exit 0 || exit 1

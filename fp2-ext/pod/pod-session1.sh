#!/usr/bin/env bash
# H100 session 1: FlashProve 2 GPU bring-up for KV-Prove (B2b) and the verdict series. Runs ON THE POD as an ordinary
# user (never root: AGENTS.md); the root part is pod-root-setup.sh. Builds NOTHING: every binary is from one CI run of
# build-fp2-gpu.yml, pushed to /dev/shm/kv by push-to-pod.sh (no GitHub token on the pod).
#
#   bash /dev/shm/kv/pod-session1.sh RUN_ID           (as tester; S1_REPS=2 for a second, reverse-order rep)
#   S1_DRYRUN=1 bash pod-session1.sh RUN_ID           x86 host: the steps that need no GPU
#
# Phases (out/s1.log, out/verdicts.txt, out/steps.jsonl, out/provenance/):
#   0 preflight + provenance   1 verify the run's artifacts   2 Python 3.12 venv from the CI lock (wheels only)
#   3 GPU prover libraries     4 test A's CPU half (k3: 3-turn session, test keys, CI cpu/prove) in the background,
#   unless k3.tar was pushed   5 preplan plain 1..8 (CPU, parallel)   6 the series, interleaved n1,i1,n2,i2,..,n8,i8
#   (n = naive = plain t; i = incremental turn t) on the GPU, test keys; between items, test A's GPU half runs as soon as
#   k3 is ready (so GPU work never overlaps); if A fails, incremental turns stop and naive goes on
#   7 test B: SKIPPED without RK-11   8 summary table   9 /dev/shm/out-s1.tgz
set -uo pipefail
export LC_ALL=C

RUN=${1:?usage: pod-session1.sh RUN_ID}
KV=${S1_ROOT:-/dev/shm/kv}
DRY=${S1_DRYRUN:-0}
REPS=${S1_REPS:-3}
export S1_K=${S1_K:-4}   # sessions per batch in every regime (toy: 2 cards x 2 slots, so at most 4); 1 = ablation only
OUT=$KV/out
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
finish() {
  say "packing /dev/shm/out-s1.tgz"
  ( cd /dev/shm && tar czf out-s1.tgz --ignore-failed-read kv/out kv/run.json kv/manifest \
      $(ls kv/artifacts/*/BUILD-INFO.json kv/k3/times.jsonl kv/g*/times.jsonl kv/g*/series.jsonl kv/g*/eq.jsonl kv/g*/pre-turns.json kv/out/gpu-busy.jsonl 2> /dev/null) \
      $(ls -d kv/k3/provider/*/t*/plan/0/dump/log kv/k3/provider/*/t*/plan/0/dump/trace kv/k3/provider/t*/plan/0/dump/log 2> /dev/null) ) \
    && ls -l /dev/shm/out-s1.tgz && sha256sum /dev/shm/out-s1.tgz
}
die() { say "FAILED: $*"; echo "STOP: $*" >> "$OUT/verdicts.txt"; finish; exit 1; }

[ "$(id -u)" != 0 ] || die "run as the ordinary user (pod-root-setup.sh makes 'tester'), never as root"
say "H100 session 1, run $RUN, dry run $DRY, reps $REPS, root $KV, user $(id -un)"
echo "session 1 run $RUN dry=$DRY started $(date -u +%FT%TZ)" >> "$OUT/verdicts.txt"

# 0. Preflight and provenance ---------------------------------------------------------------------------------------------
{ date -u +%FT%TZ; uname -a; grep -E '^(PRETTY_NAME|VERSION_ID)=' /etc/os-release; ldd --version | head -1; nproc; free -g; df -h /dev/shm /
  command -v "$PY" && "$PY" --version; } > "$OUT/provenance/host.txt" 2>&1
cat "$OUT/provenance/host.txt"
glibc=$(ldd --version | head -1 | grep -oE '[0-9]+\.[0-9]+$')
[ "$(printf '%s\n2.38\n' "$glibc" | sort -V | head -1)" = 2.38 ] || die "glibc $glibc < 2.38 (CI binaries need GLIBC_2.38, GLIBCXX_3.4.32: Ubuntu 24.04)"
command -v "$PY" > /dev/null || die "$PY not found"
if [ "$DRY" != 1 ]; then
  nvidia-smi > "$OUT/provenance/nvidia-smi.txt" 2>&1 || die "nvidia-smi failed: no GPU visible"
  nvidia-smi -q > "$OUT/provenance/nvidia-smi-q.txt" 2>&1
  nvidia-smi --query-gpu=name,memory.total,driver_version,compute_cap,clocks.max.sm,power.limit --format=csv | tee "$OUT/provenance/gpu.csv"
  drv=$(nvidia-smi --query-gpu=driver_version --format=csv,noheader | head -1)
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
  [ "$DRY" = 1 ] && missing=${missing//libcuda.so.1/}
  [ -z "${missing// /}" ] || { echo "unresolved: $missing"; return 1; }
  "$TREE/build/prove" --help > "$OUT/provenance/prove-help.txt" 2>&1   # exits 2 after printing its usage
  grep -q '^usage: prove' "$OUT/provenance/prove-help.txt" || [ "$DRY" = 1 ]
}
libs || die "GPU prover's libraries"
cd "$TREE"
export FP2_GPUS=1 FP2_GPU_PROVER=build/prove FP2_GPU_TEST_PROVER=build-testing/prove

# 4. Precomputed inputs (precompute.sh): plain plans of both reps, test A's CPU half; unpacked if pushed --------------------
if [ -f "$KV/pre-s1.tar" ] && [ ! -f "$KV/.pre-unpacked" ]; then
  (cd "$KV" && sha256sum -c pre-s1.tar.sha256 && tar -xf pre-s1.tar && touch .pre-unpacked) || die "pre-s1.tar corrupt"
  python3 - "$KV" << 'PY' || die "pre-s1 is from another tree"
import json, sys, pathlib
d = pathlib.Path(sys.argv[1]); m = json.loads((d / "manifest/MANIFEST.json").read_text()); p = json.loads((d / "pre-s1.json").read_text())
assert p["fp2_tree"] == m["series"]["tree"], (p["fp2_tree"], m["series"]["tree"])
print("pre-s1:", p["made"], "keys", p["keys"], "contents", p["contents"])
PY
fi
KEYS=${S1_KEYS:-test}; TURNS=${S1_TURNS:-8}
# EQ (lead's decision (a)): CPU replay tensors on the pod's spare cores, on the GPU runs' inputs; real-key mode only
if [ "$KEYS" = real ] && [ -z "${S1_EQ_CMD+x}" ]; then
  # eq.py compares one session's turn with its plain run: with k > 1, on the k = 1 ablation folders (batched EQ: EQ lane)
  if [ "$S1_K" -gt 1 ]; then eqi=$KV/gIa eqn=$KV/gNa; else eqi=$KV/gI1 eqn=$KV/gN1; fi
  S1_EQ_CMD="python3 $HERE/eqhook.py $eqi $eqn $(seq -s' ' 1 $(( TURNS < 8 ? TURNS : 8 )))"
fi
export S1_KEYS=$KEYS S1_GPU_LOCK=$OUT/gpu.lock S1_GPU_BUSY=$OUT/gpu-busy.jsonl

if [ "$DRY" = 1 ]; then
  step dry-series-import python3 -c "import runpy; runpy.run_path('$HERE/series.py', run_name='not_main'); print('series.py imports ok, keys $KEYS, k $S1_K (batch driver interface present)' if $S1_K > 1 else 'series.py imports ok, keys $KEYS, k 1')" \
    || die "series.py with k=$S1_K: the batch driver (S1_BATCH_DRIVER) is missing or lacks the interface (series.py header)"
  for d in "$KV"/gN1 "$KV"/gI1 $([ "$S1_K" -gt 1 ] && [ "${S1_ABLATION:-1}" = 1 ] && echo "$KV/gNa"); do
    [ -d "$d" ] || die "dry run: precomputed $d missing (precompute.sh)"; done
  verdict "DRY RUN: preflight, verify, python, libraries, pre-s1 passed; GPU parts not run"
  finish; exit 0
fi

# Results leave continuously: a tarball every 2 minutes, so a stopped pod loses at most 2 minutes of rows
( while sleep 120; do finish > /dev/null 2>&1; done ) & TARLOOP=$!
T0=$(date +%s)

# 5. Test A (test-key mode, B2b driver): kernel equality vs the CPU, before the series, under the GPU lock -----------------
if [ "$KEYS" = test ] && ls "$KV"/k3/provider/*/t3/plan/0/batch.cpu.proof "$KV"/k3/provider/t3/plan/0/batch.cpu.proof > /dev/null 2>&1; then
  good=1
  for t in 1 2 3; do
    step "A-kernel-t$t" flock "$S1_GPU_LOCK" python3 spike/b2/gpu_session.py kernel "$KV/k3" "$t" > "$OUT/A-t$t.log" 2>&1
    line=$(grep "gpu kernel test, turn $t: .* attention outputs" "$OUT/A-t$t.log" | tail -1)
    case "$line" in
      *"ALL EQUAL; proof SAME"*) verdict "A t$t: GO (outputs ALL EQUAL, proof SAME) | $line" ;;
      *"ALL EQUAL; proof differs"*) verdict "A t$t: GO-KERNEL (outputs equal; proof differs: B2b's kv test-key slot) | $line" ;;
      "") verdict "A t$t: NO-GO (no comparison reached; A-t$t.log)"; good=0 ;;
      *) verdict "A t$t: NO-GO (outputs differ) | $line"; good=0 ;;
    esac
  done
  [ $good = 1 ] || echo stop > "$OUT/gate"
else
  verdict "A: NOT RUN (keys $KEYS; needs test-key mode and a precomputed k3)"
fi
export S1_GATE=$OUT/gate

# 6. The pipeline: naive lane and incremental lane in parallel; one GPU lock, so the GPU proves one run at a time while
#    the other lane's CPU plans, witnesses and checks. AP (CPU cores) and EQ are optional commands.
naive_lane() {
  for rep in $(seq 1 "$REPS"); do
    [ "$rep" = 1 ] && order=$(seq -s, -f 'n%g' 1 8) || order=$(seq -s, -f 'n%g' 8 -1 1)
    S1_LANE=naive python3 "$HERE/series.py" preplan "$KV/gN$rep" $(seq 1 8) > "$OUT/preplan-N$rep.log" 2>&1   # no-op if precomputed
    S1_LANE=naive python3 "$HERE/series.py" run "$KV/gN$rep" "$rep" "$order"
  done
}
incremental_lane() {
  for rep in $(seq 1 "$REPS"); do
    S1_LANE=incremental python3 "$HERE/series.py" run "$KV/gI$rep" "$rep" "$(seq -s, -f 'i%g' 1 "$TURNS")"
  done
}
# EQ needs no GPU output (CPU replay of the precomputed plans and witness-key stacks): it starts now, on the spare cores
if [ -n "${S1_EQ_CMD:-}" ]; then bash -c "$S1_EQ_CMD" > "$OUT/eq.log" 2>&1 & EQ=$!; say "EQ started: $S1_EQ_CMD"; fi
# The ablation row (one session per batch), once, after the batched reps, unless S1_ABLATION=0
ablation_lane() {
  [ "${S1_ABLATION:-1}" = 1 ] && [ "$S1_K" -gt 1 ] || return 0
  S1_K=1 S1_LANE=ablation-naive python3 "$HERE/series.py" run "$KV/gNa" 1 "$(seq -s, -f 'n%g' 1 8)"
  S1_K=1 S1_LANE=ablation-incremental python3 "$HERE/series.py" run "$KV/gIa" 1 "$(seq -s, -f 'i%g' 1 "$TURNS")"
}
naive_lane > "$OUT/lane-naive.log" 2>&1 & NL=$!
incremental_lane > "$OUT/lane-incremental.log" 2>&1 & IL=$!
if [ -n "${S1_AP_CMD:-}" ]; then bash -c "$S1_AP_CMD" > "$OUT/ap.log" 2>&1 & AP=$!; say "AP started: $S1_AP_CMD"; fi
wait $NL; say "naive lane done (exit $?)"
wait $IL; say "incremental lane done (exit $?)"
ablation_lane > "$OUT/lane-ablation.log" 2>&1; say "ablation lane done (exit $?)"
grep -h '^ROW' "$OUT"/lane-*.log | tee "$OUT/rows.txt"
if [ -n "${EQ:-}" ]; then
  wait "$EQ"; rc=$?
  [ $rc = 0 ] && verdict "EQ: ALL BIT-EQUAL (CPU replay tensors; GPU proofs verified)" \
    || verdict "EQ: not all equal or incomplete, exit $rc (CPU replay tensors; GPU proofs verified): $(grep '^EQ t' "$OUT/eq.log" | tr '\n' ';')"
  verdict "EQ inputs = the GPU run's for turns without fallback: $(python3 -c "import json;p=json.load(open('$KV/gI1/pre-turns.json'));print('all' if p['fallback_from'] is None else 'turns before %s' % p['fallback_from'])" 2>/dev/null)"
fi
for f in "$KV"/gI*/pre-turns.json; do [ -f "$f" ] && cp "$f" "$OUT/pre-turns-$(basename "$(dirname "$f")").json"; done
grep -h 'GPU root' "$OUT"/lane-incremental.log | head -1 | sed 's/^/ROOT CHECK: /' | while read -r l; do verdict "$l"; done
if [ -n "${AP:-}" ]; then wait "$AP"; say "AP done (exit $?)"; fi

# 7. B ------------------------------------------------------------------------------------------------------------------------
if [ "$KEYS" = real ]; then verdict "B: incremental lane ran under real keys (--evidence): ROW lines, ok = client ACCEPTS"
else verdict "B: SKIPPED in test-key mode (real-key GPU: S1_KEYS=real with the int/s1 build and the int/s1-drv driver)"; fi

# 8. Summary: the table, and GPU-busy minutes against wall minutes ------------------------------------------------------------
python3 "$HERE/series.py" summary $(ls -d "$KV"/gN* "$KV"/gI* 2> /dev/null) | tee "$OUT/summary.md"   # per k
python3 - "$OUT/gpu-busy.jsonl" "$T0" << 'PY' | tee -a "$OUT/summary.md"
import json, os, sys, time
rows = [json.loads(x) for x in open(sys.argv[1])] if os.path.exists(sys.argv[1]) else []
busy = sum(r["seconds"] for r in rows); wall = time.time() - float(sys.argv[2])
print(f"GPU busy {busy / 60:.1f} min of {wall / 60:.1f} min since the series began ({100 * busy / max(wall, 1):.0f}%); {len(rows)} GPU calls")
PY
for f in "$KV"/g*/series.jsonl; do cp "$f" "$OUT/series-$(basename "$(dirname "$f")").jsonl"; done
nvidia-smi --query-gpu=name,temperature.gpu,power.draw,clocks.sm --format=csv > "$OUT/provenance/gpu-after.csv" 2>&1
kill "$TARLOOP" 2> /dev/null
say "done; verdicts:"; cat "$OUT/verdicts.txt"
finish

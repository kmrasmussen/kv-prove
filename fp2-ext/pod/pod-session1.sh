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
REPS=${S1_REPS:-1}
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
      $(ls kv/artifacts/*/BUILD-INFO.json kv/k3/times.jsonl kv/g*/times.jsonl kv/g*/series.jsonl 2> /dev/null) \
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
  "$TREE/build/prove" --help > "$OUT/provenance/prove-help.txt" 2>&1 || [ "$DRY" = 1 ]
}
libs || die "GPU prover's libraries"
cd "$TREE"
export FP2_GPUS=1 FP2_GPU_PROVER=build/prove FP2_GPU_TEST_PROVER=build-testing/prove

# 4. Test A's CPU half: pushed (k3.tar), else made here in the background ---------------------------------------------------
K3=$KV/k3
if [ -f "$KV/k3.tar" ] && [ ! -d "$K3" ]; then
  (cd "$KV" && sha256sum -c k3.tar.sha256 && tar -xf k3.tar) || die "pushed k3.tar corrupt"
fi
if [ -f "$K3/.done" ] || ls "$K3"/provider/*/t3/plan/0/batch.cpu.proof "$K3"/provider/t3/plan/0/batch.cpu.proof > /dev/null 2>&1; then
  touch "$K3/.done"; say "k3 present"
else
  say "test A CPU half: 3-turn session under test keys on this CPU (CI cpu/prove), in the background"
  mkdir -p "$K3"
  ( t0=$(date +%s)
    for t in 1 2 3; do SPIKE_TEST_KEYS=1 python3 spike/session.py turn "$K3" "$t" || { echo "k3 turn $t failed" > "$K3/.failed"; exit 1; }; done
    echo "$(( $(date +%s) - t0 ))" > "$K3/.done" ) > "$OUT/A-cpu.log" 2>&1 &
  echo $! > "$OUT/A-cpu.pid"
fi

# Test A's GPU half, called between series items (idempotent; runs once k3 is done)
cat > "$OUT/a-gpu.sh" << EOF
#!/usr/bin/env bash
cd "$TREE"; OUT="$OUT"; K3="$K3"
[ -f "\$OUT/.a-done" ] && exit 0
if [ -f "\$K3/.failed" ]; then echo "A: NO-GO (CPU half failed: \$(cat \$K3/.failed); see A-cpu.log)" >> "\$OUT/verdicts.txt"; echo stop > "\$OUT/gate"; touch "\$OUT/.a-done"; exit 0; fi
[ -f "\$K3/.done" ] || exit 0
good=1
for t in 1 2 3; do
  python3 spike/b2/gpu_session.py kernel "\$K3" "\$t" > "\$OUT/A-t\$t.log" 2>&1
  line=\$(grep "gpu kernel test, turn \$t: .* attention outputs" "\$OUT/A-t\$t.log" | tail -1)
  case "\$line" in
    *"ALL EQUAL; proof SAME"*) v="GO (outputs ALL EQUAL, proof SAME)";;
    *"ALL EQUAL; proof differs"*) v="GO-KERNEL (outputs equal; proof differs: expected at B2b, kv test-key slot differs CPU vs GPU)";;
    "") v="NO-GO (no comparison reached; A-t\$t.log)"; good=0;;
    *) v="NO-GO (outputs differ; dumps kept)"; good=0;;
  esac
  echo "A t\$t: \$v | \$line" >> "\$OUT/verdicts.txt"; echo "[\$(date -u +%H:%M:%S)] VERDICT A t\$t: \$v"
done
[ \$good = 1 ] || echo stop > "\$OUT/gate"
touch "\$OUT/.a-done"
EOF
chmod +x "$OUT/a-gpu.sh"

if [ "$DRY" = 1 ]; then
  step dry-series-import python3 -c "import sys; sys.argv=['x']; sys.path.insert(0,'$HERE'); import runpy; runpy.run_path('$HERE/series.py', run_name='not_main'); print('series.py imports ok')"
  verdict "DRY RUN: preflight, verify, python, libraries passed; GPU parts not run"
  finish; exit 0
fi

# 5-6. The series ---------------------------------------------------------------------------------------------------------
export S1_GATE=$OUT/gate S1_BETWEEN=$OUT/a-gpu.sh
order1=$(for t in 1 2 3 4 5 6 7 8; do printf 'n%d,i%d,' "$t" "$t"; done); order1=${order1%,}
order2=$(for t in 1 2 3 4 5 6 7 8; do printf 'n%d,i%d,' "$((9 - t))" "$t"; done); order2=${order2%,}   # naive reversed
for rep in $(seq 1 "$REPS"); do
  G=$KV/g$rep
  python3 "$HERE/series.py" preplan "$G" 1 2 3 4 5 6 7 8 > "$OUT/preplan-$rep.log" 2>&1 &
  sleep 5
  [ "$rep" = 1 ] && order=$order1 || order=$order2
  step "series-rep$rep" python3 "$HERE/series.py" run "$G" "$rep" "$order" 2>&1 | tee "$OUT/series-rep$rep.log"
done
"$OUT/a-gpu.sh"   # if A's CPU half finished only after the last item
[ -f "$OUT/.a-done" ] || verdict "A: NOT RUN (CPU half not done by the series' end; see A-cpu.log)"

# 7. Test B ---------------------------------------------------------------------------------------------------------------
grep -q -- '--session-keys' "$OUT/provenance/prove-help.txt" \
  && verdict "B: prover has --session-keys but this script does not drive it yet (run by hand)" \
  || verdict "B: SKIPPED: no --session-keys in this run's GPU prover (RK-11 not in the series); real-key GPU kv would use the weights key slot"

# 8. Summary --------------------------------------------------------------------------------------------------------------
python3 "$HERE/series.py" summary $(seq -f "$KV/g%g" 1 "$REPS") | tee "$OUT/summary.md"
for f in "$KV"/g*/series.jsonl; do cp "$f" "$OUT/series-$(basename "$(dirname "$f")").jsonl"; done
nvidia-smi --query-gpu=name,temperature.gpu,power.draw,clocks.sm --format=csv > "$OUT/provenance/gpu-after.csv" 2>&1
say "done; verdicts:"; cat "$OUT/verdicts.txt"
finish

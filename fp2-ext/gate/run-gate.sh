#!/usr/bin/env bash
# Pod-readiness gate (BI): rehearses one H100 pod session end to end on a CPU-only Ubuntu 24.04 container, and says
# READY or NOT READY. Runs as root in the container (.github/workflows/pod-readiness.yml); see fp2-ext/gate/README.md.
#   run-gate.sh SERIES_DIR POD_DIR POD_SCRIPT [BUILD_RUN]
#     SERIES_DIR  fp2-ext/patches/NAME in this checkout          POD_DIR  the folder holding the pod scripts
#     POD_SCRIPT  the session script's file name in POD_DIR      BUILD_RUN  a build-fp2-gpu.yml run id (default: find it)
# Env: GH_TOKEN (actions: read; write to start a missing build), GATE (work dir, /gate), GATE_DEADLINE_MIN (session
#      time limit, 38), GATE_EXEC_MAX_T (1: GPU calls of turns/plains up to t run on the CPU prover), GATE_REF (ref with
#      the series, for starting a build), GITHUB_REPOSITORY.
# What is real and what is mocked: README.md. The pod scripts are run UNCHANGED, in their GPU (non-dry) mode.
set -uo pipefail
SERIES_DIR=$(cd "$1" && pwd); POD_DIR=$(cd "$2" && pwd); SCRIPT=$3; BUILD_RUN=${4:-}
HERE=$(cd "$(dirname "$0")" && pwd)
GATE=${GATE:-/gate}
DEADLINE=${GATE_DEADLINE_MIN:-30}
MAXT=${GATE_EXEC_MAX_T:-1}
REPS=${GATE_REPS:-2}
GATE_KEYS_INPUT=${GATE_KEYS:-}; KEYS=${GATE_KEYS:-test}
REPO=${GITHUB_REPOSITORY:-kmrasmussen/kv-prove}
mkdir -p "$GATE/report"
H=$GATE/harness.jsonl; : > "$H"
say() { echo "[gate $(date -u +%H:%M:%S)] $*"; }
note() {  # note STEP STATUS DETAIL
  python3 -c 'import json,sys; print(json.dumps({"step": sys.argv[1], "status": sys.argv[2], "detail": sys.argv[3]}))' "$1" "$2" "$3" >> "$H"
  say "$1: $2 $3"
}
report() { export GATE_KEYS=$KEYS GATE_KV=${REALKV:-/dev/shm/kv}; python3 "$HERE/report.py" "$GATE" "$SERIES_DIR" "$POD_DIR/$SCRIPT"; exit $?; }

PINNED=""
if [ -f "$POD_DIR/s1-run.env" ]; then  # the pod lane pins the session's build run and settings here
  PINNED=$(sed -n 's/^S1_RUN_ID=//p' "$POD_DIR/s1-run.env")
  [ -n "${GATE_KEYS_INPUT:-}" ] || KEYS=$(sed -n 's/^S1_KEYS=//p' "$POD_DIR/s1-run.env")
  KEYS=${KEYS:-test}
fi
if [ -n "$PINNED" ] && [ -z "$BUILD_RUN" ]; then BUILD_RUN=$PINNED; fi
note inputs INFO "series=${SERIES_DIR#"$PWD"/} script=$SCRIPT pod_dir=${POD_DIR#"$PWD"/} build_run=${BUILD_RUN:-auto}${PINNED:+ (s1-run.env pins $PINNED)} keys=$KEYS reps=$REPS exec_max_t=$MAXT deadline=${DEADLINE}m"
[ -f "$POD_DIR/$SCRIPT" ] || { note script FAIL "no $SCRIPT in $POD_DIR"; report; }

# 1. The build: reuse the run whose manifest has this series' tree; else start one (no waiting) -------------------------
python3 "$HERE/find-build.py" "$SERIES_DIR" "$BUILD_RUN" > "$GATE/build.json" 2> "$GATE/build.err" || { note build FAIL "find-build.py: $(tail -3 "$GATE/build.err")"; report; }
RUN=$(python3 -c 'import json,sys; r=json.load(open(sys.argv[1]))["run"]; print(r or "")' "$GATE/build.json")
if [ -z "$RUN" ]; then
  why=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["reason"])' "$GATE/build.json")
  busy=$(curl -fsSL -H "Authorization: Bearer $GH_TOKEN" "https://api.github.com/repos/$REPO/actions/workflows/build-fp2-gpu.yml/runs?per_page=20" \
    | python3 -c 'import json,sys; print(" ".join(f"{r[\"id\"]}({r[\"head_branch\"]},{r[\"status\"]})" for r in json.load(sys.stdin)["workflow_runs"] if r["status"] in ("queued","in_progress","waiting","pending")))')
  if [ -n "$BUILD_RUN" ]; then
    note build FAIL "$why. The run named (${PINNED:+pinned by s1-run.env: }$BUILD_RUN) is not a build of this series, so the session would push other binaries."
  elif [ -n "$busy" ]; then
    note build FAIL "$why. Build runs still going: $busy. Re-run the gate when one has finished (it is reused if it is this series)."
  elif [ -n "${GATE_REF:-}" ] && curl -fsS -X POST -H "Authorization: Bearer $GH_TOKEN" -H "Accept: application/vnd.github+json" \
      "https://api.github.com/repos/$REPO/actions/workflows/build-fp2-gpu.yml/dispatches" \
      -d "{\"ref\": \"$GATE_REF\", \"inputs\": {\"series\": \"${SERIES_DIR#"$GITHUB_WORKSPACE"/kv/}\"}}" > /dev/null; then
    note build FAIL "$why. Started build-fp2-gpu.yml on $GATE_REF for this series; re-run the gate after it succeeds."
  else
    note build FAIL "$why. Start: gh workflow run build-fp2-gpu.yml --repo $REPO --ref <branch with the series> -f series=<series dir>"
  fi
  report
fi
note build PASS "run $RUN has every pod artifact and the series' tree $(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["tree"][:12])' "$GATE/build.json")"

# 2. Lead-host side: fetch and verify (fetch-artifacts.sh, as push-to-pod.sh calls it) ------------------------------------
FETCH=$GATE/fetch
if bash "$HERE/../ci/fetch-artifacts.sh" "$RUN" "$FETCH" > "$GATE/fetch.log" 2>&1; then
  note fetch PASS "fetch-artifacts.sh $RUN: $(grep -E '^OK:' "$GATE/fetch.log")"
else
  note fetch FAIL "fetch-artifacts.sh $RUN: $(grep -E 'FAILED' "$GATE/fetch.log" | tail -1)"; report
fi

# 3. Pod side, as root: pod-root-setup.sh (user tester; /dev/shm/kv -> ~tester/kv when /dev/shm is noexec, as on the pod)
PODS=$GATE/pod; rm -rf "$PODS"; mkdir -p "$PODS"
find "$POD_DIR" -maxdepth 1 -type f \( -name '*.sh' -o -name '*.py' -o -name '*.env' \) -exec cp {} "$PODS/" \;
chmod -R a+rX "$PODS" "$FETCH"; chmod a+x "$GATE"
if [ -f "$PODS/pod-root-setup.sh" ]; then
  if bash "$PODS/pod-root-setup.sh" > "$GATE/root-setup.log" 2>&1; then note root-setup PASS "$(tail -1 "$GATE/root-setup.log"); /dev/shm/kv -> $(realpath /dev/shm/kv)"
  else note root-setup FAIL "pod-root-setup.sh: $(tail -2 "$GATE/root-setup.log" | tr '\n' ' ')"; report; fi
else
  note root-setup INFO "no pod-root-setup.sh beside $SCRIPT"; id tester > /dev/null 2>&1 || useradd -m -s /bin/bash tester; mkdir -p /dev/shm/kv; chown tester: /dev/shm/kv; echo "S1_ROOT=/dev/shm/kv" > "$GATE/root-setup.log"
fi
KV=$(sed -n 's/^S1_ROOT=//p' "$GATE/root-setup.log" 2> /dev/null | tail -1); KV=${KV:-/dev/shm/kv}   # newer root setups print the session's root
REALKV=$(realpath "$KV")
as_tester() { su - tester -c "$1"; }

# 4. Lead side, off the pod: precompute.sh (venv tarball, plans of plain 1..8 per rep) at the pod's path, as tester ------
PRE=$GATE/pre; mkdir -p "$PRE"
if [ -f "$PODS/precompute.sh" ]; then
  t0=$(date +%s)
  if timeout -k 30 "${GATE_PRE_MIN:-25}m" su - tester -c "env S1_ROOT=$REALKV S1_REPS=$REPS S1_KEYS=$KEYS bash $PODS/precompute.sh $FETCH" > "$GATE/precompute.log" 2>&1; then
    for f in venv.tar.gz venv.tar.gz.sha256 pre-s1.tar pre-s1.tar.sha256 pre-s1.json; do mv "$REALKV/$f" "$PRE/"; done
    note precompute PASS "precompute.sh (S1_REPS=$REPS S1_KEYS=$KEYS) in $(( $(date +%s) - t0 )) s: venv.tar.gz $(stat -c %s "$PRE/venv.tar.gz") B, pre-s1.tar $(stat -c %s "$PRE/pre-s1.tar") B (uploaded as artifact pod-pre)"
  else
    note precompute FAIL "precompute.sh (exit or ${GATE_PRE_MIN:-25} min deadline): $(tail -3 "$GATE/precompute.log" | tr '\n' ' ')"; report
  fi
  pkill -KILL -u tester 2> /dev/null; find "$REALKV" -mindepth 1 -delete   # the pod starts empty
else
  # s1-venv.yml's recipe: the run's lock (fp2-python), wheels only, at the pod's path /home/tester/kv/venv, tarred
  t0=$(date +%s)
  if su - tester -c "set -e; python3.12 -m venv $REALKV/venv && $REALKV/venv/bin/pip install -q --no-cache-dir --require-hashes --only-binary=:all: -r $FETCH/fp2/pod/requirements-pod.txt \
      && $REALKV/venv/bin/python -c 'import numpy, torch; print(\"venv ok\", numpy.__version__, torch.__version__)' && cd $REALKV && tar -czf venv.tar.gz venv && sha256sum venv.tar.gz > venv.tar.gz.sha256" > "$GATE/precompute.log" 2>&1; then
    mv "$REALKV/venv.tar.gz" "$REALKV/venv.tar.gz.sha256" "$PRE/"
    note venv PASS "venv tarball as s1-venv.yml makes it, in $(( $(date +%s) - t0 )) s: $(tail -1 "$GATE/precompute.log"); $(stat -c %s "$PRE/venv.tar.gz") B (artifact pod-pre)"
  else
    note venv FAIL "venv from the run's lock: $(tail -3 "$GATE/precompute.log" | tr '\n' ' ')"; report
  fi
  find "$REALKV" -mindepth 1 -delete
fi

# 5. Push: what push-to-pod.sh copies (artifacts, manifest, run.json, artifacts.json, PRE's files, the session scripts) -----
# push-to-pod.sh rsyncs as root to /dev/shm/kv/. After pod-root-setup.sh on a noexec /dev/shm that is a symlink owned by
# tester in a sticky folder, which the kernel refuses to root (fs.protected_symlinks). Check that path as root, as the push does.
if [ -L "$KV" ] && ! ls "$KV/" > /dev/null 2> "$GATE/push-root.err"; then
  note push-as-root FAIL "push-to-pod.sh copies as root to $KV/, but root may not follow that symlink here ($(cat "$GATE/push-root.err"); $(sysctl -n fs.protected_symlinks 2> /dev/null | sed 's/^/fs.protected_symlinks=/')). The pod's /dev/shm was noexec too (RUNBOOK). The gate goes on through the real path $REALKV."
  KV=$REALKV
fi
pushed=1
exec 3>&2 2>> "$GATE/push.log"
cp -r "$FETCH/artifacts" "$FETCH/manifest" "$FETCH/run.json" "$FETCH/artifacts.json" "$KV/" || pushed=0
for f in "$PRE"/*; do [ -e "$f" ] || continue; ln -f "$f" "$KV/" 2> /dev/null || cp "$f" "$KV/" || pushed=0; done   # same disk: a hard link, not 5 GB more
cp "$PODS"/* "$KV/" || pushed=0
chown -R tester: "$REALKV" || pushed=0
[ -f "$KV/$SCRIPT" ] || { pushed=0; echo "no $KV/$SCRIPT; $KV: $(ls -la "$KV"/ | head -20 | tr '\n' ' '); PODS: $(ls "$PODS" | tr '\n' ' ')" >&2; }
exec 2>&3 3>&-
[ $pushed = 1 ] || { note push FAIL "copying to $KV failed: $(tail -c 1500 "$GATE/push.log" | tr '\n' ' ') | $(df -h "$REALKV" | tail -1)"; report; }
note disk INFO "$(df -h "$REALKV" | tail -1)"
KV=$(sed -n 's/^S1_ROOT=//p' "$GATE/root-setup.log" 2> /dev/null | tail -1); KV=${KV:-/dev/shm/kv}
note push PASS "copied the run's artifacts, manifest, run.json, artifacts.json, $(ls "$PRE" | wc -l) precompute files and the pod scripts to $KV"

# 6. The session script's dry run (the pod lane's gate contract): exit 0 and "DRY RUN: ... passed" ---------------------------
timeout -k 30 "${GATE_DRY_MIN:-20}m" su - tester -c "cd $KV && env S1_ROOT=$KV S1_DRYRUN=1 S1_KEYS=$KEYS S1_REPS=1 S1_TURNS=${GATE_TURNS:-2} S1_PLAN_WORKERS=4 bash $SCRIPT $RUN" > "$GATE/dry.out" 2>&1; rc=$?
pkill -KILL -u tester 2> /dev/null
[ $rc = 124 ] || [ $rc = 137 ] && { echo "dry run stopped at the ${GATE_DRY_MIN:-20} min limit"; for f in "$REALKV"/out/plan-*.log; do [ -f "$f" ] && { echo "== $f"; tail -8 "$f" | cut -c1-300; }; done; free -g; dmesg 2> /dev/null | grep -iE "killed process|out of memory" | tail -5; } >> "$GATE/dry.out"
if [ $rc = 0 ] && grep -q 'DRY RUN.*passed' "$REALKV/out/verdicts.txt"; then note dry-run PASS "S1_DRYRUN=1 $SCRIPT: $(grep 'DRY RUN' "$REALKV/out/verdicts.txt" | tail -1)"
else note dry-run FAIL "S1_DRYRUN=1 $SCRIPT exit $rc$( [ $rc = 124 ] && echo " (no end within ${GATE_DRY_MIN:-20} min)"): $(grep -E 'STOP|FAILED' "$REALKV/out/verdicts.txt" "$REALKV/out/s1.log" 2> /dev/null | tail -2 | tr '\n' ' ')"; fi
echo "----- dry run, last lines (dry.out) -----"; tail -40 "$GATE/dry.out" | cut -c1-400; echo "-----"
mv "$REALKV/out" "$GATE/out-dry"; rm -f /dev/shm/out-s1.tgz

# 7. The GPU stand-ins (all labelled GATE MOCK) ---------------------------------------------------------------------------
mkdir -p /opt/gate/bin /opt/gate/py /opt/gate/lib
cp "$HERE/mock/nvidia-smi" /opt/gate/bin/ && chmod 755 /opt/gate/bin/nvidia-smi
cp "$HERE/mock/sitecustomize.py" "$HERE/mock/mock_prove.py" /opt/gate/py/; chmod -R a+rX /opt/gate
bash "$HERE/mock/libcuda-stub.sh" /opt/gate/lib "$FETCH/fp2/build/prove" "$FETCH/fp2/build-testing/prove" > "$GATE/libcuda.log" 2>&1 \
  || { note mocks FAIL "libcuda stub: $(tail -2 "$GATE/libcuda.log")"; report; }
cp /opt/gate/lib/libcuda.so.1 /usr/lib/x86_64-linux-gnu/libcuda.so.1 && ldconfig
PROVERS="$REALKV/fp2/build/prove:$REALKV/fp2/build-testing/prove"
touch "$GATE/calls.jsonl"; chmod 666 "$GATE/calls.jsonl"; chmod 777 "$GATE"
note mocks INFO "nvidia-smi (H100, driver ${GATE_MOCK_DRIVER:-580.95.05}), libcuda.so.1 ($(head -1 "$GATE/libcuda.log")), GPU prover calls -> mock_prove.py (run on the CPU prover for t <= $MAXT)"

# 8. The session script in its GPU mode, unchanged, as the pod's user, with the stand-ins ----------------------------------
say "GPU-mode rehearsal: $SCRIPT $RUN as tester (deadline ${DEADLINE} min)"
start=$(date +%s)
timeout -k 60 "${DEADLINE}m" su - tester -c "cd $KV && env S1_ROOT=$KV PATH=/opt/gate/bin:\$PATH PYTHONPATH=/opt/gate/py GATE_MOCK=/opt/gate/py/mock_prove.py \
  GATE_GPU_PROVERS=$PROVERS GATE_LOG=$GATE/calls.jsonl GATE_DIR=$GATE GATE_EXEC_MAX_T=$MAXT S1_KEYS=$KEYS S1_REPS=1 S1_TURNS=${GATE_TURNS:-2} S1_PLAN_WORKERS=4 bash $SCRIPT $RUN > $GATE/session.out 2>&1 < /dev/null"
rc=$?
pkill -KILL -u tester 2> /dev/null
secs=$(( $(date +%s) - start ))
if [ $rc = 124 ] || [ $rc = 137 ]; then note session FAIL "the deadline (${DEADLINE} min) ended the GPU-mode rehearsal; see the steps it reached"
else note session INFO "GPU-mode rehearsal: $SCRIPT exited $rc after ${secs} s"; fi
echo "$rc" > "$GATE/session.rc"
echo "----- GPU-mode rehearsal, last lines (session.out) -----"; tail -60 "$GATE/session.out" | cut -c1-400; echo "-----"
dmesg 2> /dev/null | grep -iE 'killed process|out of memory' | tail -5

# 9. Collect ----------------------------------------------------------------------------------------------------------------
mkdir -p "$GATE/report/pod"
cp -r "$REALKV/out" "$GATE/report/pod/" 2> /dev/null; cp -r "$GATE/out-dry" "$GATE/report/pod/" 2> /dev/null
for f in "$REALKV"/g*/series.jsonl "$KV"/g*/times.jsonl; do [ -f "$f" ] && cp "$f" "$GATE/report/pod/$(basename "$(dirname "$f")")-$(basename "$f")"; done
cp "$GATE/calls.jsonl" "$GATE/session.out" "$GATE/harness.jsonl" "$GATE/build.json" "$GATE/fetch.log" "$GATE/precompute.log" "$GATE/dry.out" "$GATE/pre/pre-s1.json" "$GATE/report/" 2> /dev/null
t=$(ls -t /dev/shm/out-s1.tgz "$REALKV"/../out-s1.tgz "$REALKV"/out-s1.tgz 2> /dev/null | head -1); [ -n "$t" ] && note tarball INFO "the script packed $t ($(stat -c %s "$t") bytes)"
report

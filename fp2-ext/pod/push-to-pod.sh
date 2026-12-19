#!/usr/bin/env bash
# Lead host: fetch a CI run's artifacts by run ID (the token stays here) and verify them, push them and the pod scripts to
# the pod, do the root setup (pod-root-setup.sh), and start the session as user tester.
#   push-to-pod.sh RUN_ID root@IP PORT [--start]
# Env: FETCH (fetch-artifacts.sh from branch ci/fp2-gpu-build), LOCAL (staging, default /dev/shm/s1-push/RUN_ID),
#      KEY (ssh identity, default ~/.ssh/id_ed25519), VENV_DIR (s1-venv artifact folder), S1_KEYS (real|test), S1_K, S1_TURNS,
#      S1_REPS (1 or 2).
set -euo pipefail
RUN=${1:?usage: push-to-pod.sh RUN_ID root@IP PORT [--start]}; POD=${2:?}; PORT=${3:?}; START=${4:-}
HERE=$(cd "$(dirname "$0")" && pwd)
FETCH=${FETCH:-$HOME/zk-inference/wt-bi0/fp2-ext/ci/fetch-artifacts.sh}
LOCAL=${LOCAL:-/dev/shm/s1-push/$RUN}
KEY=${KEY:-$HOME/.ssh/id_ed25519}
SSH=(ssh -p "$PORT" -i "$KEY" -o StrictHostKeyChecking=accept-new "$POD")
[ -f "$LOCAL/fp2/build/prove" ] || bash "$FETCH" "$RUN" "$LOCAL"   # needs GH_TOKEN or gh here, and unzip
KVROOT=$("${SSH[@]}" bash -s < "$HERE/pod-root-setup.sh" | tee /dev/stderr | sed -n 's/^S1_ROOT=//p')
[ -n "$KVROOT" ] || { echo "root setup gave no S1_ROOT"; exit 1; }
# VENV_DIR: the s1-venv artifact of s1-venv.yml (gh run download RUN --repo kmrasmussen/kv-prove -n s1-venv -D DIR)
pre=(); [ -n "${VENV_DIR:-}" ] && pre=("$VENV_DIR/venv.tar.gz" "$VENV_DIR/venv.tar.gz.sha256")
rsync -a -e "ssh -p $PORT -i $KEY" "$LOCAL/artifacts" "$LOCAL/manifest" "$LOCAL/run.json" "$LOCAL/artifacts.json" "${pre[@]}" \
  "$HERE/pod-session1.sh" "$HERE/series.py" "$HERE/preturns.py" "$HERE/eqhook.py" "$HERE/prove-free.sh" "$HERE/s1-run.env" "$POD:$KVROOT/"
"${SSH[@]}" "chown -R tester: $KVROOT"
echo "pushed run $RUN to the pod's $KVROOT"
if [ "$START" = --start ]; then
  "${SSH[@]}" "su - tester -c 'cd $KVROOT && S1_ROOT=$KVROOT S1_REPS=${S1_REPS:-3} S1_K=${S1_K:-4} S1_TURNS=${S1_TURNS:-8} S1_KEYS=${S1_KEYS:-real} setsid nohup bash pod-session1.sh $RUN > $KVROOT/nohup.log 2>&1 < /dev/null & echo started'"
fi

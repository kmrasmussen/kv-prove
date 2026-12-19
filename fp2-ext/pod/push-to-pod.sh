#!/usr/bin/env bash
# Lead host: fetch a CI run's artifacts by run ID (the token stays here) and verify them, push them and the pod scripts to
# the pod, do the root setup (pod-root-setup.sh), and start the session as user tester.
#   push-to-pod.sh RUN_ID root@IP PORT [--start]
# Env: FETCH (fetch-artifacts.sh from branch ci/fp2-gpu-build), LOCAL (staging, default /dev/shm/s1-push/RUN_ID),
#      KEY (ssh identity, default ~/.ssh/id_ed25519), PRE (precompute.sh output folder), S1_KEYS (test|real),
#      S1_REPS (1 or 2).
set -euo pipefail
RUN=${1:?usage: push-to-pod.sh RUN_ID root@IP PORT [--start]}; POD=${2:?}; PORT=${3:?}; START=${4:-}
HERE=$(cd "$(dirname "$0")" && pwd)
FETCH=${FETCH:-$HOME/zk-inference/wt-bi0/fp2-ext/ci/fetch-artifacts.sh}
LOCAL=${LOCAL:-/dev/shm/s1-push/$RUN}
KEY=${KEY:-$HOME/.ssh/id_ed25519}
SSH=(ssh -p "$PORT" -i "$KEY" -o StrictHostKeyChecking=accept-new "$POD")
[ -f "$LOCAL/fp2/build/prove" ] || bash "$FETCH" "$RUN" "$LOCAL"   # needs GH_TOKEN or gh here, and unzip
"${SSH[@]}" bash -s < "$HERE/pod-root-setup.sh"
# PRE: precompute.sh's S1_ROOT (venv.tar.gz, pre-s1.tar and their .sha256, pre-s1.json)
pre=(); [ -n "${PRE:-}" ] && pre=("$PRE/venv.tar.gz" "$PRE/venv.tar.gz.sha256" "$PRE/pre-s1.tar" "$PRE/pre-s1.tar.sha256" "$PRE/pre-s1.json")
rsync -a -e "ssh -p $PORT -i $KEY" "$LOCAL/artifacts" "$LOCAL/manifest" "$LOCAL/run.json" "$LOCAL/artifacts.json" "${pre[@]}" \
  "$HERE/pod-session1.sh" "$HERE/series.py" "$HERE/preturns.py" "$HERE/eqhook.py" "$HERE/prove-free.sh" "$POD:/dev/shm/kv/"
"${SSH[@]}" 'chown -R tester: /dev/shm/kv'
echo "pushed run $RUN to the pod's /dev/shm/kv"
if [ "$START" = --start ]; then
  "${SSH[@]}" "su - tester -c 'cd /dev/shm/kv && S1_REPS=${S1_REPS:-2} S1_KEYS=${S1_KEYS:-test} setsid nohup bash pod-session1.sh $RUN > /dev/shm/kv/nohup.log 2>&1 < /dev/null & echo started'"
fi

#!/usr/bin/env bash
# Lead host: fetch a CI run's artifacts by run ID (the token stays here) and verify them, push them and the pod scripts to
# the pod, do the root setup (pod-root-setup.sh), and start the session as user tester.
#   push-to-pod.sh RUN_ID root@IP PORT [--start]
# Env: FETCH (fetch-artifacts.sh from branch ci/fp2-gpu-build), LOCAL (staging, default /dev/shm/s1-push/RUN_ID),
#      KEY (ssh identity, default ~/.ssh/id_ed25519), K3DIR (optional: a folder with k3.tar, k3.tar.sha256, k3.provenance.json),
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
k3=(); [ -n "${K3DIR:-}" ] && k3=("$K3DIR/k3.tar" "$K3DIR/k3.tar.sha256" "$K3DIR/k3.provenance.json")
rsync -a -e "ssh -p $PORT -i $KEY" "$LOCAL/artifacts" "$LOCAL/manifest" "$LOCAL/run.json" "$LOCAL/artifacts.json" "${k3[@]}" \
  "$HERE/pod-session1.sh" "$HERE/series.py" "$POD:/dev/shm/kv/"
"${SSH[@]}" 'chown -R tester: /dev/shm/kv'
echo "pushed run $RUN to the pod's /dev/shm/kv"
if [ "$START" = --start ]; then
  "${SSH[@]}" "su - tester -c 'cd /dev/shm/kv && S1_REPS=${S1_REPS:-1} setsid nohup bash pod-session1.sh $RUN > /dev/shm/kv/nohup.log 2>&1 < /dev/null & echo started'"
fi

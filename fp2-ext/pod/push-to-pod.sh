#!/usr/bin/env bash
# Lead host: fetch a CI run's artifacts by run ID (token stays here), verify them, and push them, the precomputed k3
# and the pod scripts to the pod. Then start the session on the pod under nohup.
#   push-to-pod.sh RUN_ID POD PORT [--start]          POD = root@IP from the owner's ssh line, PORT its -p
# Env: FETCH (fetch-artifacts.sh of branch ci/fp2-gpu-build), X86 (ssh target of the x86 host holding /dev/shm/kv/k3.tar),
#      LOCAL (staging dir, default /dev/shm/s1-push/RUN_ID).
set -euo pipefail
RUN=${1:?usage: push-to-pod.sh RUN_ID root@IP PORT [--start]}; POD=${2:?}; PORT=${3:?}; START=${4:-}
HERE=$(cd "$(dirname "$0")" && pwd)
FETCH=${FETCH:-$HOME/zk-inference/wt-bi0/fp2-ext/ci/fetch-artifacts.sh}
X86=${X86:?set X86 to the x86 host ssh target (see MACHINES.local.md)}
LOCAL=${LOCAL:-/dev/shm/s1-push/$RUN}
SSH=(ssh -p "$PORT" -o StrictHostKeyChecking=accept-new "$POD")
mkdir -p "$LOCAL"
# 1. Fetch and verify here (unzip from nix if the host has none)
if command -v unzip > /dev/null; then bash "$FETCH" "$RUN" "$LOCAL"; else nix-shell -p unzip --run "bash '$FETCH' '$RUN' '$LOCAL'"; fi
# 2. k3 from the x86 host, checked
scp -q "$X86:/dev/shm/kv/k3.tar" "$X86:/dev/shm/kv/k3.tar.sha256" "$X86:/dev/shm/kv/k3.provenance.json" "$LOCAL/"
(cd "$LOCAL" && sha256sum -c k3.tar.sha256)
# 3. Push: artifacts as downloaded (the pod re-verifies and unpacks), k3, scripts
"${SSH[@]}" 'mkdir -p /dev/shm/kv && df -h /dev/shm | tail -1'
rsync -a --info=stats1 -e "ssh -p $PORT" "$LOCAL/artifacts" "$LOCAL/manifest" "$LOCAL/run.json" "$LOCAL/artifacts.json" \
  "$LOCAL/k3.tar" "$LOCAL/k3.tar.sha256" "$LOCAL/k3.provenance.json" "$HERE/pod-session1.sh" "$POD:/dev/shm/kv/"
echo "pushed run $RUN to $POD:/dev/shm/kv"
if [ "$START" = --start ]; then
  "${SSH[@]}" "cd /dev/shm/kv && nohup bash pod-session1.sh $RUN > /dev/shm/kv/nohup.log 2>&1 < /dev/null & echo started"
  echo "watch: ssh -p $PORT $POD 'tail -f /dev/shm/kv/out/s1.log'   verdicts: cat /dev/shm/kv/out/verdicts.txt"
fi

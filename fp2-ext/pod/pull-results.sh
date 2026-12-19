#!/usr/bin/env bash
# Lead host: copy the session's tarball back from the pod and check it arrived whole.
#   pull-results.sh root@IP PORT [DEST]          DEST defaults to ~/zk-inference/h100-s1-results/<UTC time>
set -euo pipefail
POD=${1:?usage: pull-results.sh root@IP PORT [DEST]}; PORT=${2:?}
DEST=${3:-$HOME/zk-inference/h100-s1-results/$(date -u +%Y%m%dT%H%M%SZ)}
mkdir -p "$DEST"
remote=$(ssh -p "$PORT" "$POD" 'sha256sum /dev/shm/out-s1.tgz' | awk '{print $1}')
scp -P "$PORT" "$POD:/dev/shm/out-s1.tgz" "$DEST/"
echo "$remote  $DEST/out-s1.tgz" | sha256sum -c
tar -xzf "$DEST/out-s1.tgz" -C "$DEST"
cat "$DEST/kv/out/verdicts.txt"
echo "results in $DEST. Only now stop the pod."

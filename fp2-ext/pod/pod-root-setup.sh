#!/usr/bin/env bash
# On the pod, as root: the only root steps. An ordinary user 'tester' (AGENTS.md: never run the programs as root),
# python3.12-venv if missing (a package, not a build), /dev/shm/kv owned by tester.
set -euo pipefail
python3.12 -c 'import ensurepip, venv' 2> /dev/null || { apt-get update -qq && apt-get install -y -qq python3.12-venv; }
id tester > /dev/null 2>&1 || useradd -m -s /bin/bash tester
# /dev/shm is often mounted noexec on pods: the tree, venv and binaries live on disk in ~tester/kv, and /dev/shm/kv
# is a symlink to it so every path in the scripts stays the same.
if mount | grep -E ' /dev/shm .*noexec' > /dev/null; then
  if [ -d /dev/shm/kv ] && [ ! -L /dev/shm/kv ]; then mkdir -p /home/tester/kv && cp -a /dev/shm/kv/. /home/tester/kv/ && rm -rf /dev/shm/kv; fi
  mkdir -p /home/tester/kv && ln -sfn /home/tester/kv /dev/shm/kv
else
  mkdir -p /dev/shm/kv
fi
chown -R tester: /dev/shm/kv/ /dev/shm/kv
echo "root setup ok: $(id tester)"

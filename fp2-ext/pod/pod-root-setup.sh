#!/usr/bin/env bash
# On the pod, as root: the only root steps. An ordinary user 'tester' (AGENTS.md: never run the programs as root),
# python3.12-venv if missing (a package, not a build), /dev/shm/kv owned by tester.
set -euo pipefail
python3.12 -c 'import ensurepip, venv' 2> /dev/null || { apt-get update -qq && apt-get install -y -qq python3.12-venv; }
id tester > /dev/null 2>&1 || useradd -m -s /bin/bash tester
mkdir -p /dev/shm/kv
chown -R tester: /dev/shm/kv
echo "root setup ok: $(id tester)"

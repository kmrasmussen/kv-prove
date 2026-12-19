#!/usr/bin/env bash
# On the pod, as root: the only root steps. An ordinary user 'tester' (AGENTS.md: never run the programs as root),
# python3.12-venv if missing (a package, not a build), /dev/shm/kv owned by tester.
set -euo pipefail
python3.12 -c 'import ensurepip, venv' 2> /dev/null || { apt-get update -qq && apt-get install -y -qq python3.12-venv; }
id tester > /dev/null 2>&1 || useradd -m -s /bin/bash tester
# The session's root: /dev/shm/kv, or ~tester/kv on disk when /dev/shm is noexec (it was on the first pod). No symlink:
# fs.protected_symlinks forbids following one in a sticky shared folder like /dev/shm.
if mount | grep -E ' /dev/shm .*noexec' > /dev/null; then KVROOT=/home/tester/kv; else KVROOT=/dev/shm/kv; fi
[ -L /dev/shm/kv ] && rm -f /dev/shm/kv
mkdir -p "$KVROOT" && chown -R tester: "$KVROOT"
echo "S1_ROOT=$KVROOT"
echo "root setup ok: $(id tester)"

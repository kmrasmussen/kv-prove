#!/usr/bin/env bash
# x86 host (ThinkPad), before the pod: test A's CPU half and its package. Uses the CI run's own binaries, at the pod's paths.
#   host-precompute.sh run       3-turn toy session under test keys in /dev/shm/kv/k3 (needs /dev/shm/kv/fp2 from
#                                fetch-artifacts.sh RUN /dev/shm/kv; Python with numpy: nix-shell ~/spike-env/shell.nix)
#   host-precompute.sh pack      /dev/shm/kv/k3.tar, k3.tar.sha256, k3.provenance.json (tree, run, cpu/prove sha256)
# Every prover call goes through spike/prove.sh = flock /tmp/kvprove-prove.lock nice -n 10 cpu/prove (do not wrap this
# script in the same flock: the prover calls inside it would wait on it forever).
set -euo pipefail
KV=${S1_ROOT:-/dev/shm/kv}
case ${1:?run|pack} in
run)
  cd "$KV/fp2"
  python3 --version
  for t in 1 2 3; do
    echo "=== turn $t $(date +%T)"
    SPIKE_TEST_KEYS=1 python3 spike/session.py turn "$KV/k3" "$t"   # each: "turn T: client ACCEPTS"
  done
  echo "PRECOMPUTE-DONE $(date +%T)" ;;
pack)
  cd "$KV"
  tar -cf k3.tar k3
  sha256sum k3.tar > k3.tar.sha256
  python3 - "$KV" << 'PY'
import json, sys, pathlib, hashlib, platform
d = pathlib.Path(sys.argv[1]); m = json.loads((d / "manifest/MANIFEST.json").read_text())
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
json.dump({"what": "test A CPU half: SPIKE_TEST_KEYS=1 spike/session.py turn k3 1..3", "fp2_tree": m["series"]["tree"],
           "run_id": m["run"]["run_id"], "cpu_prove_sha256": sha(d / "fp2/cpu/prove"), "host": platform.machine(),
           "times": [json.loads(x) for x in open(d / "k3/times.jsonl")]}, open(d / "k3.provenance.json", "w"), indent=1)
PY
  ls -l k3.tar; cat k3.tar.sha256 ;;
esac

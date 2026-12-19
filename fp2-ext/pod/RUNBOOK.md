# H100 session 1: runbook (simple form)

1. rsync the CI build (one `build-fp2-gpu.yml` run) and the venv tarball (`s1-venv.yml`) to the pod.
2. On the pod's cores: all CPU planning, started at once and in parallel.
3. The GPU proves everything: k = 4 sessions a batch in every regime, 3 reps, plus the k = 1 ablation.
4. The clients check every proof.
5. Pull the results. They are repacked every 2 minutes.

No builds on the pod, no GitHub token on the pod, no program as root (AGENTS.md).

## Files (fp2-ext/pod/)

| file | where | does |
|-|-|-|
| `push-to-pod.sh RUN_ID root@IP PORT --start` | lead host | fetches and verifies the run by ID (the token stays local), runs `pod-root-setup.sh` as root, rsyncs the run's artifacts, the venv tarball (`VENV_DIR`) and the scripts, then starts `pod-session1.sh` as `tester` |
| `pod-root-setup.sh` | pod, root | user `tester`; `python3.12-venv` if missing; `/dev/shm/kv` → `~tester/kv` when /dev/shm is `noexec` |
| `pod-session1.sh RUN_ID` | pod, `tester` | preflight, verify, venv, libraries; **all planning in parallel**; GPU lanes under one lock; EQ on spare cores; summary with GPU-busy share; `S1_DRYRUN=1` mocks every GPU call (the gate) |
| `series.py` | pod | the lanes: per item one batch (k sessions) on the GPU and every client's check; JSON rows; summary per k |
| `preturns.py` | pod | k = 1 incremental chain: `skel` (all turns' plans with placeholder roots, in parallel), `chain` (witness, rows and CPU root per turn, serial and short), `final` (real plans per turn, in parallel), `gpu` (record check, GPU root vs CPU root, batch, client check; fallback on a difference) |
| `eqhook.py`, `prove-free.sh` | pod, spare cores | EQ: CPU replay tensors of the k = 1 runs, `spike/eq.py compare` per turn, labelled "CPU replay tensors; GPU proofs verified" |
| `pull-results.sh root@IP PORT` | lead host | the tarball back, sha256 checked |
| `s1-run.env` | – | the build run ID and the defaults |
| `.github/workflows/s1-venv.yml` | CI | the venv tarball (artifact `s1-venv`) and a k = 1 smoke dry run |

Batch drivers (other lanes): `spike/b2/gpu_multi.py` (`init`, `turn`) and `spike/b2/gpu_plain.py` (`plain`) in the build's tree, with an optional `prepare` in each. The interface is in `series.py`'s header. Until they exist, a run with k ≥ 2 stops at once with "the batch driver … is not in this tree", and so does the gate.

## Commands

```sh
cd ~/zk-inference/wt-h100s1/fp2-ext/pod; . ./s1-run.env
gh run download <s1-venv run> --repo kmrasmussen/kv-prove -n s1-venv -D /dev/shm/s1-venv
VENV_DIR=/dev/shm/s1-venv ./push-to-pod.sh $S1_RUN_ID root@IP PORT --start
ssh -p PORT root@IP "su - tester -c 'tail -f /dev/shm/kv/out/s1.log'"
./pull-results.sh root@IP PORT
```

Gate: `S1_DRYRUN=1 S1_TURNS=2 S1_REPS=1 bash pod-session1.sh RUN_ID` in `S1_ROOT` (with `run.json`, `artifacts/`, `manifest/`, the venv and the scripts there). Exit 0 and the verdict "DRY RUN (GPU mocked): … passed" mean the script is ready.

## Facts from the first pod (2026-12-19)

- `/dev/shm` was mounted `noexec`.
- The image put CUDA 13.2's compat `libcuda` ahead of the driver's; the script now prefers the driver's.
- `prove --help` exits 2 after printing its usage.
- pip install of the lock took 1 min 51 s; the venv tarball replaces it.

## Owner: rent

One H100 SXM 80 GB, direct TCP ssh, **Ubuntu 24.04** image (GLIBC 2.38), driver ≥ 580.

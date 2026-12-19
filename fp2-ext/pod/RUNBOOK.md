# H100 session 1: runbook (pipeline design)

The H100 does the proving. The pod's 224 CPU cores plan the next runs while the GPU proves the current one. Everything
CPU-bound that can be made before renting is made off the pod. **No builds on the pod**: every binary comes from one CI
run of `build-fp2-gpu.yml`. No GitHub token goes on the pod. No program runs as root (AGENTS.md).

## Files (fp2-ext/pod/)

| file | where | does |
|-|-|-|
| `precompute.sh RUN_DIR` | off the pod: x86 **Ubuntu 24.04**, python3.12 (CI runner or host), at `S1_ROOT=/home/tester/kv` | builds the venv tarball (CI lock, wheels only), the provider and client plans of plain 1..8 for each rep (`gN1`, `gN2`), and optionally test A's CPU half (`S1_PRE_K3=1`) → `venv.tar.gz`, `pre-s1.tar`, `pre-s1.json` (+ sha256) |
| `push-to-pod.sh RUN_ID root@IP PORT --start` | lead host | fetches and verifies the run by ID (token stays local), runs `pod-root-setup.sh` as root, rsyncs artifacts + `PRE` + scripts, starts `pod-session1.sh` as `tester` |
| `pod-root-setup.sh` | pod, root | user `tester`; `python3.12-venv` if missing; `/dev/shm/kv` → `~tester/kv` symlink when /dev/shm is `noexec` (it was on the first pod) |
| `pod-session1.sh RUN_ID` | pod, `tester` | preflight, verify, venv (tarball, pip as fallback), libraries, unpack pre-s1, test A (test-key mode), then the **pipeline**: naive lane ∥ incremental lane under one GPU lock, optional AP (`S1_AP_CMD`) and EQ (`S1_EQ_CMD`) hooks, continuous tarball (every 2 min), summary with GPU-busy minutes |
| `preturns.py` | off the pod (`pre`) and pod (`gpu`) | real keys: each incremental turn's CPU half off the pod (plan, witness, real key files, the client's programs) and the stack's **CPU root under the same key bytes**; on the pod only the GPU half; checks the kv record before using a precomputed plan and the **GPU root against the CPU root** after the stack's commit; on a difference, the later turns fall back to on-pod planning (flagged in `pre-turns.json` and verdicts) |
| `eqhook.py` + `prove-free.sh` | pod, spare cores | EQ (decision (a)): CPU replay passes of incremental turn t and plain t on the precomputed inputs, `spike/eq.py compare`; starts with the pipeline; labelled "CPU replay tensors; GPU proofs verified"; valid for turns before any fallback |
| `.github/workflows/s1-precompute.yml` | CI, ubuntu-24.04 | on a push to ops/h100-s1: waits for the run in `s1-run.env`, fetches and verifies it, runs `precompute.sh` at /home/tester/kv, then the pod script's dry run; artifact `s1-precompute` (what push-to-pod.sh `PRE=` takes) |
| `series.py` | pod | the lanes' driver: `gpu_session.py` `plain`/`turn` per item, JSON rows with provenance; `S1_KEYS=test` (B2b, TESTING build, `--test-keys`) or `real` (int/s1-drv driver, `--evidence`) |
| `pull-results.sh root@IP PORT` | lead host | copies the tarball back (sha256 checked) |

Pod-readiness gate (ci/pod-gate): run `S1_DRYRUN=1 S1_ROOT=… bash pod-session1.sh RUN_ID` after `precompute.sh` on the same runner, with the run's `artifacts/`, `manifest/` and `run.json` in `S1_ROOT`. Exit 0 and the `verdicts.txt` line `DRY RUN: … passed` mean READY. No GPU is needed.

## The first GPU step is the root check

In real-key mode the incremental lane's first GPU work is turn 1's stack: first table, copy and tie under its real key files. Its root is compared with the root the CPU computed off the pod from the same key bytes and rows (`turn 1: GPU root EQUALS|DIFFERS FROM the CPU's`). If they are equal, every later precomputed plan is the pod's own and the run stays GPU-bound. If not, turns 2.. are planned on the pod (the pipeline fallback, about 3 min of CPU per turn), and the verdicts say so.

## Owner: rent

One H100 SXM 80 GB, direct TCP ssh, **Ubuntu 24.04** image (the binaries need GLIBC 2.38), driver ≥ 580. Give the lead the ssh line only.

## Lead

```sh
cd ~/zk-inference/wt-h100s1/fp2-ext/pod
gh run download <s1-precompute run> --repo kmrasmussen/kv-prove -n s1-precompute -D /dev/shm/s1-pre
PRE=/dev/shm/s1-pre S1_KEYS=real S1_REPS=2 ./push-to-pod.sh RUN_ID root@IP PORT --start
ssh -p PORT root@IP "su - tester -c 'tail -f /dev/shm/kv/out/s1.log'"
./pull-results.sh root@IP PORT        # at any time; the pod repacks /dev/shm/out-s1.tgz every 2 minutes
```

## Facts from the first pod (2026-12-19, about 5 min of setup, no GPU work done)

- `/dev/shm` was mounted `noexec`. Root could not read tester's home through the symlink (user namespace); tester could.
- The image's ld.so.conf put CUDA 13.2's forward-compat `libcuda` ahead of the driver's (595.112.07). The script now prefers the driver's.
- `build/prove --help` exits 2 after printing its usage. The CI lock's torch wheels are cu128 (CUDA 12 libraries), so they do not serve `build/prove`. The image's CUDA 13.2 libraries did (`libcublasLt.so.13` 13.3, `libcupti.so.13`).
- Verifying the artifacts took 3 s. pip install of the full lock on the pod took 1 min 51 s.

## Outcomes

| test | GO | NO-GO |
|-|-|-|
| A (test keys) t1..t3 | `ALL EQUAL` (proof `differs` is expected at B2b: kv test-key slot) | outputs differ: incremental turns stop (gate), naive continues |
| naive / incremental rows | `ok: True` (client ACCEPTS) with prove, kv, witness, verify seconds and bytes | `ok: False` with the error; incremental stops at the first failure |
| summary | per t: naive vs incremental, cumulative, tax vs post-hoc (= plain 8); GPU busy % | – |

Everything is bring-up, n = 1 or 2. Test-key rows are labelled dev/test keys.

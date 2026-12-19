# Pod-readiness gate (Big Iron)

GPU time is precious, and nothing is built or debugged on the pod. `.github/workflows/pod-readiness.yml` rehearses one
H100 session on a CPU-only `ubuntu:24.04` container (glibc 2.39, Python 3.12) and ends **READY** (green run) or
**NOT READY** (red run). A NOT READY run lists the reasons first. Every run uploads `gate-report` (the report, logs and
rows) and `pod-pre` (precompute.sh's `venv.tar.gz` and `pre-s1.tar`, for `push-to-pod.sh PRE=...`).

## Before asking for an H100: the gate run ID must be READY for the exact series and script you will run

- Run the gate for the **same series, pod script (at the same commit), keys and reps** you will push. A READY run for
  `gpu-B2b` says nothing about `int-s1`. A READY run for an older script commit says nothing about a newer one.
- The run must use the **same build run** (`build-fp2-gpu.yml` run ID) that you will push. The report names it.
- Put the gate run's URL in the request to the owner. If the run is red, or no run exists, do not ask for a pod.
- A NOT READY whose reason you think is wrong is a gate bug. Fix the gate, then re-run. Never ask for a pod anyway.

```sh
gh workflow run pod-readiness.yml --repo kmrasmussen/kv-prove --ref ci/pod-gate \
  -f series=fp2-ext/patches/gpu-B2b -f pod_script=fp2-ext/pod/pod-session1.sh -f pod_ref=ops/h100-s1 -f keys=test -f reps=2
gh run list --repo kmrasmussen/kv-prove --workflow pod-readiness.yml      # green = READY; the summary has the checks
```

Pushes to `ci/**` and `int*` branches that touch `fp2-ext/` run it too, with the defaults (gpu-B2b, pod-session1.sh
from `ops/h100-s1`, keys and run from its `s1-run.env`). A series that lives on another branch is named with
`series_ref`, e.g. `-f series=fp2-ext/patches/int-s1-drv -f series_ref=ci/fp2-int-s1-drv`.

## What it does, in order (fp2-ext/gate/run-gate.sh)

| # | step | real or stand-in |
|-|-|-|
| 0 | read `s1-run.env` beside the script (if any): its `S1_RUN_ID` becomes the build run and its `S1_KEYS` the keys, unless the inputs say otherwise | – |
| 1 | find the `build-fp2-gpu.yml` run whose `MANIFEST.json` has this series' tree and every pod artifact (`find-build.py`). If there is none, start a build (or name the one in progress) and stop: NOT READY. A run pinned by `s1-run.env` (or `build_run`) must be a build of the series, or the gate stops: NOT READY | real |
| 2 | `fp2-ext/ci/fetch-artifacts.sh RUN`: download, check every sha256, one patched tree | real (lead-host step) |
| 3 | `pod-root-setup.sh` as root: user `tester`, `python3.12-venv`, `/dev/shm/kv` → `~tester/kv` (Docker's `/dev/shm` is `noexec`, as on the first pod) | real |
| 4 | `precompute.sh` as `tester` at the pod's path if the script folder has one; otherwise the venv tarball exactly as `s1-venv.yml` makes it (the run's lock, wheels only, at `/home/tester/kv/venv`) | real (off-pod step), products uploaded as `pod-pre` |
| 5 | push: the files `push-to-pod.sh` copies (artifacts, manifest, run.json, artifacts.json, PRE's files, scripts) into an empty `/dev/shm/kv` | real copy (no ssh) |
| 6 | `S1_DRYRUN=1 S1_TURNS=2 S1_REPS=1 pod-session1.sh RUN`: the pod lane's own contract (exit 0 and `DRY RUN … passed`). Its `S1_MOCK_GPU` makes no prover call: an item counts if its plans exist | real |
| 7 | **GPU-mode rehearsal**: the same script, unchanged, **without** `S1_DRYRUN` (`S1_TURNS=2 S1_REPS=1`), as `tester`. Preflight, verify, venv from the tarball, libraries, pre-s1 unpack, test A, both lanes, B, summary, tarball | real, except the GPU (below) |
| 8 | `report.py`: READY or NOT READY | – |

The dry run (6) alone is not enough. It stops before any prover call, so a session whose driver cannot drive its build
would pass it. That is what happened before this gate existed. Step 7 makes every prover call.

### The GPU stand-ins (only these are not real; every output says GATE MOCK)

- `mock/nvidia-smi` reports one H100 80 GB with driver 580.95.05 (set `GATE_MOCK_DRIVER` to try another).
- `mock/libcuda-stub.sh` builds a `libcuda.so.1` with every `cu*` symbol the two CI GPU binaries import. Each returns an
  error, so the real binaries load and `ldd` resolves them as on a pod, but they can do no CUDA work.
- `mock/sitecustomize.py` (on `PYTHONPATH` of the session's processes) sends every call of `build/prove` or
  `build-testing/prove` that has PROGRAM and PROOF to `mock/mock_prove.py`. `--version` and the usage text go to the
  real binary. `mock_prove.py`:
  1. parses the words exactly as the GPU prover's `main()` does;
  2. checks each option against **that binary's own usage text** (it runs the real binary for it). This is stricter
     than the binary on a toy, which skips the check, so for example `--session-keys` given to a build without RK-11
     fails here instead of being silently ignored on the pod;
  3. checks the inputs exist and that no output is there already;
  4. for turn or plain t ≤ `exec_max_t` (default 1), runs **the same argument set** on the run's CPU prover (`cpu/prove`,
     GPU-only options such as `--gpus` dropped and listed). The session's real client then checks those proofs. Above
     that t, and for every kernel-equality call (`--dump`/`--trace`, test A), it exits 97 after the checks. The kernel
     calls are never run on the CPU, so the gate can never print a GO for a GPU kernel.

No timing from a gate run is a GPU number. Rows of t ≤ `exec_max_t` were proved on a 4-core runner's CPU.

### READY means

- every gate step passed, the dry run passed, and the rehearsal ended by itself with exit 0 and reached its summary;
- every GPU prover call was valid for its binary, and every call run on the CPU prover succeeded;
- every naive and incremental row with t ≤ `exec_max_t` is ok (the client ACCEPTS), and every row above it stopped only
  at the gate's exit 97;
- every verdict line of the script is of a known kind. An unknown kind fails the gate until someone classifies it in
  `report.py`.

### What READY does not cover (the request to the owner must still say these)

- GPU kernels and their equality with the CPU (test A's GPU half). Only their arguments are checked.
- Test A needs a k3 precomputed with `S1_PRE_K3=1` (30–60 min). The gate does not make it by default, so the script
  reports `A: NOT RUN`, which is a note in the report.
- Incremental turns t ≥ `exec_max_t + 1` after the first one. `series.py` stops a lane at its first failed turn, and
  the gate's stop counts as a failure. Their arguments are those of turn `exec_max_t + 1` with more past stacks.
- The pod image itself: its driver, CUDA 13 libraries, `/dev/shm` and disk. The script's preflight checks these on the
  pod within a minute. The gate's container installs `python3 curl ca-certificates git procps` (step "Image"), which a
  CUDA Ubuntu 24.04 template is expected to have.

## Requests to the pod-scripts lane (ops/h100-s1)

The gate needs no change to the pod scripts. It runs them unchanged, with `S1_KEYS`, `S1_REPS` and `S1_DRYRUN` from the
environment. It would be more exact if the scripts had:
- a `S1_GATE_ENV` hook, or a documented list of environment variables that `pod-session1.sh` passes to its children. The
  gate relies on `PATH` and `PYTHONPATH` reaching `series.py`'s processes, which they do today.

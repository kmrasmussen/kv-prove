# H100 session 1: runbook

Session 1 is FlashProve 2's GPU bring-up for KV-Prove: B2b's attention over past KV. It is one scripted pod run that
**builds nothing**. Every binary comes from one CI run of `build-fp2-gpu.yml`, and the pod has no GitHub token.
Budget: **about 1 GPU-hour** (section 5).

## 1. Owner: rent the pod (5 min)

- **One H100 SXM 80 GB**, RunPod-style, with **direct TCP ssh** (`ssh root@IP -p PORT`).
- **Image: Ubuntu 24.04** with an NVIDIA driver **≥ 580** (CUDA 13), for example a CUDA 13 `…-ubuntu24.04` template.
  This is required: the CI binaries need GLIBC 2.38 and GLIBCXX 3.4.32. Ubuntu 22.04 cannot run them, and the script
  stops within a minute if it gets one.
- Container disk ≥ 40 GB. `/dev/shm` ≥ 16 GB (the default on 80 GB cards is enough). Big files go in `/dev/shm`.
- Add the lead's ssh public key. Then give the lead **only the ssh line**. Do not paste it into any repo file.

## 2. Lead: run it (all from the lead host)

```sh
cd ~/zk-inference/wt-h100s1/fp2-ext/pod
# Before renting (done ahead): host-precompute.sh run + pack on the x86 host, giving /dev/shm/kv/k3.tar there
X86=<x86 host, MACHINES.local.md> ./push-to-pod.sh RUN_ID root@IP PORT --start   # fetch+verify here, push, start
ssh -p PORT root@IP 'tail -f /dev/shm/kv/out/s1.log'                             # watch; verdicts.txt for the summary
./pull-results.sh root@IP PORT                                                   # tarball back, sha256 checked
```

`RUN_ID` is the CI run of `ci/fp2-gpu-build` that has the `fp2-python` artifact (run 50507502225 or later, green). A
pod that lacks `python3.12-venv` gets it with `apt-get install -y python3.12-venv` (a package install, not a build).

## 3. What the pod does (`pod-session1.sh RUN_ID`)

| # | step | needs GPU | pod time (est.) |
|-|-|-|-|
| 0 | provenance (OS, glibc, `nvidia-smi -q`, driver, GPU name/clock/power) and preflight: glibc ≥ 2.38, driver ≥ 580, H100 | – | < 1 min |
| 1 | verify: run.json (id, success), manifest and every artifact SHA256SUMS, ALL-SHA256SUMS, one patched tree, every unpacked file; precomputed k3 sha256 and the same tree | – | 1 min |
| 2 | Python 3.12 venv from the CI-checked lock `pod/requirements-pod.txt` (`--require-hashes --only-binary=:all:`) | – | 3–6 min |
| 2b | `build/prove`'s CUDA 13 libraries: the image's `/usr/local/cuda/lib64`, else the lock's nvidia wheels; `ldd` must resolve all | – | – |
| A | `gpu_session.py kernel k3 T`, T = 1, 2, 3 (TESTING build, test keys, `--dump last`) | yes | 5–10 min |
| B | real-key 2-turn session; **SKIPPED** unless the run's prover has `--session-keys` (RK-11) | yes | (15 min if run) |
| C | `gpu_session.py plain g2 1`, `plain g2 2`, `table`: naive re-proving and post-hoc single-shot | yes | 10–20 min |
| – | `/dev/shm/out-s1.tgz` (logs, verdicts, steps.jsonl, provenance, times.jsonl, dump logs) | – | < 1 min |

Test A's CPU half (the 3-turn session under test keys, about 1–2 h of CPU) is **not** run on the pod. It runs on the
x86 host from the same CI binaries at the same paths (`/dev/shm/kv/fp2`, `/dev/shm/kv/k3`), and it is pushed as
`k3.tar`. On the pod, the CPU still does the planning and the client's checks in C (about a minute per run).

## 4. Expected outputs and what they mean (go / no-go)

`out/verdicts.txt` has one line per test.

| test | expected line (log) | GO means | NO-GO means / next |
|-|-|-|-|
| preflight | – | the image and driver are right | **stop the pod at once**, rent a 24.04 / driver ≥ 580 image |
| A t1 | `gpu kernel test, turn 1: N attention outputs, ALL EQUAL; proof …` | the plain path (no past keys) on this tree's kernels equals the CPU | a regression of the plain path (`last`→`hide` rewrite, Sizes) |
| A t2, t3 | `… ALL EQUAL; …` (one, then two past stacks) | **the past-KV kernel equals the CPU reference end to end on the toy**: B2b's main claim | a past-key bug; the dumps (`dump/log`, `trace`) localize it: tops/scores → FindTops/hide masks; mix/o → joinPast/turnValues/Mix; score rows → row map/shuffle |
| A proof | `proof SAME` ideal; **`proof differs` expected** at this series | – | not a kernel fault: B2b's CPU draws kv stacks from test keys 4/5, its GPU from the weights test key (found in RK-11). Verdict `GO-KERNEL` |
| B | `gpu turn T: client ACCEPTS` T = 1, 2; 0 `--replay` | the GPU's real-key kv path is accepted by the client | if A passed: the real-key kv path (§6.1 B2b) or the driver; the client's line says which check |
| B (now) | `B: SKIPPED: … no --session-keys (RK-11 not in series …)` | – | expected for run 50505482073 / 50507502225 |
| C plain 1, 2 | `gpu plain T: proved on the GPU in S s` then `client ACCEPTS` | plain FlashProve 2 at our toy shapes works on the H100, with GPU seconds for naive (1+2) and post-hoc (2) | a GPU-path problem unrelated to KV (route 4 regression) |

How to read the numbers: this is a **bring-up, n = 1**. The seconds are wall times of the prover process, with CUDA
set-up included. They are not measured results (those need n ≥ 3 on an idle pod, all regimes under one accounting).
For N = 2, post-hoc single-shot and naive turn 2 are the same proof. A's seconds are test-key times and are never results.

## 5. GPU-hours and when to stop

- Estimate **0.7–1.0 H100-hours**: about 10 min of set-up (push, verify, venv), A 5–10 min, C 10–20 min, packing.
  Add 15 min if B runs. Wall time from `--start` to tarball: about 35–50 min.
- **Stop the pod** right after `pull-results.sh` prints the verdicts and "Only now stop the pod". Stop it early on a
  preflight failure, or if any step hangs past 20 min with no log line. Pull first: `finish` packs the tarball on a
  stop as well.
- Nothing on the pod is needed afterwards. Do not keep it running for debugging: a no-go is debugged on the CPU from
  the dumps first.

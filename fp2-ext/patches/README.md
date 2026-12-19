# FlashProve 2 patch series (BI-0)

Our FlashProve 2 work lives in local-only git branches, because pushing them would upload FlashProve's own history.
What this repository holds instead is a **patch series** per build. That is `git format-patch c0b9013..BRANCH`
against upstream `anthropics/FlashProve` at `c0b901329435f3060a9b98720529ef1d5575ae69`. The workflow
`.github/workflows/build-fp2-gpu.yml` turns a series into every binary the H100 pod runs. **Nothing is built on the pod.**

## A series folder

`fp2-ext/patches/NAME/` contains:

- `NNNN-*.patch`: one patch per commit, in order, binary-safe and with full blob ids. Commit ids are zeroed, so the
  same branch always gives the same files.
- `SERIES`: `upstream=`, `upstream_repo=`, `source_branch=`, `source_commit=`, `patches=`, and `tree=`, the git tree
  the series must give. Applying the series to upstream must reproduce the source branch's tree exactly.
  `make-patches.sh` checks this locally, and CI (`fp2-ext/ci/apply-series.sh`) checks it again before building.
- `SHA256SUMS`: the patches' checksums.

Current series:

| Folder | Source | Contents |
|---|---|---|
| `gpu-B2b` | `gpu/B2b` @ 149a8b47 in `~/zk-inference/fp2-gpu-B2b` | S0–S1 spike (CPU/planner, real keys), B4, B5 baseline, B2 wip, B2b GPU attention over past KV |
| `int-s1` | `int/s1` @ c11a0549 in `~/zk-inference/fp2-int-s1` | gpu/B2b 149a8b47; then `git cherry-pick -x 76a2cecd..rk/real-keys` (ed88681c: S1 pause snapshot, RK-1, RK-2 C++ key files/ledger, RK-1 negative control, EQ hand-in); then `git cherry-pick -x 149a8b47..gpu/rk11` (3a1b8dc4: RK-11 GPU session keys `--session-keys`/`--evidence`, sm_90a build script, equivalence test, evidence). No conflicts: the three lanes touch disjoint files; each step's tree equals `git merge-tree` of its inputs. **Known gap:** `spike/b2/gpu_session.py` (B2b's driver) still calls the pre-real-keys `spike/session.py` API (`begin`, `plan(name, …)`, `bring_past(plan, t)`, `witness(plan, t)`, `write_kv(plan, t)`, …) and passes no `--session-keys`/`--evidence`; it needs a port before a real-key GPU session can run through it |
| `int-s2` | `int/s2` @ 1f54b715 in `~/zk-inference/fp2-int-s2` | int-s1-batch6 (fix/row0 c7e33b86: row-0 fix, audit trailing-2 fix, eq.py row-restricted declarations) plus: one permanent GPU keep per provider, used in place, no key file copied (78ce9a26; the H100 hot-fix); keeps.py key file at 0600 (7ef7ac29); gpu_plain client programs planned once per turn and shared, each client checking their sha256 or planning its own (c2ea6d09); plans count as made only with plan/record (66a8e621); the CPU root's scratch key copies and cpu-root keep unlinked once read (3f943e1d); real_keys logs a prepared key's first GPU use apart from a re-run (c7093696); evidence.sh takes the host login from KVPROVE_X86_HOST (1f54b715). Its history is rewritten locally (git filter-repo on c0b9013..int/s2) so that no commit names a host: the series carries no host login, name or address (make-patches.sh checks). 46 patches, tree 8aad9cd2. **Use this one** |
| `int-s2-tiecache` | `client/tie-cache` @ 1b378cea in `~/zk-inference/fp2-tie-cache` | int-s2 (its 46 patches, identical but for the `[PATCH n/64]` numbering) plus 18: the client's tie cache of verified foreign ties (docs/spike/tie-cache.md) and the fixes of its security review F1–F10 (own tie and names staged; inbox files only as plain files of at most 64 MiB; stack names exactly kv+12 digits; foreign ties verified without --tapes; key holds verifier flags, driver code, planner env and Python version, digests per check; batch plan reused only for the same batch.json; equivocation is a hard NO), with evidence. Its local commits were rewritten (git filter-branch on 1f54b715..client/tie-cache) so that no file names a host. 64 patches, tree 4ba1978d |

## Regenerate

```sh
fp2-ext/make-patches.sh ~/zk-inference/fp2-gpu-B2b gpu/B2b            # -> fp2-ext/patches/gpu-B2b
fp2-ext/make-patches.sh REPO BRANCH NAME                               # any FlashProve-2-based branch, into NAME
```

The branch must contain c0b9013 and have no merge commits after it. If it has some, rebase it into a linear history
first. The script ends with `(checked)` only if the series, applied to upstream with `git am`, gives the branch's tree.

**Later, for an integrated branch** (for example spike/S1 + gpu/B2b + RK-11's session keys): build the integration
branch in a FlashProve 2 clone, linear on top of c0b9013. Then run `fp2-ext/make-patches.sh REPO integrate/bi NAME`,
commit `fp2-ext/patches/NAME/`, and run the workflow with `series=fp2-ext/patches/NAME`. Old series stay as they are,
so every earlier run can still be rebuilt.

Before committing, check that no patch contains host addresses or other private machine details. The evidence logs
in a branch are where they would appear.

## Build and fetch

```sh
gh workflow run build-fp2-gpu.yml --repo kmrasmussen/kv-prove --ref BRANCH_WITH_SERIES -f series=fp2-ext/patches/gpu-B2b
gh run list --repo kmrasmussen/kv-prove --workflow build-fp2-gpu.yml        # the run id
# on the pod (GH_TOKEN with read access to Actions artifacts):
fp2-ext/ci/fetch-artifacts.sh RUN_ID /dev/shm/fp2run                      # downloads, checks every sha256, lays out the tree
```

Artifacts of a run (30 days):

| Artifact | Contains |
|---|---|
| `fp2-gpu-release` | `build/prove`: GPU prover, sm_90a, CUDA 13.4, CUTLASS 4.5.0 |
| `fp2-gpu-testing` | `build-testing/prove`: the same with `TESTING=1` (`--test-keys`, `--dump`); never serve with it |
| `fp2-cpu` | `client/target/release/road` and `proved/out/` (the client), `verifier/target/release/verifier`, `cpu/prove`. All x86-64-v3 |
| `fp2-python` | `pod/requirements-pod.txt`: upstream's hash-pinned `requirements.txt` with `fp2-ext/python/overrides.txt` applied (upstream pins a certifi release that is not on PyPI). CI checks every hash on PyPI, installs the lock wheels-only on Python 3.12 and imports it. Also `pod/python-wheels.json` and `pod/pip-freeze-py312.txt`. On the pod: `pip install --require-hashes --only-binary=:all: -r pod/requirements-pod.txt` |
| `fp2-source` | the patched source tree (`git archive`), so the pod needs no clone |
| `manifest` | `MANIFEST.json` (upstream commit, series lines and patch sha256s, kv-prove commit, per-artifact sha256s and compiler versions) and `ALL-SHA256SUMS` |

Each build artifact is `NAME.tar.gz` with paths as in the tree (modes kept), `NAME.files.sha256` for every file inside,
`BUILD-INFO.json` and `SHA256SUMS`.

## On the pod

- **Do not run `start.py build`, `make` or `build.sh`** in the fetched tree. The C++/CUDA object files are not shipped,
  so make would rebuild. Call `build/prove`, `build-testing/prove` and `cpu/prove` directly. The Rust programs carry
  their `.from` files, so `build.sh` would leave them alone, but don't count on it.
- `build/prove` links `libcublasLt`, `libcupti` and `libcuda` and has RUNPATH `/usr/local/cuda/lib64`. The pod needs
  the CUDA 13.4 runtime libraries there (a `nvidia/cuda:13.4.x` image), or on `LD_LIBRARY_PATH`. `MANIFEST.json`
  lists each binary's `NEEDED` libraries.

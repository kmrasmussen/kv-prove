# Milestone 3: Big Iron (BI)

**Status:** outline; BI-1 is in progress early, because it is the long pole. **Starts fully after:** Flat Tax.

## Goal

The same incremental session on FlashProve 2's **GPU** prover, at a size where the three regimes separate. Fair, real-size measurements of post-hoc single-shot, naive re-proving and incremental validate or correct the projection.

## Hard rules for GPU time (owner, 2026-12-19)

- **No building on the H100, ever.** Every GPU binary, including test or debug variants, is built up front by GitHub Actions, as in version 1. FlashProve 2 at the pinned upstream commit plus our patch set (stored in the kv-prove repo, e.g. `fp2-ext/patches/`, because the FlashProve history is not pushed), built for sm_90a with CUDA 13.4 and CUTLASS 4.5. The pod only downloads the artifacts and runs.
- **Every pod session runs a prepared, scripted run list end to end:** setup, tests, measurements, and copying out all dumps and logs. Then the pod is shut down. Debugging happens offline against the CPU emulation and the saved dumps, never on a running pod.
- **Budget by GPU-hours, not wall-clock.** Expect about 1–3 H100-hours per attempt. The B2b agent's "1–2 days" estimate counted on-pod debugging and is withdrawn.
- **No RTX 4090 pre-test:** FlashProve 2's GPU code requires Hopper (sm_90a). The CPU emulation harness (`spike/b2/attend_ref.py` on branch `gpu/B2b`) plays that role.

## Sub-milestones (draft)

- **BI-0 CI build:** a GitHub Actions workflow that builds all GPU artifacts (prover, TESTING build, verifier) from upstream c0b9013 plus our patches. Artifacts are checksummed and their versions recorded. The pod runbook downloads them by run ID.

- **BI-1 GPU attention reads past KV** (in progress): the CUTLASS attention kernel takes past keys and values from committed stacks, bit-equal to the CPU reference. It compiles for sm_90a, and the H100 test commands are prepared.
- **BI-2 GPU dry run:** the full GPU flow exercised on CPU before renting GPU time.
- **BI-3 Single H100:** the toy-on-GPU route with incremental under real keys, plus both baselines, with timing protocol and n ≥ 3.
- **BI-4 Size choice:** the largest model or class that fits the available hardware (one H100; 8×H100 only by owner decision).
- **BI-5 Projection check:** measured against projected, with the cost model updated.

## Open questions to refine together

- **What counts as real size,** given that FlashProve 2's full size needs 8×H100 and 2 TB RAM?
- **Budget** for any 8×H100 session.

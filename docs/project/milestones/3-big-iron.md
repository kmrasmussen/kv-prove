# Milestone 3: Big Iron (BI)

**Status:** outline; BI-1 is in progress early, because it is the long pole. **Starts fully after:** Flat Tax.

## Goal

The same incremental session on FlashProve 2's **GPU** prover, at a size where the three regimes separate. Fair, real-size measurements of post-hoc single-shot, naive re-proving and incremental validate or correct the projection.

## Sub-milestones (draft)

- **BI-1 GPU attention reads past KV** (in progress): the CUTLASS attention kernel takes past keys and values from committed stacks, bit-equal to the CPU reference. It compiles for sm_90a, and the H100 test commands are prepared.
- **BI-2 GPU dry run:** the full GPU flow exercised on CPU before renting GPU time.
- **BI-3 Single H100:** the toy-on-GPU route with incremental under real keys, plus both baselines, with timing protocol and n ≥ 3.
- **BI-4 Size choice:** the largest model or class that fits the available hardware (one H100; 8×H100 only by owner decision).
- **BI-5 Projection check:** measured against projected, with the cost model updated.

## Open questions to refine together

- **What counts as real size,** given that FlashProve 2's full size needs 8×H100 and 2 TB RAM?
- **Budget** for any 8×H100 session.

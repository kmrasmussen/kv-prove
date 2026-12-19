# Known issues

This file lists known gaps between what parts of this repository are described as doing and
what they actually do. It is kept short and factual. Each entry names the code involved.

## 1. LSM re-blinding merge proof: leaks, and is not sound

**Where.**

- Lean spec: `kv-prove/KVProve/LSMReblind.lean`, `ReblindMergeProof`, `proveLSMReblindMerge`,
  `verifyLSMReblindMerge`, and the `...Unbatched` variants.
- C++: `blocks/frame/kv_lsm_reblind.h`, `KvLsmMergeProof` and its verifier (same fields, same
  check), introduced in commit `dc8c1057`.
- Rust verifier: `crates/kv-prove-verify/src/kv_blinded.rs` follows the same format.

**What the merge proof does.** When two level-ℓ KV blocks L and R are merged into a re-blinded
level-(ℓ+1) block M, the prover derives Fiat–Shamir challenges (γ, δ, α) and sends, for each
block B ∈ {L, R, M}:

- a masked evaluation p̂_B = p_B + μ_B (`maskedEvalLeft/Right/Merged`), where p_B is the
  (γ, δ)-evaluation of the block's KV payload;
- the mask evaluation μ_B (`leftMaskEval/rightMaskEval/mergedMaskEval`);
- a commitment to the mask row (`leftMaskRowCommit/...`), masked folded codewords, and Merkle
  column openings.

The verifier checks

    p̂_M + μ_L + α·μ_R  =  μ_M + p̂_L + α·p̂_R

plus Merkle openings and per-column fold agreement of the masked codewords.

**Leak.** μ_B is sent in the clear next to p̂_B, so any holder of the proof computes
p_B = p̂_B − μ_B for every block at every merge. The mask hides nothing at this step.

**Unsound.** No check ties μ_B to the mask-row commitments (they are only absorbed into the
transcript), and no check ties p̂_B to the opened codewords. The scalar check is therefore
always satisfiable: for any merged content and any p̂_L, p̂_R, p̂_M, μ_L, μ_R the prover may set

    μ_M := p̂_M − (p̂_L − μ_L) − α·(p̂_R − μ_R)

and the check passes. In particular the merged block need not equal L ‖ R.

**Lean status.** `lsmMerge_blindedIdentity_iff` (`kv-prove-soundness/Soundness/LSMReblindSound.lean`)
proves the check is equivalent to p_M = p_L + α·p_R *on the values the prover claims*. The
"binding" lemmas (`lsmReblindMerge_binding` and the Schwartz–Zippel bounds) are statements about
arbitrary field elements and are not connected to `verifyLSMReblindMerge` returning success.
The existing tamper tests modify proof fields after the fact and do not exercise the forgery above.

**Not yet analysed.** The blinded prefix-evaluation proof in `blocks/frame/kv_blinded_commit.h`
also serialises a `mask_eval` next to a `masked_eval`; whether it has the same problem has not
been checked.

## 2. `KVPRV002` is experimental

`KVPRV002` (blinded ZK-RS KV commitments plus the LSM re-blinding merge above) was developed on
branch `kv-prove-p2-c1-blinded-kv` (commit `dc8c1057`). That branch has since been merged into
`main`, so the code is present on `main` (`blocks/frame/kv_blinded_commit.h`,
`blocks/frame/kv_lsm_reblind.h`, `crates/kv-prove-verify/src/kv_blinded.rs`, and the includes in
`prover/prover/prover.h` and `verifier/src/cp_verify.cpp`). It is **not** part of the
`kv-prove-paper-v1` branch's code, although that branch's paper text cites it.

Because of issue 1, `KVPRV002` should be treated as experimental: it should not be relied on
for zero-knowledge or for soundness of the KV-cache merge.

## 3. Lean multi-turn theorems are conditional composition theorems

The Lean multi-turn soundness and zero-knowledge theorems compose per-turn guarantees that are
**assumed as hypotheses**, not proved for a concrete KV-Prove prover or verifier.

**Zero-knowledge.** `multiTurn_zeroKnowledge` (`kv-prove-soundness/Soundness/ZeroKnowledge.lean`)
and its instantiations `m46_multiTurn_zeroKnowledge`, `m47b_multiTurn_zeroKnowledge`,
`m48_multiTurn_zeroKnowledge` assume:

- `hPerTurnSim`: a per-turn simulator exists whose output is within εTurnZK of the real
  per-turn proof. No such simulator is constructed anywhere in the repository.
- `hRootSim`: the weight-commitment root can be simulated within εWeightZK. This is trivially
  satisfiable (output the real root, distance 0) and carries no content.

The result is a hybrid argument: N turns cost N·εTurnZK + εWeightZK. The theorems previously
also took `hKVBudget`, `hLeafBudget` and `hRefused`; the proof never used them and they were
removed. A former M4.7a wrapper set `kvMaskBudget` so that the budget hypothesis held by
definition (the field is not read by the protocol) and was presented as an unbounded-horizon
result; it was removed. No concrete `MultiTurnProver` is instantiated for KV-Prove except by
repackaging.

**Soundness.** The multi-turn soundness theorems (e.g. `multiTurnSound_m47a_underPolicy`,
`multiTurnSound_m47a_exact`, `multiTurnSound_m47a_spanAdaptive` in
`kv-prove-soundness/Soundness/LSMReblindSound.lean`, and the analogous M4.6/M4.7b/M4.8
theorems) are union bounds over caller-supplied bad events and assume:

- `hWeight`: the weight-binding bad event has probability ≤ εWeight;
- `hTurn`: each per-turn bad event has probability ≤ εTurn;
- `hSound`: outside the bad events, every accepted turn step is sound.

No theorem connects these hypotheses to the random-oracle model; the byte-level soundness
theorem fixes a single hash function (`blake2bFam`).

**What holds without such hypotheses.** `runTurns_eq_model` (`kv-prove/KVProve/Equivalence.lean`), the
incremental-equals-full-recompute equivalence, needs only non-empty turns and tokens in the
vocabulary.

## 4. Mask budget differs between branches

On `main`, `lsmLevelMaskBudget ℓ q = (2^ℓ + 2) * q` (`kv-prove/KVProve/M32Spec.lean`), which
matches the paper's (2^ℓ+2)q. On `kv-prove-paper-v1` and `kv-prove-p2-c1-blinded-kv` the same
definition is `2^ℓ * q`. The paper text on `kv-prove-paper-v1` cites
`KVProve/GeneralSecuritySpec.lean` for the claim that (2^ℓ+2)q is "exact and sharp"; that file
exists on `main` but not on `kv-prove-paper-v1`.

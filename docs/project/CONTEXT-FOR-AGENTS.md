# KV-Prove: context pack for every agent (read fully before doing anything)

> **Read `docs/project/PROJECT.md` first.** Host addresses and access live in the owner's local machine notes (`~/zk-inference/MACHINES.local.md`), never in the repo. It is the project node: description, milestones and current state. This file adds the rules, the history and the traps.

*Maintained by the lead session. Last update 2026-12-19, 15:30. If something here conflicts with your brief, stop and ask the lead.*

## 1. What the project is

KV-Prove gives **incremental zero-knowledge proofs for multi-turn LLM agent sessions**: one proof per turn, checked *before* the agent acts on a tool call. Each turn proves only its new tokens, against **committed KV cache** from earlier turns, instead of re-proving the whole history.

We build on **FlashProve 2 (0.20.0)**, Anthropic's verifiable-inference system: upstream at commit `c0b9013`, read-only copy at `~/zk-inference/flashprove-v2-upstream`. FlashProve 2's own release says chat history is "proved again at each turn", and that long agent sessions cost 160–190× vLLM serving time (fast variant, synthetic loads). That gap is our contribution. FlashProve 2's theorems cover requests "without chats".

**The three regimes.** Always name them; never number them.
- **Post-hoc single-shot:** prove the whole session once, at the end. Cheapest in total, but there is no proof before acting.
- **Naive re-proving:** each turn re-proves the whole history. This is FlashProve 2 today.
- **Incremental:** KV-Prove.

The headline claim is the **tax**: incremental's *cumulative* cost divided by post-hoc single-shot's. Our goal is a small tax, and incremental per-turn cost that stays flat while naive re-proving grows. Every number must say whether it is per turn or cumulative, and whether it is measured, model or projection.

## 2. History you must not repeat (version 1, on FlashProve 0.16)

An external review and our own audit found:
- the ZK KV layer sent masks in the clear and didn't bind them, so it leaked and accepted forgeries;
- the headline numbers came from a non-hiding format;
- the Lean theorems were overstated as unconditional, and some didn't build;
- model outputs were presented as measurements;
- comparisons mixed different builds and used n = 1;
- citations were fabricated;
- the tax was understated.

The full list and current status are in `docs/project/NONREGRESSION.md`. **Any work that would recreate one of these is a failure, even if it "passes".**

## 3. Decisions made (don't relitigate without the lead)

- **Base:** FlashProve 2, not 0.16. **Scope:** no version without zero knowledge.
- **Design:** `docs/design/kv-layer-fp2.md`. **§9 (revision 1) and §10 override the earlier sections.**
  - Per-turn KV commitments are bound to a session (nonce, chain hash, P, c).
  - The export rule covers every row; non-token rows are zero; position 0 is never exported.
  - Prefix reads go only through FlashProve 2's masked openings.
  - Merging (Bentley–Saxe) and cross-session batching are part of the design.
- **Milestones:** `docs/project/MILESTONES.md`: **Honest Toy → Flat Tax → Big Iron → Ship It**. Exit criteria are in `docs/project/RULES.md`, which is the contract.
- **Plan page (owner-facing):** https://claude.ai/artifact/88EgaygAcSx9sqAsLJQfRi. The lead updates it, not you.

## 4. What is verified (only these may be relied on)

- **Lean, prefix equivalence:** `~/zk-inference/fp2-lean-L4/KL/TurnEquiv.lean`, also in `fp2-ext/` on branch `fix/L1-fp2-turn` (PR #43). In FlashProve 2's integer-transformer eval, running a turn on `kvOf(prefix)` gives exactly the joined text's outputs and cache. No sorry.
- **Lean, turn relation:** a turn's validity is equivalent to FlashProve 2's `specRelation` on `history ++ prompt` (PR #43). No sorry.
- **Cost model (about the MODEL only):** the theorems in PR #42 (`costmodel/lean`). The KV constants are **assumed**.
- **Prototype facts (toy, test keys, n = 1):** see `~/zk-inference/fp2-spike/docs/spike/S1-results.md` and the audit log. **Test keys hide nothing.**

## 5. Machines and hard rules

- **Lead host** (the lead host): aarch64 NixOS, about 13 GB free RAM, shared with Lean builds. Use `LEAN_NUM_THREADS=4`. No system toolchain; use `nix shell nixpkgs#…`.
- **x86 proving host:** `the x86 proving host (address in the local machine notes)` (x86-64, AVX2/BMI2/PCLMUL, 30 GB, nix). It is the only host that can run the FlashProve 2 CPU prover.
  - **Every prove or heavy build runs as `flock /tmp/kvprove-prove.lock nice -n 10 …`.**
  - Timings from overlapping runs are void.
  - Don't touch other agents' directories.
- **H100:** the owner provides one on request. Don't plan on it without the lead.
- **Git:**
  - Repo `kmrasmussen/kv-prove`. Always pass `gh … --repo kmrasmussen/kv-prove`; the default resolves to upstream.
  - **Never `cp -a` a worktree.** Use `git worktree add`.
  - Never push FlashProve's history (local branches only for `fp2-*` trees). Never merge PRs.
  - Commit trailer: `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>` and `Claude-Session: https://claude.ai/code/session_01L1tqF7sZZScrq1wXha8xTD`.
- **FlashProve 2 traps:**
  - `--test-keys` hides nothing.
  - The spent-randomness ledger (`spend()`, `cpu/commit.cpp`) refuses reused tails.
  - The toy's output head is zero, so logits alone prove nothing.
  - **Weight hiding** (checked in FlashProve 2's `guide/weight-hiding.md`: "built to hide the weights, and in hidden also which model of a class answered"):
    - **fastest** is built to hide the weights and its zero-knowledge theorem covers them, but it reveals the shape and all fitted settings, which count as public. In FlashProve 2's words: "over 400,000 numbers … enough to match a known checkpoint's body. No theorem bounds what they tell, as the spec counts as public. So take fastest for public weights, or where such a fingerprint may show." (FlashProve 2, guide/weight-hiding.md:9) State this caveat verbatim; don't paraphrase it as either "secret weights" or "public weights only";
    - **hidden** also hides which model in a class answered;
    - public weights are a separate `--published` mode.
  - **Our target is fastest, with secret weights** (owner decision, 2026-12-19). Hidden architecture is out of scope.
  - Toy keys are weak, not 128-bit.

## 6. How to report

- **Every claim carries evidence:** the exact command, its output (or the path to a saved log), and the commit hash. Put evidence files where your brief says.
- **Three outcomes only per item:** **done (with evidence)**, **not done**, **unknown**. Reporting "not done" or "unknown" is good. Reporting a claim you didn't check is a failure.
- **Stop and report early instead of improvising when:**
  - the brief's acceptance criteria can't be met as written;
  - meeting them would require touching files you don't own;
  - you find a security or soundness problem;
  - you'd need to weaken a test or criterion to pass.
- Never describe intended behavior as actual behavior (in code comments too). Never fill a gap with a default (test keys, a guessed number) without flagging it.

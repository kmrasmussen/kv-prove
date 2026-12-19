# Milestone 1: Honest Toy (HT)

**Status:** active. **Owner of this spec:** the lead and the project owner, refined together. **Last update:** 2026-12-19.

## Goal

A multi-turn session of incremental proofs on FlashProve 2's CPU toy prover that is **honest in every respect that failed in version 1**:
- real keys;
- a separate client that sees only public data;
- every tampering rejected;
- nothing leaked;
- per-layer results identical to naive re-proving.

It must also be provably extendable to batching and merging (Flat Tax).

## Why

This answers "can it be built honestly?". If FlashProve 2 cannot host per-turn commitments under real keys with hiding, the project is in question.

It guards NONREGRESSION rows 1, 2, 3, 4, 14, 15, 16 and 17.

## Scope

- **In scope:** the FlashProve 2 CPU toy route on the x86 proving host; the spike tree (local branch `spike/S1`).
- **Out of scope:** GPU, full-size models, performance claims (except HT-10), and the paper.

## Global rules

All of `../RULES.md` applies: real keys, client boundary, timing protocol, three regimes by name, per-session masks, no clear KV, per-layer bit-equality, and position 0 never exported.

## Sub-milestones

Each sub-milestone is dispatchable on its own. "Evidence" means the exact command, its output and the commit, saved under `docs/spike/evidence/` in the spike tree.

### HT-1 Real-keys design (status: done, reviewed: build with changes)

- **Deliverable:** `docs/spike/real-keys-design.md`, and the review `docs/design/review-real-keys.md`.
- **Accept:** the reviewer's verdict is "build as designed" or "build with changes", and every High issue has an agreed fix (H1–H3, M1–M4 below).

### HT-2 Per-session, per-generation keys (status: todo)

- **Do:**
  - one key file and one ledger per (session, commitment generation);
  - renewal means a new name and a new key;
  - the first table's key lives in exactly one file (fixes H3, M1);
  - the provider holds 2 or more live sessions at once (fixes M3).
- **Accept:**
  1. Two sessions are set up concurrently. Their key files are listed, and they don't collide.
  2. A renewed commitment has a new name, a new key and different tails. Show the roots differ.
  3. Each key has exactly one ledger. Show the files.

### HT-3 Opaque public names (status: todo)

- **Do:** no session id in any public name or frame. The prover maps opaque names to keys (fixes M2).
- **Accept:** a scan of every public file of a turn finds neither the session id nor the nonce. Show the scanner, plus a positive control with a planted id.

### HT-4 Real-key session, 3 turns (status: todo)

- **Do:** run a 3-turn session with no `--test-keys` anywhere.
- **Accept:**
  1. The command lines are shown and contain no `--test-keys`.
  2. Every turn proves.
  3. The separate client (HT-5) accepts every turn.

### HT-5 Separate client (status: todo)

- **Do:** the client runs in its own directory or process. It receives only proofs, tie proofs, commitment descriptions and public parameters, and plans its own programs.
- **Accept:**
  1. A listing of the client's inbox shows only public files.
  2. The client never opens a provider path. Show an `strace`-style file-open log or code proof.
  3. It accepts HT-4's turns.

### HT-6 Tamper suite under real keys (status: todo)

- **Do:** each tamper kind runs as its own process. The whole tampered turn runs under one scratch key (fixes H1, H2). An honest control runs under the real key.
- **Tampers:**
  - flip-k;
  - non-zero pad row;
  - row 0 exported;
  - wrong C1;
  - a commitment from another session;
  - out-of-order commitments;
  - **export rule removed / wrong C_t**;
  - a flipped byte in each proof and each tie.
- **Accept:** the control is accepted. Every tamper is rejected by the HT-5 client, with the client's rejection reason saved. **None is rejected for a trivial reason** (missing file, crash). Show that the prover produced a proof for each tamper.

### HT-7 Leak test (status: todo)

- **Do:** scan every file in the client's inbox for each exported k,v value and each mask evaluation, as field elements in every encoding the proof uses.
- **Accept:**
  1. Zero hits.
  2. A positive control: a planted value is found.
  3. The scanner and its coverage are described.

### HT-8 Per-layer bit-equality (status: partial)

- **Do:** compare per-layer tensors at every turn position against plain FlashProve 2 on the joined prompt, on the current code: attention outputs, residual streams, k, v, and the input norm.
- **Accept:**
  1. Turns 2 **and** 3 are equal on every listed tensor.
  2. The list of compared tensors is saved.
  3. Known declared differences (e.g. per-turn noise in safeguard logits) are listed with their reason.

### HT-9 Spec and parameters stated (status: todo)

- **Accept:** every result in `S1-results.md` names:
  - the spec;
  - "toy keys: weak, not 128-bit";
  - for fastest, the fingerprint caveat.

### HT-10 Forward-compatibility gate (status: todo; starts after HT-2 to HT-9)

- **HT-10a, batch smoke:** a 2-session batch proves under real keys, and both clients accept. Pass or fail.
- **HT-10b, merge smoke:** one merge of 2 commitments proves and verifies under real keys, and a turn reads the merged commitment. Pass or fail.
- **HT-10c, cost sanity:** quiet runs (timing protocol) measure the marginal proving cost of one more commitment read and of one more exported row. Compare both with the cost model's assumed ranges. Anything above the high case goes straight to the owner.
- **HT-10d, one codebase:** the batching and merging code is rebuilt on `spike/S1`.

### HT-11 Audit (status: todo)

- **Accept:** the independent auditor marks NONREGRESSION rows 1–4 and 14–17 **verified** against the evidence above.

## Done when

HT-2 to HT-11 are all accepted, as judged by the auditor.

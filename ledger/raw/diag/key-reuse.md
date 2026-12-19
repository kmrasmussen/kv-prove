# Key reuse in the gI1 lane ("key files from an unfinished run, taken again")

Date: 2026-12-19. Read-only investigation; no code changed.

**Verdict: SAFE for this run.** No real session key's tails were opened in any published object beyond what that key's own
ledger counted, and nothing derived from the CPU scratch-copy commit left the provider. The log line is misleading but
harmless. It fires on the normal prepare-then-GPU path. Two hygiene fixes are listed at the end.

## 1. When the real key files are made

The code is the pod's `pod-pull-2026-12-19/patched-spike-b2/`. Its `gpu_multi.py` and `gpu_batch.py` match
`fp2-gpu-batch-int/spike/b2/`, except that the pod's `gpu_batch.py` adds a skip-if-same-path check in the past-stack copy.

- `gpu_multi.pre` (prepare runs it on the pod), per batch t and per export:
  `exports[export] = (nonce, cpu.stack_keys(nonce, export, new=not files.exists()))`.
  `stack_keys(new=True)` calls `make_key`, which writes 32 bytes from `os.urandom` plus the "keyed streams" record, opened
  with `O_EXCL`, mode 0600 (spike/session.py `make_key`, `stack_keys`). **This is the only point where the real key files
  are created.**
- `gpu_multi.cpu_roots` then copies each real key file byte for byte to `keys/<sid>/root-scratch/<export>/` with
  `shutil.copyfile`, which only reads the source. It commits the copies with `RootKeep.commit_kv` into
  `plan/0/cpu-root`, which is its own keep, and keeps only the root (`public/<export>.names`). The real files are opened
  read-only and their ledger records are never written.
- `gpu_multi.gpu_turn` → `GpuBatch.gpu_half` → `GpuProvider.real_keys(nonce, export, state)` (gpu_session.py):
  - If neither file exists, it makes them now.
  - If the stack is already recorded in the state, it exits with "committed already".
  - Otherwise it logs **"key files from an unfinished run, taken again"** and returns them.

  On the prepare path the files always exist, because pre made them, and the state never has the stack yet, because
  only the GPU half writes it after a successful prove. So the line fires for every export of every precomputed batch.
  It means "created by prepare, first used by the GPU". It does not mean a second use.
- `fp2-ext/pod/preturns.py` (`chain`, `cpu_root`) follows the same pattern: `stack_keys(new=...)`, scratch copies, and
  `RootKeep.commit_kv` into `plan/0/cpu-root`.

A real second GPU use would need a GPU half that booked the real files and then failed before `cpu.save`. In the code,
the state is saved only when `done.returncode == 0`, and clients get files (`hand_over`/`checks`) only after that. So
even a real re-run publishes only once.

## 2. Which tails were spent by published objects

How the ledger works (cpu/commit.cpp `spend`; prover/sessionkeys.cpp `sessionBook`, RK-11):

- The key file holds 32 key bytes followed by 72-byte records. Each record is (stack id, root, count).
- Each booking adds t to the count of the entry with that (id, root). A different root under the same id is refused
  ("these tails already hide other weights"). A count above `tails − max(16, tails/256)` is refused with exit 11 ("the
  tails are used up").
- The tails are **not ranges**. They are one fixed random block per (key, stack) (see section 3), and every opening reveals
  a few evaluations of it. Zero knowledge needs the total number of reveals across all published objects to stay within
  the budget. The ledger counts exactly that, per key file.

What was published in gI1 (s1/gI1/times.jsonl, lanes/lane-incremental-clean.log):

| Batch | Exports (real keys, booked by the GPU only) | Ties | Batch opening reads |
|---|---|---|---|
| 1 | kv080530224261, kv158394949919, kv692821707826, kv577329394194 | 4 ties (528,776 B in total) | the 4 exports |
| 2 | kv622196557185, kv833752262170, kv507944133618, kv562318914619 | 4 ties (529,032 B) | its exports plus batch 1's stacks |
| 3 | kv333440067923, kv334381173524, kv192898496047, kv802476054121 | 4 ties (526,568 B) | its exports plus batches 1–2 |
| 4 | kv093906899948, kv006055931488, kv498134841973, kv654825289359 | 4 ties (526,984 B) | its exports plus batches 1–3 |

- There are 16 "taken again" lines naming 16 distinct stacks, one per export.
- times.jsonl has exactly one `gpu batch turn` per batch, each with `returncode` 0 and `precomputed: true`. There is no
  fallback and no retried batch.
- Each export's first table, copy and tie ran once on the GPU, under the real key files, and booked their real ledgers.
- Later batches open past stacks again by design. `gpu_prove` passes `ctx["real"] | mine`, so each re-opening books the
  same (id, root) entry on the same real ledger. No real ledger refused, which would have shown as exit 11/12 and
  `returncode ≠ 0`.

So every published reveal of every real key's tails went through that key's single ledger. The scratch copies' bookings
are separate, but they cover reveals that were never published (section 3).

**Gap:** the ledgers themselves were not pulled; they are key files and stay on the pod. Reading their records with
ledger_read.py, which skips the 32 key bytes, would confirm the counts directly. The code path and the exit codes
already imply them.

## 3. Is the CPU scratch commit published, and is the commitment deterministic?

**Not published.**
- `GpuProvider.hand_over` (gpu_session.py) sends only GPU files:
  - `batch.cards.proof`, `receipts.cards`, `openings.cards` and `layout.cards`;
  - the `*.seal` files and `weights`/`safeguard` proofs;
  - `public/<x>.names` and `<x>.cards.proof` from `provider/gpu-keep/cards`.
- `GpuBatch.hand_over` adds other sessions' `<stack>.cards.proof` and `names`, also from the GPU keep.
- Nothing from `plan/0/cpu-root` or any `*.cpu.proof` is handed over.
- The CPU root is stored only in the local `pre-turns.json` (`cpu_roots`), and it equals the published root.

**Deterministic.**
- The kv stack's tails come from the prover's "random" op keyed by the session key: prover/main.cpp:407, as in
  cpu/arithmetic.cpp:233 `secret_block(key, label, card, i)`.
- The leaf salts are `secret_block(session_key(...), salt, 0, i)` (cpu/commit.cpp:218; prover/commit.cu:33).
- The root is the Merkle root of the salted leaves of the encoded (rows ‖ tails). It is therefore a fixed function of
  (key bytes, rows, program).
- Measured: `gpu batch roots` has `root_equal: true` for all 4 batches, comparing all 16 exports' roots
  (log: "GPU roots EQUAL the CPU's" × 4).

**Why committing twice reveals nothing more.** The scratch run is a function of the same secrets (key, rows), and its
outputs stay inside the provider. A simulator for the client's view only has to simulate the published objects. The
scratch transcript adds nothing to that view: its root is bit-identical to the published one, and its tie and openings
are never sent. Zero knowledge is a property of what the verifier sees. A computation that is kept private and repeats
the same deterministic function cannot change that view.

## 4. Verdict and fixes

**SAFE** for the gI1 run:
- (a) The real key files were created by prepare and booked only by the GPU, once per object, through their single
  ledger.
- (b) The scratch commit's outputs were never published, and its root equals the published root.
- (c) There were no retries or fallbacks.

Hygiene fixes. None is needed for this run's zero knowledge.

1. **Scratch copies stay on disk.** `keys/<sid>/root-scratch/<export>/*.key` hold the real key bytes with a fresh
   ledger. A future bug that publishes from `cpu-root` would get past the ledger budget. Minimal fix: unlink the copies
   (and `cpu-root`) right after `cpu_roots`/`cpu_root` reads the root. Better fix: compute the CPU root without booking
   anything, for example with a prover mode that runs the deterministic root only (no tie, no `spend`).
2. **Misleading log line.** `real_keys` cannot tell "made by prepare, never booked" apart from "booked by a failed GPU
   run". Have pre write a marker such as `<export>.prepared`, or check whether the real ledger has any record past byte
   32. Log "made by prepare" in the first case, and keep "taken again" for files whose ledger already has records.

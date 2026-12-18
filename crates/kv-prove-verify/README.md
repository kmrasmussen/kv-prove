# `kv-prove-verify` — Memory-Safe Rust + WebAssembly (`wasm32`) Verifier

[![Zero Unsafe](https://img.shields.io/badge/unsafe-forbidden-brightgreen)](#safety-guarantees)
[![no_std](https://img.shields.io/badge/no__std-compatible-blue)](#webassembly-wasm32-build)
[![Zero Dependencies](https://img.shields.io/badge/dependencies-0-brightgreen)](#safety-guarantees)

Memory-safe, zero-`unsafe`, zero-dependency, `no_std`-compatible Rust + WebAssembly (`wasm32`) verifier foundation for **FlashProve / KV-Prove**.

## Safety Guarantees

- `#![forbid(unsafe_code)]` enforced at compile time across the entire crate.
- **Zero external crate dependencies** — eliminates supply-chain risk and enables deterministic offline builds and minimal `.wasm` footprints.
- `#![cfg_attr(not(feature = "std"), no_std)]` with `extern crate alloc` — targets native hosts, browsers (`wasm32-unknown-unknown`), and TEEs.
- Constant-time digest/MAC/signature comparisons (`hex_util::ct_eq`).

## Phase 1 (Shipped & Differentially Tested)

Phase 1 delivers all cryptographic, algebraic, checkpoint-chaining, PKI, and receipt-verification primitives with **100% bit-for-bit parity** against CUDA (`sm_89`), Lean 4 (`KVProve/`), C++ (`blocks/`), and Python (`kv-prove/harness/`):

| Module | Scope | Reference Parity |
|---|---|---|
| `field.rs` | Goldilocks `Fp` ($p = 2^{64} - 2^{32} + 1$), cubic extension `Ext3` ($F_p[X]/(X^3 - 2)$), `eval_mle`, degree-2 `sumcheck_round_poly` & `verify_sumcheck` | `blocks/field/gl64.h`, `blocks/field/field.h`, `lean/OnBytes/Field/Ext.lean`, `kv-prove/KVProve/Sumcheck.lean` |
| `blake2b.rs` | Pure-Rust RFC 7693 BLAKE2b-256 (unkeyed, keyed MAC, personalized/salted) | `blocks/frame/kv_checkpoint.h`, `lean/Fmt/Blake2bFast.lean`, `kv-prove/harness/` |
| `transcript.rs` | Domain-separated BLAKE2b-256 Fiat-Shamir transcript (`KVProve/Init`, `Absorb`, `Chal`, `Next`, `Seal`) | `kv-prove/KVProve/Crypto.lean`, `prover/tests/cuda_lean_diff_vectors.cu` |
| `merkle.rs` | Column-oriented BLAKE2b Merkle tree (`merkle_hash_leaf`, `merkle_hash_node`, single-column `verify_merkle_path`, deduplicated `verify_merkle_multiproof`) | `kv-prove/KVProve/Crypto.lean`, `blocks/tree/tree.h` |
| `checkpoint.rs` | `KVPRV001` binary checkpoint parser/serializer, `kv_state_hash`, `FirstQuery` (40B) / `SecondChain` (32B) packing, multi-turn `verify_kv_turn_chain` | `blocks/frame/kv_checkpoint.h`, `prover/prover/service.cuh`, `verifier/src/cp_verify.cpp` |
| `pq_sig.rs` | Post-quantum Merkle-WOTS+ (`pq_hash_sig`, $w=16$, 67 chains, BLAKE2b-256) signature verifier | `kv-prove/harness/crypto_pq_sig.py` |
| `pki.rs` | 2-tier PQ PKI (`RootCATrustStore` $\to$ `ProviderCert` $\to$ `ModelManifest`) + UTC ISO-8601 validity checks + 1-tier `ProviderManifest` | `kv-prove/harness/pq_pki.py`, `kv-prove/harness/tools.py` |
| `receipt.rs` | Agentic harness per-turn `InputReceipt` verifier (`pq_hash_sig` & `blake2b_mac`, args/result/turn-seal binding) | `kv-prove/harness/tools.py`, `kv-prove/KVProve/Protocol.lean` |
| `wasm.rs` | Zero-`unsafe` `wasm32-unknown-unknown` C-ABI exports (`kv_fp_add`, `kv_fp_sub`, `kv_fp_mul`, `kv_fp_inv`) | Browser / WASI hosts |

## Phase 2 Roadmap (Full FlashProve Proof Verification)

Phase 2 builds directly on top of Phase 1's `field`, `blake2b`, `merkle`, and `checkpoint` modules to replace the remaining C++ `cp_verify` (`37,824` LoC across `120` files):

1. **WHIR / Reed-Solomon IOP Verifier (`blocks/iop/`):**
   - Port `OracleTreeShape` / `LeafHash` / `read_opening` / `check_opening` (`blocks/tree/opening.h`) with FlashProve domain-separation tags (`blocks/hash/domains.h`).
   - Port `ChainT` / `FirstQuery` / `VerifierRounds` rejection-sampling draws (`blocks/chain/chain.h`, `blocks/chain/rounds.h`).
   - Port WHIR folding, out-of-domain (OOD) consistency checks, and Reed-Solomon proximity verification (`blocks/iop/`).
2. **Full Transformer Layer & Attention Verification (`verifier/src/`):**
   - Port `cp_verify.cpp` parameter/policy parser (`PolScan`), weight-commitment verification (`key.bin` + `leaf/<k>.bin`), and per-layer sumcheck / lookup / attention sub-proof verification.
3. **Browser `wasm-bindgen` SDK:**
   - Thin JS/TS wrapper crate exposing `verifyTrustChain()`, `verifyInputReceipt()`, `verifyKvCheckpoint()`, and Phase 2 `verifyInferenceProof()` for in-browser zero-trust verification.

## Building & Testing

### Native Tests (Unit + Differential + Adversarial Tamper)

```bash
cd crates/kv-prove-verify
cargo test --release
```

### `no_std` Check

```bash
cd crates/kv-prove-verify
cargo rustc --lib --no-default-features --crate-type rlib
```

### WebAssembly (`wasm32-unknown-unknown`) Build

```bash
rustup target add wasm32-unknown-unknown
cd crates/kv-prove-verify
cargo build --target wasm32-unknown-unknown --release
ls -lh target/wasm32-unknown-unknown/release/kv_prove_verify.wasm
```

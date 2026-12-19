# `kv-prove-verify` — Memory-Safe Rust + WebAssembly (`wasm32`) Verifier

[![Zero Unsafe](https://img.shields.io/badge/unsafe-forbidden-brightgreen)](#safety-guarantees)
[![no_std](https://img.shields.io/badge/no__std-compatible-blue)](#webassembly-wasm32-build)
[![Zero Dependencies](https://img.shields.io/badge/dependencies-0-brightgreen)](#safety-guarantees)

Memory-safe, zero-`unsafe`, zero-dependency, `no_std`-compatible Rust + WebAssembly (`wasm32`) verifier for **FlashProve / KV-Prove**.

## Safety Guarantees

- `#![forbid(unsafe_code)]` enforced at compile time across the entire crate.
- **Zero external crate dependencies** — eliminates supply-chain risk and enables deterministic offline builds and minimal `.wasm` footprints.
- `#![cfg_attr(not(feature = "std"), no_std)]` with `extern crate alloc` — targets native hosts, browsers (`wasm32-unknown-unknown`), and TEEs.
- Optional `#[cfg(feature = "std")]` multi-threading via `std::thread::scope` (zero external deps).
- Constant-time digest/MAC/signature comparisons (`hex_util::ct_eq`).

## Head-to-Head Benchmarks: Rust (`kv-prove-verify`) vs. C++ (`blocks/`)

Measured on a **16-core ARM64 Neoverse-N1** (`aarch64`, `rustc 1.91.1` with `opt-level=3`, `lto=true`, `RUSTFLAGS="-C target-cpu=native"`, `#![forbid(unsafe_code)]`) vs. C++ (`g++ 14.3.0 -O3 -march=native -std=c++20 -pthread -DBLK_FIELD=2` with hand-written ARM NEON `Blake2bF::F_x2` intrinsics from PR #7):

### 1. Head-to-Head Hot-Path Comparison (1T & 16T)

| Workload | Threads | Rust (`kv-prove-verify`, zero-`unsafe`) | C++ (`blocks/`, NEON `F_x2`) | Rust vs. C++ |
|---|---:|---:|---:|---:|
| **BLAKE2b-256 `F` (1-way, 4M blk)** | 1T | 528.4 MB/s (`242.23 ns/blk`) | 761.8 MB/s (`168.03 ns/blk`) | 0.69× |
| **BLAKE2b-256 `F_x2` (2-way, 4M blk)** | 1T | **736.2 MB/s** (`173.86 ns/blk`) | 872.8 MB/s (`146.66 ns/blk`) | **0.84×** |
| **BLAKE2b-256 `F_x2` (2-way, 16M blk)** | 16T | **6,937.2 MB/s** (`18.45 ns/blk`) | 8,421.1 MB/s (`15.20 ns/blk`) | **0.82×** (9.4× scaling) |
| **Merkle 64k-leaf internal nodes (65,535 hashes)** | 1T | 11.456 ms (`11,455.5 µs`) | 10.973 ms (`10,973.3 µs`) | 0.96× |
| **Merkle 64k-leaf internal nodes (subtree-parallel)** | 16T | **3.114 ms** (`3,113.8 µs`) | 3.591 ms (`3,591.2 µs`) | **1.15× faster** |
| **Goldilocks `Fp` mul+add (50M ops)** | 1T | 139.1 Mops/s (`7.19 ns/op`) | 189.0 Mops/s (`5.29 ns/op`) | 0.74× |
| **Goldilocks `Ext3` mul+add (12.5M ops)** | 1T | 36.6 Mops/s (`27.29 ns/op`) | 44.5 Mops/s (`22.47 ns/op`) | **0.82×** |
| **IOP BASE RS `symbol_at` 2048q (`ell=512, r=64`)** | 1T | **10.868 ms** (`5.31 µs/q`) | 15.318 ms (`7.48 µs/q`) | **1.41× faster** |
| **IOP BASE RS `symbol_at` 2048q (`ell=512, r=64`)** | 16T | **2.964 ms** (`1.45 µs/q`) | 3.967 ms (`1.94 µs/q`) | **1.34× faster** |
| **IOP FOLD `2^14` `Ext3` table (14 rounds)** | 1T | 0.584 ms (`583.6 µs`) | 0.537 ms (`536.9 µs`) | **0.92×** |
| **Fiat-Shamir `Chain::draw_words` 262k (2 MB)** | 1T | 6.435 ms (`325.9 MB/s`) | 5.158 ms (`406.5 MB/s`) | **0.80×** |
| **Fiat-Shamir `Chain::draw_words` 262k (2 MB)** | 16T | 2.700 ms (`776.7 MB/s`) | 0.967 ms (`2,168.9 MB/s`) | 0.36× (`std::thread::scope` vs persistent pool) |
| **Merkle `read_opening + check_opening` (`4k/w32/256q`)** | 1T | 0.457 ms (`457.2 µs`) | 0.376 ms (`375.7 µs`) | **0.82×** |
| **Merkle `read_opening + check_opening` (`4k/w32/256q`)** | 16T | **0.440 ms** (`440.1 µs`) | 2.714 ms (`2,713.6 µs`) | **6.17× faster** (adaptive threshold) |
| **Proof-Frame `layout_read` (27 KB real `layout.txt`)** | 1T | **0.126 ms** (`125.9 µs`) | 0.628 ms (`627.9 µs`) | **4.99× faster** |
| **`KVPRV002` 8-turn LSM verify (7 `prefEval` + 8 `kv_out` + 7 merges)** | 1T | **6.399 ms/session** (`799.8 µs/turn`) | 7.982 ms/session (`997.8 µs/turn`) | **1.25× faster** |
| **`KVPRV002` 8-turn LSM verify (16 parallel sessions)** | 16T | **1.715 ms/session** (`214.4 µs/turn`) | 2.496 ms/session (`312.0 µs/turn`) | **1.46× faster** (3.73× scaling) |
| **Real `examples/accepted-proof/` Plan + Key + ID + Header** | 1T | **1.372 ms** (`1,372.2 µs`, incl. 2× `AFork::shape()`) | 1.569 ms (`1,569.4 µs`, frame+ID only) | **1.14× faster** |
| **Real `examples/accepted-proof/` Plan + Key + ID + Header** | 16T | **1.037 ms/req** (incl. full `AFork::shape()`) | 0.367 ms/req (frame+ID only) | 0.35× (Rust also computes `Tt` + `N1..N9`) |

### 2. Full Rust Verifier Primitives (End-to-End Turn & Proof Verification)

| Verifier Operation | Threads | Latency |
|---|---:|---:|
| **Merkle 16k multiproof (256 queries)** | 1T / 16T (16 trees) | **298.0 µs/tree** / **133.1 µs/tree** |
| **Merkle 64k multiproof (512 queries)** | 1T / 16T (16 trees) | **795.4 µs/tree** / **178.5 µs/tree** (4.46× scaling) |
| **IOP `verify_base_case` 2048q (main + mask rows)** | 1T / 16T | **13.159 ms** / **3.760 ms** (3.50× scaling) |
| **IOP `FoldVerifierRounds` (14 rounds)** | 1T | **0.804 µs/proof** (`803.6 ns/proof`) |
| **4-round Sumcheck verify (incl. BLAKE2b Fiat-Shamir)** | 1T | **5.197 µs/proof** |
| **`KVPRV001` parse + 4-turn chain verify** | 1T | **46.08 µs/chain** (`11.52 µs/turn`) |
| **2-tier PQ PKI Trust Chain (`Root CA → ProviderCert → ModelManifest`)** | 1T | **254.8 µs/chain** (`0.255 ms/chain`) |
| **Agentic `InputReceipt` (`pq_hash_sig`, Merkle-WOTS+)** | 1T | **119.4 µs/turn** |
| **Agentic `InputReceipt` (`blake2b_mac`)** | 1T | **1.324 µs/turn** |

> **Why Rust beats C++ on IOP BASE RS queries (1.41× 1T / 1.34× 16T):** `RsCode::symbol_at_ext3` evaluates `sum_j c[j] * z^j` via zero-allocation 4-way unrolled Horner with `Ext3::mul_fp` (3 `Fp` muls per term), eliminating the heap `std::vector` allocation and `log(ell)` folding passes in C++ `blocks/field/mle.h::product_dot` while remaining 100% bit-for-bit identical in exact Goldilocks arithmetic.

## Shipped Modules (Phase 1 + Phase 2A + Phase 2B + Phase 3)

All modules are differentially tested bit-for-bit against C++ (`blocks/`), CUDA (`sm_89`), Lean 4 (`KVProve/`), Python (`kv-prove/harness/`), and the real `examples/accepted-proof/` proof/key/config files with exhaustive adversarial 1-bit tamper controls:

| Module | Scope | Reference Parity |
|---|---|---|
| `field.rs` | Goldilocks `Fp` ($p = 2^{64} - 2^{32} + 1$), cubic extension `Ext3` ($F_p[X]/(X^3 - 2)$), `eval_mle`, degree-2 `sumcheck_round_poly` & `verify_sumcheck` | `blocks/field/gl64.h`, `blocks/field/field.h`, `lean/OnBytes/Field/Ext.lean`, `kv-prove/KVProve/Sumcheck.lean` |
| `blake2b.rs` | Pure-Rust RFC 7693 BLAKE2b-256 (unkeyed, keyed MAC, personalized/salted) + unrolled `compress_f`, 2-way `compress_f_x2`, 4-way `compress_f_x4` | `blocks/hash/blake2b_f.h`, `blocks/frame/kv_checkpoint.h`, `lean/Fmt/Blake2bFast.lean` |
| `chain.rs` | FlashProve tweaked BLAKE2b-256 (`Domain`, `Tag`, `Hasher`, `run_value`, `vertex`/`vertex_x2`, `leaf`/`leaf_x2`), Fiat-Shamir `Chain` (`FirstQuery`, `ChainKind`, `draw_words`, `draw_words_parallel`, `draw_fp`, `draw_ext3`, `draw_ext3_nonzero`, `draw_position`, `draw_trits`, PoW `step`/`search_nonce`, `record_seeds`), exact `q_V` compression counting (`hash_calls_counted`) | `blocks/hash/hash.h`, `blocks/chain/chain.h`, `blocks/chain/rounds.h` |
| `opening.rs` | FlashProve compressed Merkle opening reader & verifier (`PositionList`, `TreeShape`, `TreeValues` cross-opening clash detection, `tree_check`, `OracleTreeShape`, `Opening`, `read_opening`, `read_opening_parallel`, `check_opening`, `check_opening_parallel`, `FlashMerkleTree`) with 2-way `compress_f_x2` batching | `blocks/tree/positions.h`, `blocks/tree/tree.h`, `blocks/tree/opening.h` |
| `frame.rs` | Canonical little-endian `Reader`/`Writer`, format version (`H821`), file headers (`TAG_KEY`/`TAG_ENTRY`/`TAG_PROOF`, `read_proof_header`, `read_key_table_unproved`), `configuration_digest`, `index_name`, `published_id` (verified bit-for-bit against `examples/accepted-proof/ID.txt`), `layout_read` (`layout.txt`), and smallness packing/tie (`ShP`, `PlaceF`, `same_place_f`, `tie_left`, `tie_right`, `eq_plain_f`) | `blocks/iop/message.h`, `blocks/frame/version.h`, `blocks/frame/heads.h`, `blocks/frame/req_frame.h`, `blocks/iop/foldeq.h`, `verifier/src/vf_smallness_packing.h` |
| `kv_blinded.rs` | `KVPRV002` blinded ZK-RS KV commitment & binary LSM re-blinding verifier (`r_l = (2^l + 2) * q`, 12-bit clamping, salted BLAKE2b Merkle openings, blinded `prefEval`, algebraic `kv_out` binding, 8-turn LSM carry-chain merge verification, `KVPRV002`/`KVPRF002` binary wire codecs, 0 B clear KV) | `blocks/frame/kv_blinded_commit.h`, `blocks/frame/kv_lsm_reblind.h`, `blocks/frame/tests/kv_blinded_test.cpp` |
| `verifier_segments.rs` | Attention subproof shape (`AFork::shape()`, Bet-4 `NAs_eff` auto-partitioning `<= KCAP`, `wd=4` 4-byte softmax remainders up to `T_kv = 524,288`, `N1..N9` no-overflow checks), subproof segment equation assembly (`SegmentState`, `t2AddN`/`t2AddP`/`t2Batch`/`t2Lin`/`door_h`, `EqRun`, `row_weights`), and `policy.txt` + `layout.txt` `-plan accounting` verification | `verifier/src/vf_attention_shape.h`, `verifier/src/vf_subproof_segment.h`, `blocks/frame/parameters.h`, `verifier/src/cp_verify.cpp` |
| `bin/cp_verify_rs.rs` | Standalone `std` CLI verifier binary for real FlashProve proofs (`example.proof` + `key.bin` + `config/` + `ID.txt`) and `KVPRV002`/`KVPRF002` blinded checkpoints & turn proofs with exact timing & `q_V` hash counts | `verifier/src/cp_verify.cpp` |
| `transcript.rs` | Domain-separated BLAKE2b-256 Fiat-Shamir transcript (`KVProve/Init`, `Absorb`, `Chal`, `Next`, `Seal`) | `kv-prove/KVProve/Crypto.lean`, `prover/tests/cuda_lean_diff_vectors.cu` |
| `merkle.rs` | Column-oriented BLAKE2b Merkle tree (`merkle_hash_leaf`, `merkle_hash_node`, 2-way batched `merkle_hash_node_x2`, flat double-buffered `verify_merkle_multiproof`, subtree-parallel `build_parallel`, `verify_merkle_multiproofs_parallel`, `verify_merkle_paths_parallel`) | `kv-prove/KVProve/Crypto.lean`, `blocks/tree/tree.h` |
| `iop.rs` | Goldilocks coset Reed-Solomon (`RsCode`, `RsEncoder`, `gl64_table`, `gl64_point`, 4-way Horner `symbol_at_fp`/`symbol_at_ext3`), WHIR/IOPP fold algebra (`fold_low_once`, `fold_low`, `pair_products`, `fold_mask_table`, `fold_mask_weights`, `fold_mask_form`), `FoldVerifierRounds`, OOD claim batching (`bat_combine_claims`), and parallel BASE query verification (`verify_base_case`, `verify_base_case_parallel`) | `blocks/code/cosets.h`, `blocks/code/code.h`, `blocks/iop/fold_algebra.h`, `blocks/iop/fold_rounds.h`, `blocks/iop/bat.h`, `blocks/iop/base_case.h` |
| `checkpoint.rs` | `KVPRV001` binary checkpoint parser/serializer, `kv_state_hash`, `FirstQuery` (40B) / `SecondChain` (32B) packing, multi-turn `verify_kv_turn_chain` | `blocks/frame/kv_checkpoint.h`, `prover/prover/service.cuh`, `verifier/src/cp_verify.cpp` |
| `pq_sig.rs` | Post-quantum Merkle-WOTS+ (`pq_hash_sig`, $w=16$, 67 chains, BLAKE2b-256) signature verifier | `kv-prove/harness/crypto_pq_sig.py` |
| `pki.rs` | 2-tier PQ PKI (`RootCATrustStore` $\to$ `ProviderCert` $\to$ `ModelManifest`) + UTC ISO-8601 validity checks + 1-tier `ProviderManifest` | `kv-prove/harness/pq_pki.py`, `kv-prove/harness/tools.py` |
| `receipt.rs` | Agentic harness per-turn `InputReceipt` verifier (`pq_hash_sig` & `blake2b_mac`, args/result/turn-seal binding) | `kv-prove/harness/tools.py`, `kv-prove/KVProve/Protocol.lean` |
| `wasm.rs` | Zero-`unsafe` `wasm32-unknown-unknown` C-ABI exports (`kv_fp_add`, `kv_fp_sub`, `kv_fp_mul`, `kv_fp_inv`) | Browser / WASI hosts |

## Standalone CLI (`cp_verify_rs`)

```bash
cd crates/kv-prove-verify
cargo run --release --bin cp_verify_rs -- \
    --proof ../../examples/accepted-proof/example.proof \
    --key ../../examples/accepted-proof/ivk/key.bin \
    --config ../../examples/accepted-proof/config \
    --id ../../examples/accepted-proof/ID.txt

cargo run --release --bin cp_verify_rs -- --kv-lsm-selftest
```

## Building, Testing & Benchmarking

### Native Tests (Unit + Differential vs. C++/CUDA/Lean/Python + Adversarial Tamper)

```bash
cd crates/kv-prove-verify
cargo test --release
```

### Head-to-Head Rust vs. C++ Benchmarks

```bash
cd crates/kv-prove-verify
RUSTFLAGS="-C target-cpu=native" cargo run --release --example bench_verify

g++ -O3 -march=native -std=c++20 -pthread -DBLK_FIELD=2 -I../../blocks \
    benches/cpp_compare.cpp -o /tmp/cpp_compare
/tmp/cpp_compare --bench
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
cargo build --lib --target wasm32-unknown-unknown --release
ls -lh target/wasm32-unknown-unknown/release/kv_prove_verify.wasm
```

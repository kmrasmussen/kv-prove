// Copyright 2026 KV-Prove Contributors
// SPDX-License-Identifier: Apache-2.0

//! WebAssembly (`wasm32-unknown-unknown`) zero-`unsafe` verifier facade.
//!
//! Because `#![forbid(unsafe_code)]` is enforced crate-wide (including disallowing
//! `#[no_mangle]`), this module provides flat, allocation-minimal entry points ready
//! to be re-exported by a thin `wasm-bindgen` JS/TS wrapper crate.

use crate::checkpoint::parse_kv_checkpoint;
use crate::field::Fp;

/// Goldilocks base-field addition `a + b mod p`.
pub fn kv_fp_add(a: u64, b: u64) -> u64 {
    (Fp::new(a) + Fp::new(b)).value()
}

/// Goldilocks base-field subtraction `a - b mod p`.
pub fn kv_fp_sub(a: u64, b: u64) -> u64 {
    (Fp::new(a) - Fp::new(b)).value()
}

/// Goldilocks base-field multiplication `a * b mod p`.
pub fn kv_fp_mul(a: u64, b: u64) -> u64 {
    (Fp::new(a) * Fp::new(b)).value()
}

/// Goldilocks base-field multiplicative inverse `a^(p - 2) mod p`.
pub fn kv_fp_inv(a: u64) -> u64 {
    Fp::new(a).inv().value()
}

/// Verify a raw `KVPRV001` binary checkpoint buffer, returning `true` iff header,
/// shape, length, and BLAKE2b-256 `H_kv` digest are all valid.
pub fn kv_verify_checkpoint_bytes(bytes: &[u8]) -> bool {
    parse_kv_checkpoint(bytes).is_ok()
}

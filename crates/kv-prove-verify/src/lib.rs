// Copyright 2026 KV-Prove Contributors
// SPDX-License-Identifier: Apache-2.0

//! # `kv-prove-verify` (Phase 1)
//!
//! Memory-safe, zero-`unsafe`, `no_std`-compatible Rust + WebAssembly (`wasm32`)
//! verifier foundation for **FlashProve / KV-Prove**:
//!
//! - [`field`]: Goldilocks base field `Fp` (`p = 2^64 - 2^32 + 1`), cubic extension
//!   `Ext3 = Fp[X] / (X^3 - 2)`, multilinear extension `eval_mle`, and degree-2 sumcheck verifier.
//! - [`blake2b`]: Pure-Rust RFC 7693 BLAKE2b-256 (unkeyed, keyed MAC, personalized/salted).
//! - [`transcript`]: Domain-separated BLAKE2b Fiat-Shamir transcript (`KVProve/*`).
//! - [`merkle`]: Column-oriented BLAKE2b Merkle tree inclusion & deduplicated multiproof verifier.
//! - [`checkpoint`]: `KVPRV001` binary checkpoint parser/serializer & `FirstQuery` / `SecondChain`
//!   multi-turn hash-chain verifier.
//! - [`pq_sig`]: Post-quantum Merkle-WOTS+ (`pq_hash_sig`) verifier over BLAKE2b-256.
//! - [`pki`]: 2-tier post-quantum PKI verifier (`Root CA -> ProviderCert -> ModelManifest`).
//! - [`receipt`]: Agentic harness per-turn `InputReceipt` verifier (`pq_hash_sig` and `blake2b_mac`).

#![forbid(unsafe_code)]
#![cfg_attr(not(feature = "std"), no_std)]

extern crate alloc;

pub mod blake2b;
pub mod chain;
pub mod checkpoint;
pub mod field;
pub mod frame;
pub mod hex_util;
pub mod iop;
pub mod kv_blinded;
pub mod merkle;
pub mod opening;
pub mod pki;
pub mod pq_sig;
pub mod receipt;
pub mod transcript;
pub mod verifier_segments;

#[cfg(target_arch = "wasm32")]
pub mod wasm;

#[cfg(test)]
mod unit_tests {
    use super::blake2b::Blake2b256;
    use super::field::{Ext3, Fp, GOLDILOCKS_P};
    use super::hex_util::{canonical_json_str_map, ct_eq, decode_hex, encode_hex};
    use super::pki::parse_utc_iso8601;

    #[test]
    fn fp_signed_and_identities() {
        assert_eq!(Fp::from_i64(0), Fp::ZERO);
        assert_eq!(Fp::from_i64(-1), Fp::new(GOLDILOCKS_P - 1));
        assert_eq!(Fp::from_i64(-42) + Fp::from_i64(42), Fp::ZERO);
        assert_eq!(Fp::ZERO.inv(), Fp::ZERO);
        assert_eq!(Fp::ONE.inv(), Fp::ONE);
        assert_eq!(Fp::from_word(GOLDILOCKS_P), None);
        assert_eq!(Fp::from_word(GOLDILOCKS_P - 1), Some(Fp::new(GOLDILOCKS_P - 1)));
    }

    #[test]
    fn ext3_non_residue_irreducibility_and_inverse() {
        // X^3 == NR = 2 in Ext3
        let x = Ext3::new(Fp::ZERO, Fp::ONE, Fp::ZERO);
        assert_eq!(x * x * x, Ext3::from_fp(Fp::new(2)));
        assert_eq!(Ext3::ZERO.inv(), Ext3::ZERO);
        assert_eq!(Ext3::ONE.inv(), Ext3::ONE);
        assert_eq!(x * x.inv(), Ext3::ONE);
    }

    #[test]
    fn blake2b_rfc7693_empty_vector() {
        // Standard RFC 7693 BLAKE2b-256("") = 0e5751c026e543b2e8ab2eb06099daa1d1e5df47778f7787faab45cdf12fe3a8
        let digest = Blake2b256::digest(b"");
        assert_eq!(
            encode_hex(&digest),
            "0e5751c026e543b2e8ab2eb06099daa1d1e5df47778f7787faab45cdf12fe3a8"
        );
    }

    #[test]
    fn blake2b_streaming_matches_oneshot_multiblock() {
        let data: alloc::vec::Vec<u8> = (0..300u32).map(|i| (i * 31) as u8).collect();
        let oneshot = Blake2b256::digest(&data);
        let mut streaming = Blake2b256::new();
        for chunk in data.chunks(17) {
            streaming.update(chunk);
        }
        assert_eq!(oneshot, streaming.finalize());
    }

    #[test]
    fn utc_iso8601_parser_handles_leap_and_rejects_bad() {
        let t0 = parse_utc_iso8601("1970-01-01T00:00:00Z").unwrap();
        assert_eq!(t0.0, 0);
        let leap = parse_utc_iso8601("2024-02-29T12:00:00Z").unwrap();
        let tz = parse_utc_iso8601("2024-02-29T14:00:00+02:00").unwrap();
        assert_eq!(leap, tz);
        // 2026 is not a leap year
        assert!(parse_utc_iso8601("2026-02-29T00:00:00Z").is_none());
        // Missing timezone rejected
        assert!(parse_utc_iso8601("2026-06-15T12:00:00").is_none());
    }

    #[test]
    fn hex_and_canonical_json_helpers() {
        let raw = [0x00u8, 0xab, 0xcd, 0xef];
        let hex = encode_hex(&raw);
        assert_eq!(hex, "00abcdef");
        assert_eq!(decode_hex(&hex).unwrap(), raw);
        assert!(decode_hex("abc").is_none());
        assert!(decode_hex("zzzz").is_none());
        assert!(ct_eq(&raw, &raw));
        assert!(!ct_eq(&raw, &[0x00, 0xab, 0xcd, 0xee]));

        let json = canonical_json_str_map(&[("a", "1"), ("b", "x\"y")]);
        assert_eq!(json, br#"{"a":"1","b":"x\"y"}"#);
    }
}

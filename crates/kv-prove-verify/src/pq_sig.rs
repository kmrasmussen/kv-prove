// Copyright 2026 KV-Prove Contributors
// SPDX-License-Identifier: Apache-2.0

//! Post-Quantum Hash-Based Signatures (`pq_hash_sig`: Merkle-WOTS+ over BLAKE2b-256).
//!
//! Bit-for-bit parity with `kv-prove/harness/crypto_pq_sig.py`:
//! - RFC 8391 Merkle-WOTS+ design, `n = 32` bytes (128-bit PQ security), `w = 16`
//! - `l1 = 64` message nibbles + `l2 = 3` checksum nibbles = `67` chains
//! - Merkle height `H in [1, 10]`
//! - Public key: 64 bytes (`pub_root[32] || pub_seed[32]`)
//! - Signature: `1 (height) + 4 (leaf_idx u32 LE) + 32 (msg_rand) + (67 + H) * 32` bytes

use alloc::vec::Vec;

use crate::blake2b::Blake2b256;
use crate::hex_util::{ct_eq, decode_hex, decode_hex64};

pub const PQ_SIG_SCHEME_NAME: &str = "pq_hash_sig";

const WOTS_W: u8 = 16;
const WOTS_L1: usize = 64;
const WOTS_L2: usize = 3;
const WOTS_LEN: usize = WOTS_L1 + WOTS_L2; // 67
const HEADER_LEN: usize = 1 + 4 + 32; // 37

const DOM_WOTS_CHAIN: &[u8] = b"KVProve/WOTS+/Chain/v1";
const DOM_WOTS_LEAF: &[u8] = b"KVProve/WOTS+/Leaf/v1";
const DOM_WOTS_NODE: &[u8] = b"KVProve/WOTS+/Node/v1";
const DOM_WOTS_MSG: &[u8] = b"KVProve/WOTS+/Msg/v1";

fn wots_chain(
    val: &[u8; 32],
    start: u8,
    steps: u8,
    pub_seed: &[u8; 32],
    leaf_idx: u32,
    chain_idx: u16,
) -> [u8; 32] {
    let mut out = *val;
    let mut buf = [0u8; 32 + 4 + 2 + 1 + 32];
    buf[0..32].copy_from_slice(pub_seed);
    buf[32..36].copy_from_slice(&leaf_idx.to_le_bytes());
    buf[36..38].copy_from_slice(&chain_idx.to_le_bytes());
    for j in start..(start + steps) {
        buf[38] = j;
        buf[39..71].copy_from_slice(&out);
        out = Blake2b256::domain_u16_keyed(&[], DOM_WOTS_CHAIN, &buf);
    }
    out
}

fn msg_to_base16_with_checksum(digest: &[u8; 32]) -> [u8; WOTS_LEN] {
    let mut nibbles = [0u8; WOTS_LEN];
    let mut csum: u16 = 0;
    for (i, &byte) in digest.iter().enumerate() {
        let hi = (byte >> 4) & 0x0f;
        let lo = byte & 0x0f;
        nibbles[2 * i] = hi;
        nibbles[2 * i + 1] = lo;
        csum += (WOTS_W - 1 - hi) as u16;
        csum += (WOTS_W - 1 - lo) as u16;
    }
    nibbles[64] = ((csum >> 8) & 0x0f) as u8;
    nibbles[65] = ((csum >> 4) & 0x0f) as u8;
    nibbles[66] = (csum & 0x0f) as u8;
    nibbles
}

fn merkle_node_hash(
    pub_seed: &[u8; 32],
    level: u8,
    pos: u32,
    left: &[u8; 32],
    right: &[u8; 32],
) -> [u8; 32] {
    let mut buf = [0u8; 32 + 1 + 4 + 32 + 32];
    buf[0..32].copy_from_slice(pub_seed);
    buf[32] = level;
    buf[33..37].copy_from_slice(&pos.to_le_bytes());
    buf[37..69].copy_from_slice(left);
    buf[69..101].copy_from_slice(right);
    Blake2b256::domain_u16_keyed(&[], DOM_WOTS_NODE, &buf)
}

/// Verify a raw `pq_hash_sig` signature over `message` against a 64-byte public key
/// (`pub_root[32] || pub_seed[32]`).
pub fn pq_verify_bytes(public_key: &[u8; 64], message: &[u8], sig: &[u8]) -> bool {
    let mut pub_root = [0u8; 32];
    let mut pub_seed = [0u8; 32];
    pub_root.copy_from_slice(&public_key[0..32]);
    pub_seed.copy_from_slice(&public_key[32..64]);

    if sig.len() < HEADER_LEN + WOTS_LEN * 32 {
        return false;
    }
    let height = sig[0];
    if !(1..=10).contains(&height) {
        return false;
    }
    let expected_len = HEADER_LEN + (WOTS_LEN + height as usize) * 32;
    if sig.len() != expected_len {
        return false;
    }

    let leaf_idx = u32::from_le_bytes([sig[1], sig[2], sig[3], sig[4]]);
    if leaf_idx >= (1u32 << height) {
        return false;
    }
    let msg_rand = &sig[5..37];

    // msg_digest = _b2b(DOM_WOTS_MSG, pub_seed || leaf_idx || msg_rand || message)
    let mut msg_buf = Vec::with_capacity(32 + 4 + 32 + message.len());
    msg_buf.extend_from_slice(&pub_seed);
    msg_buf.extend_from_slice(&leaf_idx.to_le_bytes());
    msg_buf.extend_from_slice(msg_rand);
    msg_buf.extend_from_slice(message);
    let msg_digest = Blake2b256::domain_u16_keyed(&[], DOM_WOTS_MSG, &msg_buf);
    let digits = msg_to_base16_with_checksum(&msg_digest);

    // Reconstruct all 67 WOTS+ public key chains
    let mut leaf_buf = Vec::with_capacity(32 + 4 + WOTS_LEN * 32);
    leaf_buf.extend_from_slice(&pub_seed);
    leaf_buf.extend_from_slice(&leaf_idx.to_le_bytes());

    let mut offset = HEADER_LEN;
    for (c, &d_val) in digits.iter().enumerate() {
        let mut sig_c = [0u8; 32];
        sig_c.copy_from_slice(&sig[offset..offset + 32]);
        offset += 32;
        let pk_c = wots_chain(&sig_c, d_val, (WOTS_W - 1) - d_val, &pub_seed, leaf_idx, c as u16);
        leaf_buf.extend_from_slice(&pk_c);
    }

    let mut node = Blake2b256::domain_u16_keyed(&[], DOM_WOTS_LEAF, &leaf_buf);

    let mut idx = leaf_idx;
    for lvl in 0..height {
        let mut sib = [0u8; 32];
        sib.copy_from_slice(&sig[offset..offset + 32]);
        offset += 32;
        let (left, right) = if (idx & 1) == 0 {
            (&node, &sib)
        } else {
            (&sib, &node)
        };
        node = merkle_node_hash(&pub_seed, lvl + 1, idx >> 1, left, right);
        idx >>= 1;
    }

    ct_eq(&node, &pub_root)
}

/// Verify a hex-encoded `pq_hash_sig` signature against a 128-char hex public key.
/// Matches `kv-prove/harness/crypto_pq_sig.py::pq_verify_hex`.
pub fn pq_verify_hex(public_key_hex: &str, message: &[u8], signature_hex: &str) -> bool {
    let Some(pk) = decode_hex64(public_key_hex.trim()) else {
        return false;
    };
    let Some(sig) = decode_hex(signature_hex.trim()) else {
        return false;
    };
    pq_verify_bytes(&pk, message, &sig)
}

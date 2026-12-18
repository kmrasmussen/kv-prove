// Copyright 2026 KV-Prove Contributors
// SPDX-License-Identifier: Apache-2.0

//! `KVPRV001` binary KV-cache checkpoint parser/serializer and BLAKE2b-256
//! `FirstQuery` / `SecondChain` hash-chain binding verifier.
//!
//! Bit-for-bit parity with `blocks/frame/kv_checkpoint.h`, `prover/prover/service.cuh`,
//! and `verifier/src/cp_verify.cpp`.

use alloc::string::String;
use alloc::vec::Vec;
use core::fmt;

use crate::blake2b::Blake2b256;
use crate::hex_util::ct_eq;

/// 8-byte magic header for KV-Prove binary checkpoints (`blocks/frame/kv_checkpoint.h`).
pub const KV_CKPT_MAGIC: [u8; 8] = *b"KVPRV001";

/// 17-byte domain separation prefix for `kv_state_hash`.
pub const KV_STATE_DOMAIN: &[u8; 17] = b"kv-prove-state-v1";

/// Header byte size: 8B magic + 16B `(L, dkv, P, reserved=0)` + 32B `H_kv` = 56 bytes.
pub const KV_CKPT_HEADER_BYTES: usize = 8 + 16 + 32;

/// Parsed and BLAKE2b-256 integrity-verified `KVPRV001` KV-cache checkpoint.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KvCheckpoint {
    /// Number of transformer layers `L`.
    pub layers: u32,
    /// KV hidden dimension `dkv`.
    pub dkv: u32,
    /// Prefix sequence length `P` (RoPE position offset for next turn).
    pub prefix_len: u32,
    /// Verified 32-byte BLAKE2b-256 commitment `H_kv`.
    pub h_kv: [u8; 32],
    /// Quantized INT16 K tensor `[L][P][dkv]` in row-major order.
    pub k: Vec<i16>,
    /// Quantized INT16 V tensor `[L][P][dkv]` in row-major order.
    pub v: Vec<i16>,
}

/// Errors returned when parsing or verifying a `KVPRV001` checkpoint or turn chain.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CheckpointError {
    TruncatedHeader,
    BadMagic([u8; 8]),
    ShapeOverflow,
    TruncatedPayload { expected: usize, actual: usize },
    TrailingBytes { expected: usize, actual: usize },
    HashMismatch { expected: [u8; 32], computed: [u8; 32] },
    ShapeMismatch { field: &'static str, expected: u32, actual: u32 },
    ChainLinkBroken { turn: usize, reason: &'static str },
}

impl fmt::Display for CheckpointError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::TruncatedHeader => write!(f, "kv-in truncated header (< 56 bytes)"),
            Self::BadMagic(_) => write!(f, "kv-in bad magic (expected KVPRV001)"),
            Self::ShapeOverflow => write!(f, "kv-in shape L * P * dkv overflow"),
            Self::TruncatedPayload { expected, actual } => {
                write!(f, "kv-in truncated K/V payload: expected {expected} bytes, got {actual}")
            }
            Self::TrailingBytes { expected, actual } => {
                write!(f, "kv-in unexpected trailing bytes: expected {expected}, got {actual}")
            }
            Self::HashMismatch { .. } => {
                write!(f, "kv-in BLAKE2b-256 hash mismatch (corrupted or tampered checkpoint)")
            }
            Self::ShapeMismatch {
                field,
                expected,
                actual,
            } => write!(f, "kv-in shape mismatch on {field}: expected {expected}, got {actual}"),
            Self::ChainLinkBroken { turn, reason } => {
                write!(f, "KV-Prove chain link broken at turn {turn}: {reason}")
            }
        }
    }
}

/// Compute `H_kv = BLAKE2b-256("kv-prove-state-v1" || L || dkv || P || K_le_bytes || V_le_bytes)`,
/// matching `blocks/frame/kv_checkpoint.h::kv_state_hash` bit-for-bit.
pub fn kv_state_hash(layers: u32, dkv: u32, prefix_len: u32, k: &[i16], v: &[i16]) -> [u8; 32] {
    let mut h = Blake2b256::new();
    h.update(KV_STATE_DOMAIN);
    h.update(&layers.to_le_bytes());
    h.update(&dkv.to_le_bytes());
    h.update(&prefix_len.to_le_bytes());
    for &x in k {
        h.update(&x.to_le_bytes());
    }
    for &x in v {
        h.update(&x.to_le_bytes());
    }
    h.finalize()
}

/// Parse and cryptographically verify a `KVPRV001` binary checkpoint from raw bytes.
///
/// Rejects malformed headers, wrong magic, integer overflows, truncated or trailing bytes,
/// and any 1-bit modification to `(L, dkv, P, H_kv, K, V)`.
pub fn parse_kv_checkpoint(bytes: &[u8]) -> Result<KvCheckpoint, CheckpointError> {
    if bytes.len() < KV_CKPT_HEADER_BYTES {
        return Err(CheckpointError::TruncatedHeader);
    }
    let mut magic = [0u8; 8];
    magic.copy_from_slice(&bytes[0..8]);
    if magic != KV_CKPT_MAGIC {
        return Err(CheckpointError::BadMagic(magic));
    }

    let layers = u32::from_le_bytes([bytes[8], bytes[9], bytes[10], bytes[11]]);
    let dkv = u32::from_le_bytes([bytes[12], bytes[13], bytes[14], bytes[15]]);
    let prefix_len = u32::from_le_bytes([bytes[16], bytes[17], bytes[18], bytes[19]]);
    // bytes[20..24] is reserved (0u32 in writer)

    let mut file_hash = [0u8; 32];
    file_hash.copy_from_slice(&bytes[24..56]);

    let n_elems = (layers as usize)
        .checked_mul(prefix_len as usize)
        .and_then(|v| v.checked_mul(dkv as usize))
        .ok_or(CheckpointError::ShapeOverflow)?;
    let tensor_bytes = n_elems
        .checked_mul(2)
        .ok_or(CheckpointError::ShapeOverflow)?;
    let payload_bytes = tensor_bytes
        .checked_mul(2)
        .ok_or(CheckpointError::ShapeOverflow)?;
    let total_expected = KV_CKPT_HEADER_BYTES
        .checked_add(payload_bytes)
        .ok_or(CheckpointError::ShapeOverflow)?;

    if bytes.len() < total_expected {
        return Err(CheckpointError::TruncatedPayload {
            expected: total_expected,
            actual: bytes.len(),
        });
    }
    if bytes.len() > total_expected {
        return Err(CheckpointError::TrailingBytes {
            expected: total_expected,
            actual: bytes.len(),
        });
    }

    let mut k = Vec::with_capacity(n_elems);
    let mut v = Vec::with_capacity(n_elems);
    let k_slice = &bytes[KV_CKPT_HEADER_BYTES..KV_CKPT_HEADER_BYTES + tensor_bytes];
    let v_slice = &bytes[KV_CKPT_HEADER_BYTES + tensor_bytes..total_expected];
    for chunk in k_slice.chunks_exact(2) {
        k.push(i16::from_le_bytes([chunk[0], chunk[1]]));
    }
    for chunk in v_slice.chunks_exact(2) {
        v.push(i16::from_le_bytes([chunk[0], chunk[1]]));
    }

    let computed = kv_state_hash(layers, dkv, prefix_len, &k, &v);
    if !ct_eq(&computed, &file_hash) {
        return Err(CheckpointError::HashMismatch {
            expected: file_hash,
            computed,
        });
    }

    Ok(KvCheckpoint {
        layers,
        dkv,
        prefix_len,
        h_kv: file_hash,
        k,
        v,
    })
}

/// Serialize a `KvCheckpoint` into canonical `KVPRV001` wire bytes, computing `H_kv`.
pub fn serialize_kv_checkpoint(
    layers: u32,
    dkv: u32,
    prefix_len: u32,
    k: &[i16],
    v: &[i16],
) -> Result<(Vec<u8>, [u8; 32]), CheckpointError> {
    let n_elems = (layers as usize)
        .checked_mul(prefix_len as usize)
        .and_then(|x| x.checked_mul(dkv as usize))
        .ok_or(CheckpointError::ShapeOverflow)?;
    if k.len() != n_elems || v.len() != n_elems {
        return Err(CheckpointError::TruncatedPayload {
            expected: n_elems,
            actual: k.len().min(v.len()),
        });
    }
    let h_kv = kv_state_hash(layers, dkv, prefix_len, k, v);
    let mut out = Vec::with_capacity(KV_CKPT_HEADER_BYTES + n_elems * 4);
    out.extend_from_slice(&KV_CKPT_MAGIC);
    out.extend_from_slice(&layers.to_le_bytes());
    out.extend_from_slice(&dkv.to_le_bytes());
    out.extend_from_slice(&prefix_len.to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    out.extend_from_slice(&h_kv);
    for &x in k {
        out.extend_from_slice(&x.to_le_bytes());
    }
    for &x in v {
        out.extend_from_slice(&x.to_le_bytes());
    }
    Ok((out, h_kv))
}

/// Pack the 40-byte `FirstQuery` KV binding (`u64_le(pos_offset) || H_kv_in[32]`),
/// matching `blocks/frame/kv_checkpoint.h::kv_pack_first_bind`.
pub fn kv_pack_first_bind(pos_offset: u64, h_kv_in: &[u8; 32]) -> [u8; 40] {
    let mut out = [0u8; 40];
    out[0..8].copy_from_slice(&pos_offset.to_le_bytes());
    out[8..40].copy_from_slice(h_kv_in);
    out
}

/// Pack the 32-byte `SecondChain` KV binding (`H_kv_out[32]`),
/// matching `blocks/frame/kv_checkpoint.h::kv_pack_second_bind`.
pub fn kv_pack_second_bind(h_kv_out: &[u8; 32]) -> [u8; 32] {
    *h_kv_out
}

/// Unpack a 40-byte `FirstQuery` KV binding into `(pos_offset, H_kv_in)`.
pub fn kv_unpack_first_bind(bind: &[u8; 40]) -> (u64, [u8; 32]) {
    let mut p = [0u8; 8];
    p.copy_from_slice(&bind[0..8]);
    let mut h = [0u8; 32];
    h.copy_from_slice(&bind[8..40]);
    (u64::from_le_bytes(p), h)
}

/// Metadata for a single turn's KV-Prove checkpoint transition `(FirstQuery -> SecondChain)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TurnChainBinding {
    /// Expected RoPE position offset `P_in` bound into `FirstQuery`.
    pub pos_offset: u64,
    /// Number of newly generated tokens `NT` in this turn (`P_out = P_in + NT`).
    pub new_tokens: u64,
    /// 40-byte `FirstQuery` binding (`pos_offset || H_kv_in`).
    pub first_bind: [u8; 40],
    /// 32-byte `SecondChain` binding (`H_kv_out`).
    pub second_bind: [u8; 32],
}

/// Verify a multi-turn KV-Prove hash chain across `turns`:
/// - Turn 0 starts at `pos_offset == 0` with `H_kv_in == [0; 32]` (genesis empty prefix),
/// - Every turn `t` has `first_bind == kv_pack_first_bind(pos_offset, h_kv_in)`,
/// - Every consecutive turn `t -> t + 1` satisfies:
///   - `turns[t+1].pos_offset == turns[t].pos_offset + turns[t].new_tokens`,
///   - `H_kv_in(t + 1) == H_kv_out(t)` (`SecondChain(t) == FirstQuery(t+1).h_kv_in`).
/// - If `final_checkpoint` is provided, verifies its `prefix_len` and `h_kv` match the last turn's `SecondChain`.
pub fn verify_kv_turn_chain(
    turns: &[TurnChainBinding],
    final_checkpoint: Option<&KvCheckpoint>,
) -> Result<[u8; 32], CheckpointError> {
    if turns.is_empty() {
        return Err(CheckpointError::ChainLinkBroken {
            turn: 0,
            reason: "empty turn chain",
        });
    }

    let mut expected_pos: u64 = 0;
    let mut expected_h_in: [u8; 32] = [0u8; 32];

    for (idx, turn) in turns.iter().enumerate() {
        let (bound_pos, bound_h_in) = kv_unpack_first_bind(&turn.first_bind);
        if bound_pos != turn.pos_offset {
            return Err(CheckpointError::ChainLinkBroken {
                turn: idx,
                reason: "FirstQuery pos_offset disagrees with turn metadata",
            });
        }
        if bound_pos != expected_pos {
            return Err(CheckpointError::ChainLinkBroken {
                turn: idx,
                reason: "RoPE pos_offset discontinuity between turns",
            });
        }
        if !ct_eq(&bound_h_in, &expected_h_in) {
            return Err(CheckpointError::ChainLinkBroken {
                turn: idx,
                reason: "FirstQuery H_kv_in does not match previous SecondChain H_kv_out",
            });
        }
        if turn.new_tokens == 0 {
            return Err(CheckpointError::ChainLinkBroken {
                turn: idx,
                reason: "turn must advance by at least 1 token",
            });
        }
        expected_pos = expected_pos
            .checked_add(turn.new_tokens)
            .ok_or(CheckpointError::ShapeOverflow)?;
        expected_h_in = turn.second_bind;
    }

    if let Some(ckpt) = final_checkpoint {
        if ckpt.prefix_len as u64 != expected_pos {
            return Err(CheckpointError::ShapeMismatch {
                field: "prefix_len",
                expected: expected_pos as u32,
                actual: ckpt.prefix_len,
            });
        }
        if !ct_eq(&ckpt.h_kv, &expected_h_in) {
            return Err(CheckpointError::HashMismatch {
                expected: expected_h_in,
                computed: ckpt.h_kv,
            });
        }
    }

    Ok(expected_h_in)
}

/// Format a 32-byte digest as 64 lowercase hex chars (matching `kv_format_hex32`).
pub fn format_hex32(digest: &[u8; 32]) -> String {
    crate::hex_util::encode_hex(digest)
}

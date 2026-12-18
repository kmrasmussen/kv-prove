// Copyright 2026 KV-Prove Contributors
// SPDX-License-Identifier: Apache-2.0

//! Agentic Harness Per-Turn `InputReceipt` Verifier.
//!
//! Bit-for-bit parity with `kv-prove/harness/tools.py` and `kv-prove/KVProve/Protocol.lean`:
//! - `hash_tool_args_from_canonical_json`: `BLAKE2b-256("KVProve/Args", {"args":<canonical>,"tool":"<name>"})`
//! - `hash_result_bytes`: `BLAKE2b-256("KVProve/Result", result_bytes)`
//! - `verify_input_receipt`: supports BOTH `auth_mode == "pq_hash_sig"` (Merkle-WOTS+ PQ public-key)
//!   and `auth_mode == "blake2b_mac"` (symmetric keyed BLAKE2b-256 MAC).

use alloc::string::String;
use alloc::vec::Vec;
use core::fmt;

use crate::blake2b::Blake2b256;
use crate::hex_util::{ct_eq, ct_eq_hex_str, decode_hex, encode_hex, push_json_string};
use crate::pq_sig::{pq_verify_hex, PQ_SIG_SCHEME_NAME};

pub const DOMAIN_ARGS: &[u8] = b"KVProve/Args";
pub const DOMAIN_RESULT: &[u8] = b"KVProve/Result";
pub const DOMAIN_MAC: &[u8] = b"KVProve/MAC";
pub const DOMAIN_RECEIPT_PQ_SIG: &[u8] = b"KVProve/InputReceipt/PQHashSig/v1";

pub const AUTH_MODE_BLAKE2B_MAC: &str = "blake2b_mac";

/// Cryptographic receipt authenticating a tool execution result fed into Turn `t + 1`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InputReceipt {
    pub turn_id: u64,
    pub prev_turn_seal: String,
    pub tool_name: String,
    pub args_hash: String,
    pub result_hash: String,
    pub signer_id: String,
    pub mac: String,
    pub auth_mode: String,
    pub signature_hex: String,
    pub signer_pubkey_hex: String,
}

/// Errors returned by `InputReceipt` verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReceiptError {
    TurnIdMismatch { expected: u64, actual: u64 },
    PrevTurnSealMismatch,
    ToolNameMismatch,
    ArgsHashMismatch,
    ResultHashMismatch,
    MissingMacKey,
    MalformedHexDigest(&'static str),
    MacVerificationFailed,
    MissingSignerPubkey,
    SignerPubkeyMismatch,
    PqSignatureVerificationFailed,
    UnsupportedAuthMode(String),
}

impl fmt::Display for ReceiptError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::TurnIdMismatch { expected, actual } => {
                write!(f, "turn_id mismatch: got {actual}, expected {expected}")
            }
            Self::PrevTurnSealMismatch => write!(f, "prev_turn_seal mismatch"),
            Self::ToolNameMismatch => write!(f, "tool_name mismatch"),
            Self::ArgsHashMismatch => write!(f, "args_hash mismatch"),
            Self::ResultHashMismatch => write!(f, "result_hash mismatch"),
            Self::MissingMacKey => write!(f, "mac_key is required for auth_mode='blake2b_mac'"),
            Self::MalformedHexDigest(field) => write!(f, "malformed hex digest in field: {field}"),
            Self::MacVerificationFailed => write!(f, "BLAKE2b MAC verification failed"),
            Self::MissingSignerPubkey => write!(f, "receipt missing signer_pubkey_hex"),
            Self::SignerPubkeyMismatch => write!(f, "signer_pubkey_hex mismatch"),
            Self::PqSignatureVerificationFailed => {
                write!(f, "pq_hash_sig signature verification failed")
            }
            Self::UnsupportedAuthMode(mode) => write!(f, "unsupported auth_mode: {mode}"),
        }
    }
}

/// Compute `BLAKE2b-256("KVProve/Result", result_bytes)` as lowercase 64-char hex,
/// matching `kv-prove/harness/tools.py::hash_result_bytes`.
pub fn hash_result_bytes(result_bytes: &[u8]) -> String {
    encode_hex(&Blake2b256::domain_u64(DOMAIN_RESULT, result_bytes))
}

/// Compute `BLAKE2b-256("KVProve/Args", canonical({"args":<canonical_args_json>,"tool":<tool_name>}))`
/// as lowercase 64-char hex, matching `kv-prove/harness/tools.py::hash_tool_args`.
///
/// `canonical_args_json` MUST be canonical JSON (sorted keys, `,` and `:` separators, `ensure_ascii=True`).
pub fn hash_tool_args_from_canonical_json(tool_name: &str, canonical_args_json: &str) -> String {
    let mut payload = String::with_capacity(20 + tool_name.len() + canonical_args_json.len());
    payload.push_str("{\"args\":");
    payload.push_str(canonical_args_json);
    payload.push_str(",\"tool\":");
    push_json_string(&mut payload, tool_name);
    payload.push('}');
    encode_hex(&Blake2b256::domain_u64(DOMAIN_ARGS, payload.as_bytes()))
}

fn receipt_mac_message(receipt: &InputReceipt) -> Result<Vec<u8>, ReceiptError> {
    let seal_b = receipt.prev_turn_seal.as_bytes();
    let tool_b = receipt.tool_name.as_bytes();
    let args_b = decode_hex(&receipt.args_hash)
        .ok_or(ReceiptError::MalformedHexDigest("args_hash"))?;
    let res_b = decode_hex(&receipt.result_hash)
        .ok_or(ReceiptError::MalformedHexDigest("result_hash"))?;
    let signer_b = receipt.signer_id.as_bytes();

    let mut out = Vec::with_capacity(
        8 + 8 + seal_b.len() + 8 + tool_b.len() + args_b.len() + res_b.len() + 8 + signer_b.len(),
    );
    out.extend_from_slice(&receipt.turn_id.to_le_bytes());
    out.extend_from_slice(&(seal_b.len() as u64).to_le_bytes());
    out.extend_from_slice(seal_b);
    out.extend_from_slice(&(tool_b.len() as u64).to_le_bytes());
    out.extend_from_slice(tool_b);
    out.extend_from_slice(&args_b);
    out.extend_from_slice(&res_b);
    out.extend_from_slice(&(signer_b.len() as u64).to_le_bytes());
    out.extend_from_slice(signer_b);
    Ok(out)
}

fn receipt_pq_sig_message(receipt: &InputReceipt, norm_pk_hex: &str) -> Result<Vec<u8>, ReceiptError> {
    let body = receipt_mac_message(receipt)?;
    let pk_b = decode_hex(norm_pk_hex)
        .ok_or(ReceiptError::MalformedHexDigest("signer_pubkey_hex"))?;

    let mut out = Vec::with_capacity(8 + DOMAIN_RECEIPT_PQ_SIG.len() + body.len() + 8 + pk_b.len());
    out.extend_from_slice(&(DOMAIN_RECEIPT_PQ_SIG.len() as u64).to_le_bytes());
    out.extend_from_slice(DOMAIN_RECEIPT_PQ_SIG);
    out.extend_from_slice(&body);
    out.extend_from_slice(&(pk_b.len() as u64).to_le_bytes());
    out.extend_from_slice(&pk_b);
    Ok(out)
}

/// Verify an `InputReceipt` (`pq_hash_sig` or `blake2b_mac`) and its binding to
/// `(expected_turn_id, expected_prev_turn_seal, expected_tool_name, expected_args_hash, result_bytes)`.
#[allow(clippy::too_many_arguments)]
pub fn verify_input_receipt(
    receipt: &InputReceipt,
    expected_turn_id: u64,
    expected_prev_turn_seal: &str,
    expected_tool_name: &str,
    expected_args_hash: &str,
    result_bytes: &[u8],
    mac_key: Option<&[u8]>,
    expected_pubkey_hex: Option<&str>,
) -> Result<(), ReceiptError> {
    if receipt.turn_id != expected_turn_id {
        return Err(ReceiptError::TurnIdMismatch {
            expected: expected_turn_id,
            actual: receipt.turn_id,
        });
    }
    if !ct_eq(
        receipt.prev_turn_seal.as_bytes(),
        expected_prev_turn_seal.as_bytes(),
    ) {
        return Err(ReceiptError::PrevTurnSealMismatch);
    }
    if receipt.tool_name != expected_tool_name {
        return Err(ReceiptError::ToolNameMismatch);
    }
    if !ct_eq_hex_str(&receipt.args_hash, expected_args_hash) {
        return Err(ReceiptError::ArgsHashMismatch);
    }
    let expected_result_hash = hash_result_bytes(result_bytes);
    if !ct_eq_hex_str(&receipt.result_hash, &expected_result_hash) {
        return Err(ReceiptError::ResultHashMismatch);
    }

    if receipt.auth_mode == AUTH_MODE_BLAKE2B_MAC {
        let key = mac_key.ok_or(ReceiptError::MissingMacKey)?;
        let msg = receipt_mac_message(receipt)?;
        let expected_mac = encode_hex(&Blake2b256::keyed_mac_u64(key, DOMAIN_MAC, &msg));
        if !ct_eq_hex_str(&receipt.mac, &expected_mac) {
            return Err(ReceiptError::MacVerificationFailed);
        }
        return Ok(());
    }

    if receipt.auth_mode == PQ_SIG_SCHEME_NAME {
        if receipt.signer_pubkey_hex.is_empty() {
            return Err(ReceiptError::MissingSignerPubkey);
        }
        let norm_receipt_pk = receipt.signer_pubkey_hex.to_ascii_lowercase();
        let verify_pk = if let Some(exp) = expected_pubkey_hex {
            if !ct_eq_hex_str(&norm_receipt_pk, exp) {
                return Err(ReceiptError::SignerPubkeyMismatch);
            }
            exp.to_ascii_lowercase()
        } else {
            norm_receipt_pk.clone()
        };
        let msg = receipt_pq_sig_message(receipt, &norm_receipt_pk)?;
        if !pq_verify_hex(&verify_pk, &msg, &receipt.signature_hex) {
            return Err(ReceiptError::PqSignatureVerificationFailed);
        }
        return Ok(());
    }

    Err(ReceiptError::UnsupportedAuthMode(receipt.auth_mode.clone()))
}

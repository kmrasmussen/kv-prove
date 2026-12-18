// Copyright 2026 KV-Prove Contributors
// SPDX-License-Identifier: Apache-2.0

//! 2-Tier Post-Quantum Hash-Based PKI / CA Trust Chain Verifier.
//!
//! Bit-for-bit parity with `kv-prove/harness/pq_pki.py` and `kv-prove/harness/tools.py`:
//! - **Tier 0**: Client-pinned `RootCATrustStore` (`ca_id -> 64-byte pq_hash_sig pubkey`)
//! - **Tier 1**: `ProviderCert` signed by Root CA (`KVProve/PKI/ProviderCert/PQ/v1`), with UTC validity window check
//! - **Tier 2**: `ModelManifest` signed by Provider (`KVProve/PKI/ModelManifest/PQ/v1`), binding
//!   `(model_id, weight_merkle_root, policy_hash, provider_id, issued_at)`
//! - Also verifies legacy 1-tier `ProviderManifest` (`KVProve/ProviderManifest/PQ/v1`).

use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec::Vec;
use core::fmt;

use crate::hex_util::{canonical_json_str_map, ct_eq_hex_str, decode_hex64};
use crate::pq_sig::{pq_verify_hex, PQ_SIG_SCHEME_NAME};

pub const DOMAIN_PROVIDER_CERT: &[u8] = b"KVProve/PKI/ProviderCert/PQ/v1";
pub const DOMAIN_MODEL_MANIFEST: &[u8] = b"KVProve/PKI/ModelManifest/PQ/v1";
pub const DOMAIN_PROVIDER_MANIFEST: &[u8] = b"KVProve/ProviderManifest/PQ/v1";

/// Civil UTC timestamp in Unix seconds (used for `ProviderCert` validity window checks).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct UtcTimestamp(pub i64);

fn is_leap_year(y: i64) -> bool {
    (y % 4 == 0 && y % 100 != 0) || (y % 400 == 0)
}

fn days_in_month(y: i64, m: u32) -> u32 {
    match m {
        1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,
        4 | 6 | 9 | 11 => 30,
        2 => {
            if is_leap_year(y) {
                29
            } else {
                28
            }
        }
        _ => 0,
    }
}

/// Howard Hinnant's civil-from-days inverse: days since 1970-01-01 (Gregorian proleptic).
fn days_from_civil(y: i64, m: u32, d: u32) -> i64 {
    let y = if m <= 2 { y - 1 } else { y };
    let era = y.div_euclid(400);
    let yoe = (y - era * 400) as u64; // [0, 399]
    let mp = if m > 2 { m - 3 } else { m + 9 } as u64; // [0, 11]
    let doy = (153 * mp + 2) / 5 + (d as u64) - 1; // [0, 365]
    let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy; // [0, 146096]
    era * 146097 + (doe as i64) - 719468
}

fn parse_uint(s: &str) -> Option<u32> {
    if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    s.parse::<u32>().ok()
}

/// Parse an ISO-8601 / RFC 3339 UTC timestamp (`YYYY-MM-DDTHH:MM:SSZ` or `...±HH:MM`,
/// optional fractional seconds) into `UtcTimestamp` (Unix seconds).
pub fn parse_utc_iso8601(ts: &str) -> Option<UtcTimestamp> {
    let s = ts.trim();
    if s.len() < 20 {
        return None;
    }
    let b = s.as_bytes();
    if b[4] != b'-' || b[7] != b'-' || (b[10] != b'T' && b[10] != b't') || b[13] != b':' || b[16] != b':' {
        return None;
    }
    let year = parse_uint(&s[0..4])? as i64;
    let month = parse_uint(&s[5..7])?;
    let day = parse_uint(&s[8..10])?;
    let hour = parse_uint(&s[11..13])?;
    let minute = parse_uint(&s[14..16])?;
    let second = parse_uint(&s[17..19])?;

    if !(1..=12).contains(&month) || day == 0 || day > days_in_month(year, month) {
        return None;
    }
    if hour > 23 || minute > 59 || second > 59 {
        return None;
    }

    let mut rest = &s[19..];
    // Skip optional fractional seconds `.123456`
    if let Some(after_dot) = rest.strip_prefix('.') {
        let digits = after_dot.bytes().take_while(|c| c.is_ascii_digit()).count();
        if digits == 0 {
            return None;
        }
        rest = &after_dot[digits..];
    }

    // Timezone suffix MUST be present (`Z`, `z`, `+HH:MM`, or `-HH:MM`)
    let tz_offset_secs: i64 = if rest == "Z" || rest == "z" {
        0
    } else if rest.len() == 6 && (rest.starts_with('+') || rest.starts_with('-')) && rest.as_bytes()[3] == b':' {
        let sign: i64 = if rest.starts_with('+') { 1 } else { -1 };
        let tz_h = parse_uint(&rest[1..3])? as i64;
        let tz_m = parse_uint(&rest[4..6])? as i64;
        if tz_h > 23 || tz_m > 59 {
            return None;
        }
        sign * (tz_h * 3600 + tz_m * 60)
    } else {
        return None;
    };

    let days = days_from_civil(year, month, day);
    let secs = days * 86400 + (hour as i64) * 3600 + (minute as i64) * 60 + (second as i64) - tz_offset_secs;
    Some(UtcTimestamp(secs))
}

/// Errors returned by 2-tier PQ PKI verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PkiError {
    UnsupportedScheme(String),
    MissingField(&'static str),
    UntrustedRootCa(String),
    InvalidTimestamp(String),
    InvalidValidityWindow,
    CertNotYetValid,
    CertExpired,
    ProviderCertSignatureInvalid,
    ProviderIdMismatch,
    ModelIdMismatch,
    PolicyHashMismatch,
    ModelManifestSignatureInvalid,
    PubkeyMismatch,
    WeightRootMismatch,
    ConfigHashMismatch,
    ProviderManifestSignatureInvalid,
    InvalidRootCaKey(String),
}

impl fmt::Display for PkiError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnsupportedScheme(s) => write!(f, "unsupported sig_scheme: {s}"),
            Self::MissingField(field) => write!(f, "missing required field: {field}"),
            Self::UntrustedRootCa(id) => write!(f, "untrusted Root CA: {id}"),
            Self::InvalidTimestamp(ts) => write!(f, "invalid UTC ISO-8601 timestamp: {ts}"),
            Self::InvalidValidityWindow => write!(f, "invalid validity window: valid_until <= valid_from"),
            Self::CertNotYetValid => write!(f, "ProviderCert is not yet valid"),
            Self::CertExpired => write!(f, "ProviderCert has expired"),
            Self::ProviderCertSignatureInvalid => write!(f, "ProviderCert CA pq_hash_sig verification failed"),
            Self::ProviderIdMismatch => write!(f, "ModelManifest provider_id != ProviderCert provider_id"),
            Self::ModelIdMismatch => write!(f, "ModelManifest model_id mismatch"),
            Self::PolicyHashMismatch => write!(f, "ModelManifest policy_hash mismatch"),
            Self::ModelManifestSignatureInvalid => write!(f, "ModelManifest provider pq_hash_sig verification failed"),
            Self::PubkeyMismatch => write!(f, "provider_pubkey_hex mismatch"),
            Self::WeightRootMismatch => write!(f, "weight_root mismatch"),
            Self::ConfigHashMismatch => write!(f, "config_hash mismatch"),
            Self::ProviderManifestSignatureInvalid => write!(f, "ProviderManifest pq_hash_sig verification failed"),
            Self::InvalidRootCaKey(msg) => write!(f, "invalid Root CA key: {msg}"),
        }
    }
}

/// Tier 0: Client-pinned Root CA trust store (`ca_id -> lowercase 128-char hex pubkey`).
#[derive(Clone, Debug, Default)]
pub struct RootCATrustStore {
    cas: BTreeMap<String, String>,
}

impl RootCATrustStore {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn add_root_ca(&mut self, ca_id: &str, ca_pq_pubkey_hex: &str) -> Result<(), PkiError> {
        if ca_id.is_empty() {
            return Err(PkiError::InvalidRootCaKey("ca_id must be non-empty".to_string()));
        }
        let norm = ca_pq_pubkey_hex.trim().to_ascii_lowercase();
        if norm.len() != 128 || decode_hex64(&norm).is_none() {
            return Err(PkiError::InvalidRootCaKey(format!(
                "Root CA pq_hash_sig public key must be 64 bytes (128 hex), got {} chars",
                norm.len()
            )));
        }
        self.cas.insert(ca_id.to_string(), norm);
        Ok(())
    }

    pub fn get_ca_pubkey(&self, ca_id: &str) -> Option<&str> {
        self.cas.get(ca_id).map(String::as_str)
    }

    pub fn has_ca(&self, ca_id: &str) -> bool {
        self.cas.contains_key(ca_id)
    }
}

/// Tier 1: Root-CA-signed provider certificate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProviderCert {
    pub ca_id: String,
    pub provider_id: String,
    pub provider_pq_pubkey: String,
    pub valid_from: String,
    pub valid_until: String,
    pub ca_signature: String,
    pub sig_scheme: String,
}

/// Tier 2: Provider-signed model manifest binding `model_id` to `weight_merkle_root` (`C_M`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModelManifest {
    pub model_id: String,
    pub weight_merkle_root: String,
    pub policy_hash: String,
    pub provider_id: String,
    pub provider_signature: String,
    pub issued_at: String,
    pub sig_scheme: String,
}

/// 1-tier `ProviderManifest` (from `kv-prove/harness/tools.py`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProviderManifest {
    pub model_id: String,
    pub weight_root: String,
    pub config_hash: String,
    pub provider_pubkey_hex: String,
    pub issued_at: String,
    pub signature_hex: String,
    pub sig_scheme: String,
}

/// Construct the exact signing message for `ProviderCert` matching `pq_pki.py::_provider_cert_signing_message`.
pub fn provider_cert_signing_message(cert: &ProviderCert) -> Vec<u8> {
    let pk_lower = cert.provider_pq_pubkey.to_ascii_lowercase();
    let payload = canonical_json_str_map(&[
        ("ca_id", &cert.ca_id),
        ("provider_id", &cert.provider_id),
        ("provider_pq_pubkey", &pk_lower),
        ("sig_scheme", &cert.sig_scheme),
        ("valid_from", &cert.valid_from),
        ("valid_until", &cert.valid_until),
    ]);
    let mut out = Vec::with_capacity(8 + DOMAIN_PROVIDER_CERT.len() + payload.len());
    out.extend_from_slice(&(DOMAIN_PROVIDER_CERT.len() as u64).to_le_bytes());
    out.extend_from_slice(DOMAIN_PROVIDER_CERT);
    out.extend_from_slice(&payload);
    out
}

/// Construct the exact signing message for `ModelManifest` matching `pq_pki.py::_model_manifest_signing_message`.
pub fn model_manifest_signing_message(manifest: &ModelManifest) -> Vec<u8> {
    let root_lower = manifest.weight_merkle_root.to_ascii_lowercase();
    let policy_lower = manifest.policy_hash.to_ascii_lowercase();
    let payload = canonical_json_str_map(&[
        ("issued_at", &manifest.issued_at),
        ("model_id", &manifest.model_id),
        ("policy_hash", &policy_lower),
        ("provider_id", &manifest.provider_id),
        ("sig_scheme", &manifest.sig_scheme),
        ("weight_merkle_root", &root_lower),
    ]);
    let mut out = Vec::with_capacity(8 + DOMAIN_MODEL_MANIFEST.len() + payload.len());
    out.extend_from_slice(&(DOMAIN_MODEL_MANIFEST.len() as u64).to_le_bytes());
    out.extend_from_slice(DOMAIN_MODEL_MANIFEST);
    out.extend_from_slice(&payload);
    out
}

/// Construct the exact signing message for `ProviderManifest` matching `tools.py::_provider_manifest_signing_message`.
pub fn provider_manifest_signing_message(manifest: &ProviderManifest) -> Vec<u8> {
    let pk_lower = manifest.provider_pubkey_hex.to_ascii_lowercase();
    let payload = canonical_json_str_map(&[
        ("config_hash", &manifest.config_hash),
        ("issued_at", &manifest.issued_at),
        ("model_id", &manifest.model_id),
        ("provider_pubkey_hex", &pk_lower),
        ("sig_scheme", &manifest.sig_scheme),
        ("weight_root", &manifest.weight_root),
    ]);
    let mut out = Vec::with_capacity(8 + DOMAIN_PROVIDER_MANIFEST.len() + payload.len());
    out.extend_from_slice(&(DOMAIN_PROVIDER_MANIFEST.len() as u64).to_le_bytes());
    out.extend_from_slice(DOMAIN_PROVIDER_MANIFEST);
    out.extend_from_slice(&payload);
    out
}

/// Verify a Tier-1 `ProviderCert` against the client's pinned `RootCATrustStore` at `now_utc`.
pub fn verify_provider_cert(
    cert: &ProviderCert,
    trust_store: &RootCATrustStore,
    now_utc: UtcTimestamp,
) -> Result<(), PkiError> {
    if cert.sig_scheme != PQ_SIG_SCHEME_NAME {
        return Err(PkiError::UnsupportedScheme(cert.sig_scheme.clone()));
    }
    if cert.provider_id.is_empty() {
        return Err(PkiError::MissingField("provider_id"));
    }
    let ca_pubkey = trust_store
        .get_ca_pubkey(&cert.ca_id)
        .ok_or_else(|| PkiError::UntrustedRootCa(cert.ca_id.clone()))?;

    let t_from = parse_utc_iso8601(&cert.valid_from)
        .ok_or_else(|| PkiError::InvalidTimestamp(cert.valid_from.clone()))?;
    let t_until = parse_utc_iso8601(&cert.valid_until)
        .ok_or_else(|| PkiError::InvalidTimestamp(cert.valid_until.clone()))?;
    if t_until <= t_from {
        return Err(PkiError::InvalidValidityWindow);
    }
    if now_utc < t_from {
        return Err(PkiError::CertNotYetValid);
    }
    if now_utc > t_until {
        return Err(PkiError::CertExpired);
    }

    let msg = provider_cert_signing_message(cert);
    if !pq_verify_hex(ca_pubkey, &msg, &cert.ca_signature) {
        return Err(PkiError::ProviderCertSignatureInvalid);
    }
    Ok(())
}

/// Verify a Tier-2 `ModelManifest` against an already-verified `ProviderCert`.
pub fn verify_model_manifest(
    manifest: &ModelManifest,
    provider_cert: &ProviderCert,
    expected_model_id: Option<&str>,
    expected_policy_hash: Option<&str>,
) -> Result<(), PkiError> {
    if manifest.sig_scheme != PQ_SIG_SCHEME_NAME {
        return Err(PkiError::UnsupportedScheme(manifest.sig_scheme.clone()));
    }
    if manifest.weight_merkle_root.is_empty() {
        return Err(PkiError::MissingField("weight_merkle_root"));
    }
    if manifest.provider_id != provider_cert.provider_id {
        return Err(PkiError::ProviderIdMismatch);
    }
    if let Some(expected) = expected_model_id {
        if manifest.model_id != expected {
            return Err(PkiError::ModelIdMismatch);
        }
    }
    if let Some(expected) = expected_policy_hash {
        if !ct_eq_hex_str(&manifest.policy_hash, expected) {
            return Err(PkiError::PolicyHashMismatch);
        }
    }

    let msg = model_manifest_signing_message(manifest);
    if !pq_verify_hex(
        &provider_cert.provider_pq_pubkey,
        &msg,
        &manifest.provider_signature,
    ) {
        return Err(PkiError::ModelManifestSignatureInvalid);
    }
    Ok(())
}

/// Verify the full 2-tier post-quantum chain: `Root CA -> ProviderCert -> ModelManifest`.
pub fn verify_trust_chain(
    provider_cert: &ProviderCert,
    model_manifest: &ModelManifest,
    trust_store: &RootCATrustStore,
    now_utc: UtcTimestamp,
    expected_model_id: Option<&str>,
    expected_policy_hash: Option<&str>,
) -> Result<(), PkiError> {
    verify_provider_cert(provider_cert, trust_store, now_utc)?;
    verify_model_manifest(
        model_manifest,
        provider_cert,
        expected_model_id,
        expected_policy_hash,
    )?;
    Ok(())
}

/// Verify a 1-tier `ProviderManifest` against `expected_weight_root` and `expected_pubkey_hex`.
pub fn verify_provider_manifest(
    manifest: &ProviderManifest,
    expected_weight_root: &str,
    expected_pubkey_hex: &str,
    expected_model_id: Option<&str>,
    expected_config_hash: Option<&str>,
) -> Result<(), PkiError> {
    if manifest.sig_scheme != PQ_SIG_SCHEME_NAME {
        return Err(PkiError::UnsupportedScheme(manifest.sig_scheme.clone()));
    }
    if expected_weight_root.is_empty() {
        return Err(PkiError::MissingField("expected_weight_root"));
    }
    if expected_pubkey_hex.is_empty() {
        return Err(PkiError::MissingField("expected_pubkey_hex"));
    }
    if !ct_eq_hex_str(&manifest.provider_pubkey_hex, expected_pubkey_hex) {
        return Err(PkiError::PubkeyMismatch);
    }
    if !ct_eq_hex_str(&manifest.weight_root, expected_weight_root) {
        return Err(PkiError::WeightRootMismatch);
    }
    if let Some(expected) = expected_model_id {
        if manifest.model_id != expected {
            return Err(PkiError::ModelIdMismatch);
        }
    }
    if let Some(expected) = expected_config_hash {
        if !ct_eq_hex_str(&manifest.config_hash, expected) {
            return Err(PkiError::ConfigHashMismatch);
        }
    }
    let msg = provider_manifest_signing_message(manifest);
    if !pq_verify_hex(expected_pubkey_hex, &msg, &manifest.signature_hex) {
        return Err(PkiError::ProviderManifestSignatureInvalid);
    }
    Ok(())
}

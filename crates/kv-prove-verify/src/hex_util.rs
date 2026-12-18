// Copyright 2026 KV-Prove Contributors
// SPDX-License-Identifier: Apache-2.0

//! Hex encoding/decoding, constant-time comparison, and canonical JSON helpers.

use alloc::string::String;
use alloc::vec::Vec;

const HEX_LOWER: &[u8; 16] = b"0123456789abcdef";

/// Encode a byte slice as a lowercase hexadecimal string.
pub fn encode_hex(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX_LOWER[(b >> 4) as usize] as char);
        out.push(HEX_LOWER[(b & 0x0f) as usize] as char);
    }
    out
}

/// Decode a single ASCII hex nibble into `0..=15`.
#[inline]
fn hex_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

/// Decode a hexadecimal string (even length, ASCII hex digits) into bytes.
pub fn decode_hex(s: &str) -> Option<Vec<u8>> {
    let bytes = s.as_bytes();
    if bytes.len() % 2 != 0 {
        return None;
    }
    let mut out = Vec::with_capacity(bytes.len() / 2);
    for pair in bytes.chunks_exact(2) {
        let hi = hex_nibble(pair[0])?;
        let lo = hex_nibble(pair[1])?;
        out.push((hi << 4) | lo);
    }
    Some(out)
}

/// Decode a 64-character hex string into a 32-byte array.
pub fn decode_hex32(s: &str) -> Option<[u8; 32]> {
    let v = decode_hex(s)?;
    if v.len() != 32 {
        return None;
    }
    let mut arr = [0u8; 32];
    arr.copy_from_slice(&v);
    Some(arr)
}

/// Decode a 128-character hex string into a 64-byte array.
pub fn decode_hex64(s: &str) -> Option<[u8; 64]> {
    let v = decode_hex(s)?;
    if v.len() != 64 {
        return None;
    }
    let mut arr = [0u8; 64];
    arr.copy_from_slice(&v);
    Some(arr)
}

/// Constant-time byte-slice equality check (prevents timing side-channels on MACs/digests).
#[inline]
pub fn ct_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut diff: u8 = 0;
    for (&x, &y) in a.iter().zip(b.iter()) {
        diff |= x ^ y;
    }
    diff == 0
}

/// Constant-time ASCII case-insensitive hex string equality check.
#[inline]
pub fn ct_eq_hex_str(a: &str, b: &str) -> bool {
    let ab = a.as_bytes();
    let bb = b.as_bytes();
    if ab.len() != bb.len() {
        return false;
    }
    let mut diff: u8 = 0;
    for (&x, &y) in ab.iter().zip(bb.iter()) {
        diff |= x.to_ascii_lowercase() ^ y.to_ascii_lowercase();
    }
    diff == 0
}

/// Write a JSON-escaped ASCII string matching Python's
/// `json.dumps(s, ensure_ascii=True)`.
pub fn push_json_string(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\x08' => out.push_str("\\b"),
            '\x0c' => out.push_str("\\f"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let code = c as u32;
                out.push_str("\\u00");
                out.push(HEX_LOWER[((code >> 4) & 0xf) as usize] as char);
                out.push(HEX_LOWER[(code & 0xf) as usize] as char);
            }
            c if c.is_ascii() => out.push(c),
            c => {
                // UTF-16 escape matching Python's json.dumps(..., ensure_ascii=True)
                let mut buf = [0u16; 2];
                for &mut unit in c.encode_utf16(&mut buf) {
                    out.push_str("\\u");
                    out.push(HEX_LOWER[((unit >> 12) & 0xf) as usize] as char);
                    out.push(HEX_LOWER[((unit >> 8) & 0xf) as usize] as char);
                    out.push(HEX_LOWER[((unit >> 4) & 0xf) as usize] as char);
                    out.push(HEX_LOWER[(unit & 0xf) as usize] as char);
                }
            }
        }
    }
    out.push('"');
}

/// Serialize a sorted list of `(key, string_value)` pairs as canonical JSON matching
/// Python's `json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True)`.
/// Caller MUST pass pairs in lexicographical key order (verified in debug builds).
pub fn canonical_json_str_map(pairs: &[(&str, &str)]) -> Vec<u8> {
    #[cfg(debug_assertions)]
    for w in pairs.windows(2) {
        debug_assert!(w[0].0 < w[1].0, "canonical_json_str_map keys must be sorted");
    }
    let mut out = String::new();
    out.push('{');
    for (i, &(k, v)) in pairs.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        push_json_string(&mut out, k);
        out.push(':');
        push_json_string(&mut out, v);
    }
    out.push('}');
    out.into_bytes()
}

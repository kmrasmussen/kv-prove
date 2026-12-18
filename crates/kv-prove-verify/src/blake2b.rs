// Copyright 2026 KV-Prove Contributors
// SPDX-License-Identifier: Apache-2.0

//! Pure-Rust, zero-`unsafe` RFC 7693 BLAKE2b-256 implementation supporting:
//! - Standard unkeyed BLAKE2b-256 (matching `blocks/frame/kv_checkpoint.h::KvBlake2b256` and Python `hashlib.blake2b`)
//! - Keyed BLAKE2b-256 MAC (matching `kv-prove/harness/tools.py::blake2b_keyed_mac` and `crypto_pq_sig.py::_b2b`)
//! - Personalized / salted BLAKE2b-256 (matching Lean `Fmt.blake2bF` and `KVProve/Crypto.lean::blake2bHash`)

const IV: [u64; 8] = [
    0x6a09e667f3bcc908,
    0xbb67ae8584caa73b,
    0x3c6ef372fe94f82b,
    0xa54ff53a5f1d36f1,
    0x510e527fade682d1,
    0x9b05688c2b3e6c1f,
    0x1f83d9abfb41bd6b,
    0x5be0cd19137e2179,
];

const SIGMA: [[usize; 16]; 12] = [
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
    [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
    [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
    [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
    [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
    [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
    [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
    [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
    [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
];

/// Streaming RFC 7693 BLAKE2b-256 hasher.
#[derive(Clone)]
pub struct Blake2b256 {
    h: [u64; 8],
    buf: [u8; 128],
    buflen: usize,
    t_low: u64,
    t_high: u64,
}

impl Blake2b256 {
    /// Initialize an unkeyed, unpersonalized BLAKE2b-256 hasher.
    pub fn new() -> Self {
        Self::new_with_params(&[], &[], &[])
    }

    /// Initialize a keyed BLAKE2b-256 hasher (`key.len() <= 64`).
    /// If `key.len() > 64`, hashes the key down to 32 bytes first (matching `blake2b_keyed_mac`).
    pub fn new_keyed(key: &[u8]) -> Self {
        if key.len() <= 64 {
            Self::new_with_params(key, &[], &[])
        } else {
            let hashed = Self::digest(key);
            Self::new_with_params(&hashed, &[], &[])
        }
    }

    /// Initialize a personalized BLAKE2b-256 hasher (`pers.len() <= 16`, 0-padded),
    /// matching Lean `Fmt.blake2bF 32 empty pers msg`.
    pub fn new_personalized(pers: &[u8]) -> Self {
        Self::new_with_params(&[], &[], pers)
    }

    /// Initialize a BLAKE2b-256 hasher with optional key (`<= 64B`), salt (`<= 16B`),
    /// and personalization (`<= 16B`) per RFC 7693 §2.5.
    pub fn new_with_params(key: &[u8], salt: &[u8], pers: &[u8]) -> Self {
        debug_assert!(key.len() <= 64);
        debug_assert!(salt.len() <= 16);
        debug_assert!(pers.len() <= 16);

        let key_len = key.len().min(64);
        let mut param = [0u8; 64];
        param[0] = 32; // digest_length = 32 bytes
        param[1] = key_len as u8;
        param[2] = 1; // fanout = 1
        param[3] = 1; // depth = 1

        let s_len = salt.len().min(16);
        param[32..32 + s_len].copy_from_slice(&salt[..s_len]);

        let p_len = pers.len().min(16);
        param[48..48 + p_len].copy_from_slice(&pers[..p_len]);

        let mut h = IV;
        for i in 0..8 {
            let mut word = [0u8; 8];
            word.copy_from_slice(&param[8 * i..8 * i + 8]);
            h[i] ^= u64::from_le_bytes(word);
        }

        let mut state = Self {
            h,
            buf: [0u8; 128],
            buflen: 0,
            t_low: 0,
            t_high: 0,
        };

        if key_len > 0 {
            let mut key_block = [0u8; 128];
            key_block[..key_len].copy_from_slice(&key[..key_len]);
            state.update(&key_block);
        }
        state
    }

    #[inline]
    fn add_counter(&mut self, inc: u64) {
        let (new_low, carry) = self.t_low.overflowing_add(inc);
        self.t_low = new_low;
        if carry {
            self.t_high = self.t_high.wrapping_add(1);
        }
    }

    #[inline]
    fn g(v: &mut [u64; 16], a: usize, b: usize, c: usize, d: usize, x: u64, y: u64) {
        v[a] = v[a].wrapping_add(v[b]).wrapping_add(x);
        v[d] = (v[d] ^ v[a]).rotate_right(32);
        v[c] = v[c].wrapping_add(v[d]);
        v[b] = (v[b] ^ v[c]).rotate_right(24);
        v[a] = v[a].wrapping_add(v[b]).wrapping_add(y);
        v[d] = (v[d] ^ v[a]).rotate_right(16);
        v[c] = v[c].wrapping_add(v[d]);
        v[b] = (v[b] ^ v[c]).rotate_right(63);
    }

    fn compress(&mut self, last: bool) {
        let mut m = [0u64; 16];
        for i in 0..16 {
            let mut word = [0u8; 8];
            word.copy_from_slice(&self.buf[8 * i..8 * i + 8]);
            m[i] = u64::from_le_bytes(word);
        }

        let mut v = [0u64; 16];
        v[..8].copy_from_slice(&self.h);
        v[8..16].copy_from_slice(&IV);
        v[12] ^= self.t_low;
        v[13] ^= self.t_high;
        if last {
            v[14] = !v[14];
        }

        for s in &SIGMA {
            Self::g(&mut v, 0, 4, 8, 12, m[s[0]], m[s[1]]);
            Self::g(&mut v, 1, 5, 9, 13, m[s[2]], m[s[3]]);
            Self::g(&mut v, 2, 6, 10, 14, m[s[4]], m[s[5]]);
            Self::g(&mut v, 3, 7, 11, 15, m[s[6]], m[s[7]]);
            Self::g(&mut v, 0, 5, 10, 15, m[s[8]], m[s[9]]);
            Self::g(&mut v, 1, 6, 11, 12, m[s[10]], m[s[11]]);
            Self::g(&mut v, 2, 7, 8, 13, m[s[12]], m[s[13]]);
            Self::g(&mut v, 3, 4, 9, 14, m[s[14]], m[s[15]]);
        }

        for i in 0..8 {
            self.h[i] ^= v[i] ^ v[i + 8];
        }
    }

    /// Feed input bytes into the hash state.
    pub fn update(&mut self, mut data: &[u8]) {
        while !data.is_empty() {
            if self.buflen == 128 {
                self.add_counter(128);
                self.compress(false);
                self.buflen = 0;
            }
            let take = (128 - self.buflen).min(data.len());
            self.buf[self.buflen..self.buflen + take].copy_from_slice(&data[..take]);
            self.buflen += take;
            data = &data[take..];
        }
    }

    /// Finalize and return the 32-byte BLAKE2b-256 digest.
    pub fn finalize(mut self) -> [u8; 32] {
        self.add_counter(self.buflen as u64);
        for b in &mut self.buf[self.buflen..128] {
            *b = 0;
        }
        self.compress(true);
        let mut out = [0u8; 32];
        for i in 0..4 {
            out[8 * i..8 * i + 8].copy_from_slice(&self.h[i].to_le_bytes());
        }
        out
    }

    /// One-shot unkeyed BLAKE2b-256 digest.
    pub fn digest(data: &[u8]) -> [u8; 32] {
        let mut h = Self::new();
        h.update(data);
        h.finalize()
    }

    /// One-shot personalized BLAKE2b-256 digest matching `KVProve/Crypto.lean::blake2bHash`.
    pub fn personalized(domain: &[u8], msg: &[u8]) -> [u8; 32] {
        let mut h = Self::new_personalized(domain);
        h.update(msg);
        h.finalize()
    }

    /// One-shot length-prefixed domain-separated BLAKE2b-256 digest (`u64_le(len) || domain || data`),
    /// matching `kv-prove/harness/tools.py::blake2b_digest`.
    pub fn domain_u64(domain: &[u8], data: &[u8]) -> [u8; 32] {
        let mut h = Self::new();
        h.update(&(domain.len() as u64).to_le_bytes());
        h.update(domain);
        h.update(data);
        h.finalize()
    }

    /// One-shot length-prefixed (`u16_le`) domain-separated BLAKE2b-256 (optional key),
    /// matching `kv-prove/harness/crypto_pq_sig.py::_b2b`.
    pub fn domain_u16_keyed(key: &[u8], domain: &[u8], data: &[u8]) -> [u8; 32] {
        let mut h = if key.is_empty() {
            Self::new()
        } else {
            Self::new_keyed(key)
        };
        h.update(&(domain.len() as u16).to_le_bytes());
        h.update(domain);
        h.update(data);
        h.finalize()
    }

    /// One-shot keyed BLAKE2b-256 MAC (`u64_le(len) || domain || message`),
    /// matching `kv-prove/harness/tools.py::blake2b_keyed_mac`.
    pub fn keyed_mac_u64(key: &[u8], domain: &[u8], message: &[u8]) -> [u8; 32] {
        let mut h = Self::new_keyed(key);
        h.update(&(domain.len() as u64).to_le_bytes());
        h.update(domain);
        h.update(message);
        h.finalize()
    }
}

impl Default for Blake2b256 {
    fn default() -> Self {
        Self::new()
    }
}

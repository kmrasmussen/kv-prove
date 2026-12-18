// Copyright 2026 KV-Prove Contributors
// SPDX-License-Identifier: Apache-2.0

//! Pure-Rust, zero-`unsafe` RFC 7693 BLAKE2b-256 implementation supporting:
//! - Standard unkeyed BLAKE2b-256 (matching `blocks/frame/kv_checkpoint.h::KvBlake2b256` and Python `hashlib.blake2b`)
//! - Keyed BLAKE2b-256 MAC (matching `kv-prove/harness/tools.py::blake2b_keyed_mac` and `crypto_pq_sig.py::_b2b`)
//! - Personalized / salted BLAKE2b-256 (matching Lean `Fmt.blake2bF` and `KVProve/Crypto.lean::blake2bHash`)
//! - High-throughput unrolled single-block `compress_f` and 2-way / 4-way batched `compress_f_x2` / `compress_f_x4`
//!   (matching C++ `blocks/hash/blake2b_f.h::Blake2bF::F`, `F_x2`, `F_x4`).

pub const IV: [u64; 8] = [
    0x6a09e667f3bcc908,
    0xbb67ae8584caa73b,
    0x3c6ef372fe94f82b,
    0xa54ff53a5f1d36f1,
    0x510e527fade682d1,
    0x9b05688c2b3e6c1f,
    0x1f83d9abfb41bd6b,
    0x5be0cd19137e2179,
];

/// Precomputed initial chaining value for unkeyed, unpersonalized BLAKE2b-256
/// (`digest_length = 32, key_length = 0, fanout = 1, depth = 1`).
const IV_256: [u64; 8] = [
    IV[0] ^ 0x0000_0000_0101_0020,
    IV[1],
    IV[2],
    IV[3],
    IV[4],
    IV[5],
    IV[6],
    IV[7],
];

macro_rules! g_scalar {
    ($v:ident, $a:literal, $b:literal, $c:literal, $d:literal, $x:expr, $y:expr) => {
        $v[$a] = $v[$a].wrapping_add($v[$b]).wrapping_add($x);
        $v[$d] = ($v[$d] ^ $v[$a]).rotate_right(32);
        $v[$c] = $v[$c].wrapping_add($v[$d]);
        $v[$b] = ($v[$b] ^ $v[$c]).rotate_right(24);
        $v[$a] = $v[$a].wrapping_add($v[$b]).wrapping_add($y);
        $v[$d] = ($v[$d] ^ $v[$a]).rotate_right(16);
        $v[$c] = $v[$c].wrapping_add($v[$d]);
        $v[$b] = ($v[$b] ^ $v[$c]).rotate_right(63);
    };
}

macro_rules! round_scalar {
    ($v:ident, $m:ident,
     $s0:literal, $s1:literal, $s2:literal, $s3:literal,
     $s4:literal, $s5:literal, $s6:literal, $s7:literal,
     $s8:literal, $s9:literal, $s10:literal, $s11:literal,
     $s12:literal, $s13:literal, $s14:literal, $s15:literal) => {
        g_scalar!($v, 0, 4, 8, 12, $m[$s0], $m[$s1]);
        g_scalar!($v, 1, 5, 9, 13, $m[$s2], $m[$s3]);
        g_scalar!($v, 2, 6, 10, 14, $m[$s4], $m[$s5]);
        g_scalar!($v, 3, 7, 11, 15, $m[$s6], $m[$s7]);
        g_scalar!($v, 0, 5, 10, 15, $m[$s8], $m[$s9]);
        g_scalar!($v, 1, 6, 11, 12, $m[$s10], $m[$s11]);
        g_scalar!($v, 2, 7, 8, 13, $m[$s12], $m[$s13]);
        g_scalar!($v, 3, 4, 9, 14, $m[$s14], $m[$s15]);
    };
}

macro_rules! g_x2 {
    ($v0:ident, $v1:ident, $a:literal, $b:literal, $c:literal, $d:literal,
     $x0:expr, $y0:expr, $x1:expr, $y1:expr) => {
        $v0[$a] = $v0[$a].wrapping_add($v0[$b]).wrapping_add($x0);
        $v1[$a] = $v1[$a].wrapping_add($v1[$b]).wrapping_add($x1);
        $v0[$d] = ($v0[$d] ^ $v0[$a]).rotate_right(32);
        $v1[$d] = ($v1[$d] ^ $v1[$a]).rotate_right(32);
        $v0[$c] = $v0[$c].wrapping_add($v0[$d]);
        $v1[$c] = $v1[$c].wrapping_add($v1[$d]);
        $v0[$b] = ($v0[$b] ^ $v0[$c]).rotate_right(24);
        $v1[$b] = ($v1[$b] ^ $v1[$c]).rotate_right(24);
        $v0[$a] = $v0[$a].wrapping_add($v0[$b]).wrapping_add($y0);
        $v1[$a] = $v1[$a].wrapping_add($v1[$b]).wrapping_add($y1);
        $v0[$d] = ($v0[$d] ^ $v0[$a]).rotate_right(16);
        $v1[$d] = ($v1[$d] ^ $v1[$a]).rotate_right(16);
        $v0[$c] = $v0[$c].wrapping_add($v0[$d]);
        $v1[$c] = $v1[$c].wrapping_add($v1[$d]);
        $v0[$b] = ($v0[$b] ^ $v0[$c]).rotate_right(63);
        $v1[$b] = ($v1[$b] ^ $v1[$c]).rotate_right(63);
    };
}

macro_rules! round_x2 {
    ($v0:ident, $v1:ident, $m0:ident, $m1:ident,
     $s0:literal, $s1:literal, $s2:literal, $s3:literal,
     $s4:literal, $s5:literal, $s6:literal, $s7:literal,
     $s8:literal, $s9:literal, $s10:literal, $s11:literal,
     $s12:literal, $s13:literal, $s14:literal, $s15:literal) => {
        g_x2!($v0, $v1, 0, 4, 8, 12, $m0[$s0], $m0[$s1], $m1[$s0], $m1[$s1]);
        g_x2!($v0, $v1, 1, 5, 9, 13, $m0[$s2], $m0[$s3], $m1[$s2], $m1[$s3]);
        g_x2!($v0, $v1, 2, 6, 10, 14, $m0[$s4], $m0[$s5], $m1[$s4], $m1[$s5]);
        g_x2!($v0, $v1, 3, 7, 11, 15, $m0[$s6], $m0[$s7], $m1[$s6], $m1[$s7]);
        g_x2!($v0, $v1, 0, 5, 10, 15, $m0[$s8], $m0[$s9], $m1[$s8], $m1[$s9]);
        g_x2!($v0, $v1, 1, 6, 11, 12, $m0[$s10], $m0[$s11], $m1[$s10], $m1[$s11]);
        g_x2!($v0, $v1, 2, 7, 8, 13, $m0[$s12], $m0[$s13], $m1[$s12], $m1[$s13]);
        g_x2!($v0, $v1, 3, 4, 9, 14, $m0[$s14], $m0[$s15], $m1[$s14], $m1[$s15]);
    };
}

/// Core RFC 7693 BLAKE2b compression function `F(h, m, t_low, t_high, last)`,
/// fully unrolled across all 12 rounds with compile-time `SIGMA` indices.
/// Matches `blocks/hash/blake2b_f.h::Blake2bF::F`.
#[inline(always)]
pub fn compress_f(h: &mut [u64; 8], m: &[u64; 16], t_low: u64, t_high: u64, last: bool) {
    let mut v = [
        h[0],
        h[1],
        h[2],
        h[3],
        h[4],
        h[5],
        h[6],
        h[7],
        IV[0],
        IV[1],
        IV[2],
        IV[3],
        IV[4] ^ t_low,
        IV[5] ^ t_high,
        if last { !IV[6] } else { IV[6] },
        IV[7],
    ];

    round_scalar!(v, m, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15);
    round_scalar!(v, m, 14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3);
    round_scalar!(v, m, 11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4);
    round_scalar!(v, m, 7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8);
    round_scalar!(v, m, 9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13);
    round_scalar!(v, m, 2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9);
    round_scalar!(v, m, 12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11);
    round_scalar!(v, m, 13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10);
    round_scalar!(v, m, 6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5);
    round_scalar!(v, m, 10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0);
    round_scalar!(v, m, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15);
    round_scalar!(v, m, 14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3);

    h[0] ^= v[0] ^ v[8];
    h[1] ^= v[1] ^ v[9];
    h[2] ^= v[2] ^ v[10];
    h[3] ^= v[3] ^ v[11];
    h[4] ^= v[4] ^ v[12];
    h[5] ^= v[5] ^ v[13];
    h[6] ^= v[6] ^ v[14];
    h[7] ^= v[7] ^ v[15];
}

/// 2-way interleaved BLAKE2b compression matching `blocks/hash/blake2b_f.h::Blake2bF::F_x2`.
/// Exposes 2x instruction-level / SIMD parallelism to LLVM across independent Merkle/leaf lanes
/// with zero `unsafe`.
#[inline(always)]
pub fn compress_f_x2(
    h0: &mut [u64; 8],
    h1: &mut [u64; 8],
    m0: &[u64; 16],
    m1: &[u64; 16],
    t_low: u64,
    t_high: u64,
    last: bool,
) {
    let f_word = if last { !IV[6] } else { IV[6] };
    let t_lo_word = IV[4] ^ t_low;
    let t_hi_word = IV[5] ^ t_high;

    let mut v0 = [
        h0[0], h0[1], h0[2], h0[3], h0[4], h0[5], h0[6], h0[7],
        IV[0], IV[1], IV[2], IV[3], t_lo_word, t_hi_word, f_word, IV[7],
    ];
    let mut v1 = [
        h1[0], h1[1], h1[2], h1[3], h1[4], h1[5], h1[6], h1[7],
        IV[0], IV[1], IV[2], IV[3], t_lo_word, t_hi_word, f_word, IV[7],
    ];

    round_x2!(v0, v1, m0, m1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15);
    round_x2!(v0, v1, m0, m1, 14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3);
    round_x2!(v0, v1, m0, m1, 11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4);
    round_x2!(v0, v1, m0, m1, 7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8);
    round_x2!(v0, v1, m0, m1, 9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13);
    round_x2!(v0, v1, m0, m1, 2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9);
    round_x2!(v0, v1, m0, m1, 12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11);
    round_x2!(v0, v1, m0, m1, 13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10);
    round_x2!(v0, v1, m0, m1, 6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5);
    round_x2!(v0, v1, m0, m1, 10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0);
    round_x2!(v0, v1, m0, m1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15);
    round_x2!(v0, v1, m0, m1, 14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3);

    for i in 0..8 {
        h0[i] ^= v0[i] ^ v0[i + 8];
        h1[i] ^= v1[i] ^ v1[i + 8];
    }
}

/// 4-way batched BLAKE2b compression matching `blocks/hash/blake2b_f.h::Blake2bF::F_x4`.
/// Dispatches as two `compress_f_x2` calls (optimal for ARM64 register pressure without spills).
#[inline(always)]
pub fn compress_f_x4(
    h: &mut [[u64; 8]; 4],
    m: &[[u64; 16]; 4],
    t_low: u64,
    t_high: u64,
    last: bool,
) {
    let (h_lo, h_hi) = h.split_at_mut(2);
    let (h0, h1) = h_lo.split_at_mut(1);
    let (h2, h3) = h_hi.split_at_mut(1);
    compress_f_x2(&mut h0[0], &mut h1[0], &m[0], &m[1], t_low, t_high, last);
    compress_f_x2(&mut h2[0], &mut h3[0], &m[2], &m[3], t_low, t_high, last);
}

#[inline(always)]
fn load_block_le(block: &[u8]) -> [u64; 16] {
    let mut m = [0u64; 16];
    for i in 0..16 {
        let base = 8 * i;
        m[i] = u64::from_le_bytes([
            block[base],
            block[base + 1],
            block[base + 2],
            block[base + 3],
            block[base + 4],
            block[base + 5],
            block[base + 6],
            block[base + 7],
        ]);
    }
    m
}

/// Compute the initial chaining value `h` for a personalized BLAKE2b-256 (`pers.len() <= 16`).
#[inline(always)]
pub const fn init_state_personalized(pers: &[u8]) -> [u64; 8] {
    let mut p_bytes = [0u8; 16];
    let len = if pers.len() < 16 { pers.len() } else { 16 };
    let mut i = 0;
    while i < len {
        p_bytes[i] = pers[i];
        i += 1;
    }
    let p0 = u64::from_le_bytes([
        p_bytes[0], p_bytes[1], p_bytes[2], p_bytes[3],
        p_bytes[4], p_bytes[5], p_bytes[6], p_bytes[7],
    ]);
    let p1 = u64::from_le_bytes([
        p_bytes[8], p_bytes[9], p_bytes[10], p_bytes[11],
        p_bytes[12], p_bytes[13], p_bytes[14], p_bytes[15],
    ]);
    [
        IV_256[0],
        IV_256[1],
        IV_256[2],
        IV_256[3],
        IV_256[4],
        IV_256[5],
        IV_256[6] ^ p0,
        IV_256[7] ^ p1,
    ]
}

#[inline(always)]
fn load_32_le(src: &[u8; 32]) -> [u64; 4] {
    [
        u64::from_le_bytes([src[0], src[1], src[2], src[3], src[4], src[5], src[6], src[7]]),
        u64::from_le_bytes([src[8], src[9], src[10], src[11], src[12], src[13], src[14], src[15]]),
        u64::from_le_bytes([src[16], src[17], src[18], src[19], src[20], src[21], src[22], src[23]]),
        u64::from_le_bytes([src[24], src[25], src[26], src[27], src[28], src[29], src[30], src[31]]),
    ]
}

#[inline(always)]
fn store_32_le(h: &[u64; 8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    out[0..8].copy_from_slice(&h[0].to_le_bytes());
    out[8..16].copy_from_slice(&h[1].to_le_bytes());
    out[16..24].copy_from_slice(&h[2].to_le_bytes());
    out[24..32].copy_from_slice(&h[3].to_le_bytes());
    out
}

/// Fast one-block personalized BLAKE2b-256 of two 32-byte halves (`left || right`, 64 bytes).
#[inline(always)]
pub fn hash_two_32(init_h: &[u64; 8], left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    let l = load_32_le(left);
    let r = load_32_le(right);
    let m = [
        l[0], l[1], l[2], l[3], r[0], r[1], r[2], r[3],
        0, 0, 0, 0, 0, 0, 0, 0,
    ];
    let mut h = *init_h;
    compress_f(&mut h, &m, 64, 0, true);
    store_32_le(&h)
}

/// Fast 2-way batched personalized BLAKE2b-256 of two pairs of 32-byte inputs.
#[inline(always)]
pub fn hash_two_32_x2(
    init_h: &[u64; 8],
    l0: &[u8; 32],
    r0: &[u8; 32],
    l1: &[u8; 32],
    r1: &[u8; 32],
) -> ([u8; 32], [u8; 32]) {
    let a0 = load_32_le(l0);
    let b0 = load_32_le(r0);
    let a1 = load_32_le(l1);
    let b1 = load_32_le(r1);
    let m0 = [
        a0[0], a0[1], a0[2], a0[3], b0[0], b0[1], b0[2], b0[3],
        0, 0, 0, 0, 0, 0, 0, 0,
    ];
    let m1 = [
        a1[0], a1[1], a1[2], a1[3], b1[0], b1[1], b1[2], b1[3],
        0, 0, 0, 0, 0, 0, 0, 0,
    ];
    let mut h0 = *init_h;
    let mut h1 = *init_h;
    compress_f_x2(&mut h0, &mut h1, &m0, &m1, 64, 0, true);
    (store_32_le(&h0), store_32_le(&h1))
}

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
    #[inline(always)]
    pub fn new() -> Self {
        Self {
            h: IV_256,
            buf: [0u8; 128],
            buflen: 0,
            t_low: 0,
            t_high: 0,
        }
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
    #[inline(always)]
    pub fn new_personalized(pers: &[u8]) -> Self {
        Self {
            h: init_state_personalized(pers),
            buf: [0u8; 128],
            buflen: 0,
            t_low: 0,
            t_high: 0,
        }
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

    #[inline(always)]
    fn add_counter(&mut self, inc: u64) {
        let (new_low, carry) = self.t_low.overflowing_add(inc);
        self.t_low = new_low;
        if carry {
            self.t_high = self.t_high.wrapping_add(1);
        }
    }

    #[inline(always)]
    fn compress(&mut self, last: bool) {
        let m = load_block_le(&self.buf);
        compress_f(&mut self.h, &m, self.t_low, self.t_high, last);
    }

    /// Feed input bytes into the hash state.
    /// Uses a zero-copy direct block loop when aligned on 128-byte boundaries.
    #[inline]
    pub fn update(&mut self, mut data: &[u8]) {
        if data.is_empty() {
            return;
        }
        if self.buflen > 0 {
            let fill = 128 - self.buflen;
            if data.len() > fill {
                self.buf[self.buflen..128].copy_from_slice(&data[..fill]);
                self.add_counter(128);
                self.compress(false);
                self.buflen = 0;
                data = &data[fill..];
            } else {
                self.buf[self.buflen..self.buflen + data.len()].copy_from_slice(data);
                self.buflen += data.len();
                return;
            }
        }
        // Fast direct-block path: keep at least 1 byte for finalize().
        while data.len() > 128 {
            let m = load_block_le(&data[..128]);
            self.add_counter(128);
            compress_f(&mut self.h, &m, self.t_low, self.t_high, false);
            data = &data[128..];
        }
        if !data.is_empty() {
            self.buf[..data.len()].copy_from_slice(data);
            self.buflen = data.len();
        }
    }

    /// Finalize and return the 32-byte BLAKE2b-256 digest.
    #[inline]
    pub fn finalize(mut self) -> [u8; 32] {
        self.add_counter(self.buflen as u64);
        for b in &mut self.buf[self.buflen..128] {
            *b = 0;
        }
        self.compress(true);
        store_32_le(&self.h)
    }

    /// One-shot unkeyed BLAKE2b-256 digest.
    #[inline]
    pub fn digest(data: &[u8]) -> [u8; 32] {
        let mut h = Self::new();
        h.update(data);
        h.finalize()
    }

    /// One-shot personalized BLAKE2b-256 digest matching `KVProve/Crypto.lean::blake2bHash`.
    #[inline]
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

// Copyright 2026 KV-Prove Contributors
// SPDX-License-Identifier: Apache-2.0

//! FlashProve tweaked BLAKE2b-256 hash mode (`blocks/hash/hash.h`) and Fiat-Shamir
//! transcript chain (`blocks/chain/chain.h`, `blocks/chain/rounds.h`).
//!
//! Bit-for-bit parity with:
//! - `blocks/hash/domains.h`, `blocks/hash/tweak.h`, `blocks/hash/hash.h`
//! - `blocks/chain/chain.h` (`ChainT`, `FirstQuery`, `ChainKind`, `search_nonce`)
//! - `blocks/chain/rounds.h` (`SampleSeed`, `record_seeds`, `BitsDraw::trits`)
//!
//! All hash compressions flow through [`compress_counted`], [`compress_x2_counted`],
//! and [`compress_x4_counted`], maintaining exact `q_V` compression-call parity with
//! C++ `-DBLK_COUNT_HASH_CALLS=1`.

use alloc::vec;
use alloc::vec::Vec;
use core::sync::atomic::{AtomicU64, Ordering};

use crate::blake2b::{compress_f, compress_f_x2, compress_f_x4, IV};
use crate::field::{Ext3, Fp, DRAW_TRIES};

/// 32-byte digest matching C++ `blk::Digest`.
pub type Digest = [u8; 32];

/// Zero digest sentinel.
pub const ZERO_DIGEST: Digest = [0u8; 32];

/// Length of a BLAKE2b-256 digest in bytes.
pub const DIGEST_BYTES: usize = 32;

/// Length of the 2-word domain/index label prefix (`tag.word`, `index`).
pub const LABEL_BYTES: usize = 16;

/// BLAKE2b compression block size in bytes.
pub const HASH_BLOCK_BYTES: usize = 128;

/// Bounds on per-leaf salt length (bytes), matching `blocks/hash/hash.h`.
pub const SALT_FLOOR_BYTES: usize = 40;
pub const SALT_MOST_BYTES: usize = 64;

/// Cap on nonzero `Ext3` rejection sampling (`blocks/base.h::NONZERO_TRIES`).
pub const NONZERO_TRIES: usize = 2;

/// Label for committed-table record seeds (`blocks/chain/chain.h::LABEL_RECORD`).
pub const LABEL_RECORD: u64 = 1u64 << 32;

// ============================================================================
// Global `q_V` BLAKE2b compression call counter (matches `BLK_COUNT_HASH_CALLS`)
// ============================================================================

static HASH_CALLS_MADE: AtomicU64 = AtomicU64::new(0);

/// Reset the global BLAKE2b compression call counter to 0.
#[inline]
pub fn reset_hash_calls() {
    HASH_CALLS_MADE.store(0, Ordering::Relaxed);
}

/// Return the total number of BLAKE2b compression calls counted since the last reset.
#[inline]
pub fn hash_calls_counted() -> u64 {
    HASH_CALLS_MADE.load(Ordering::Relaxed)
}

#[inline(always)]
pub(crate) fn count_hash_calls(n: u64) {
    HASH_CALLS_MADE.fetch_add(n, Ordering::Relaxed);
}

#[inline(always)]
pub(crate) fn compress_counted(h: &mut [u64; 8], m: &[u64; 16], t_low: u64, last: bool) {
    count_hash_calls(1);
    compress_f(h, m, t_low, 0, last);
}

#[inline(always)]
pub(crate) fn compress_x2_counted(
    h0: &mut [u64; 8],
    h1: &mut [u64; 8],
    m0: &[u64; 16],
    m1: &[u64; 16],
    t_low: u64,
    last: bool,
) {
    count_hash_calls(2);
    compress_f_x2(h0, h1, m0, m1, t_low, 0, last);
}

#[inline(always)]
pub(crate) fn compress_x4_counted(
    h: &mut [[u64; 8]; 4],
    m: &[[u64; 16]; 4],
    t_low: u64,
    last: bool,
) {
    count_hash_calls(4);
    compress_f_x4(h, m, t_low, 0, last);
}

// ============================================================================
// Domains & Tags (`blocks/hash/domains.h`, `blocks/hash/hash.h`)
// ============================================================================

/// Domain-separation numbers matching `blocks/hash/domains.h::Domain`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u32)]
pub enum Domain {
    ChainStart = 160,
    ChainQuery = 162,
    LeafMain = 164,
    TreeNode = 166,
    Statement = 168,
    Parameters = 169,
    TestCoins = 171,
    Run = 172,
    LeafBinding = 173,
    LeafStoredMain = 174,
    CoinInputs = 176,
    Reserved = 177,
    BindingNode = 178,
    PublishedId = 179,
}

impl Domain {
    #[inline]
    pub const fn is_given_out(self) -> bool {
        !matches!(self, Domain::Reserved)
    }

    #[inline]
    pub const fn start_in_tag(self) -> bool {
        matches!(
            self,
            Domain::LeafMain
                | Domain::TreeNode
                | Domain::LeafBinding
                | Domain::LeafStoredMain
                | Domain::BindingNode
        )
    }

    #[inline]
    pub const fn is_leaf(self) -> bool {
        matches!(
            self,
            Domain::LeafMain | Domain::LeafBinding | Domain::LeafStoredMain
        )
    }

    #[inline]
    pub const fn is_vertex(self) -> bool {
        matches!(self, Domain::TreeNode | Domain::BindingNode)
    }

    #[inline]
    pub const fn has_start(self) -> bool {
        self.start_in_tag() || matches!(self, Domain::ChainQuery | Domain::TestCoins)
    }
}

/// Check whether `salt_bytes` is a valid leaf salt length (40..=64, multiple of 8).
#[inline]
pub const fn salt_length_fits(salt_bytes: u64) -> bool {
    salt_bytes >= SALT_FLOOR_BYTES as u64
        && salt_bytes <= SALT_MOST_BYTES as u64
        && salt_bytes % 8 == 0
}

/// Offset of a leaf's salt within the hashed string (counting the 16-byte label).
/// Matches `blocks/hash/hash.h::leaf_salt_at`.
#[inline]
pub const fn leaf_salt_at(symbols: u64, salt_bytes: u64) -> u64 {
    let base = LABEL_BYTES as u64 + 8 * symbols;
    let blk = HASH_BLOCK_BYTES as u64;
    if (base % blk) + salt_bytes <= blk {
        base
    } else {
        (base / blk + 1) * blk
    }
}

/// Total length of a leaf's hashed string (counting the 16-byte label).
/// Matches `blocks/hash/hash.h::leaf_bytes`.
#[inline]
pub const fn leaf_bytes(symbols: u64, salt_bytes: u64) -> u64 {
    leaf_salt_at(symbols, salt_bytes) + salt_bytes
}

/// Compressions in a hash of `bytes` input bytes (label added): `ceil((16 + bytes) / 128)`.
#[inline]
pub const fn mode_calls(bytes: u64) -> u64 {
    (LABEL_BYTES as u64 + bytes + HASH_BLOCK_BYTES as u64 - 1) / HASH_BLOCK_BYTES as u64
}

/// Initialize BLAKE2b chaining value `h` from `start` (salt + personalization) and `digest_bytes`.
/// Matches `blocks/hash/blake2b_f.h::Blake2bF::begin64`.
#[inline]
pub fn begin64(start: &Digest, digest_bytes: u32) -> [u64; 8] {
    let p0 = (digest_bytes as u64) | (1u64 << 16) | (1u64 << 24);
    let s0 = u64::from_le_bytes([
        start[0], start[1], start[2], start[3], start[4], start[5], start[6], start[7],
    ]);
    let s1 = u64::from_le_bytes([
        start[8], start[9], start[10], start[11], start[12], start[13], start[14], start[15],
    ]);
    let s2 = u64::from_le_bytes([
        start[16], start[17], start[18], start[19], start[20], start[21], start[22], start[23],
    ]);
    let s3 = u64::from_le_bytes([
        start[24], start[25], start[26], start[27], start[28], start[29], start[30], start[31],
    ]);
    [
        IV[0] ^ p0,
        IV[1],
        IV[2],
        IV[3],
        IV[4] ^ s0,
        IV[5] ^ s1,
        IV[6] ^ s2,
        IV[7] ^ s3,
    ]
}

#[inline]
fn h_to_digest(h: &[u64; 8]) -> Digest {
    let mut out = [0u8; 32];
    out[0..8].copy_from_slice(&h[0].to_le_bytes());
    out[8..16].copy_from_slice(&h[1].to_le_bytes());
    out[16..24].copy_from_slice(&h[2].to_le_bytes());
    out[24..32].copy_from_slice(&h[3].to_le_bytes());
    out
}

/// Domain-separated hash tag matching `blocks/hash/hash.h::TagT<Blake2bF>`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Tag {
    pub word: u64,
    pub start: Digest,
    domain: Domain,
}

impl Tag {
    /// Tag for a domain whose start is not stored in the tag (e.g. `ChainStart`, `ChainQuery`,
    /// `Parameters`, `Run`, `PublishedId`, `Statement`, `TestCoins`).
    pub fn plain(d: Domain, tree_or_chain: u64) -> Self {
        assert!(d.is_given_out(), "reserved domain");
        let limit = if d == Domain::ChainQuery {
            1u64 << 48
        } else {
            1u64 << 16
        };
        assert!(tree_or_chain < limit, "tree or chain label out of range");
        assert!(!d.start_in_tag(), "tree domain requires a start digest");
        Self {
            word: (d as u64) | (tree_or_chain << 16),
            start: ZERO_DIGEST,
            domain: d,
        }
    }

    /// Tag for a Merkle tree's leaves (`LeafMain`, `LeafBinding`, `LeafStoredMain`).
    pub fn leaf(d: Domain, tree: u32, from: Digest, symbols: u64, salt_bytes: u64) -> Self {
        assert!(d.is_leaf(), "not a leaf domain");
        assert!(tree < (1u32 << 16), "tree number out of range");
        assert!(symbols < (1u64 << 24), "leaf symbols out of range");
        assert!(salt_length_fits(salt_bytes), "leaf salt_bytes out of range");
        assert!(from != ZERO_DIGEST, "leaf start digest must be nonzero");
        Self {
            word: (d as u64)
                | ((tree as u64) << 16)
                | (symbols << 32)
                | ((salt_bytes / 8) << 56),
            start: from,
            domain: d,
        }
    }

    /// Tag for a Merkle tree's internal vertices (`TreeNode`, `BindingNode`).
    pub fn vertex(d: Domain, from: Digest) -> Self {
        assert!(d.is_vertex(), "not a vertex domain");
        assert!(from != ZERO_DIGEST, "vertex start digest must be nonzero");
        Self {
            word: d as u64,
            start: from,
            domain: d,
        }
    }

    #[inline]
    pub const fn domain(self) -> Domain {
        self.domain
    }

    #[inline]
    pub const fn symbols(self) -> u64 {
        (self.word >> 32) & 0xFF_FFFF
    }

    #[inline]
    pub const fn salt_bytes(self) -> u64 {
        8 * (self.word >> 56)
    }
}

// ============================================================================
// Streaming Tweaked Hasher (`blocks/hash/hash.h::HasherT`)
// ============================================================================

/// Streaming tweaked BLAKE2b hasher matching `blocks/hash/hash.h::HasherT<Blake2bF>`.
#[derive(Clone, Debug)]
pub struct Hasher {
    h: [u64; 8],
    t: u64,
    leaf_len: u64,
    buf: [u8; HASH_BLOCK_BYTES],
    buflen: usize,
    finished: bool,
}

impl Hasher {
    const MOST_BYTES: u64 = (1u64 << 32) - HASH_BLOCK_BYTES as u64;

    /// Start a 32-byte hash whose start is in `tag` (or zero for unstarted domains).
    pub fn new(tag: Tag, index: u64) -> Self {
        assert!(
            !(tag.domain().has_start() && !tag.domain().start_in_tag()),
            "domain requires explicit start digest"
        );
        Self::init(tag, index, &tag.start, DIGEST_BYTES as u32)
    }

    /// Start a hash under a domain whose start is passed per-call (`ChainQuery` -> 64B, `TestCoins` -> 32B).
    pub fn with_start(tag: Tag, index: u64, start: &Digest) -> Self {
        assert!(
            tag.domain().has_start() && !tag.domain().start_in_tag(),
            "domain does not take explicit start digest"
        );
        let digest_bytes = if tag.domain() == Domain::ChainQuery {
            64
        } else {
            DIGEST_BYTES as u32
        };
        Self::init(tag, index, start, digest_bytes)
    }

    fn init(tag: Tag, index: u64, start: &Digest, digest_bytes: u32) -> Self {
        assert!((index >> 63) == 0, "hash index must be < 2^63");
        let leaf_len = if tag.domain().is_leaf() {
            leaf_bytes(tag.symbols(), tag.salt_bytes())
        } else {
            0
        };
        let mut s = Self {
            h: begin64(start, digest_bytes),
            t: 0,
            leaf_len,
            buf: [0u8; HASH_BLOCK_BYTES],
            buflen: 0,
            finished: false,
        };
        s.push_u64(tag.word);
        s.push_u64(index);
        s
    }

    #[inline]
    pub fn push_u32(&mut self, x: u32) {
        self.push(&x.to_le_bytes());
    }

    #[inline]
    pub fn push_u64(&mut self, x: u64) {
        self.push(&x.to_le_bytes());
    }

    #[inline]
    pub fn push_fp(&mut self, x: Fp) {
        self.push_u64(x.value());
    }

    #[inline]
    pub fn push_ext3(&mut self, x: Ext3) {
        self.push_u64(x.c[0].value());
        self.push_u64(x.c[1].value());
        self.push_u64(x.c[2].value());
    }

    #[inline]
    pub fn push_digest(&mut self, d: &Digest) {
        self.push(d);
    }

    /// Number of payload bytes pushed so far (excluding the 16-byte label).
    #[inline]
    pub fn bytes(&self) -> u64 {
        self.t + self.buflen as u64 - LABEL_BYTES as u64
    }

    /// Append `input` bytes to the hash stream.
    pub fn push(&mut self, mut input: &[u8]) {
        if input.is_empty() {
            return;
        }
        assert!(!self.finished, "cannot push after finish");
        assert!(
            (input.len() as u64) <= Self::MOST_BYTES - (self.t + self.buflen as u64),
            "hash input exceeds 2^32 - 128 bytes"
        );
        let fill = HASH_BLOCK_BYTES - self.buflen;
        if input.len() > fill {
            self.buf[self.buflen..HASH_BLOCK_BYTES].copy_from_slice(&input[..fill]);
            self.buflen = 0;
            self.t += HASH_BLOCK_BYTES as u64;
            let blk = self.buf;
            self.compress_block(&blk, false);
            self.buf = [0u8; HASH_BLOCK_BYTES];
            input = &input[fill..];
            while input.len() > HASH_BLOCK_BYTES {
                self.t += HASH_BLOCK_BYTES as u64;
                let mut blk = [0u8; HASH_BLOCK_BYTES];
                blk.copy_from_slice(&input[..HASH_BLOCK_BYTES]);
                self.compress_block(&blk, false);
                input = &input[HASH_BLOCK_BYTES..];
            }
        }
        self.buf[self.buflen..self.buflen + input.len()].copy_from_slice(input);
        self.buflen += input.len();
    }

    /// Finalize and return the 32-byte digest.
    pub fn finish(&mut self) -> Digest {
        assert!(!self.finished, "hasher already finished");
        assert!(
            self.leaf_len == 0 || self.t + self.buflen as u64 == self.leaf_len,
            "leaf length mismatch"
        );
        self.t += self.buflen as u64;
        self.finished = true;
        let blk = self.buf;
        self.compress_block(&blk, true);
        self.buf = [0u8; HASH_BLOCK_BYTES];
        self.buflen = 0;
        h_to_digest(&self.h)
    }

    /// Finish without compressing the last block, returning a [`ChainPrefix`] for counter-mode calls.
    pub fn before_nonce(&mut self) -> ChainPrefix {
        assert!(!self.finished, "hasher already finished");
        self.finished = true;
        assert!(
            self.bytes() > 0 && self.buflen % 8 == 0,
            "round message must be non-empty multiple of 8 bytes"
        );
        let last_word = u64::from_le_bytes([
            self.buf[self.buflen - 8],
            self.buf[self.buflen - 7],
            self.buf[self.buflen - 6],
            self.buf[self.buflen - 5],
            self.buf[self.buflen - 4],
            self.buf[self.buflen - 3],
            self.buf[self.buflen - 2],
            self.buf[self.buflen - 1],
        ]);
        assert!(
            (last_word >> 16) == 0,
            "last word of round message must leave upper 48 bits zero"
        );
        let mut block = [0u64; 16];
        for i in 0..16 {
            let o = 8 * i;
            block[i] = u64::from_le_bytes([
                self.buf[o],
                self.buf[o + 1],
                self.buf[o + 2],
                self.buf[o + 3],
                self.buf[o + 4],
                self.buf[o + 5],
                self.buf[o + 6],
                self.buf[o + 7],
            ]);
        }
        let out = ChainPrefix {
            cv: self.h,
            block,
            fill: self.buflen as u32,
            steps: (self.t / HASH_BLOCK_BYTES as u64) as u32,
        };
        self.t += self.buflen as u64;
        self.buf = [0u8; HASH_BLOCK_BYTES];
        self.buflen = 0;
        out
    }

    #[inline]
    fn compress_block(&mut self, block: &[u8; HASH_BLOCK_BYTES], last: bool) {
        let mut m = [0u64; 16];
        for i in 0..16 {
            let o = 8 * i;
            m[i] = u64::from_le_bytes([
                block[o],
                block[o + 1],
                block[o + 2],
                block[o + 3],
                block[o + 4],
                block[o + 5],
                block[o + 6],
                block[o + 7],
            ]);
        }
        compress_counted(&mut self.h, &m, self.t, last);
    }
}

// ============================================================================
// Two-Digest, Vertex & Leaf Helpers (`blocks/hash/hash.h`)
// ============================================================================

#[inline]
fn digest_to_words(d: &Digest) -> [u64; 4] {
    [
        u64::from_le_bytes([d[0], d[1], d[2], d[3], d[4], d[5], d[6], d[7]]),
        u64::from_le_bytes([d[8], d[9], d[10], d[11], d[12], d[13], d[14], d[15]]),
        u64::from_le_bytes([d[16], d[17], d[18], d[19], d[20], d[21], d[22], d[23]]),
        u64::from_le_bytes([d[24], d[25], d[26], d[27], d[28], d[29], d[30], d[31]]),
    ]
}

/// Hash `(tag, index, left, right)` in a single BLAKE2b compression.
#[inline]
pub fn two_digests(tag: Tag, index: u64, left: &Digest, right: &Digest) -> Digest {
    assert!((index >> 63) == 0, "index out of range");
    let mut h = begin64(&tag.start, DIGEST_BYTES as u32);
    let lw = digest_to_words(left);
    let rw = digest_to_words(right);
    let m = [
        tag.word, index, lw[0], lw[1], lw[2], lw[3], rw[0], rw[1], rw[2], rw[3], 0, 0, 0, 0, 0, 0,
    ];
    compress_counted(&mut h, &m, (LABEL_BYTES + 64) as u64, true);
    h_to_digest(&h)
}

/// Hash a Merkle tree internal vertex (`Domain::TreeNode` or `Domain::BindingNode`).
#[inline]
pub fn vertex(tag: Tag, left: &Digest, right: &Digest) -> Digest {
    assert!(tag.domain().is_vertex());
    two_digests(tag, 0, left, right)
}

/// 2-way batched Merkle tree internal vertex hash using `compress_f_x2`.
#[inline]
pub fn vertex_x2(
    tag: Tag,
    l0: &Digest,
    r0: &Digest,
    l1: &Digest,
    r1: &Digest,
) -> (Digest, Digest) {
    assert!(tag.domain().is_vertex());
    let mut h0 = begin64(&tag.start, DIGEST_BYTES as u32);
    let mut h1 = h0;
    let lw0 = digest_to_words(l0);
    let rw0 = digest_to_words(r0);
    let lw1 = digest_to_words(l1);
    let rw1 = digest_to_words(r1);
    let m0 = [
        tag.word, 0, lw0[0], lw0[1], lw0[2], lw0[3], rw0[0], rw0[1], rw0[2], rw0[3], 0, 0, 0, 0, 0,
        0,
    ];
    let m1 = [
        tag.word, 0, lw1[0], lw1[1], lw1[2], lw1[3], rw1[0], rw1[1], rw1[2], rw1[3], 0, 0, 0, 0, 0,
        0,
    ];
    compress_x2_counted(&mut h0, &mut h1, &m0, &m1, (LABEL_BYTES + 64) as u64, true);
    (h_to_digest(&h0), h_to_digest(&h1))
}

/// Compute a chain's run value: `H(Domain::Run, label; parameters, random_bytes)`.
#[inline]
pub fn run_value(label: u64, parameters: &Digest, random_bytes: &Digest) -> Digest {
    two_digests(Tag::plain(Domain::Run, 0), label, parameters, random_bytes)
}

#[inline]
fn fill_leaf_block(
    m: &mut [u64; 16],
    block_idx: u64,
    tag_word: u64,
    index: u64,
    symbols: &[Fp],
    salt: &[u8],
    salt_word: u64,
    salt_words: u64,
) {
    let base = block_idx * 16;
    let count = symbols.len() as u64;
    if base >= 2 && base + 16 <= 2 + count {
        let off = (base - 2) as usize;
        for k in 0..16 {
            m[k] = symbols[off + k].value();
        }
        return;
    }
    for k in 0..16 {
        let w = base + k as u64;
        m[k] = if w == 0 {
            tag_word
        } else if w == 1 {
            index
        } else if w < 2 + count {
            symbols[(w - 2) as usize].value()
        } else if w >= salt_word && w < salt_word + salt_words {
            let o = (8 * (w - salt_word)) as usize;
            u64::from_le_bytes([
                salt[o],
                salt[o + 1],
                salt[o + 2],
                salt[o + 3],
                salt[o + 4],
                salt[o + 5],
                salt[o + 6],
                salt[o + 7],
            ])
        } else {
            0
        };
    }
}

/// Hash a single Merkle leaf column of `Fp` symbols plus `salt`.
/// Matches `blocks/hash/hash.h::leaf`.
pub fn leaf(tag: Tag, index: u64, symbols: &[Fp], salt: &[u8]) -> Digest {
    assert!(
        tag.domain().is_leaf()
            && symbols.len() as u64 == tag.symbols()
            && salt.len() as u64 == tag.salt_bytes(),
        "leaf shape mismatch"
    );
    assert!((index >> 63) == 0, "leaf index out of range");
    let count = symbols.len() as u64;
    let salt_len = salt.len() as u64;
    let total_bytes = leaf_bytes(count, salt_len);
    let salt_word = leaf_salt_at(count, salt_len) / 8;
    let salt_words = salt_len / 8;
    let blocks = (total_bytes + 127) / 128;

    let mut h = begin64(&tag.start, DIGEST_BYTES as u32);
    let mut m = [0u64; 16];
    for b in 0..blocks.saturating_sub(1) {
        fill_leaf_block(&mut m, b, tag.word, index, symbols, salt, salt_word, salt_words);
        compress_counted(&mut h, &m, 128 * (b + 1), false);
    }
    fill_leaf_block(
        &mut m,
        blocks - 1,
        tag.word,
        index,
        symbols,
        salt,
        salt_word,
        salt_words,
    );
    compress_counted(&mut h, &m, total_bytes, true);
    h_to_digest(&h)
}

/// 2-way batched Merkle leaf hash using `compress_f_x2`.
/// Matches `blocks/hash/hash.h::leaf_x2`.
#[allow(clippy::too_many_arguments)]
pub fn leaf_x2(
    tag: Tag,
    idx0: u64,
    sym0: &[Fp],
    salt0: &[u8],
    idx1: u64,
    sym1: &[Fp],
    salt1: &[u8],
) -> (Digest, Digest) {
    assert!(
        tag.domain().is_leaf()
            && sym0.len() as u64 == tag.symbols()
            && sym1.len() as u64 == tag.symbols()
            && salt0.len() as u64 == tag.salt_bytes()
            && salt1.len() as u64 == tag.salt_bytes(),
        "leaf_x2 shape mismatch"
    );
    assert!((idx0 >> 63) == 0 && (idx1 >> 63) == 0);
    let count = sym0.len() as u64;
    let salt_len = salt0.len() as u64;
    let total_bytes = leaf_bytes(count, salt_len);
    let salt_word = leaf_salt_at(count, salt_len) / 8;
    let salt_words = salt_len / 8;
    let blocks = (total_bytes + 127) / 128;

    let mut h0 = begin64(&tag.start, DIGEST_BYTES as u32);
    let mut h1 = h0;
    let mut m0 = [0u64; 16];
    let mut m1 = [0u64; 16];
    for b in 0..blocks.saturating_sub(1) {
        fill_leaf_block(&mut m0, b, tag.word, idx0, sym0, salt0, salt_word, salt_words);
        fill_leaf_block(&mut m1, b, tag.word, idx1, sym1, salt1, salt_word, salt_words);
        compress_x2_counted(&mut h0, &mut h1, &m0, &m1, 128 * (b + 1), false);
    }
    fill_leaf_block(
        &mut m0,
        blocks - 1,
        tag.word,
        idx0,
        sym0,
        salt0,
        salt_word,
        salt_words,
    );
    fill_leaf_block(
        &mut m1,
        blocks - 1,
        tag.word,
        idx1,
        sym1,
        salt1,
        salt_word,
        salt_words,
    );
    compress_x2_counted(&mut h0, &mut h1, &m0, &m1, total_bytes, true);
    (h_to_digest(&h0), h_to_digest(&h1))
}

// ============================================================================
// Chain Query Primitives (`ChainAbsorb`, `ChainPrefix`, `ChainCall`)
// ============================================================================

/// Shared hash state for all counter-mode calls of a single Fiat-Shamir round.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ChainPrefix {
    pub cv: [u64; 8],
    pub block: [u64; 16],
    pub fill: u32,
    pub steps: u32,
}

/// 64-byte output of one `chain_call` (8 little-endian `u64` words = two 32-byte blocks).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ChainCall {
    pub w: [u64; 8],
}

impl ChainCall {
    /// Extract half `0` (words 0..4) or half `1` (words 4..8) as a 32-byte [`Digest`].
    #[inline]
    pub fn block(&self, half: usize) -> Digest {
        let base = 4 * half;
        let mut out = [0u8; 32];
        out[0..8].copy_from_slice(&self.w[base].to_le_bytes());
        out[8..16].copy_from_slice(&self.w[base + 1].to_le_bytes());
        out[16..24].copy_from_slice(&self.w[base + 2].to_le_bytes());
        out[24..32].copy_from_slice(&self.w[base + 3].to_le_bytes());
        out
    }
}

/// Open message accumulator for a round of [`Chain`].
#[derive(Clone, Debug)]
pub struct ChainAbsorb {
    inner: Hasher,
}

impl ChainAbsorb {
    pub fn new(rho_prev: &Digest, round: u64, chain_label: u64) -> Self {
        Self {
            inner: Hasher::with_start(Tag::plain(Domain::ChainQuery, chain_label), round, rho_prev),
        }
    }

    #[inline]
    pub fn push(&mut self, bytes: &[u8]) {
        self.inner.push(bytes);
    }

    #[inline]
    pub fn push_u32(&mut self, x: u32) {
        self.inner.push_u32(x);
    }

    #[inline]
    pub fn push_u64(&mut self, x: u64) {
        self.inner.push_u64(x);
    }

    #[inline]
    pub fn push_fp(&mut self, x: Fp) {
        self.inner.push_fp(x);
    }

    #[inline]
    pub fn push_ext3(&mut self, x: Ext3) {
        self.inner.push_ext3(x);
    }

    #[inline]
    pub fn push_digest(&mut self, d: &Digest) {
        self.inner.push_digest(d);
    }

    #[inline]
    pub fn prefix(mut self) -> ChainPrefix {
        self.inner.before_nonce()
    }
}

#[inline]
fn chain_call_raw(p: &ChainPrefix, nonce: u64, j: u64) -> (ChainCall, u64) {
    assert!((j >> 48) == 0, "chain call index must be < 2^48");
    let at64 = (p.fill / 8) as usize;
    let mut h = p.cv;
    let mut m = p.block;
    m[at64 - 1] |= j << 16;
    let bytes = (p.steps as u64) * 128 + (p.fill as u64) + 8;
    let calls = if at64 == 16 {
        compress_f(&mut h, &m, 128 * (p.steps as u64 + 1), 0, false);
        m = [0u64; 16];
        m[0] = nonce;
        2
    } else {
        m[at64] = nonce;
        1
    };
    compress_f(&mut h, &m, bytes, 0, true);
    (ChainCall { w: h }, calls)
}

#[inline]
fn chain_call_x2_raw(p: &ChainPrefix, nonce: u64, j0: u64, j1: u64) -> (ChainCall, ChainCall, u64) {
    assert!((j0 >> 48) == 0 && (j1 >> 48) == 0);
    let at64 = (p.fill / 8) as usize;
    let mut h0 = p.cv;
    let mut h1 = p.cv;
    let mut m0 = p.block;
    let mut m1 = p.block;
    m0[at64 - 1] |= j0 << 16;
    m1[at64 - 1] |= j1 << 16;
    let bytes = (p.steps as u64) * 128 + (p.fill as u64) + 8;
    let calls = if at64 == 16 {
        compress_f_x2(&mut h0, &mut h1, &m0, &m1, 128 * (p.steps as u64 + 1), 0, false);
        m0 = [0u64; 16];
        m1 = [0u64; 16];
        m0[0] = nonce;
        m1[0] = nonce;
        4
    } else {
        m0[at64] = nonce;
        m1[at64] = nonce;
        2
    };
    compress_f_x2(&mut h0, &mut h1, &m0, &m1, bytes, 0, true);
    (ChainCall { w: h0 }, ChainCall { w: h1 }, calls)
}

/// Evaluate call `j` of a round with `nonce`. Matches `blocks/hash/hash.h::chain_call`.
#[inline]
pub fn chain_call(p: &ChainPrefix, nonce: u64, j: u64) -> ChainCall {
    let (c, calls) = chain_call_raw(p, nonce, j);
    count_hash_calls(calls);
    c
}

/// 2-way batched `chain_call` for `(j0, j1)` using `compress_f_x2`.
#[inline]
pub fn chain_call_x2(p: &ChainPrefix, nonce: u64, j0: u64, j1: u64) -> (ChainCall, ChainCall) {
    let (c0, c1, calls) = chain_call_x2_raw(p, nonce, j0, j1);
    count_hash_calls(calls);
    (c0, c1)
}

/// 4-way batched `chain_call` for `j0..j0+4` using `compress_f_x4`.
#[inline]
pub fn chain_call_x4(p: &ChainPrefix, nonce: u64, j0: u64) -> [ChainCall; 4] {
    assert!(((j0 + 3) >> 48) == 0);
    let at64 = (p.fill / 8) as usize;
    let mut h = [p.cv; 4];
    let mut m = [p.block; 4];
    for lane in 0..4 {
        m[lane][at64 - 1] |= (j0 + lane as u64) << 16;
    }
    let bytes = (p.steps as u64) * 128 + (p.fill as u64) + 8;
    if at64 == 16 {
        compress_x4_counted(&mut h, &m, 128 * (p.steps as u64 + 1), false);
        m = [[0u64; 16]; 4];
        for lane in 0..4 {
            m[lane][0] = nonce;
        }
    } else {
        for lane in 0..4 {
            m[lane][at64] = nonce;
        }
    }
    compress_x4_counted(&mut h, &m, bytes, true);
    [
        ChainCall { w: h[0] },
        ChainCall { w: h[1] },
        ChainCall { w: h[2] },
        ChainCall { w: h[3] },
    ]
}

/// Check whether the low `bits` bits of `word` are all zero (`0 <= bits <= 64`).
/// Matches `blocks/hash/hash.h::work_test`.
#[inline]
pub fn work_test(word: u64, bits: u32) -> bool {
    assert!(bits <= 64, "work_bits must be <= 64");
    bits == 0 || (word << (64 - bits)) == 0
}

// ============================================================================
// Fiat-Shamir Chain (`blocks/chain/chain.h`)
// ============================================================================

/// Kind of verifier message in a round, matching `blocks/chain/chain.h::ChainKind`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u32)]
pub enum ChainKind {
    Algebraic = 1,
    Epsilon = 2,
    Seed = 3,
    Positions = 4,
    Bits = 5,
    Seal = 6,
    Empty = 7,
}

/// Initial public context of a Fiat-Shamir chain, matching `blocks/chain/chain.h::FirstQuery`.
#[derive(Clone, Debug)]
pub struct FirstQuery {
    pub label: u64,
    pub parameters: Digest,
    pub statement: Vec<u8>,
    pub record: Vec<u8>,
    pub salted: bool,
    pub salt_in_proof: bool,
    pub salt: Digest,
}

impl Default for FirstQuery {
    fn default() -> Self {
        Self {
            label: 0,
            parameters: ZERO_DIGEST,
            statement: Vec::new(),
            record: Vec::new(),
            salted: true,
            salt_in_proof: true,
            salt: ZERO_DIGEST,
        }
    }
}

impl FirstQuery {
    /// Compute the run's value of a salted chain (`blocks/chain/chain.h::first_query_run`).
    #[inline]
    pub fn run_value(&self) -> Digest {
        run_value(self.label, &self.parameters, &self.salt)
    }
}

/// Fiat-Shamir hash chain matching `blocks/chain/chain.h::ChainT<Blake2bF>`.
#[derive(Clone, Debug)]
pub struct Chain {
    rho: Digest,
    rounds: u64,
    label: u64,
    query: ChainPrefix,
    nonce: u64,
    call: u64,
    word: [u64; 8],
    next: usize,
    have: usize,
}

impl Chain {
    const SHUT: usize = 0xFF;

    /// Construct a new chain from a [`FirstQuery`].
    pub fn new(q: &FirstQuery) -> Self {
        assert!((q.label >> 48) == 0, "chain label must be < 2^48");
        let mut h = Hasher::new(Tag::plain(Domain::ChainStart, 0), q.label);
        h.push_digest(&q.parameters);
        h.push_u64(q.statement.len() as u64);
        h.push(&q.statement);
        h.push_u64(q.record.len() as u64);
        h.push(&q.record);
        h.push_u64(if q.salted { 1 } else { 0 });
        if q.salted {
            let rv = q.run_value();
            h.push_digest(&rv);
        }
        Self {
            rho: h.finish(),
            rounds: 0,
            label: q.label,
            query: ChainPrefix::default(),
            nonce: 0,
            call: 0,
            word: [0u64; 8],
            next: 0,
            have: 0,
        }
    }

    #[inline]
    pub fn rounds(&self) -> u64 {
        self.rounds
    }

    #[inline]
    pub fn label(&self) -> u64 {
        self.label
    }

    #[inline]
    pub fn value(&self) -> &Digest {
        &self.rho
    }

    /// Start the next round's query.
    #[inline]
    pub fn message(&self) -> ChainAbsorb {
        ChainAbsorb::new(&self.rho, self.rounds + 1, self.label)
    }

    /// End the message and return the round prefix (everything except the nonce).
    #[inline]
    pub fn prefix(mut message: ChainAbsorb, kind: ChainKind, work_bits: u32) -> ChainPrefix {
        assert!(work_bits < 256, "work_bits must fit in one byte");
        message.push_u64((kind as u64) | ((work_bits as u64) << 8));
        message.prefix()
    }

    /// Verify proof-of-work on call 0 of a round.
    #[inline]
    pub fn has_work(first: &ChainCall, work_bits: u32) -> bool {
        work_test(first.w[0], work_bits)
    }

    /// Execute a round with optional proof-of-work (`work_bits` bits).
    /// Returns `false` (leaving the chain unchanged) if the PoW test fails.
    pub fn step(&mut self, p: &ChainPrefix, nonce: u64, work_bits: u32) -> bool {
        assert!(work_bits > 0 || nonce == 0, "round without work must have nonce == 0");
        let first = chain_call(p, nonce, 0);
        if !Self::has_work(&first, work_bits) {
            return false;
        }
        self.take(p, nonce, work_bits, &first);
        true
    }

    /// Close a round without proof-of-work.
    #[inline]
    pub fn close(&mut self, message: ChainAbsorb, kind: ChainKind) {
        let p = Self::prefix(message, kind, 0);
        let ok = self.step(&p, 0, 0);
        debug_assert!(ok);
    }

    /// Run an entire round without proof-of-work whose message is `words`.
    pub fn round_words(&mut self, words: &[u64], kind: ChainKind) {
        let mut m = self.message();
        for &w in words {
            m.push_u64(w);
        }
        self.close(m, kind);
    }

    /// Run an entire round without proof-of-work with an empty message.
    #[inline]
    pub fn round_empty(&mut self, kind: ChainKind) {
        let m = self.message();
        self.close(m, kind);
    }

    /// Shut the current verifier message (no further draws until next round).
    #[inline]
    pub fn shut(&mut self) {
        self.next = 0;
        self.have = Self::SHUT;
    }

    fn take(&mut self, p: &ChainPrefix, nonce: u64, work_bits: u32, first: &ChainCall) {
        self.rho = first.block(if work_bits > 0 { 1 } else { 0 });
        self.rounds += 1;
        self.query = *p;
        self.nonce = nonce;
        self.call = 1;
        self.next = 0;
        self.have = 0;
        if work_bits == 0 {
            self.word[0..4].copy_from_slice(&first.w[4..8]);
            self.have = 4;
        }
    }

    /// Draw the next 64-bit word from the current round's answer stream.
    #[inline]
    pub fn next_word(&mut self) -> u64 {
        assert!(self.rounds > 0, "draw before first round");
        assert!(self.have != Self::SHUT, "verifier message is shut");
        if self.next == self.have {
            let c = chain_call(&self.query, self.nonce, self.call);
            self.call += 1;
            self.word = c.w;
            self.next = 0;
            self.have = 8;
        }
        let w = self.word[self.next];
        self.next += 1;
        w
    }

    /// Draw `out.len()` words in exact counter-mode order using 2-way `chain_call_x2` batching.
    pub fn draw_words(&mut self, out: &mut [u64]) {
        assert!(self.rounds > 0, "draw before first round");
        assert!(self.have != Self::SHUT, "verifier message is shut");
        let n = out.len();
        let mut pos = 0usize;
        while pos < n && self.next < self.have {
            out[pos] = self.word[self.next];
            self.next += 1;
            pos += 1;
        }
        let rem = n - pos;
        let full_calls = rem / 8;
        if full_calls > 0 {
            let base_call = self.call;
            self.call += full_calls as u64;
            let q = self.query;
            let nonce = self.nonce;
            let mut b = 0usize;
            let mut local_calls = 0u64;
            while b + 2 <= full_calls {
                let (c0, c1, n_c) = chain_call_x2_raw(&q, nonce, base_call + b as u64, base_call + b as u64 + 1);
                local_calls += n_c;
                out[pos + b * 8..pos + b * 8 + 8].copy_from_slice(&c0.w);
                out[pos + (b + 1) * 8..pos + (b + 1) * 8 + 8].copy_from_slice(&c1.w);
                b += 2;
            }
            while b < full_calls {
                let (c, n_c) = chain_call_raw(&q, nonce, base_call + b as u64);
                local_calls += n_c;
                out[pos + b * 8..pos + b * 8 + 8].copy_from_slice(&c.w);
                b += 1;
            }
            count_hash_calls(local_calls);
            pos += full_calls * 8;
        }
        while pos < n {
            out[pos] = self.next_word();
            pos += 1;
        }
    }

    /// Parallel multi-threaded `draw_words` using `std::thread::scope` and 2-way `chain_call_x2`.
    #[cfg(feature = "std")]
    pub fn draw_words_parallel(&mut self, out: &mut [u64], threads: usize) {
        assert!(self.rounds > 0, "draw before first round");
        assert!(self.have != Self::SHUT, "verifier message is shut");
        let n = out.len();
        let mut pos = 0usize;
        while pos < n && self.next < self.have {
            out[pos] = self.word[self.next];
            self.next += 1;
            pos += 1;
        }
        let rem = n - pos;
        let full_calls = rem / 8;
        if full_calls >= 32 && threads > 1 {
            let base_call = self.call;
            self.call += full_calls as u64;
            let q = self.query;
            let nonce = self.nonce;
            let nt = threads.min((full_calls + 15) / 16).max(1);
            let calls_per_t = (full_calls + nt - 1) / nt;
            let full_slice = &mut out[pos..pos + full_calls * 8];
            std::thread::scope(|s| {
                for (t, chunk) in full_slice.chunks_mut(calls_per_t * 8).enumerate() {
                    let lo = t * calls_per_t;
                    let chunk_calls = chunk.len() / 8;
                    s.spawn(move || {
                        let mut b = 0usize;
                        let mut local_calls = 0u64;
                        while b + 2 <= chunk_calls {
                            let (c0, c1, n_c) = chain_call_x2_raw(
                                &q,
                                nonce,
                                base_call + (lo + b) as u64,
                                base_call + (lo + b + 1) as u64,
                            );
                            local_calls += n_c;
                            chunk[b * 8..b * 8 + 8].copy_from_slice(&c0.w);
                            chunk[(b + 1) * 8..(b + 1) * 8 + 8].copy_from_slice(&c1.w);
                            b += 2;
                        }
                        while b < chunk_calls {
                            let (c, n_c) = chain_call_raw(&q, nonce, base_call + (lo + b) as u64);
                            local_calls += n_c;
                            chunk[b * 8..b * 8 + 8].copy_from_slice(&c.w);
                            b += 1;
                        }
                        count_hash_calls(local_calls);
                    });
                }
            });
            pos += full_calls * 8;
        } else if full_calls > 0 {
            let base_call = self.call;
            self.call += full_calls as u64;
            let q = self.query;
            let nonce = self.nonce;
            let mut b = 0usize;
            let mut local_calls = 0u64;
            while b + 2 <= full_calls {
                let (c0, c1, n_c) = chain_call_x2_raw(&q, nonce, base_call + b as u64, base_call + b as u64 + 1);
                local_calls += n_c;
                out[pos + b * 8..pos + b * 8 + 8].copy_from_slice(&c0.w);
                out[pos + (b + 1) * 8..pos + (b + 1) * 8 + 8].copy_from_slice(&c1.w);
                b += 2;
            }
            while b < full_calls {
                let (c, n_c) = chain_call_raw(&q, nonce, base_call + b as u64);
                local_calls += n_c;
                out[pos + b * 8..pos + b * 8 + 8].copy_from_slice(&c.w);
                b += 1;
            }
            count_hash_calls(local_calls);
            pos += full_calls * 8;
        }
        while pos < n {
            out[pos] = self.next_word();
            pos += 1;
        }
    }

    /// Rejection-sample a Goldilocks base-field element `Fp` (at most `DRAW_TRIES = 6` words).
    /// Matches `blocks/chain/chain.h::ChainT::draw_F`.
    #[inline]
    pub fn draw_fp(&mut self) -> Fp {
        for _ in 0..DRAW_TRIES {
            if let Some(x) = Fp::from_word(self.next_word()) {
                return x;
            }
        }
        Fp::ZERO
    }

    /// Draw a cubic extension field element `Ext3` (three `Fp` draws).
    /// Matches `blocks/chain/chain.h::ChainT::draw_E`.
    #[inline]
    pub fn draw_ext3(&mut self) -> Ext3 {
        let c0 = self.draw_fp();
        let c1 = self.draw_fp();
        let c2 = self.draw_fp();
        Ext3::new(c0, c1, c2)
    }

    /// Draw a nonzero `Ext3` element (at most `NONZERO_TRIES = 2` attempts, else `Ext3::ONE`).
    /// Matches `blocks/chain/chain.h::ChainT::draw_E_nonzero`.
    #[inline]
    pub fn draw_ext3_nonzero(&mut self) -> Ext3 {
        for _ in 0..NONZERO_TRIES {
            let x = self.draw_ext3();
            if !x.is_zero() {
                return x;
            }
        }
        Ext3::ONE
    }

    /// Draw a position in `[0, 2^log_n)` (`log_n < 64`).
    /// Matches `blocks/chain/chain.h::ChainT::draw_position`.
    #[inline]
    pub fn draw_position(&mut self, log_n: u32) -> u64 {
        assert!(log_n < 64, "log_n must be < 64");
        self.next_word() & ((1u64 << log_n) - 1)
    }

    /// Draw `n` trits in `{-1, 0, 1}` with `Pr[0] = 1/2`, `Pr[1] = Pr[-1] = 1/4`.
    /// Matches `blocks/chain/rounds.h::BitsDraw::trits` bit-for-bit.
    pub fn draw_trits(&mut self, n: usize) -> Vec<i8> {
        let nwords = (n + 31) / 32;
        let mut words = vec![0u64; nwords];
        self.draw_words(&mut words);
        let mut out = vec![0i8; n];
        for (wi, &word) in words.iter().enumerate() {
            let mut w = word;
            let base = wi * 32;
            let lim = (n - base).min(32);
            for j in 0..lim {
                out[base + j] = ((w & 1) as i8) - (((w & (w << 1)) & 2) as i8);
                w >>= 2;
            }
        }
        out
    }

    /// Draw a 32-byte seal digest (4 words) after closing a `ChainKind::Seal` round.
    pub fn draw_seal(&mut self) -> Digest {
        let mut out = [0u8; 32];
        for i in 0..4 {
            let w = self.next_word();
            out[8 * i..8 * i + 8].copy_from_slice(&w.to_le_bytes());
        }
        out
    }
}

/// CPU proof-of-work nonce search: smallest `nonce >= from` passing `work_bits`.
/// Matches `blocks/chain/chain.h::search_nonce`.
pub fn search_nonce(p: &ChainPrefix, work_bits: u32, from: u64) -> u64 {
    if work_bits == 0 {
        return 0;
    }
    let mut nonce = from;
    loop {
        if Chain::has_work(&chain_call(p, nonce, 0), work_bits) {
            return nonce;
        }
        nonce = nonce.wrapping_add(1);
    }
}

// ============================================================================
// Out-of-Domain Sample Seeds (`blocks/chain/rounds.h::SampleSeed`, `record_seeds`)
// ============================================================================

/// Out-of-domain sample seed `(z, beta)` matching `blocks/chain/rounds.h::SampleSeed`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SampleSeed {
    pub z: Vec<Ext3>,
    pub beta: Ext3,
}

/// Derive the deterministic record seeds of a committed table from its commitment name bytes.
/// Matches `blocks/chain/rounds.h::record_seeds` bit-for-bit.
pub fn record_seeds(commitment: &[u8], variables: usize, answers: usize) -> Vec<SampleSeed> {
    let q = FirstQuery {
        label: LABEL_RECORD,
        parameters: ZERO_DIGEST,
        statement: commitment.to_vec(),
        record: Vec::new(),
        salted: false,
        salt_in_proof: false,
        salt: ZERO_DIGEST,
    };
    let mut c = Chain::new(&q);
    c.round_empty(ChainKind::Seed);
    let mut seeds = Vec::with_capacity(answers);
    for _ in 0..answers {
        let mut z = Vec::with_capacity(variables);
        for _ in 0..variables {
            z.push(c.draw_ext3());
        }
        let beta = c.draw_ext3_nonzero();
        seeds.push(SampleSeed { z, beta });
    }
    seeds
}

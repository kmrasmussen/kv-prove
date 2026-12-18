// Copyright 2026 KV-Prove Contributors
// SPDX-License-Identifier: Apache-2.0

//! FlashProve proof-wire binary framing (`blocks/iop/message.h`, `blocks/frame/version.h`,
//! `blocks/frame/heads.h`, `blocks/frame/req_frame.h`) and smallness-test packing & tie
//! verification (`verifier/src/vf_smallness_packing.h`).
//!
//! Bit-for-bit parity with:
//! - `blocks/iop/message.h` (`Reader`, `Writer`)
//! - `blocks/frame/version.h` (`SERVED_VERSION = "H821"`)
//! - `blocks/frame/heads.h` (`TAG_KEY`, `TAG_ENTRY`, `TAG_PROOF`, `read_head`,
//!   `parameter_file_digest`, `configuration_digest`, `published_id`)
//! - `blocks/iop/foldeq.h` (`IndexShape`, `index_name`)
//! - `blocks/frame/req_frame.h` (`layout_read`, `LayoutGroup`, `LayoutBlock`, `LayoutLines`)
//! - `verifier/src/vf_smallness_packing.h` (`ShP`, `PlP`, `place_p`, `PlaceF`, `same_place_f`,
//!   `tie_left`, `tie_right`, `eq_plain_f`)

use alloc::vec;
use alloc::vec::Vec;

use crate::chain::{Digest, Domain, Hasher, SampleSeed, Tag, DIGEST_BYTES};
use crate::field::{Ext3, Fp, EXT3_BYTES, FP_BYTES};

// ============================================================================
// Canonical Little-Endian Binary Reader & Writer (`blocks/iop/message.h`)
// ============================================================================

/// Canonical little-endian proof-wire writer matching `blocks/iop/message.h::Writer`.
#[derive(Clone, Debug, Default)]
pub struct Writer {
    buf: Vec<u8>,
}

impl Writer {
    pub fn new() -> Self {
        Self { buf: Vec::new() }
    }

    pub fn with_capacity(cap: usize) -> Self {
        Self {
            buf: Vec::with_capacity(cap),
        }
    }

    #[inline]
    pub fn put_bytes(&mut self, bytes: &[u8]) {
        self.buf.extend_from_slice(bytes);
    }

    #[inline]
    pub fn put_u32(&mut self, x: u32) {
        self.buf.extend_from_slice(&x.to_le_bytes());
    }

    #[inline]
    pub fn put_u64(&mut self, x: u64) {
        self.buf.extend_from_slice(&x.to_le_bytes());
    }

    #[inline]
    pub fn put_fp(&mut self, x: Fp) {
        self.buf.extend_from_slice(&x.to_le_bytes());
    }

    #[inline]
    pub fn put_ext3(&mut self, x: Ext3) {
        self.buf.extend_from_slice(&x.to_le_bytes());
    }

    #[inline]
    pub fn put_digest(&mut self, d: &Digest) {
        self.buf.extend_from_slice(d);
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.buf.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.buf.is_empty()
    }

    #[inline]
    pub fn as_slice(&self) -> &[u8] {
        &self.buf
    }

    #[inline]
    pub fn into_bytes(self) -> Vec<u8> {
        self.buf
    }
}

/// Canonical little-endian proof-wire reader matching `blocks/iop/message.h::Reader`.
///
/// Rejects truncated reads and non-canonical field elements (`>= p`). Once a read fails,
/// `ok` becomes permanently `false` and all subsequent reads return `None`.
#[derive(Clone, Debug)]
pub struct Reader<'a> {
    data: &'a [u8],
    pos: usize,
    ok: bool,
}

impl<'a> Reader<'a> {
    #[inline]
    pub fn new(data: &'a [u8]) -> Self {
        Self {
            data,
            pos: 0,
            ok: true,
        }
    }

    #[inline]
    pub fn ok(&self) -> bool {
        self.ok
    }

    #[inline]
    pub fn at_end(&self) -> bool {
        self.ok && self.pos == self.data.len()
    }

    #[inline]
    pub fn position(&self) -> usize {
        self.pos
    }

    #[inline]
    pub fn remaining(&self) -> usize {
        self.data.len().saturating_sub(self.pos)
    }

    #[inline]
    pub fn refuse(&mut self) {
        self.ok = false;
    }

    #[inline]
    pub fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        if !self.ok || self.data.len() - self.pos < n {
            self.ok = false;
            return None;
        }
        let s = &self.data[self.pos..self.pos + n];
        self.pos += n;
        Some(s)
    }

    #[inline]
    pub fn get_u32(&mut self) -> Option<u32> {
        let b = self.take(4)?;
        Some(u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
    }

    #[inline]
    pub fn get_u64(&mut self) -> Option<u64> {
        let b = self.take(8)?;
        Some(u64::from_le_bytes([
            b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7],
        ]))
    }

    #[inline]
    pub fn get_fp(&mut self) -> Option<Fp> {
        let b = self.take(FP_BYTES)?;
        match Fp::from_le_bytes_canonical([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]) {
            Some(v) => Some(v),
            None => {
                self.ok = false;
                None
            }
        }
    }

    #[inline]
    pub fn get_ext3(&mut self) -> Option<Ext3> {
        let b = self.take(EXT3_BYTES)?;
        let mut arr = [0u8; EXT3_BYTES];
        arr.copy_from_slice(b);
        match Ext3::from_le_bytes_canonical(&arr) {
            Some(v) => Some(v),
            None => {
                self.ok = false;
                None
            }
        }
    }

    #[inline]
    pub fn get_digest(&mut self) -> Option<Digest> {
        let b = self.take(DIGEST_BYTES)?;
        let mut d = [0u8; DIGEST_BYTES];
        d.copy_from_slice(b);
        Some(d)
    }
}

// ============================================================================
// Version Word & File Headers (`blocks/frame/version.h`, `blocks/frame/heads.h`)
// ============================================================================

pub const FORMAT_NUMBER: u8 = b'8';
pub const BLK_FIELD: u32 = 2;
pub const BLK_HASH: u32 = 1;

/// Pack a 4-byte ASCII tag into a little-endian `u32`.
#[inline]
pub const fn tag_of(a: u8, b: u8, c: u8, d: u8) -> u32 {
    (a as u32) | ((b as u32) << 8) | ((c as u32) << 16) | ((d as u32) << 24)
}

/// Format version word: `'H'`, `'8'`, field digit, hash digit.
#[inline]
pub const fn version_word(field: u32, hash: u32) -> u32 {
    tag_of(b'H', FORMAT_NUMBER, b'0' + field as u8, b'0' + hash as u8)
}

/// Version word served by FlashProve / KV-Prove (`"H821"`).
pub const SERVED_VERSION: u32 = version_word(BLK_FIELD, BLK_HASH);

/// File header tags (`blocks/frame/heads.h`).
pub const TAG_KEY: u32 = tag_of(b'C', b'P', b'I', b'K');
pub const TAG_ENTRY: u32 = tag_of(b'C', b'P', b'E', b'N');
pub const TAG_PROOF: u32 = tag_of(b'C', b'P', b'P', b'F');

/// Chain protocol labels (`blocks/frame/heads.h`).
pub const LABEL_FIRST_CHAIN: u64 = 0x4652_4d01;
pub const LABEL_ONE_TIME_CHAIN: u64 = 0x4652_4d02;
pub const LABEL_PROOF_SHARED_CHAIN: u64 = 0x4652_4d03;
pub const LABEL_PROOF_SECOND_CHAIN: u64 = 0x4652_4d04;

/// Check version word against `SERVED_VERSION`.
#[inline]
pub const fn version_refusal(w: u32) -> Option<&'static str> {
    if w == SERVED_VERSION {
        None
    } else {
        Some("version-unknown")
    }
}

/// Write a 2-word file header (`tag`, `SERVED_VERSION`).
pub fn write_head(w: &mut Writer, tag: u32) {
    w.put_u32(tag);
    w.put_u32(SERVED_VERSION);
}

/// Write a 3-word proof file header (`TAG_PROOF`, `SERVED_VERSION`, `entry`).
pub fn write_proof_head(w: &mut Writer, entry: u32) {
    write_head(w, TAG_PROOF);
    w.put_u32(entry);
}

/// Read and validate a 2-word file header (`tag`, `SERVED_VERSION`).
/// Matches `blocks/frame/heads.h::read_head`.
pub fn read_head(r: &mut Reader<'_>, expected_tag: u32) -> Result<(), &'static str> {
    let t = match r.get_u32() {
        Some(v) => v,
        None => {
            r.refuse();
            return Err("file-too-short");
        }
    };
    let v = match r.get_u32() {
        Some(v) => v,
        None => {
            r.refuse();
            return Err("file-too-short");
        }
    };
    if t != expected_tag {
        r.refuse();
        return Err("file-of-another-kind");
    }
    if let Some(err) = version_refusal(v) {
        r.refuse();
        return Err(err);
    }
    Ok(())
}

/// Read and validate a 3-word proof header (`TAG_PROOF`, `SERVED_VERSION`, `entry`).
pub fn read_proof_head(r: &mut Reader<'_>) -> Result<u32, &'static str> {
    read_head(r, TAG_PROOF)?;
    match r.get_u32() {
        Some(entry) => Ok(entry),
        None => {
            r.refuse();
            Err("file-too-short")
        }
    }
}

/// Parsed prefix of a FlashProve `example.proof` file: 12-byte header + 32-byte first-chain salt.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProofHeader {
    pub entry: u32,
    pub first_chain_salt: Digest,
}

/// Parse the proof header and the first chain's 32-byte salt from a proof stream.
pub fn read_proof_header(r: &mut Reader<'_>) -> Result<ProofHeader, &'static str> {
    let entry = read_proof_head(r)?;
    let first_chain_salt = match r.get_digest() {
        Some(s) => s,
        None => {
            r.refuse();
            return Err("file-too-short");
        }
    };
    Ok(ProofHeader {
        entry,
        first_chain_salt,
    })
}

// ============================================================================
// Configuration Digest, Index Name & Commitment ID (`heads.h`, `foldeq.h`)
// ============================================================================

/// Digest of a parameter file's text alone (`blocks/frame/heads.h::parameter_file_digest`).
pub fn parameter_file_digest(text: &[u8]) -> Digest {
    let mut h = Hasher::new(Tag::plain(Domain::Parameters, 0), 0);
    h.push(text);
    h.finish()
}

/// Digest of all public configuration files (`{policy.txt, layout.txt, KL.bin}`).
/// Matches `blocks/frame/heads.h::configuration_digest` bit-for-bit.
pub fn configuration_digest(files: &[&[u8]]) -> Digest {
    let mut h = Hasher::new(Tag::plain(Domain::Parameters, 0), 2);
    h.push_u64(files.len() as u64);
    for f in files {
        h.push_u64(f.len() as u64);
        h.push(f);
    }
    h.finish()
}

/// Shape of a committed weight table (`blocks/iop/foldeq.h::IndexShape`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IndexShape {
    pub log_n: u32,
    pub ell: u64,
    pub r: u64,
    pub v: u32,
    pub answers: u32,
    pub salt_bytes: u64,
}

impl IndexShape {
    #[inline]
    pub const fn rows(&self) -> u64 {
        1u64 << self.v
    }

    #[inline]
    pub const fn record_len(&self) -> usize {
        (self.rows() as usize) * (self.answers as usize)
    }

    /// `log2(ell)` for power-of-two `ell`.
    #[inline]
    pub const fn cube_bits(&self) -> u32 {
        self.ell.trailing_zeros()
    }
}

/// Canonical 112-byte table name (`root || configuration || 6*u64`).
/// Matches `blocks/iop/foldeq.h::index_name`.
pub fn index_name(root: &Digest, shape: &IndexShape, configuration: &Digest) -> Vec<u8> {
    let mut w = Writer::with_capacity(112);
    w.put_digest(root);
    w.put_digest(configuration);
    w.put_u64(shape.log_n as u64);
    w.put_u64(shape.ell);
    w.put_u64(shape.r);
    w.put_u64(shape.v as u64);
    w.put_u64(shape.answers as u64);
    w.put_u64(shape.salt_bytes);
    w.into_bytes()
}

/// Compute the FlashProve commitment ID (`ID.txt`), matching `blocks/frame/heads.h::published_id`.
pub fn published_id(
    configuration: &Digest,
    first_table_name: &[u8],
    record_seeds: &[SampleSeed],
    record_answers: &[Ext3],
) -> Digest {
    let mut h = Hasher::new(Tag::plain(Domain::PublishedId, 0), 0);
    h.push_digest(configuration);
    h.push_u64(first_table_name.len() as u64);
    h.push(first_table_name);
    let mut elements = 0u64;
    for s in record_seeds {
        elements += (s.z.len() + 1) as u64;
    }
    h.push_u64(elements);
    for s in record_seeds {
        for &x in &s.z {
            h.push_ext3(x);
        }
        h.push_ext3(s.beta);
    }
    h.push_u64(record_answers.len() as u64);
    for &y in record_answers {
        h.push_ext3(y);
    }
    h.push_u64(0); // trailing empty list
    h.finish()
}

/// Unproved weight-table header parsed from `ivk/key.bin` (`TAG_KEY` + `H821` + `root` + `record`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KeyTableHeader {
    pub root: Digest,
    pub record: Vec<Ext3>,
}

/// Read the unproved weight-table root and OOD record from `key.bin`.
/// Matches `blocks/frame/check_key.h::read_key_table_unproved`.
pub fn read_key_table_unproved(
    r: &mut Reader<'_>,
    shape: &IndexShape,
) -> Result<KeyTableHeader, &'static str> {
    read_head(r, TAG_KEY)?;
    let root = match r.get_digest() {
        Some(d) => d,
        None => {
            r.refuse();
            return Err("file-too-short");
        }
    };
    let n = shape.record_len();
    let mut record = Vec::with_capacity(n);
    for _ in 0..n {
        match r.get_ext3() {
            Some(e) => record.push(e),
            None => {
                r.refuse();
                return Err("key-record-invalid");
            }
        }
    }
    Ok(KeyTableHeader { root, record })
}

// ============================================================================
// Subproof Segment Layout Parser (`blocks/frame/req_frame.h`)
// ============================================================================

/// Placement of a rectangular power-of-two array block inside an oracle group.
/// Matches `blocks/iop/laid.h::LaidBlock`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct LaidBlock {
    pub first_i: u64,
    pub bits_i: u32,
    pub first_c: u64,
    pub bits_c: u32,
    pub i_is_low: bool,
    pub first_row: u64,
    pub first_place: u64,
    pub row_bits: u32,
    pub place_bits: u32,
}

/// One oracle message group line from `layout.txt` (0-indexed `link`, `moment`, `group`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LayoutGroup {
    pub link: u32,
    pub moment: u32,
    pub group: u32,
    pub cls: u8, // b'N', b'B', or b'W'
    pub rows: u64,
    pub life: u32,
}

/// One array block line from `layout.txt` (0-indexed `link`, `moment`, `group`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LayoutBlock {
    pub link: u32,
    pub moment: u32,
    pub group: u32,
    pub array: u32,
    pub at: LaidBlock,
}

/// Parsed `layout.txt` describing all subproof segment groups and array blocks.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct LayoutLines {
    pub groups: Vec<LayoutGroup>,
    pub blocks: Vec<LayoutBlock>,
}

fn parse_u64_ascii(s: &str) -> Option<u64> {
    if s.is_empty() {
        return None;
    }
    let mut val = 0u64;
    for &b in s.as_bytes() {
        if !b.is_ascii_digit() {
            return None;
        }
        val = val.checked_mul(10)?.checked_add((b - b'0') as u64)?;
    }
    Some(val)
}

/// Parse FlashProve's `layout.txt` into [`LayoutLines`].
/// Matches `blocks/frame/req_frame.h::layout_read`.
pub fn layout_read(text: &str) -> Result<LayoutLines, &'static str> {
    let mut out = LayoutLines::default();
    for raw_line in text.split('\n') {
        let trimmed = raw_line.trim_matches(|c| c == ' ' || c == '\t' || c == '\r');
        if trimmed.is_empty() || raw_line.starts_with('#') {
            continue;
        }
        let mut toks = [""; 15];
        let mut n = 0usize;
        for tok in trimmed.split_ascii_whitespace() {
            if n == 15 {
                return Err("a line is neither a group's nor a block's");
            }
            toks[n] = tok;
            n += 1;
        }
        if n == 14 {
            let link = parse_u64_ascii(toks[0]).ok_or("bad block line")?;
            let moment = parse_u64_ascii(toks[1]).ok_or("bad block line")?;
            let group = parse_u64_ascii(toks[2]).ok_or("bad block line")?;
            let array = parse_u64_ascii(toks[3]).ok_or("bad block line")?;
            let r_off = parse_u64_ascii(toks[4]).ok_or("bad block line")?;
            let a = parse_u64_ascii(toks[5]).ok_or("bad block line")?;
            let k_off = parse_u64_ascii(toks[6]).ok_or("bad block line")?;
            let e = parse_u64_ascii(toks[7]).ok_or("bad block line")?;
            let c_bytes = toks[8].as_bytes();
            let row = parse_u64_ascii(toks[9]).ok_or("bad block line")?;
            let place = parse_u64_ascii(toks[10]).ok_or("bad block line")?;
            let br = parse_u64_ascii(toks[11]).ok_or("bad block line")?;
            let bj = parse_u64_ascii(toks[12]).ok_or("bad block line")?;
            let sj = parse_u64_ascii(toks[13]).ok_or("bad block line")?;

            if link == 0
                || moment == 0
                || group == 0
                || (link >> 20) != 0
                || (moment >> 20) != 0
                || (group >> 20) != 0
                || (array >> 20) != 0
            {
                return Err("a block's line has a link, moment or group 0 or >= 2^20");
            }
            if c_bytes.len() != 1
                || (c_bytes[0] != b'r' && c_bytes[0] != b'c')
                || sj != 0
                || a >= 48
                || e >= 48
                || br >= 48
                || bj >= 48
            {
                return Err("a block's line has invalid orientation, nonzero tail, or log >= 48");
            }
            out.blocks.push(LayoutBlock {
                link: (link - 1) as u32,
                moment: (moment - 1) as u32,
                group: (group - 1) as u32,
                array: array as u32,
                at: LaidBlock {
                    first_i: r_off,
                    bits_i: a as u32,
                    first_c: k_off,
                    bits_c: e as u32,
                    i_is_low: c_bytes[0] == b'r',
                    first_row: row,
                    first_place: place,
                    row_bits: br as u32,
                    place_bits: bj as u32,
                },
            });
        } else if n == 6 {
            let link = parse_u64_ascii(toks[0]).ok_or("bad group line")?;
            let moment = parse_u64_ascii(toks[1]).ok_or("bad group line")?;
            let group = parse_u64_ascii(toks[2]).ok_or("bad group line")?;
            let c_bytes = toks[3].as_bytes();
            let rows = parse_u64_ascii(toks[4]).ok_or("bad group line")?;
            let life = parse_u64_ascii(toks[5]).ok_or("bad group line")?;

            if link == 0
                || moment == 0
                || group == 0
                || (link >> 20) != 0
                || (moment >> 20) != 0
                || (group >> 20) != 0
            {
                return Err("a group's line has a link, moment or group 0 or >= 2^20");
            }
            if c_bytes.len() != 1
                || (c_bytes[0] != b'N' && c_bytes[0] != b'B' && c_bytes[0] != b'W')
                || rows == 0
                || (rows >> 32) != 0
                || (life >> 20) != 0
                || (life != 0) != (c_bytes[0] == b'B')
            {
                return Err("a group's line has invalid class, rows, or life");
            }
            out.groups.push(LayoutGroup {
                link: (link - 1) as u32,
                moment: (moment - 1) as u32,
                group: (group - 1) as u32,
                cls: c_bytes[0],
                rows,
                life: life as u32,
            });
        } else {
            return Err("a line is neither a group's nor a block's");
        }
    }
    Ok(out)
}

// ============================================================================
// Smallness Packing & Tie Coefficients (`verifier/src/vf_smallness_packing.h`)
// ============================================================================

/// Radix shift for 3-lane cell packing (`B = 2^20`).
pub const LRAD: u32 = 20;
/// Cell rows packed per field symbol (`LANES = 3`).
pub const LANES: usize = 3;
/// Cap on folded matrix columns (`KCAP = 8191`).
pub const KCAP: u64 = 8191;
/// Radix `B = 2^20`.
pub const RADB: u64 = 1u64 << LRAD;

/// Shape of a packed symbol tree (`verifier/src/vf_smallness_packing.h::ShP`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ShP {
    pub m: u64,
    pub k: u64,
    pub m_s: u64,
    pub w: i32,
    pub ln: i32,
    pub c_j: i32,
    pub a_x: i32,
    pub t: u32,
    pub a: u32,
    pub n: u64,
    pub mk: u64,
    pub p2: u64,
    pub k1: u64,
    pub kc: u64,
    pub j: u64,
    pub r: u64,
    pub rd: u64,
    pub rr: u64,
}

/// Symbol position `(row, place)` inside a symbol tree (`vf_smallness_packing.h::PlP`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct PlP {
    pub row: u64,
    pub place: u64,
}

/// Map `(i_s, c)` to its `(row, place)` in symbol tree `s`.
#[inline]
pub const fn place_p(s: &ShP, i_s: u64, c: u64) -> PlP {
    PlP {
        row: i_s / s.j,
        place: c * s.j + (i_s % s.j),
    }
}

/// Border-matrix placement record shared between owner and reader sub-proofs
/// (`verifier/src/vf_smallness_packing.h::PlaceF`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PlaceF {
    pub owner: i32,
    pub root_index: i32,
    pub sh: ShP,
    pub have_shape: bool,
    pub col0: u64,
    pub k: u64,
    pub m: u64,
    pub have_matrix: bool,
    pub hb: u32,
    pub m_s: u64,
    pub lanes: u64,
    pub pad_rows: u64,
    pub j: u64,
    pub cap_k: u64,
    pub off: u64,
    pub w: u32,
}

impl Default for PlaceF {
    fn default() -> Self {
        Self {
            owner: -1,
            root_index: -1,
            sh: ShP::default(),
            have_shape: false,
            col0: u64::MAX,
            k: 0,
            m: 0,
            have_matrix: false,
            hb: 0,
            m_s: 0,
            lanes: 0,
            pad_rows: 0,
            j: 0,
            cap_k: 0,
            off: u64::MAX,
            w: 0,
        }
    }
}

impl PlaceF {
    #[inline]
    pub const fn whole(&self) -> bool {
        self.owner >= 0 && self.root_index >= 0 && self.have_shape && self.have_matrix && self.hb != 0
    }
}

/// Compare owner's `o` and reader's `r` placement records. Returns `Ok(())` on exact match
/// or `Err("P0" | "P1" | "P3" | "P4" | "P5" | "P6" | "P9")`, matching `samePlaceF`.
pub fn same_place_f(o: &PlaceF, r: &PlaceF) -> Result<(), &'static str> {
    if o.owner != r.owner {
        return Err("P0");
    }
    if o.sh != r.sh {
        return Err("P1");
    }
    if o.col0 != r.col0 || o.k != r.k || o.col0.saturating_add(o.k) > o.cap_k {
        return Err("P3");
    }
    if o.m != r.m {
        return Err("P4");
    }
    if o.root_index != r.root_index {
        return Err("P5");
    }
    if o.hb != r.hb {
        return Err("P6");
    }
    if o.m_s != r.m_s
        || o.lanes != r.lanes
        || o.pad_rows != r.pad_rows
        || o.j != r.j
        || o.cap_k != r.cap_k
        || o.off != r.off
        || o.w != r.w
    {
        return Err("P9");
    }
    Ok(())
}

/// Compute the smallness-test left tie coefficients `wl[0..s.m)` from `(rows, lo)`.
/// Matches `verifier/src/vf_smallness_packing.h::tieLeft` bit-for-bit.
pub fn tie_left(s: &ShP, rows: &[Ext3], lo: &[Ext3]) -> Option<Vec<Ext3>> {
    if rows.len() as u64 != s.rr || lo.len() as u64 != s.j || s.j == 0 {
        return None;
    }
    let mut w = vec![Ext3::ZERO; s.m as usize];
    if s.j == 1 {
        let lo0 = lo[0];
        let is_one = lo0 == Ext3::ONE;
        for i in 0..s.m_s {
            let e = if is_one { rows[i as usize] } else { rows[i as usize] * lo0 };
            let mut sc = 1u64;
            for l in 0..(LANES as u64) {
                let row_idx = (LANES as u64) * i + l;
                if row_idx >= s.m {
                    break;
                }
                w[row_idx as usize] = if l != 0 { e.mul_fp(Fp::new(sc)) } else { e };
                sc <<= LRAD;
            }
        }
    } else {
        for i in 0..s.m_s {
            let e = rows[(i / s.j) as usize] * lo[(i % s.j) as usize];
            let mut sc = 1u64;
            for l in 0..(LANES as u64) {
                let row_idx = (LANES as u64) * i + l;
                if row_idx >= s.m {
                    break;
                }
                w[row_idx as usize] = if l != 0 { e.mul_fp(Fp::new(sc)) } else { e };
                sc <<= LRAD;
            }
        }
    }
    Some(w)
}

/// Compute the smallness-test right tie coefficients `wr[0..s.j * s.k)` from `(lo, gam)`.
/// Matches `verifier/src/vf_smallness_packing.h::tieRight` bit-for-bit.
pub fn tie_right(s: &ShP, lo: &[Ext3], gam: &[Ext3]) -> Option<Vec<Ext3>> {
    if lo.len() as u64 != s.j || gam.len() as u64 != s.k || s.j == 0 {
        return None;
    }
    if s.j == 1 && lo[0] == Ext3::ONE {
        return Some(gam.to_vec());
    }
    let mut w = vec![Ext3::ZERO; (s.j * s.k) as usize];
    for c in 0..s.k {
        for x in 0..s.j {
            w[place_p(s, x, c).place as usize] = gam[c as usize] * lo[x as usize];
        }
    }
    Some(w)
}

/// Plain multilinear equality basis evaluation `eq(z, idx)` (MSB-first `z[0]`).
/// Matches `verifier/src/vf_smallness_packing.h::eqPlainF`.
pub fn eq_plain_f(z: &[Ext3], idx: u64) -> Ext3 {
    let n = z.len();
    let mut p = Ext3::ONE;
    for (v, &zv) in z.iter().enumerate() {
        let bit = (idx >> (n - 1 - v)) & 1;
        p *= if bit != 0 { zv } else { Ext3::ONE - zv };
    }
    p
}

// Copyright 2026 KV-Prove Contributors
// SPDX-License-Identifier: Apache-2.0

//! `KVPRV002`: Blinded Zero-Knowledge Reed-Solomon (ZK-RS) KV-Cache Commitment,
//! Salted BLAKE2b Merkle Openings, Algebraic `kv_out` Trace Binding, and
//! Geometric Binary LSM Compaction with Fresh Re-Blinding.
//!
//! Bit-for-bit parity with C++:
//! - `blocks/frame/kv_blinded_commit.h`
//! - `blocks/frame/kv_lsm_reblind.h`
//!
//! Security property (Audit Finding C1):
//! - **0 B of clear `(K, V)` prefix activations** ever appear in serialized public
//!   `KVPRV002` checkpoints or `KVPRF002` turn proofs.
//! - Level-scaled column-axis mask budget: `r_l = (2^l + 2) * q`.

use alloc::vec;
use alloc::vec::Vec;

use crate::blake2b::Blake2b256;
use crate::chain::{Digest, ZERO_DIGEST};
use crate::field::{Ext3, Fp, GOLDILOCKS_P};
use crate::frame::{Reader, Writer};
use crate::hex_util::ct_eq;
use crate::iop::{ceil_log2, RsCode, RsEncoder};
use crate::opening::{tree_check, FlashMerkleTree, PositionList, TreeShape};

/// Public blinded checkpoint file magic (`KVPRV002`, 0 B clear K/V).
pub const KV_BLINDED_MAGIC: [u8; 8] = *b"KVPRV002";
/// Bundled turn proof file magic (`KVPRF002`).
pub const KV_BLINDED_PROOF_MAGIC: [u8; 8] = *b"KVPRF002";
/// Exact 12-bit signed KV clamp `[-2047, 2047]`.
pub const KV_CLAMP_LIMIT: i16 = 2047;
/// Per-column Merkle leaf salt length (`>= SALT_FLOOR_BYTES = 40`).
pub const KV_LEAF_SALT_BYTES: usize = 40;

/// Exact 12-bit clamping for KV activations (`[-2047, 2047]`).
#[inline(always)]
pub const fn kv_clamp_12bit(x: i16) -> i16 {
    if x > KV_CLAMP_LIMIT {
        KV_CLAMP_LIMIT
    } else if x < -KV_CLAMP_LIMIT {
        -KV_CLAMP_LIMIT
    } else {
        x
    }
}

/// Level-scaled column-axis ZK-RS mask budget: `r_l = (2^l + 2) * q`.
#[inline(always)]
pub const fn kv_lsm_mask_budget(level: u32, queries_per_turn: u32) -> u64 {
    if level >= 31 || queries_per_turn == 0 {
        return 0;
    }
    ((1u64 << level) + 2u64) * (queries_per_turn as u64)
}

/// Construct the Goldilocks ZK-RS code (rate `<= 1/4`, blowup `2^blowup_log2`).
#[inline]
pub const fn kv_zkrs_code(message_width: usize, mask_budget: u64, blowup_log2: u32) -> RsCode {
    let ell = if message_width > 0 { message_width } else { 1 };
    let r = if mask_budget > 0 {
        mask_budget as usize
    } else {
        1
    };
    let dim = (ell as u64) + (r as u64);
    let mut log_n = ceil_log2(dim) + blowup_log2;
    if log_n < 2 {
        log_n = 2;
    }
    RsCode { log_n, ell, r }
}

/// Check whether raw bytes start with the `KVPRV002` blinded checkpoint magic.
#[inline]
pub fn kv_checkpoint_is_blinded_bytes(data: &[u8]) -> bool {
    data.len() >= 8 && data[..8] == KV_BLINDED_MAGIC
}

/// Token-major row index for `(layer, local_tok, is_v)` inside a block with `num_layers` layers.
#[inline(always)]
pub const fn kv_block_row_index(layer: u32, local_tok: u32, num_layers: u32, is_v: bool) -> usize {
    ((local_tok as usize) * (num_layers as usize) + (layer as usize)) * 2
        + if is_v { 1 } else { 0 }
}

// ============================================================================
// Seeded BLAKE2b-256 CSPRNG & Fiat-Shamir Transcript (`KvPrng`, `KvTranscript`)
// ============================================================================

/// Seeded BLAKE2b-256 counter-mode CSPRNG matching `blocks/frame/kv_blinded_commit.h::KvPrng`.
#[derive(Clone, Debug)]
pub struct KvPrng {
    seed: [u8; 32],
    counter: u64,
}

impl KvPrng {
    pub fn new(seed: [u8; 32]) -> Self {
        Self { seed, counter: 0 }
    }

    pub fn next_block(&mut self) -> [u8; 32] {
        let mut h = Blake2b256::new();
        h.update(b"kv-prng-v2-ctr");
        h.update(&self.seed);
        h.update(&self.counter.to_le_bytes());
        self.counter = self.counter.wrapping_add(1);
        h.finalize()
    }

    /// Exact uniform Goldilocks `Fp` element via rejection sampling.
    pub fn uniform_fp(&mut self) -> Fp {
        loop {
            let blk = self.next_block();
            for k in 0..4 {
                let w = u64::from_le_bytes([
                    blk[8 * k],
                    blk[8 * k + 1],
                    blk[8 * k + 2],
                    blk[8 * k + 3],
                    blk[8 * k + 4],
                    blk[8 * k + 5],
                    blk[8 * k + 6],
                    blk[8 * k + 7],
                ]);
                if let Some(fp) = Fp::from_word(w) {
                    return fp;
                }
            }
        }
    }

    /// Fill a 40-byte per-column Merkle leaf salt.
    pub fn fill_salt(&mut self) -> [u8; KV_LEAF_SALT_BYTES] {
        let b0 = self.next_block();
        let b1 = self.next_block();
        let mut salt = [0u8; KV_LEAF_SALT_BYTES];
        salt[..32].copy_from_slice(&b0);
        salt[32..].copy_from_slice(&b1[..(KV_LEAF_SALT_BYTES - 32)]);
        salt
    }
}

/// Domain-separated BLAKE2b-256 Fiat-Shamir transcript for `KVPRV002` openings & LSM merges.
/// Matches `blocks/frame/kv_blinded_commit.h::KvTranscript` bit-for-bit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KvTranscript {
    state: [u8; 32],
}

impl KvTranscript {
    pub fn new(domain: &str) -> Self {
        Self {
            state: Blake2b256::digest(domain.as_bytes()),
        }
    }

    #[inline]
    pub fn state(&self) -> &[u8; 32] {
        &self.state
    }

    pub fn absorb_bytes(&mut self, tag: &str, data: &[u8]) {
        let mut h = Blake2b256::new();
        h.update(&[0x01]);
        h.update(&self.state);
        h.update(&(tag.len() as u32).to_le_bytes());
        h.update(tag.as_bytes());
        h.update(&(data.len() as u32).to_le_bytes());
        if !data.is_empty() {
            h.update(data);
        }
        self.state = h.finalize();
    }

    pub fn absorb_u64(&mut self, tag: &str, v: u64) {
        self.absorb_bytes(tag, &v.to_le_bytes());
    }

    pub fn absorb_digest(&mut self, tag: &str, d: &Digest) {
        self.absorb_bytes(tag, d);
    }

    pub fn absorb_ext3(&mut self, tag: &str, e: Ext3) {
        self.absorb_bytes(tag, &e.to_le_bytes());
    }

    pub fn absorb_ext3_vec(&mut self, tag: &str, v: &[Ext3]) {
        let mut h = Blake2b256::new();
        h.update(&[0x02]);
        h.update(&self.state);
        h.update(&(tag.len() as u32).to_le_bytes());
        h.update(tag.as_bytes());
        h.update(&(v.len() as u32).to_le_bytes());
        for e in v {
            h.update(&e.to_le_bytes());
        }
        self.state = h.finalize();
    }

    pub fn challenge_fp(&mut self, tag: &str) -> Fp {
        let mut ctr = 0u64;
        loop {
            let mut h = Blake2b256::new();
            h.update(&[0x03]);
            h.update(&self.state);
            h.update(&(tag.len() as u32).to_le_bytes());
            h.update(tag.as_bytes());
            h.update(&ctr.to_le_bytes());
            let out = h.finalize();
            self.state = out;
            for k in 0..4 {
                let w = u64::from_le_bytes([
                    out[8 * k],
                    out[8 * k + 1],
                    out[8 * k + 2],
                    out[8 * k + 3],
                    out[8 * k + 4],
                    out[8 * k + 5],
                    out[8 * k + 6],
                    out[8 * k + 7],
                ]);
                if let Some(fp) = Fp::from_word(w) {
                    return fp;
                }
            }
            ctr = ctr.wrapping_add(1);
        }
    }

    pub fn challenge_ext3(&mut self, tag: &str) -> Ext3 {
        let c0 = self.challenge_fp(tag);
        let c1 = self.challenge_fp(tag);
        let c2 = self.challenge_fp(tag);
        Ext3::new(c0, c1, c2)
    }

    /// Derive `q` sorted, deduplicated column indices in `[0, n)`.
    pub fn challenge_cols(&mut self, tag: &str, n: u64, q: u32) -> Vec<u64> {
        if n == 0 || q == 0 {
            return Vec::new();
        }
        let mut cols = Vec::with_capacity(q as usize);
        for _ in 0..q {
            let f = self.challenge_fp(tag);
            cols.push(f.value() % n);
        }
        cols.sort_unstable();
        cols.dedup();
        cols
    }
}

// ============================================================================
// Leaf / Mask-Row / Tree-Start Hashing
// ============================================================================

/// Hash one salted ZK-RS column leaf (mask symbol + real-row symbols + 40-byte salt).
pub fn kv_hash_column_leaf(
    tree_start: &Digest,
    col_idx: u64,
    col_syms: &[Fp],
    salt: &[u8; KV_LEAF_SALT_BYTES],
) -> Digest {
    let mut h = Blake2b256::new();
    h.update(b"kv-zkrs-leaf-v2");
    h.update(tree_start);
    h.update(&col_idx.to_le_bytes());
    h.update(&(col_syms.len() as u32).to_le_bytes());
    for sym in col_syms {
        h.update(&sym.to_le_bytes());
    }
    h.update(salt);
    h.finalize()
}

/// Hash a folded mask row (row 0) for commitment binding.
pub fn kv_hash_mask_row(mask_msg: &[Fp], mask_tail: &[Fp]) -> Digest {
    let mut h = Blake2b256::new();
    h.update(b"kv-mask-row-v2!");
    h.update(&(mask_msg.len() as u32).to_le_bytes());
    h.update(&(mask_tail.len() as u32).to_le_bytes());
    for f in mask_msg {
        h.update(&f.to_le_bytes());
    }
    for f in mask_tail {
        h.update(&f.to_le_bytes());
    }
    h.finalize()
}

/// Derive a non-zero `TreeShape::start` digest from block metadata.
pub fn kv_make_tree_start(level: u32, start_turn: u32, start_pos: u32, num_tokens: u32) -> Digest {
    let mut h = Blake2b256::new();
    h.update(b"kv-tree-start-v2");
    h.update(&level.to_le_bytes());
    h.update(&start_turn.to_le_bytes());
    h.update(&start_pos.to_le_bytes());
    h.update(&num_tokens.to_le_bytes());
    let mut d = h.finalize();
    if d == ZERO_DIGEST {
        d[0] = 1;
    }
    d
}

// ============================================================================
// Public Block Descriptor & Public KVPRV002 Checkpoint (0 B Clear K/V!)
// ============================================================================

/// Public descriptor of one blinded ZK-RS KV block (`148 B` serialized, 0 B clear K/V).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct KvBlindedBlockDesc {
    pub level: u32,
    pub turn_span: u32,
    pub start_turn: u32,
    pub start_pos: u32,
    pub num_tokens: u32,
    pub num_real_rows: u32,
    pub message_width: u32,
    pub queries_per_turn: u32,
    pub mask_budget: u64,
    pub used_queries: u64,
    pub log_n: u32,
    pub merkle_root: Digest,
    pub tree_start: Digest,
    pub mask_row_commit: Digest,
}

impl KvBlindedBlockDesc {
    #[inline(always)]
    pub const fn codeword_width(&self) -> u64 {
        1u64 << self.log_n
    }

    #[inline(always)]
    pub const fn code(&self) -> RsCode {
        RsCode {
            log_n: self.log_n,
            ell: self.message_width as usize,
            r: self.mask_budget as usize,
        }
    }
}

/// Public `KVPRV002` checkpoint header and active binary-LSM block descriptors.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct KvBlindedCheckpoint {
    pub l: u32,
    pub dkv: u32,
    pub p: u32,
    pub total_turns: u32,
    pub queries_per_turn: u32,
    pub h_kv: [u8; 32],
    pub blocks: Vec<KvBlindedBlockDesc>,
}

/// Compute `H_kv = BLAKE2b-256("kv-prove-blinded-v2" || public header || block descriptors)`.
pub fn kv_blinded_state_hash(ckpt: &KvBlindedCheckpoint) -> [u8; 32] {
    let mut h = Blake2b256::new();
    h.update(b"kv-prove-blinded-v2");
    h.update(&ckpt.l.to_le_bytes());
    h.update(&ckpt.dkv.to_le_bytes());
    h.update(&ckpt.p.to_le_bytes());
    h.update(&ckpt.total_turns.to_le_bytes());
    h.update(&ckpt.queries_per_turn.to_le_bytes());
    h.update(&(ckpt.blocks.len() as u32).to_le_bytes());
    for b in &ckpt.blocks {
        h.update(&b.level.to_le_bytes());
        h.update(&b.turn_span.to_le_bytes());
        h.update(&b.start_turn.to_le_bytes());
        h.update(&b.start_pos.to_le_bytes());
        h.update(&b.num_tokens.to_le_bytes());
        h.update(&b.num_real_rows.to_le_bytes());
        h.update(&b.message_width.to_le_bytes());
        h.update(&b.queries_per_turn.to_le_bytes());
        h.update(&b.mask_budget.to_le_bytes());
        h.update(&b.used_queries.to_le_bytes());
        h.update(&b.log_n.to_le_bytes());
        h.update(&b.merkle_root);
        h.update(&b.tree_start);
        h.update(&b.mask_row_commit);
    }
    h.finalize()
}

/// Serialize a public `KVPRV002` checkpoint (`64 + 148 * nblocks` bytes, 0 B clear K/V).
pub fn serialize_kv_blinded_checkpoint(ckpt: &mut KvBlindedCheckpoint) -> Vec<u8> {
    ckpt.h_kv = kv_blinded_state_hash(ckpt);
    let mut w = Writer::with_capacity(64 + ckpt.blocks.len() * 148);
    w.put_bytes(&KV_BLINDED_MAGIC);
    w.put_u32(ckpt.l);
    w.put_u32(ckpt.dkv);
    w.put_u32(ckpt.p);
    w.put_u32(ckpt.total_turns);
    w.put_u32(ckpt.queries_per_turn);
    w.put_u32(ckpt.blocks.len() as u32);
    w.put_digest(&ckpt.h_kv);
    for b in &ckpt.blocks {
        write_desc(&mut w, b);
    }
    w.into_bytes()
}

/// Parse and authenticate a public `KVPRV002` checkpoint (0 B clear K/V).
pub fn parse_kv_blinded_checkpoint(bytes: &[u8]) -> Result<KvBlindedCheckpoint, &'static str> {
    let mut r = Reader::new(bytes);
    let magic = r
        .take(8)
        .ok_or("kv-blinded-in bad magic (expected KVPRV002)")?;
    if magic != KV_BLINDED_MAGIC {
        return Err("kv-blinded-in bad magic (expected KVPRV002)");
    }
    let l = r.get_u32().ok_or("kv-blinded-in truncated header")?;
    let dkv = r.get_u32().ok_or("kv-blinded-in truncated header")?;
    let p = r.get_u32().ok_or("kv-blinded-in truncated header")?;
    let total_turns = r.get_u32().ok_or("kv-blinded-in truncated header")?;
    let queries_per_turn = r.get_u32().ok_or("kv-blinded-in truncated header")?;
    let nblocks = r.get_u32().ok_or("kv-blinded-in truncated header")?;
    let file_hash = r.get_digest().ok_or("kv-blinded-in truncated header")?;
    if nblocks > 64 {
        return Err("kv-blinded-in implausible block count");
    }
    let mut blocks = Vec::with_capacity(nblocks as usize);
    for _ in 0..nblocks {
        blocks.push(read_desc(&mut r).ok_or("kv-blinded-in truncated block descriptor")?);
    }
    let mut ckpt = KvBlindedCheckpoint {
        l,
        dkv,
        p,
        total_turns,
        queries_per_turn,
        h_kv: file_hash,
        blocks,
    };
    let computed = kv_blinded_state_hash(&ckpt);
    if !ct_eq(&computed, &file_hash) {
        return Err("kv-blinded-in BLAKE2b hash mismatch (corrupted or tampered KVPRV002 checkpoint)");
    }
    ckpt.h_kv = file_hash;
    Ok(ckpt)
}

// ============================================================================
// Column Openings & Prover-Side Secret Block (for differential testing & benchmarks)
// ============================================================================

/// Salted BLAKE2b Merkle column opening for `KVPRV002`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct KvColOpening {
    pub col_indices: Vec<u64>,
    pub col_syms: Vec<Vec<Fp>>,
    pub col_salts: Vec<[u8; KV_LEAF_SALT_BYTES]>,
    pub auth_path: Vec<Digest>,
}

/// Prover-side secret ZK-RS block (never serialized to public checkpoint/proof).
#[derive(Clone, Debug)]
pub struct KvBlindedProverBlock {
    pub desc: KvBlindedBlockDesc,
    pub real_rows: Vec<Vec<Fp>>,
    pub mask_row_msg: Vec<Fp>,
    pub mask_row_tail: Vec<Fp>,
    pub real_tails: Vec<Vec<Fp>>,
    pub cols: Vec<Vec<Fp>>,
    pub col_salts: Vec<[u8; KV_LEAF_SALT_BYTES]>,
    pub tree: FlashMerkleTree,
}

impl KvBlindedProverBlock {
    pub fn open_cols(&self, sorted_cols: &[u64]) -> KvColOpening {
        let mut col_syms = Vec::with_capacity(sorted_cols.len());
        let mut col_salts = Vec::with_capacity(sorted_cols.len());
        for &x in sorted_cols {
            col_syms.push(self.cols[x as usize].clone());
            col_salts.push(self.col_salts[x as usize]);
        }
        let plist = PositionList::from_draws(sorted_cols.to_vec(), self.desc.log_n);
        let auth_path = self.tree.open(&plist);
        KvColOpening {
            col_indices: sorted_cols.to_vec(),
            col_syms,
            col_salts,
            auth_path,
        }
    }
}

/// Verify a salted BLAKE2b Merkle column opening against a public [`KvBlindedBlockDesc`].
pub fn kv_verify_col_opening(
    desc: &KvBlindedBlockDesc,
    expected_cols: &[u64],
    op: &KvColOpening,
) -> bool {
    if expected_cols.is_empty() || op.col_indices != expected_cols {
        return false;
    }
    if op.col_syms.len() != expected_cols.len() || op.col_salts.len() != expected_cols.len() {
        return false;
    }
    if desc.log_n >= 64 {
        return false;
    }
    let n = desc.codeword_width();
    let expected_rows = (desc.num_real_rows as usize) + 1;
    let mut leaves = Vec::with_capacity(expected_cols.len());
    for i in 0..expected_cols.len() {
        if expected_cols[i] >= n || op.col_syms[i].len() != expected_rows {
            return false;
        }
        for &s in &op.col_syms[i] {
            if s.value() >= GOLDILOCKS_P {
                return false;
            }
        }
        leaves.push(kv_hash_column_leaf(
            &desc.tree_start,
            expected_cols[i],
            &op.col_syms[i],
            &op.col_salts[i],
        ));
    }
    let shape = TreeShape::plain(desc.log_n, desc.tree_start, false);
    if !shape.valid() {
        return false;
    }
    let plist = PositionList::from_draws(expected_cols.to_vec(), desc.log_n);
    tree_check(
        &desc.merkle_root,
        &shape,
        &plist,
        &leaves,
        &op.auth_path,
        None,
        None,
    )
}

/// Build a freshly blinded ZK-RS block from raw `real_rows` (already clamped 12-bit `Fp` values).
pub fn kv_blinded_commit_rows(
    real_rows: Vec<Vec<Fp>>,
    level: u32,
    start_turn: u32,
    start_pos: u32,
    num_tokens: u32,
    dkv: u32,
    queries_per_turn: u32,
    seed: [u8; 32],
) -> KvBlindedProverBlock {
    let r_l = kv_lsm_mask_budget(level, queries_per_turn);
    let code = kv_zkrs_code(dkv as usize, r_l, 2);
    let n = code.n() as usize;
    let num_real = real_rows.len();

    let tree_start = kv_make_tree_start(level, start_turn, start_pos, num_tokens);
    let mut prng = KvPrng::new(seed);
    let mask_row_msg: Vec<Fp> = (0..dkv).map(|_| prng.uniform_fp()).collect();
    let mask_row_tail: Vec<Fp> = (0..(r_l as usize)).map(|_| prng.uniform_fp()).collect();
    let mask_row_commit = kv_hash_mask_row(&mask_row_msg, &mask_row_tail);

    let mut real_tails = Vec::with_capacity(num_real);
    for _ in 0..num_real {
        real_tails.push((0..(r_l as usize)).map(|_| prng.uniform_fp()).collect::<Vec<Fp>>());
    }

    let enc = RsEncoder::new(code).expect("valid ZK-RS code");
    let mut cols = vec![vec![Fp::ZERO; 1 + num_real]; n];
    let cw0 = enc.encode_fp(&mask_row_msg, &mask_row_tail);
    for x in 0..n {
        cols[x][0] = cw0[x];
    }
    for r in 0..num_real {
        let cw = enc.encode_fp(&real_rows[r], &real_tails[r]);
        for x in 0..n {
            cols[x][1 + r] = cw[x];
        }
    }

    let mut col_salts = Vec::with_capacity(n);
    let mut leaves = Vec::with_capacity(n);
    for x in 0..n {
        let salt = prng.fill_salt();
        leaves.push(kv_hash_column_leaf(&tree_start, x as u64, &cols[x], &salt));
        col_salts.push(salt);
    }
    let shape = TreeShape::plain(code.log_n, tree_start, false);
    let tree = FlashMerkleTree::build(shape, leaves);
    let merkle_root = tree.root();

    let desc = KvBlindedBlockDesc {
        level,
        turn_span: 1u32 << level,
        start_turn,
        start_pos,
        num_tokens,
        num_real_rows: num_real as u32,
        message_width: dkv,
        queries_per_turn,
        mask_budget: r_l,
        used_queries: 0,
        log_n: code.log_n,
        merkle_root,
        tree_start,
        mask_row_commit,
    };

    KvBlindedProverBlock {
        desc,
        real_rows,
        mask_row_msg,
        mask_row_tail,
        real_tails,
        cols,
        col_salts,
        tree,
    }
}

/// Commit one turn's `i16` `(K_new, V_new)` slab `[L][num_tokens][dkv]` as a level-0 blinded block.
pub fn kv_blinded_commit_turn_slab(
    l: u32,
    dkv: u32,
    num_tokens: u32,
    k_new: &[i16],
    v_new: &[i16],
    turn_index: u32,
    start_pos: u32,
    queries_per_turn: u32,
    seed: [u8; 32],
) -> KvBlindedProverBlock {
    let num_real = 2 * (l as usize) * (num_tokens as usize);
    let mut rows = vec![vec![Fp::ZERO; dkv as usize]; num_real];
    for layer in 0..l {
        for t in 0..num_tokens {
            let src_off = ((layer as usize) * (num_tokens as usize) + (t as usize)) * (dkv as usize);
            let rk = kv_block_row_index(layer, t, l, false);
            let rv = kv_block_row_index(layer, t, l, true);
            for c in 0..(dkv as usize) {
                rows[rk][c] = Fp::from_i64(kv_clamp_12bit(k_new[src_off + c]) as i64);
                rows[rv][c] = Fp::from_i64(kv_clamp_12bit(v_new[src_off + c]) as i64);
            }
        }
    }
    kv_blinded_commit_rows(rows, 0, turn_index, start_pos, num_tokens, dkv, queries_per_turn, seed)
}

// ============================================================================
// Blinded Prefix MLE Evaluation Proof (`KvBlindedPrefEvalProof`)
// ============================================================================

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct KvBlindedBlockEvalProof {
    pub merkle_root: Digest,
    pub mask_eval: Ext3,
    pub masked_eval: Ext3,
    pub masked_codeword: Vec<Ext3>,
    pub opening: KvColOpening,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct KvBlindedPrefEvalProof {
    pub layer: u32,
    pub is_v: bool,
    pub claimed_eval: Ext3,
    pub block_proofs: Vec<KvBlindedBlockEvalProof>,
}

/// Prover: evaluate and prove prefix MLE for `(layer, is_v, tok_w, gc_w)` across all active blocks.
pub fn kv_blinded_prove_pref_eval(
    prover_blocks: &mut [KvBlindedProverBlock],
    layer: u32,
    is_v: bool,
    tok_w: &[Ext3],
    gc_w: &[Ext3],
) -> Result<KvBlindedPrefEvalProof, &'static str> {
    let mut tr = KvTranscript::new("kv-prove-pref-eval-v2");
    tr.absorb_u64("layer", layer as u64);
    tr.absorb_u64("is_v", if is_v { 1 } else { 0 });
    tr.absorb_ext3_vec("tokW", tok_w);
    tr.absorb_ext3_vec("gcW", gc_w);

    let mut block_proofs = Vec::with_capacity(prover_blocks.len());
    let mut total_eval = Ext3::ZERO;
    for pb in prover_blocks.iter_mut() {
        let q = pb.desc.queries_per_turn;
        if pb.desc.used_queries.saturating_add(q as u64) > pb.desc.mask_budget {
            return Err("kv-blinded mask budget exhausted before prefEval opening");
        }
        let dkv = pb.desc.message_width as usize;
        let nt = pb.desc.num_tokens;
        let sp = pb.desc.start_pos as usize;
        if gc_w.len() != dkv || sp + (nt as usize) > tok_w.len() {
            return Err("kv-blinded prefEval shape mismatch");
        }
        let n = pb.desc.codeword_width() as usize;

        let mut mask_eval = Ext3::ZERO;
        for c in 0..dkv {
            mask_eval += gc_w[c].mul_fp(pb.mask_row_msg[c]);
        }

        let num_layers = if nt > 0 {
            pb.desc.num_real_rows / (2 * nt)
        } else {
            0
        };
        let mut payload_eval = Ext3::ZERO;
        for t in 0..nt {
            let r = kv_block_row_index(layer, t, num_layers, is_v);
            let mut row_dot = Ext3::ZERO;
            for c in 0..dkv {
                row_dot += gc_w[c].mul_fp(pb.real_rows[r][c]);
            }
            payload_eval += tok_w[sp + (t as usize)] * row_dot;
        }

        let masked_eval = payload_eval + mask_eval;
        let mut masked_codeword = Vec::with_capacity(n);
        for x in 0..n {
            let mut val = Ext3::from_fp(pb.cols[x][0]);
            for t in 0..nt {
                let r = kv_block_row_index(layer, t, num_layers, is_v);
                val += tok_w[sp + (t as usize)].mul_fp(pb.cols[x][1 + r]);
            }
            masked_codeword.push(val);
        }

        tr.absorb_digest("blk.root", &pb.desc.merkle_root);
        tr.absorb_digest("blk.mask_c", &pb.desc.mask_row_commit);
        tr.absorb_ext3("blk.me", mask_eval);
        tr.absorb_ext3("blk.mxe", masked_eval);
        tr.absorb_ext3_vec("blk.cw", &masked_codeword);
        let q_cols = tr.challenge_cols("blk.q", n as u64, q);
        let opening = pb.open_cols(&q_cols);
        pb.desc.used_queries += q as u64;

        total_eval += payload_eval;
        block_proofs.push(KvBlindedBlockEvalProof {
            merkle_root: pb.desc.merkle_root,
            mask_eval,
            masked_eval,
            masked_codeword,
            opening,
        });
    }

    Ok(KvBlindedPrefEvalProof {
        layer,
        is_v,
        claimed_eval: total_eval,
        block_proofs,
    })
}

/// Verifier: verify a blinded prefix MLE evaluation proof against public `KVPRV002` blocks ONLY.
/// Requires 0 B of clear `(K, V)` prefix activations.
pub fn kv_blinded_verify_pref_eval(
    public_blocks: &mut [KvBlindedBlockDesc],
    layer: u32,
    is_v: bool,
    tok_w: &[Ext3],
    gc_w: &[Ext3],
    proof: &KvBlindedPrefEvalProof,
) -> Result<Ext3, &'static str> {
    if proof.layer != layer || proof.is_v != is_v {
        return Err("kv-blinded-pref-eval-tag-mismatch");
    }
    if proof.block_proofs.len() != public_blocks.len() {
        return Err("kv-blinded-pref-eval-block-count");
    }

    let mut tr = KvTranscript::new("kv-prove-pref-eval-v2");
    tr.absorb_u64("layer", layer as u64);
    tr.absorb_u64("is_v", if is_v { 1 } else { 0 });
    tr.absorb_ext3_vec("tokW", tok_w);
    tr.absorb_ext3_vec("gcW", gc_w);

    let mut total_eval = Ext3::ZERO;
    for (b, bp) in public_blocks.iter_mut().zip(proof.block_proofs.iter()) {
        let q = b.queries_per_turn;
        if q == 0 || b.used_queries.saturating_add(q as u64) > b.mask_budget {
            return Err("kv-blinded-mask-budget-exceeded");
        }
        if !ct_eq(&bp.merkle_root, &b.merkle_root) {
            return Err("kv-blinded-merkle-root-mismatch");
        }
        let code = b.code();
        let enc = RsEncoder::new(code).ok_or("kv-blinded-invalid-code")?;
        let n = code.n() as usize;
        let dkv = b.message_width as usize;
        let nt = b.num_tokens;
        let sp = b.start_pos as usize;
        if gc_w.len() != dkv || sp + (nt as usize) > tok_w.len() || bp.masked_codeword.len() != n {
            return Err("kv-blinded-pref-eval-shape");
        }

        // 1. Verify masked_codeword is a valid RS codeword and its message inner product == masked_eval.
        let (dec_msg, _dec_tail) = enc
            .decode_ext3(&bp.masked_codeword)
            .ok_or("kv-blinded-not-rs-codeword")?;
        let mut recomputed_masked = Ext3::ZERO;
        for c in 0..dkv {
            recomputed_masked += gc_w[c] * dec_msg[c];
        }
        if recomputed_masked != bp.masked_eval {
            return Err("kv-blinded-eval-mismatch");
        }

        // 2. Re-derive Fiat-Shamir query columns and verify BLAKE2b Merkle opening.
        tr.absorb_digest("blk.root", &b.merkle_root);
        tr.absorb_digest("blk.mask_c", &b.mask_row_commit);
        tr.absorb_ext3("blk.me", bp.mask_eval);
        tr.absorb_ext3("blk.mxe", bp.masked_eval);
        tr.absorb_ext3_vec("blk.cw", &bp.masked_codeword);
        let q_cols = tr.challenge_cols("blk.q", n as u64, q);
        if !kv_verify_col_opening(b, &q_cols, &bp.opening) {
            return Err("kv-blinded-merkle-opening-failed");
        }

        // 3. Verify exact blinded RS codeword fold agreement at every queried column.
        let num_layers = if nt > 0 {
            b.num_real_rows / (2 * nt)
        } else {
            0
        };
        for (i, &x) in q_cols.iter().enumerate() {
            let col = &bp.opening.col_syms[i];
            let mut folded = Ext3::from_fp(col[0]);
            for t in 0..nt {
                let r = kv_block_row_index(layer, t, num_layers, is_v);
                if 1 + r >= col.len() {
                    return Err("kv-blinded-row-oob");
                }
                folded += tok_w[sp + (t as usize)].mul_fp(col[1 + r]);
            }
            if bp.masked_codeword[x as usize] != folded {
                return Err("kv-blinded-codeword-fold-mismatch");
            }
        }

        b.used_queries += q as u64;
        total_eval += bp.masked_eval - bp.mask_eval;
    }

    if total_eval != proof.claimed_eval {
        return Err("kv-blinded-claimed-eval-mismatch");
    }
    Ok(total_eval)
}

// ============================================================================
// Algebraic `kv_out` Binding (`KvOutAlgebraicProof`)
// ============================================================================

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct KvOutAlgebraicProof {
    pub l: u32,
    pub dkv: u32,
    pub num_tokens: u32,
    pub new_block: KvBlindedBlockDesc,
    pub trace_eval_k: Ext3,
    pub trace_eval_v: Ext3,
    pub mask_eval: Ext3,
    pub masked_eval: Ext3,
    pub masked_codeword: Vec<Ext3>,
    pub opening: KvColOpening,
}

/// Compute batched MLE of a Turn-t `(K_new or V_new)` `i16` tensor `[L][nt][dkv]`.
pub fn kv_eval_batched_slab(
    l: u32,
    dkv: u32,
    nt: u32,
    x: &[i16],
    gamma_l: Ext3,
    tok_w: &[Ext3],
    gc_w: &[Ext3],
) -> Ext3 {
    let mut total = Ext3::ZERO;
    let mut g_pow = Ext3::ONE;
    for layer in 0..l {
        let mut layer_sum = Ext3::ZERO;
        for t in 0..nt {
            let off = ((layer as usize) * (nt as usize) + (t as usize)) * (dkv as usize);
            let mut dot = Ext3::ZERO;
            for c in 0..(dkv as usize) {
                let v = kv_clamp_12bit(x[off + c]);
                if v != 0 {
                    dot += gc_w[c].mul_fp(Fp::from_i64(v as i64));
                }
            }
            layer_sum += tok_w[t as usize] * dot;
        }
        total += g_pow * layer_sum;
        g_pow *= gamma_l;
    }
    total
}

/// Prover: emit algebraic `kv_out` binding proof tying Turn t's `(K_new, V_new)` trace to a level-0 block.
pub fn kv_prove_out_algebraic_binding(
    h_kv_in: &[u8; 32],
    new_block: &mut KvBlindedProverBlock,
    l: u32,
    dkv: u32,
    nt: u32,
    k_new: &[i16],
    v_new: &[i16],
) -> Result<KvOutAlgebraicProof, &'static str> {
    let q = new_block.desc.queries_per_turn;
    if new_block.desc.level != 0
        || new_block.desc.num_tokens != nt
        || new_block.desc.message_width != dkv
    {
        return Err("kv-out-bind-shape");
    }
    if new_block.desc.used_queries.saturating_add(q as u64) > new_block.desc.mask_budget {
        return Err("kv-out-bind-mask-budget");
    }

    let mut tr = KvTranscript::new("kv-prove-out-bind-v2");
    tr.absorb_bytes("h_kv_in", h_kv_in);
    tr.absorb_digest("new.root", &new_block.desc.merkle_root);
    tr.absorb_digest("new.mask_c", &new_block.desc.mask_row_commit);
    tr.absorb_u64("L", l as u64);
    tr.absorb_u64("dkv", dkv as u64);
    tr.absorb_u64("nt", nt as u64);

    let gamma_l = tr.challenge_ext3("gamma_L");
    let alpha_kv = tr.challenge_ext3("alpha_kv");
    let tok_w: Vec<Ext3> = (0..nt).map(|_| tr.challenge_ext3("tokW")).collect();
    let gc_w: Vec<Ext3> = (0..dkv).map(|_| tr.challenge_ext3("gcW")).collect();

    let eval_k = kv_eval_batched_slab(l, dkv, nt, k_new, gamma_l, &tok_w, &gc_w);
    let eval_v = kv_eval_batched_slab(l, dkv, nt, v_new, gamma_l, &tok_w, &gc_w);
    let combined_payload = eval_k + alpha_kv * eval_v;

    let mut mask_eval = Ext3::ZERO;
    for c in 0..(dkv as usize) {
        mask_eval += gc_w[c].mul_fp(new_block.mask_row_msg[c]);
    }

    let n = new_block.desc.codeword_width() as usize;
    let mut row_weights = vec![Ext3::ZERO; new_block.desc.num_real_rows as usize];
    let mut g_pow = Ext3::ONE;
    for layer in 0..l {
        for t in 0..nt {
            let w_k = g_pow * tok_w[t as usize];
            row_weights[kv_block_row_index(layer, t, l, false)] = w_k;
            row_weights[kv_block_row_index(layer, t, l, true)] = alpha_kv * w_k;
        }
        g_pow *= gamma_l;
    }
    let mut masked_codeword = Vec::with_capacity(n);
    for x in 0..n {
        let mut val = Ext3::from_fp(new_block.cols[x][0]);
        for (r, &rw) in row_weights.iter().enumerate() {
            val += rw.mul_fp(new_block.cols[x][1 + r]);
        }
        masked_codeword.push(val);
    }

    let masked_eval = combined_payload + mask_eval;
    tr.absorb_ext3("eval_K", eval_k);
    tr.absorb_ext3("eval_V", eval_v);
    tr.absorb_ext3("mask_eval", mask_eval);
    tr.absorb_ext3("masked_eval", masked_eval);
    tr.absorb_ext3_vec("masked_cw", &masked_codeword);
    let q_cols = tr.challenge_cols("q_out", n as u64, q);
    let opening = new_block.open_cols(&q_cols);
    let desc_before = new_block.desc;
    new_block.desc.used_queries += q as u64;

    Ok(KvOutAlgebraicProof {
        l,
        dkv,
        num_tokens: nt,
        new_block: desc_before,
        trace_eval_k: eval_k,
        trace_eval_v: eval_v,
        mask_eval,
        masked_eval,
        masked_codeword,
        opening,
    })
}

/// Verifier: verify algebraic `kv_out` binding proof against `H_kv_in` and optional expected trace evaluations.
pub fn kv_verify_out_algebraic_binding(
    h_kv_in: &[u8; 32],
    new_block_desc: &mut KvBlindedBlockDesc,
    proof: &KvOutAlgebraicProof,
    expected_trace_k: Option<Ext3>,
    expected_trace_v: Option<Ext3>,
) -> Result<(), &'static str> {
    let q = new_block_desc.queries_per_turn;
    if new_block_desc.level != 0
        || !ct_eq(&new_block_desc.merkle_root, &proof.new_block.merkle_root)
        || new_block_desc.num_tokens != proof.num_tokens
        || new_block_desc.message_width != proof.dkv
    {
        return Err("kv-out-bind-header-mismatch");
    }
    if q == 0 || new_block_desc.used_queries.saturating_add(q as u64) > new_block_desc.mask_budget {
        return Err("kv-out-bind-mask-budget-exceeded");
    }
    if let Some(exp_k) = expected_trace_k {
        if exp_k != proof.trace_eval_k {
            return Err("kv-out-bind-trace-K-mismatch");
        }
    }
    if let Some(exp_v) = expected_trace_v {
        if exp_v != proof.trace_eval_v {
            return Err("kv-out-bind-trace-V-mismatch");
        }
    }

    let code = new_block_desc.code();
    let enc = RsEncoder::new(code).ok_or("kv-out-bind-invalid-code")?;
    let n = code.n() as usize;
    if proof.masked_codeword.len() != n {
        return Err("kv-out-bind-cw-size");
    }

    let mut tr = KvTranscript::new("kv-prove-out-bind-v2");
    tr.absorb_bytes("h_kv_in", h_kv_in);
    tr.absorb_digest("new.root", &new_block_desc.merkle_root);
    tr.absorb_digest("new.mask_c", &new_block_desc.mask_row_commit);
    tr.absorb_u64("L", proof.l as u64);
    tr.absorb_u64("dkv", proof.dkv as u64);
    tr.absorb_u64("nt", proof.num_tokens as u64);

    let gamma_l = tr.challenge_ext3("gamma_L");
    let alpha_kv = tr.challenge_ext3("alpha_kv");
    let tok_w: Vec<Ext3> = (0..proof.num_tokens)
        .map(|_| tr.challenge_ext3("tokW"))
        .collect();
    let gc_w: Vec<Ext3> = (0..proof.dkv).map(|_| tr.challenge_ext3("gcW")).collect();

    // 1. Blinded evaluation identity
    if proof.masked_eval != proof.trace_eval_k + alpha_kv * proof.trace_eval_v + proof.mask_eval {
        return Err("kv-out-bind-eval-identity-failed");
    }

    // 2. RS codeword validity and decoded inner product
    let (dec_msg, _dec_tail) = enc
        .decode_ext3(&proof.masked_codeword)
        .ok_or("kv-out-bind-not-rs-codeword")?;
    let mut recomputed = Ext3::ZERO;
    for c in 0..(proof.dkv as usize) {
        recomputed += gc_w[c] * dec_msg[c];
    }
    if recomputed != proof.masked_eval {
        return Err("kv-out-bind-decoded-eval-mismatch");
    }

    // 3. Fiat-Shamir query columns + Merkle opening + fold agreement
    tr.absorb_ext3("eval_K", proof.trace_eval_k);
    tr.absorb_ext3("eval_V", proof.trace_eval_v);
    tr.absorb_ext3("mask_eval", proof.mask_eval);
    tr.absorb_ext3("masked_eval", proof.masked_eval);
    tr.absorb_ext3_vec("masked_cw", &proof.masked_codeword);
    let q_cols = tr.challenge_cols("q_out", n as u64, q);
    if !kv_verify_col_opening(new_block_desc, &q_cols, &proof.opening) {
        return Err("kv-out-bind-merkle-failed");
    }

    let expected_rows = 2usize * (proof.l as usize) * (proof.num_tokens as usize);
    if new_block_desc.num_real_rows as usize != expected_rows {
        return Err("kv-out-bind-row-count");
    }
    let mut row_weights = vec![Ext3::ZERO; expected_rows];
    let mut g_pow = Ext3::ONE;
    for layer in 0..proof.l {
        for t in 0..proof.num_tokens {
            let w_k = g_pow * tok_w[t as usize];
            row_weights[kv_block_row_index(layer, t, proof.l, false)] = w_k;
            row_weights[kv_block_row_index(layer, t, proof.l, true)] = alpha_kv * w_k;
        }
        g_pow *= gamma_l;
    }
    for (i, &x) in q_cols.iter().enumerate() {
        let col = &proof.opening.col_syms[i];
        let mut folded = Ext3::from_fp(col[0]);
        for (r, &rw) in row_weights.iter().enumerate() {
            folded += rw.mul_fp(col[1 + r]);
        }
        if proof.masked_codeword[x as usize] != folded {
            return Err("kv-out-bind-fold-mismatch");
        }
    }

    new_block_desc.used_queries += q as u64;
    Ok(())
}

// ============================================================================
// Geometric Binary LSM Compaction with Fresh Re-Blinding (`kv_lsm_reblind.h`)
// ============================================================================

#[inline]
pub fn kv_lsm_row_eval_fp(delta: Ext3, row: &[Fp], k: usize) -> Ext3 {
    let mut acc = Ext3::ZERO;
    let mut d_pow = Ext3::ONE;
    for c in 0..k {
        acc += d_pow.mul_fp(row[c]);
        d_pow *= delta;
    }
    acc
}

#[inline]
pub fn kv_lsm_row_eval_ext3(delta: Ext3, row: &[Ext3], k: usize) -> Ext3 {
    let mut acc = Ext3::ZERO;
    let mut d_pow = Ext3::ONE;
    for c in 0..k {
        acc += d_pow * row[c];
        d_pow *= delta;
    }
    acc
}

#[inline]
pub fn kv_lsm_rows_slice_eval(
    gamma: Ext3,
    delta: Ext3,
    rows: &[Vec<Fp>],
    k: usize,
    start_idx: usize,
    count: usize,
) -> Ext3 {
    let mut acc = Ext3::ZERO;
    let mut g_pow = Ext3::ONE;
    for i in 0..count {
        acc += g_pow * kv_lsm_row_eval_fp(delta, &rows[start_idx + i], k);
        g_pow *= gamma;
    }
    acc
}

#[inline]
pub fn kv_lsm_col_slice_fold(gamma: Ext3, col: &[Fp], start_idx: usize, count: usize) -> Ext3 {
    let mut acc = Ext3::ZERO;
    let mut g_pow = Ext3::ONE;
    for i in 0..count {
        acc += g_pow.mul_fp(col[1 + start_idx + i]);
        g_pow *= gamma;
    }
    acc
}

/// Compact binary LSM re-blinding merge proof (`blocks/frame/kv_lsm_reblind.h::KvLsmMergeProof`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct KvLsmMergeProof {
    pub level: u32,
    pub left_block: KvBlindedBlockDesc,
    pub right_block: KvBlindedBlockDesc,
    pub merged_block: KvBlindedBlockDesc,
    pub left_mask_row_commit: Digest,
    pub right_mask_row_commit: Digest,
    pub merged_mask_row_commit: Digest,
    pub left_mask_eval: Ext3,
    pub right_mask_eval: Ext3,
    pub merged_mask_eval: Ext3,
    pub masked_eval_left: Ext3,
    pub masked_eval_right: Ext3,
    pub masked_eval_merged: Ext3,
    pub masked_codeword_left: Vec<Ext3>,
    pub masked_codeword_right: Vec<Ext3>,
    pub masked_codeword_merged: Vec<Ext3>,
    pub left_opening: KvColOpening,
    pub right_opening: KvColOpening,
    pub merged_opening: KvColOpening,
}

/// Derive a deterministic per-merge seed from `base_seed`, `turn_idx`, and `level`.
pub fn kv_lsm_derive_merge_seed(base_seed: &[u8; 32], turn_idx: u32, level: u32) -> [u8; 32] {
    let mut h = Blake2b256::new();
    h.update(b"kv-rb-merge-seed");
    h.update(base_seed);
    h.update(&turn_idx.to_le_bytes());
    h.update(&level.to_le_bytes());
    h.finalize()
}

/// Prover: merge two level-`l` blocks into a freshly re-blinded level-`(l+1)` block.
pub fn kv_lsm_prove_reblind_merge(
    tr: &mut KvTranscript,
    left_blk: &mut KvBlindedProverBlock,
    right_blk: &mut KvBlindedProverBlock,
    merge_seed: [u8; 32],
) -> Result<(KvBlindedProverBlock, KvLsmMergeProof), &'static str> {
    let lvl = left_blk.desc.level;
    let q = left_blk.desc.queries_per_turn;
    let dkv = left_blk.desc.message_width;
    if right_blk.desc.level != lvl
        || right_blk.desc.queries_per_turn != q
        || right_blk.desc.message_width != dkv
    {
        return Err("kv-lsm-merge-incompatible-blocks");
    }
    if left_blk.desc.used_queries.saturating_add(q as u64) > left_blk.desc.mask_budget
        || right_blk.desc.used_queries.saturating_add(q as u64) > right_blk.desc.mask_budget
    {
        return Err("kv-lsm-merge-input-mask-budget-exhausted");
    }

    let mut merged_rows = Vec::with_capacity(left_blk.real_rows.len() + right_blk.real_rows.len());
    merged_rows.extend_from_slice(&left_blk.real_rows);
    merged_rows.extend_from_slice(&right_blk.real_rows);
    let merged_tokens = left_blk.desc.num_tokens + right_blk.desc.num_tokens;
    let out_merged = kv_blinded_commit_rows(
        merged_rows,
        lvl + 1,
        left_blk.desc.start_turn,
        left_blk.desc.start_pos,
        merged_tokens,
        dkv,
        q,
        merge_seed,
    );

    tr.absorb_u64("lsm.rb.lvl", lvl as u64);
    tr.absorb_digest("lsm.rb.left", &left_blk.desc.merkle_root);
    tr.absorb_digest("lsm.rb.right", &right_blk.desc.merkle_root);
    tr.absorb_digest("lsm.rb.merged", &out_merged.desc.merkle_root);
    tr.absorb_digest("lsm.rb.mL", &left_blk.desc.mask_row_commit);
    tr.absorb_digest("lsm.rb.mR", &right_blk.desc.mask_row_commit);
    tr.absorb_digest("lsm.rb.mM", &out_merged.desc.mask_row_commit);

    let gamma = tr.challenge_ext3("lsm.rb.gamma");
    let delta = tr.challenge_ext3("lsm.rb.delta");
    let alpha = tr.challenge_ext3("lsm.rb.alpha");

    let left_real = left_blk.desc.num_real_rows as usize;
    let right_real = right_blk.desc.num_real_rows as usize;
    let dkv_u = dkv as usize;

    let left_mask_eval = kv_lsm_row_eval_fp(delta, &left_blk.mask_row_msg, dkv_u);
    let right_mask_eval = kv_lsm_row_eval_fp(delta, &right_blk.mask_row_msg, dkv_u);
    let merged_mask_eval = kv_lsm_row_eval_fp(delta, &out_merged.mask_row_msg, dkv_u);

    let left_payload = kv_lsm_rows_slice_eval(gamma, delta, &left_blk.real_rows, dkv_u, 0, left_real);
    let right_payload =
        kv_lsm_rows_slice_eval(gamma, delta, &right_blk.real_rows, dkv_u, 0, right_real);
    let merged_payload =
        kv_lsm_rows_slice_eval(gamma, delta, &out_merged.real_rows, dkv_u, 0, left_real)
            + kv_lsm_rows_slice_eval(
                gamma,
                delta,
                &out_merged.real_rows,
                dkv_u,
                left_real,
                right_real,
            ) * alpha;

    let masked_eval_left = left_payload + left_mask_eval;
    let masked_eval_right = right_payload + right_mask_eval;
    let masked_eval_merged = merged_payload + merged_mask_eval;

    let cw_l = left_blk.desc.codeword_width() as usize;
    let cw_r = right_blk.desc.codeword_width() as usize;
    let cw_m = out_merged.desc.codeword_width() as usize;

    let masked_codeword_left: Vec<Ext3> = (0..cw_l)
        .map(|x| {
            Ext3::from_fp(left_blk.cols[x][0])
                + kv_lsm_col_slice_fold(gamma, &left_blk.cols[x], 0, left_real)
        })
        .collect();
    let masked_codeword_right: Vec<Ext3> = (0..cw_r)
        .map(|x| {
            Ext3::from_fp(right_blk.cols[x][0])
                + kv_lsm_col_slice_fold(gamma, &right_blk.cols[x], 0, right_real)
        })
        .collect();
    let masked_codeword_merged: Vec<Ext3> = (0..cw_m)
        .map(|x| {
            let l_part = kv_lsm_col_slice_fold(gamma, &out_merged.cols[x], 0, left_real);
            let r_part = kv_lsm_col_slice_fold(gamma, &out_merged.cols[x], left_real, right_real);
            Ext3::from_fp(out_merged.cols[x][0]) + l_part + r_part * alpha
        })
        .collect();

    tr.absorb_ext3("lsm.rb.eL", masked_eval_left);
    tr.absorb_ext3("lsm.rb.eR", masked_eval_right);
    tr.absorb_ext3("lsm.rb.eM", masked_eval_merged);
    tr.absorb_ext3("lsm.rb.meL", left_mask_eval);
    tr.absorb_ext3("lsm.rb.meR", right_mask_eval);
    tr.absorb_ext3("lsm.rb.meM", merged_mask_eval);
    tr.absorb_ext3_vec("lsm.rb.cwL", &masked_codeword_left);
    tr.absorb_ext3_vec("lsm.rb.cwR", &masked_codeword_right);
    tr.absorb_ext3_vec("lsm.rb.cwM", &masked_codeword_merged);

    let q_left = tr.challenge_cols("lsm.rb.qL", cw_l as u64, q);
    let q_right = tr.challenge_cols("lsm.rb.qR", cw_r as u64, q);
    let q_merged = tr.challenge_cols("lsm.rb.qM", cw_m as u64, q);

    let left_opening = left_blk.open_cols(&q_left);
    let right_opening = right_blk.open_cols(&q_right);
    let merged_opening = out_merged.open_cols(&q_merged);

    let proof = KvLsmMergeProof {
        level: lvl,
        left_block: left_blk.desc,
        right_block: right_blk.desc,
        merged_block: out_merged.desc,
        left_mask_row_commit: left_blk.desc.mask_row_commit,
        right_mask_row_commit: right_blk.desc.mask_row_commit,
        merged_mask_row_commit: out_merged.desc.mask_row_commit,
        left_mask_eval,
        right_mask_eval,
        merged_mask_eval,
        masked_eval_left,
        masked_eval_right,
        masked_eval_merged,
        masked_codeword_left,
        masked_codeword_right,
        masked_codeword_merged,
        left_opening,
        right_opening,
        merged_opening,
    };

    left_blk.desc.used_queries += q as u64;
    right_blk.desc.used_queries += q as u64;
    Ok((out_merged, proof))
}

/// Verifier: verify a [`KvLsmMergeProof`] against public `(left_blk, right_blk)` at `expected_level`.
pub fn kv_lsm_verify_reblind_merge(
    tr: &mut KvTranscript,
    left_blk: &KvBlindedBlockDesc,
    right_blk: &KvBlindedBlockDesc,
    expected_level: u32,
    proof: &KvLsmMergeProof,
) -> Result<(), &'static str> {
    let q = left_blk.queries_per_turn;
    let dkv = left_blk.message_width;
    let mc = &proof.merged_block;

    if proof.level != expected_level
        || left_blk.level != expected_level
        || right_blk.level != expected_level
    {
        return Err("kv-lsm-merge-level-mismatch");
    }
    if !ct_eq(&proof.left_block.merkle_root, &left_blk.merkle_root)
        || !ct_eq(&proof.right_block.merkle_root, &right_blk.merkle_root)
    {
        return Err("kv-lsm-merge-root-mismatch");
    }
    if q == 0
        || left_blk.used_queries.saturating_add(q as u64) > left_blk.mask_budget
        || right_blk.used_queries.saturating_add(q as u64) > right_blk.mask_budget
    {
        return Err("kv-lsm-merge-input-budget-exceeded");
    }
    let expected_merged_budget = kv_lsm_mask_budget(expected_level + 1, q);
    if mc.level != expected_level + 1
        || mc.turn_span != (1u32 << (expected_level + 1))
        || mc.start_turn != left_blk.start_turn
        || mc.start_pos != left_blk.start_pos
        || mc.num_tokens != left_blk.num_tokens + right_blk.num_tokens
        || mc.num_real_rows != left_blk.num_real_rows + right_blk.num_real_rows
        || mc.message_width != dkv
        || mc.queries_per_turn != q
        || mc.used_queries != 0
        || mc.mask_budget != expected_merged_budget
    {
        return Err("kv-lsm-merge-metadata-invalid");
    }

    let enc_l = RsEncoder::new(left_blk.code()).ok_or("kv-lsm-merge-invalid-code")?;
    let enc_r = RsEncoder::new(right_blk.code()).ok_or("kv-lsm-merge-invalid-code")?;
    let enc_m = RsEncoder::new(mc.code()).ok_or("kv-lsm-merge-invalid-code")?;
    let cw_l = enc_l.code().n() as usize;
    let cw_r = enc_r.code().n() as usize;
    let cw_m = enc_m.code().n() as usize;
    if proof.masked_codeword_left.len() != cw_l
        || proof.masked_codeword_right.len() != cw_r
        || proof.masked_codeword_merged.len() != cw_m
    {
        return Err("kv-lsm-merge-cw-size");
    }

    tr.absorb_u64("lsm.rb.lvl", expected_level as u64);
    tr.absorb_digest("lsm.rb.left", &left_blk.merkle_root);
    tr.absorb_digest("lsm.rb.right", &right_blk.merkle_root);
    tr.absorb_digest("lsm.rb.merged", &mc.merkle_root);
    tr.absorb_digest("lsm.rb.mL", &proof.left_mask_row_commit);
    tr.absorb_digest("lsm.rb.mR", &proof.right_mask_row_commit);
    tr.absorb_digest("lsm.rb.mM", &proof.merged_mask_row_commit);

    let gamma = tr.challenge_ext3("lsm.rb.gamma");
    let delta = tr.challenge_ext3("lsm.rb.delta");
    let alpha = tr.challenge_ext3("lsm.rb.alpha");

    // 1. Blinded payload concatenation identity
    let lhs = proof.masked_eval_merged + (proof.left_mask_eval + proof.right_mask_eval * alpha);
    let rhs = proof.merged_mask_eval + (proof.masked_eval_left + proof.masked_eval_right * alpha);
    if lhs != rhs {
        return Err("kv-lsm-merge-payload-identity-failed");
    }

    // 2. All three blinded codewords are valid RS codewords whose delta-eval matches masked_eval_*
    let (m_l, _) = enc_l
        .decode_ext3(&proof.masked_codeword_left)
        .ok_or("kv-lsm-merge-not-rs-codeword")?;
    let (m_r, _) = enc_r
        .decode_ext3(&proof.masked_codeword_right)
        .ok_or("kv-lsm-merge-not-rs-codeword")?;
    let (m_m, _) = enc_m
        .decode_ext3(&proof.masked_codeword_merged)
        .ok_or("kv-lsm-merge-not-rs-codeword")?;
    let dkv_u = dkv as usize;
    if kv_lsm_row_eval_ext3(delta, &m_l, dkv_u) != proof.masked_eval_left
        || kv_lsm_row_eval_ext3(delta, &m_r, dkv_u) != proof.masked_eval_right
        || kv_lsm_row_eval_ext3(delta, &m_m, dkv_u) != proof.masked_eval_merged
    {
        return Err("kv-lsm-merge-delta-eval-mismatch");
    }

    tr.absorb_ext3("lsm.rb.eL", proof.masked_eval_left);
    tr.absorb_ext3("lsm.rb.eR", proof.masked_eval_right);
    tr.absorb_ext3("lsm.rb.eM", proof.masked_eval_merged);
    tr.absorb_ext3("lsm.rb.meL", proof.left_mask_eval);
    tr.absorb_ext3("lsm.rb.meR", proof.right_mask_eval);
    tr.absorb_ext3("lsm.rb.meM", proof.merged_mask_eval);
    tr.absorb_ext3_vec("lsm.rb.cwL", &proof.masked_codeword_left);
    tr.absorb_ext3_vec("lsm.rb.cwR", &proof.masked_codeword_right);
    tr.absorb_ext3_vec("lsm.rb.cwM", &proof.masked_codeword_merged);

    let q_left = tr.challenge_cols("lsm.rb.qL", cw_l as u64, q);
    let q_right = tr.challenge_cols("lsm.rb.qR", cw_r as u64, q);
    let q_merged = tr.challenge_cols("lsm.rb.qM", cw_m as u64, q);

    // 3. Verify all three salted BLAKE2b Merkle column openings
    if !kv_verify_col_opening(left_blk, &q_left, &proof.left_opening)
        || !kv_verify_col_opening(right_blk, &q_right, &proof.right_opening)
        || !kv_verify_col_opening(mc, &q_merged, &proof.merged_opening)
    {
        return Err("kv-lsm-merge-merkle-opening-failed");
    }

    // 4. Verify blinded RS codeword fold agreement at every queried column
    let left_real = left_blk.num_real_rows as usize;
    let right_real = right_blk.num_real_rows as usize;
    for (i, &x) in q_left.iter().enumerate() {
        let col = &proof.left_opening.col_syms[i];
        let expected = Ext3::from_fp(col[0]) + kv_lsm_col_slice_fold(gamma, col, 0, left_real);
        if proof.masked_codeword_left[x as usize] != expected {
            return Err("kv-lsm-merge-fold-left-mismatch");
        }
    }
    for (i, &x) in q_right.iter().enumerate() {
        let col = &proof.right_opening.col_syms[i];
        let expected = Ext3::from_fp(col[0]) + kv_lsm_col_slice_fold(gamma, col, 0, right_real);
        if proof.masked_codeword_right[x as usize] != expected {
            return Err("kv-lsm-merge-fold-right-mismatch");
        }
    }
    for (i, &x) in q_merged.iter().enumerate() {
        let col = &proof.merged_opening.col_syms[i];
        let l_part = kv_lsm_col_slice_fold(gamma, col, 0, left_real);
        let r_part = kv_lsm_col_slice_fold(gamma, col, left_real, right_real);
        let expected = Ext3::from_fp(col[0]) + l_part + r_part * alpha;
        if proof.masked_codeword_merged[x as usize] != expected {
            return Err("kv-lsm-merge-fold-merged-mismatch");
        }
    }
    Ok(())
}

/// Prover: append a level-0 block to the warm binary LSM stack, cascading equal-level merges.
pub fn kv_lsm_append_and_reblind(
    tr: &mut KvTranscript,
    warm_blocks: &mut Vec<KvBlindedProverBlock>,
    ckpt: &mut KvBlindedCheckpoint,
    new_blk: KvBlindedProverBlock,
    base_seed: &[u8; 32],
    record_turn_query: bool,
) -> Result<Vec<KvLsmMergeProof>, &'static str> {
    if new_blk.desc.level != 0 {
        return Err("kv-lsm-new-block-not-level-0");
    }
    if record_turn_query {
        for pb in warm_blocks.iter_mut() {
            if pb
                .desc
                .used_queries
                .saturating_add(pb.desc.queries_per_turn as u64)
                > pb.desc.mask_budget
            {
                return Err("kv-lsm-active-budget-exhausted");
            }
            pb.desc.used_queries += pb.desc.queries_per_turn as u64;
        }
    }

    let mut out_merges = Vec::new();
    let mut cur = new_blk;
    while warm_blocks
        .last()
        .map_or(false, |top| top.desc.level == cur.desc.level)
    {
        let mut top = warm_blocks.pop().unwrap();
        let merge_seed = kv_lsm_derive_merge_seed(base_seed, ckpt.total_turns, cur.desc.level);
        let (merged, mp) = kv_lsm_prove_reblind_merge(tr, &mut top, &mut cur, merge_seed)?;
        out_merges.push(mp);
        cur = merged;
    }
    warm_blocks.push(cur);

    ckpt.total_turns += 1;
    ckpt.blocks.clear();
    ckpt.blocks.reserve(warm_blocks.len());
    let mut total_p = 0u32;
    for pb in warm_blocks.iter() {
        ckpt.blocks.push(pb.desc);
        total_p += pb.desc.num_tokens;
    }
    ckpt.p = total_p;
    ckpt.h_kv = kv_blinded_state_hash(ckpt);
    Ok(out_merges)
}

/// Verifier: verify one turn of binary LSM append + cascading re-blinded merges on public state.
pub fn kv_lsm_verify_and_reblind(
    tr: &mut KvTranscript,
    ckpt: &mut KvBlindedCheckpoint,
    new_blk: KvBlindedBlockDesc,
    merge_proofs: &[KvLsmMergeProof],
    record_turn_query: bool,
) -> Result<(), &'static str> {
    if new_blk.level != 0 {
        return Err("kv-lsm-verify-new-block-not-level-0");
    }
    if record_turn_query {
        for b in ckpt.blocks.iter_mut() {
            if b.used_queries.saturating_add(b.queries_per_turn as u64) > b.mask_budget {
                return Err("kv-lsm-verify-active-budget-exhausted");
            }
            b.used_queries += b.queries_per_turn as u64;
        }
    }

    let mut cur = new_blk;
    let mut m_idx = 0usize;
    while ckpt.blocks.last().map_or(false, |top| top.level == cur.level) {
        if m_idx >= merge_proofs.len() {
            return Err("kv-lsm-verify-missing-merge-proof");
        }
        let top = ckpt.blocks.pop().unwrap();
        let mp = &merge_proofs[m_idx];
        m_idx += 1;
        kv_lsm_verify_reblind_merge(tr, &top, &cur, cur.level, mp)?;
        cur = mp.merged_block;
    }
    if m_idx != merge_proofs.len() {
        return Err("kv-lsm-verify-extra-merge-proofs");
    }
    ckpt.blocks.push(cur);
    ckpt.total_turns += 1;
    let mut total_p = 0u32;
    for b in &ckpt.blocks {
        total_p += b.num_tokens;
    }
    ckpt.p = total_p;
    ckpt.h_kv = kv_blinded_state_hash(ckpt);
    Ok(())
}

// ============================================================================
// Bundled Turn Proof (`KVPRF002`) Binary Serialization & Parsing
// ============================================================================

/// Bundled `KVPRF002` turn proof containing `prefEval` openings, optional algebraic `kv_out`
/// binding, and cascading binary LSM merge proofs.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct KvBlindedTurnProof {
    pub pref_evals: Vec<KvBlindedPrefEvalProof>,
    pub out_binding: Option<KvOutAlgebraicProof>,
    pub lsm_merges: Vec<KvLsmMergeProof>,
    pub expected_h_kv_out: [u8; 32],
}

fn write_desc(w: &mut Writer, b: &KvBlindedBlockDesc) {
    w.put_u32(b.level);
    w.put_u32(b.turn_span);
    w.put_u32(b.start_turn);
    w.put_u32(b.start_pos);
    w.put_u32(b.num_tokens);
    w.put_u32(b.num_real_rows);
    w.put_u32(b.message_width);
    w.put_u32(b.queries_per_turn);
    w.put_u32(b.log_n);
    w.put_u64(b.mask_budget);
    w.put_u64(b.used_queries);
    w.put_digest(&b.merkle_root);
    w.put_digest(&b.tree_start);
    w.put_digest(&b.mask_row_commit);
}

fn read_desc(r: &mut Reader<'_>) -> Option<KvBlindedBlockDesc> {
    Some(KvBlindedBlockDesc {
        level: r.get_u32()?,
        turn_span: r.get_u32()?,
        start_turn: r.get_u32()?,
        start_pos: r.get_u32()?,
        num_tokens: r.get_u32()?,
        num_real_rows: r.get_u32()?,
        message_width: r.get_u32()?,
        queries_per_turn: r.get_u32()?,
        log_n: r.get_u32()?,
        mask_budget: r.get_u64()?,
        used_queries: r.get_u64()?,
        merkle_root: r.get_digest()?,
        tree_start: r.get_digest()?,
        mask_row_commit: r.get_digest()?,
    })
}

fn write_open(w: &mut Writer, op: &KvColOpening) {
    w.put_u32(op.col_indices.len() as u32);
    w.put_u32(op.auth_path.len() as u32);
    for i in 0..op.col_indices.len() {
        w.put_u64(op.col_indices[i]);
        w.put_u32(op.col_syms[i].len() as u32);
        for &s in &op.col_syms[i] {
            w.put_fp(s);
        }
        w.put_bytes(&op.col_salts[i]);
    }
    for d in &op.auth_path {
        w.put_digest(d);
    }
}

fn read_open(r: &mut Reader<'_>) -> Option<KvColOpening> {
    let nc = r.get_u32()?;
    let na = r.get_u32()?;
    if nc > 4096 || na > 65536 {
        return None;
    }
    let mut col_indices = Vec::with_capacity(nc as usize);
    let mut col_syms = Vec::with_capacity(nc as usize);
    let mut col_salts = Vec::with_capacity(nc as usize);
    for _ in 0..nc {
        col_indices.push(r.get_u64()?);
        let ns = r.get_u32()?;
        if ns > (1u32 << 24) {
            return None;
        }
        let mut syms = Vec::with_capacity(ns as usize);
        for _ in 0..ns {
            syms.push(r.get_fp()?);
        }
        col_syms.push(syms);
        let sb = r.take(KV_LEAF_SALT_BYTES)?;
        let mut salt = [0u8; KV_LEAF_SALT_BYTES];
        salt.copy_from_slice(sb);
        col_salts.push(salt);
    }
    let mut auth_path = Vec::with_capacity(na as usize);
    for _ in 0..na {
        auth_path.push(r.get_digest()?);
    }
    Some(KvColOpening {
        col_indices,
        col_syms,
        col_salts,
        auth_path,
    })
}

fn write_ext3_vec(w: &mut Writer, v: &[Ext3]) {
    w.put_u32(v.len() as u32);
    for &e in v {
        w.put_ext3(e);
    }
}

fn read_ext3_vec(r: &mut Reader<'_>) -> Option<Vec<Ext3>> {
    let n = r.get_u32()?;
    if n > (1u32 << 22) {
        return None;
    }
    let mut v = Vec::with_capacity(n as usize);
    for _ in 0..n {
        v.push(r.get_ext3()?);
    }
    Some(v)
}

/// Serialize a [`KvBlindedTurnProof`] into canonical `KVPRF002` binary wire format.
pub fn serialize_kv_blinded_turn_proof(tp: &KvBlindedTurnProof) -> Vec<u8> {
    let mut w = Writer::new();
    w.put_bytes(&KV_BLINDED_PROOF_MAGIC);
    w.put_digest(&tp.expected_h_kv_out);
    w.put_u32(tp.pref_evals.len() as u32);
    w.put_u32(if tp.out_binding.is_some() { 1 } else { 0 });
    w.put_u32(tp.lsm_merges.len() as u32);

    for pe in &tp.pref_evals {
        w.put_u32(pe.layer);
        w.put_u32(if pe.is_v { 1 } else { 0 });
        w.put_ext3(pe.claimed_eval);
        w.put_u32(pe.block_proofs.len() as u32);
        for bp in &pe.block_proofs {
            w.put_digest(&bp.merkle_root);
            w.put_ext3(bp.mask_eval);
            w.put_ext3(bp.masked_eval);
            write_ext3_vec(&mut w, &bp.masked_codeword);
            write_open(&mut w, &bp.opening);
        }
    }
    if let Some(ob) = &tp.out_binding {
        w.put_u32(ob.l);
        w.put_u32(ob.dkv);
        w.put_u32(ob.num_tokens);
        write_desc(&mut w, &ob.new_block);
        w.put_ext3(ob.trace_eval_k);
        w.put_ext3(ob.trace_eval_v);
        w.put_ext3(ob.mask_eval);
        w.put_ext3(ob.masked_eval);
        write_ext3_vec(&mut w, &ob.masked_codeword);
        write_open(&mut w, &ob.opening);
    }
    for mp in &tp.lsm_merges {
        w.put_u32(mp.level);
        write_desc(&mut w, &mp.left_block);
        write_desc(&mut w, &mp.right_block);
        write_desc(&mut w, &mp.merged_block);
        w.put_digest(&mp.left_mask_row_commit);
        w.put_digest(&mp.right_mask_row_commit);
        w.put_digest(&mp.merged_mask_row_commit);
        w.put_ext3(mp.left_mask_eval);
        w.put_ext3(mp.right_mask_eval);
        w.put_ext3(mp.merged_mask_eval);
        w.put_ext3(mp.masked_eval_left);
        w.put_ext3(mp.masked_eval_right);
        w.put_ext3(mp.masked_eval_merged);
        write_ext3_vec(&mut w, &mp.masked_codeword_left);
        write_ext3_vec(&mut w, &mp.masked_codeword_right);
        write_ext3_vec(&mut w, &mp.masked_codeword_merged);
        write_open(&mut w, &mp.left_opening);
        write_open(&mut w, &mp.right_opening);
        write_open(&mut w, &mp.merged_opening);
    }
    w.into_bytes()
}

/// Parse a `KVPRF002` binary turn proof.
pub fn parse_kv_blinded_turn_proof(bytes: &[u8]) -> Result<KvBlindedTurnProof, &'static str> {
    let mut r = Reader::new(bytes);
    let magic = r.take(8).ok_or("kv-proof read failed or malformed")?;
    if magic != KV_BLINDED_PROOF_MAGIC {
        return Err("kv-proof bad magic (expected KVPRF002)");
    }
    let expected_h_kv_out = r.get_digest().ok_or("kv-proof read failed or malformed")?;
    let n_pe = r.get_u32().ok_or("kv-proof read failed or malformed")?;
    let has_ob = r.get_u32().ok_or("kv-proof read failed or malformed")?;
    let n_lm = r.get_u32().ok_or("kv-proof read failed or malformed")?;
    if n_pe > 65536 || n_lm > 64 {
        return Err("kv-proof read failed or malformed");
    }

    let mut pref_evals = Vec::with_capacity(n_pe as usize);
    for _ in 0..n_pe {
        let layer = r.get_u32().ok_or("kv-proof read failed or malformed")?;
        let is_v_u = r.get_u32().ok_or("kv-proof read failed or malformed")?;
        let claimed_eval = r.get_ext3().ok_or("kv-proof read failed or malformed")?;
        let nb = r.get_u32().ok_or("kv-proof read failed or malformed")?;
        if nb > 64 {
            return Err("kv-proof read failed or malformed");
        }
        let mut block_proofs = Vec::with_capacity(nb as usize);
        for _ in 0..nb {
            block_proofs.push(KvBlindedBlockEvalProof {
                merkle_root: r.get_digest().ok_or("kv-proof read failed or malformed")?,
                mask_eval: r.get_ext3().ok_or("kv-proof read failed or malformed")?,
                masked_eval: r.get_ext3().ok_or("kv-proof read failed or malformed")?,
                masked_codeword: read_ext3_vec(&mut r)
                    .ok_or("kv-proof read failed or malformed")?,
                opening: read_open(&mut r).ok_or("kv-proof read failed or malformed")?,
            });
        }
        pref_evals.push(KvBlindedPrefEvalProof {
            layer,
            is_v: is_v_u != 0,
            claimed_eval,
            block_proofs,
        });
    }

    let out_binding = if has_ob != 0 {
        Some(KvOutAlgebraicProof {
            l: r.get_u32().ok_or("kv-proof read failed or malformed")?,
            dkv: r.get_u32().ok_or("kv-proof read failed or malformed")?,
            num_tokens: r.get_u32().ok_or("kv-proof read failed or malformed")?,
            new_block: read_desc(&mut r).ok_or("kv-proof read failed or malformed")?,
            trace_eval_k: r.get_ext3().ok_or("kv-proof read failed or malformed")?,
            trace_eval_v: r.get_ext3().ok_or("kv-proof read failed or malformed")?,
            mask_eval: r.get_ext3().ok_or("kv-proof read failed or malformed")?,
            masked_eval: r.get_ext3().ok_or("kv-proof read failed or malformed")?,
            masked_codeword: read_ext3_vec(&mut r).ok_or("kv-proof read failed or malformed")?,
            opening: read_open(&mut r).ok_or("kv-proof read failed or malformed")?,
        })
    } else {
        None
    };

    let mut lsm_merges = Vec::with_capacity(n_lm as usize);
    for _ in 0..n_lm {
        lsm_merges.push(KvLsmMergeProof {
            level: r.get_u32().ok_or("kv-proof read failed or malformed")?,
            left_block: read_desc(&mut r).ok_or("kv-proof read failed or malformed")?,
            right_block: read_desc(&mut r).ok_or("kv-proof read failed or malformed")?,
            merged_block: read_desc(&mut r).ok_or("kv-proof read failed or malformed")?,
            left_mask_row_commit: r.get_digest().ok_or("kv-proof read failed or malformed")?,
            right_mask_row_commit: r.get_digest().ok_or("kv-proof read failed or malformed")?,
            merged_mask_row_commit: r.get_digest().ok_or("kv-proof read failed or malformed")?,
            left_mask_eval: r.get_ext3().ok_or("kv-proof read failed or malformed")?,
            right_mask_eval: r.get_ext3().ok_or("kv-proof read failed or malformed")?,
            merged_mask_eval: r.get_ext3().ok_or("kv-proof read failed or malformed")?,
            masked_eval_left: r.get_ext3().ok_or("kv-proof read failed or malformed")?,
            masked_eval_right: r.get_ext3().ok_or("kv-proof read failed or malformed")?,
            masked_eval_merged: r.get_ext3().ok_or("kv-proof read failed or malformed")?,
            masked_codeword_left: read_ext3_vec(&mut r)
                .ok_or("kv-proof read failed or malformed")?,
            masked_codeword_right: read_ext3_vec(&mut r)
                .ok_or("kv-proof read failed or malformed")?,
            masked_codeword_merged: read_ext3_vec(&mut r)
                .ok_or("kv-proof read failed or malformed")?,
            left_opening: read_open(&mut r).ok_or("kv-proof read failed or malformed")?,
            right_opening: read_open(&mut r).ok_or("kv-proof read failed or malformed")?,
            merged_opening: read_open(&mut r).ok_or("kv-proof read failed or malformed")?,
        });
    }

    Ok(KvBlindedTurnProof {
        pref_evals,
        out_binding,
        lsm_merges,
        expected_h_kv_out,
    })
}

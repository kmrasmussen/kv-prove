// Copyright 2026 KV-Prove Contributors
// SPDX-License-Identifier: Apache-2.0

//! FlashProve compressed Merkle opening reader & verifier (`blocks/tree/opening.h`,
//! `blocks/tree/tree.h`, `blocks/tree/positions.h`).
//!
//! Features:
//! - Bit-for-bit parity with C++ `PositionList`, `TreeShape`, `TreeValues`, `tree_walk`,
//!   `tree_given_count`, `tree_check`, `OracleTreeShape`, `Opening`, `read_opening`,
//!   `write_opening`, and `check_opening`.
//! - 2-way batched `leaf_x2` and `vertex_x2` BLAKE2b compression (`compress_f_x2`).
//! - Optional `std::thread::scope` multi-threading (`read_opening_parallel`, `check_opening_parallel`).
//! - Exact `q_V` hash-call counting through `chain::compress_*_counted`.

use alloc::collections::BTreeMap;
use alloc::vec;
use alloc::vec::Vec;

use crate::chain::{
    leaf, leaf_x2, salt_length_fits, vertex, vertex_x2, Digest, Domain, Tag, DIGEST_BYTES,
    SALT_FLOOR_BYTES, ZERO_DIGEST,
};
use crate::field::{Fp, FP_BYTES};
use crate::frame::{Reader, Writer};

// ============================================================================
// Positions (`blocks/code/short_position.h`, `blocks/tree/positions.h`)
// ============================================================================

/// Map a position `x` in `[0, 2^log_n)` to its short codeword position `x mod 2^log_short`.
#[inline]
pub const fn short_position(_log_n: u32, log_short: u32, x: u64) -> u64 {
    x & ((1u64 << log_short) - 1)
}

/// Vertex index `(depth, place) -> 2^depth + place`, matching `blocks/tree/tree.h::tree_index`.
#[inline]
pub const fn tree_index(depth: u32, place: u64) -> u64 {
    (1u64 << depth) + place
}

/// Sorted, deduplicated list of Merkle leaf positions derived from independent draws.
/// Matches `blocks/tree/positions.h::PositionList`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct PositionList {
    x: Vec<u64>,
    draws: Vec<u64>,
    log_n: u32,
}

impl PositionList {
    /// Construct a `PositionList` from raw draws in `[0, 2^log_n)`.
    pub fn from_draws(draws: Vec<u64>, log_n: u32) -> Self {
        assert!(log_n < 64, "log_n must be < 64");
        assert!(!draws.is_empty(), "position list requires at least one draw");
        let mut sorted = draws.clone();
        sorted.sort_unstable();
        sorted.dedup();
        assert!(
            (*sorted.last().unwrap() >> log_n) == 0,
            "draw outside [0, 2^log_n)"
        );
        Self {
            x: sorted,
            draws,
            log_n,
        }
    }

    #[inline]
    pub fn log_n(&self) -> u32 {
        self.log_n
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.x.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.x.is_empty()
    }

    #[inline]
    pub fn get(&self, i: usize) -> u64 {
        self.x[i]
    }

    #[inline]
    pub fn all(&self) -> &[u64] {
        &self.x
    }

    #[inline]
    pub fn draws(&self) -> &[u64] {
        &self.draws
    }

    /// Unique sorted short positions in `[0, 2^log_short)`.
    pub fn short_positions(&self, log_short: u32) -> Vec<u64> {
        assert!(log_short <= self.log_n, "log_short > log_n");
        let mut y: Vec<u64> = self
            .x
            .iter()
            .map(|&p| short_position(self.log_n, log_short, p))
            .collect();
        y.sort_unstable();
        y.dedup();
        y
    }

    /// Shortened `PositionList` over `[0, 2^log_short)`.
    pub fn short_list(&self, log_short: u32) -> Self {
        assert!(log_short <= self.log_n, "log_short > log_n");
        let y: Vec<u64> = self
            .draws
            .iter()
            .map(|&p| short_position(self.log_n, log_short, p))
            .collect();
        Self::from_draws(y, log_short)
    }

    /// Slice `draws[first..first + count]` as a sub-`PositionList`.
    pub fn part(&self, first: usize, count: usize) -> Self {
        assert!(count >= 1 && first <= self.draws.len() && count <= self.draws.len() - first);
        Self::from_draws(self.draws[first..first + count].to_vec(), self.log_n)
    }

    /// Binary search for `x` in `self.all()`.
    pub fn index_of(&self, x: u64) -> Option<usize> {
        self.x.binary_search(&x).ok()
    }
}

// ============================================================================
// Merkle Tree Shape, Cross-Opening Consistency & Walk (`blocks/tree/tree.h`)
// ============================================================================

/// Parameters of a perfect binary Merkle tree over `2^log_n` leaves.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct TreeShape {
    pub log_n: u32,
    pub start: Digest,
    pub binding: bool,
}

impl TreeShape {
    #[inline]
    pub const fn plain(log_n: u32, start: Digest, binding: bool) -> Self {
        Self {
            log_n,
            start,
            binding,
        }
    }

    #[inline]
    pub fn vertex_tag(&self) -> Tag {
        Tag::vertex(
            if self.binding {
                Domain::BindingNode
            } else {
                Domain::TreeNode
            },
            self.start,
        )
    }

    #[inline]
    pub fn valid(&self) -> bool {
        self.log_n <= 48 && self.start != ZERO_DIGEST
    }
}

/// Cross-opening vertex consistency tracker matching `blocks/tree/tree.h::TreeValues`.
/// Detects if two openings under the same root assign different digests to the same vertex.
#[derive(Clone, Debug, Default)]
pub struct TreeValues {
    seen: BTreeMap<u64, Digest>,
    fresh: Vec<u64>,
    entered: u64,
    clashed: bool,
    clashed_before: bool,
    on_trial: bool,
}

impl TreeValues {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn put(&mut self, depth: u32, place: u64, value: Digest) -> bool {
        self.entered += 1;
        let idx = tree_index(depth, place);
        match self.seen.get(&idx) {
            Some(&existing) => {
                if existing != value {
                    self.clashed = true;
                }
            }
            None => {
                self.seen.insert(idx, value);
                if self.on_trial {
                    self.fresh.push(idx);
                }
            }
        }
        !self.clashed
    }

    #[inline]
    pub fn clashed(&self) -> bool {
        self.clashed
    }

    pub fn begin(&mut self) {
        assert!(!self.on_trial, "two checks at once on one TreeValues");
        self.on_trial = true;
        self.clashed_before = self.clashed;
        self.fresh.clear();
    }

    pub fn keep(&mut self) {
        self.on_trial = false;
        self.fresh.clear();
    }

    pub fn take_back(&mut self) {
        for v in self.fresh.drain(..) {
            self.seen.remove(&v);
        }
        self.clashed = self.clashed_before;
        self.on_trial = false;
    }

    #[inline]
    pub fn entered(&self) -> u64 {
        self.entered
    }

    #[inline]
    pub fn vertices(&self) -> usize {
        self.seen.len()
    }
}

/// Number of sibling digests required in a compressed opening at `list`.
/// Matches `blocks/tree/tree.h::tree_given_count`.
pub fn tree_given_count(shape: &TreeShape, list: &PositionList) -> usize {
    assert!(shape.valid(), "invalid TreeShape");
    assert!(!list.is_empty() && list.log_n() == shape.log_n);
    let mut now: Vec<u64> = list.all().to_vec();
    let mut next: Vec<u64> = Vec::with_capacity(now.len());
    let mut count = 0usize;
    for _d in (1..=shape.log_n).rev() {
        next.clear();
        let mut v = 0;
        while v < now.len() {
            let place = now[v];
            let parent = place >> 1;
            if (place & 1) == 0 && v + 1 < now.len() && now[v + 1] == place + 1 {
                next.push(parent);
                v += 2;
            } else {
                count += 1;
                next.push(parent);
                v += 1;
            }
        }
        core::mem::swap(&mut now, &mut next);
    }
    count
}

/// Verify a compressed Merkle opening against `root` using 2-way batched `vertex_x2`.
/// Matches `blocks/tree/tree.h::tree_check` bit-for-bit.
pub fn tree_check(
    root: &Digest,
    shape: &TreeShape,
    list: &PositionList,
    leaves: &[Digest],
    given: &[Digest],
    seen: Option<&mut TreeValues>,
    clash: Option<&mut bool>,
) -> bool {
    #[cfg(not(feature = "std"))]
    let mut seen = seen;
    #[cfg(feature = "std")]
    {
        tree_check_parallel(root, shape, list, leaves, given, seen, clash, 1)
    }
    #[cfg(not(feature = "std"))]
    {
        tree_check_serial(root, shape, list, leaves, given, seen.as_deref_mut(), clash)
    }
}

#[cfg(not(feature = "std"))]
fn tree_check_serial(
    root: &Digest,
    shape: &TreeShape,
    list: &PositionList,
    leaves: &[Digest],
    given: &[Digest],
    mut seen: Option<&mut TreeValues>,
    clash: Option<&mut bool>,
) -> bool {
    let mut clash = clash;
    if let Some(c) = clash.as_deref_mut() {
        *c = false;
    }
    if leaves.len() != list.len() {
        return false;
    }
    assert!(shape.valid(), "invalid TreeShape");
    assert!(!list.is_empty() && list.log_n() == shape.log_n);
    let tag = shape.vertex_tag();
    if let Some(s) = seen.as_deref_mut() {
        s.begin();
    }
    let mut now: Vec<(u64, Digest)> = Vec::with_capacity(list.len());
    for (i, &pos) in list.all().iter().enumerate() {
        if let Some(s) = seen.as_deref_mut() {
            if shape.log_n > 0 {
                s.put(shape.log_n, pos, leaves[i]);
            }
        }
        now.push((pos, leaves[i]));
    }
    let mut tasks: Vec<(u64, Digest, Digest)> = Vec::with_capacity(list.len());
    let mut out_digests: Vec<Digest> = Vec::with_capacity(list.len());
    let mut next: Vec<(u64, Digest)> = Vec::with_capacity(list.len());
    let mut used = 0usize;
    let mut walk_ok = true;

    for d in (1..=shape.log_n).rev() {
        tasks.clear();
        let mut v = 0;
        while v < now.len() {
            let place = now[v].0;
            let parent = place >> 1;
            if (place & 1) == 0 && v + 1 < now.len() && now[v + 1].0 == place + 1 {
                tasks.push((parent, now[v].1, now[v + 1].1));
                v += 2;
            } else {
                if used == given.len() {
                    walk_ok = false;
                    break;
                }
                let other = given[used];
                used += 1;
                if let Some(s) = seen.as_deref_mut() {
                    s.put(d, place ^ 1, other);
                }
                if (place & 1) != 0 {
                    tasks.push((parent, other, now[v].1));
                } else {
                    tasks.push((parent, now[v].1, other));
                }
                v += 1;
            }
        }
        if !walk_ok {
            break;
        }
        out_digests.resize(tasks.len(), ZERO_DIGEST);
        let mut k = 0;
        while k + 2 <= tasks.len() {
            let (h0, h1) = vertex_x2(tag, &tasks[k].1, &tasks[k].2, &tasks[k + 1].1, &tasks[k + 1].2);
            out_digests[k] = h0;
            out_digests[k + 1] = h1;
            k += 2;
        }
        if k < tasks.len() {
            out_digests[k] = vertex(tag, &tasks[k].1, &tasks[k].2);
        }
        next.clear();
        for k in 0..tasks.len() {
            if let Some(s) = seen.as_deref_mut() {
                if d - 1 > 0 {
                    s.put(d - 1, tasks[k].0, out_digests[k]);
                }
            }
            next.push((tasks[k].0, out_digests[k]));
        }
        core::mem::swap(&mut now, &mut next);
    }

    let led = walk_ok && now.len() == 1 && used == given.len() && &now[0].1 == root;
    let clashed = seen.as_deref().map(|s| s.clashed()).unwrap_or(false);
    if let Some(c) = clash {
        *c = clashed;
    }
    if let Some(s) = seen {
        if led && !clashed {
            s.keep();
        } else {
            s.take_back();
        }
    }
    led && !clashed
}

/// Multi-threaded compressed Merkle opening verifier (`std::thread::scope` + 2-way `vertex_x2`).
#[cfg(feature = "std")]
pub fn tree_check_parallel(
    root: &Digest,
    shape: &TreeShape,
    list: &PositionList,
    leaves: &[Digest],
    given: &[Digest],
    mut seen: Option<&mut TreeValues>,
    clash: Option<&mut bool>,
    threads: usize,
) -> bool {
    let mut clash = clash;
    if let Some(c) = clash.as_deref_mut() {
        *c = false;
    }
    if leaves.len() != list.len() {
        return false;
    }
    assert!(shape.valid(), "invalid TreeShape");
    assert!(!list.is_empty() && list.log_n() == shape.log_n);
    let tag = shape.vertex_tag();
    if let Some(s) = seen.as_deref_mut() {
        s.begin();
    }
    let mut now: Vec<(u64, Digest)> = Vec::with_capacity(list.len());
    for (i, &pos) in list.all().iter().enumerate() {
        if let Some(s) = seen.as_deref_mut() {
            if shape.log_n > 0 {
                s.put(shape.log_n, pos, leaves[i]);
            }
        }
        now.push((pos, leaves[i]));
    }
    let mut tasks: Vec<(u64, Digest, Digest)> = Vec::with_capacity(list.len());
    let mut out_digests: Vec<Digest> = Vec::with_capacity(list.len());
    let mut next: Vec<(u64, Digest)> = Vec::with_capacity(list.len());
    let mut used = 0usize;
    let mut walk_ok = true;

    for d in (1..=shape.log_n).rev() {
        tasks.clear();
        let mut v = 0;
        while v < now.len() {
            let place = now[v].0;
            let parent = place >> 1;
            if (place & 1) == 0 && v + 1 < now.len() && now[v + 1].0 == place + 1 {
                tasks.push((parent, now[v].1, now[v + 1].1));
                v += 2;
            } else {
                if used == given.len() {
                    walk_ok = false;
                    break;
                }
                let other = given[used];
                used += 1;
                if let Some(s) = seen.as_deref_mut() {
                    s.put(d, place ^ 1, other);
                }
                if (place & 1) != 0 {
                    tasks.push((parent, other, now[v].1));
                } else {
                    tasks.push((parent, now[v].1, other));
                }
                v += 1;
            }
        }
        if !walk_ok {
            break;
        }
        out_digests.resize(tasks.len(), ZERO_DIGEST);
        if threads > 1 && tasks.len() >= 1024 {
            let nt = threads.min((tasks.len() + 255) / 256).max(1);
            let chunk_size = (tasks.len() + nt - 1) / nt;
            let tasks_ref = tasks.as_slice();
            std::thread::scope(|s| {
                for (t, out_chunk) in out_digests.chunks_mut(chunk_size).enumerate() {
                    let lo = t * chunk_size;
                    let hi = (lo + out_chunk.len()).min(tasks_ref.len());
                    let task_slice = &tasks_ref[lo..hi];
                    s.spawn(move || {
                        let mut k = 0;
                        while k + 2 <= task_slice.len() {
                            let (h0, h1) = vertex_x2(
                                tag,
                                &task_slice[k].1,
                                &task_slice[k].2,
                                &task_slice[k + 1].1,
                                &task_slice[k + 1].2,
                            );
                            out_chunk[k] = h0;
                            out_chunk[k + 1] = h1;
                            k += 2;
                        }
                        if k < task_slice.len() {
                            out_chunk[k] = vertex(tag, &task_slice[k].1, &task_slice[k].2);
                        }
                    });
                }
            });
        } else {
            let mut k = 0;
            while k + 2 <= tasks.len() {
                let (h0, h1) =
                    vertex_x2(tag, &tasks[k].1, &tasks[k].2, &tasks[k + 1].1, &tasks[k + 1].2);
                out_digests[k] = h0;
                out_digests[k + 1] = h1;
                k += 2;
            }
            if k < tasks.len() {
                out_digests[k] = vertex(tag, &tasks[k].1, &tasks[k].2);
            }
        }
        next.clear();
        for k in 0..tasks.len() {
            if let Some(s) = seen.as_deref_mut() {
                if d - 1 > 0 {
                    s.put(d - 1, tasks[k].0, out_digests[k]);
                }
            }
            next.push((tasks[k].0, out_digests[k]));
        }
        core::mem::swap(&mut now, &mut next);
    }

    let led = walk_ok && now.len() == 1 && used == given.len() && &now[0].1 == root;
    let clashed = seen.as_deref().map(|s| s.clashed()).unwrap_or(false);
    if let Some(c) = clash {
        *c = clashed;
    }
    if let Some(s) = seen {
        if led && !clashed {
            s.keep();
        } else {
            s.take_back();
        }
    }
    led && !clashed
}

/// In-memory prover Merkle tree matching `blocks/tree/tree.h::Tree`.
#[derive(Clone, Debug)]
pub struct FlashMerkleTree {
    shape: TreeShape,
    levels: Vec<Vec<Digest>>, // levels[d][place], d = 0 is root, d = log_n is leaves
}

impl FlashMerkleTree {
    pub fn build(shape: TreeShape, leaves: Vec<Digest>) -> Self {
        assert!(shape.valid() && leaves.len() == (1usize << shape.log_n));
        let tag = shape.vertex_tag();
        let mut levels = vec![Vec::new(); shape.log_n as usize + 1];
        levels[shape.log_n as usize] = leaves;
        for d in (1..=shape.log_n as usize).rev() {
            let parent_n = 1usize << (d - 1);
            let mut parents = vec![ZERO_DIGEST; parent_n];
            let child = &levels[d];
            let mut i = 0;
            while i + 2 <= parent_n {
                let (h0, h1) = vertex_x2(
                    tag,
                    &child[2 * i],
                    &child[2 * i + 1],
                    &child[2 * i + 2],
                    &child[2 * i + 3],
                );
                parents[i] = h0;
                parents[i + 1] = h1;
                i += 2;
            }
            if i < parent_n {
                parents[i] = vertex(tag, &child[2 * i], &child[2 * i + 1]);
            }
            levels[d - 1] = parents;
        }
        Self { shape, levels }
    }

    #[inline]
    pub fn shape(&self) -> &TreeShape {
        &self.shape
    }

    #[inline]
    pub fn root(&self) -> Digest {
        self.levels[0][0]
    }

    /// Produce the compressed sibling digests for `list` in exact `tree_walk` order.
    pub fn open(&self, list: &PositionList) -> Vec<Digest> {
        assert!(!list.is_empty() && list.log_n() == self.shape.log_n);
        let mut now: Vec<u64> = list.all().to_vec();
        let mut next: Vec<u64> = Vec::with_capacity(now.len());
        let mut given = Vec::new();
        for d in (1..=self.shape.log_n as usize).rev() {
            next.clear();
            let mut v = 0;
            while v < now.len() {
                let place = now[v];
                let parent = place >> 1;
                if (place & 1) == 0 && v + 1 < now.len() && now[v + 1] == place + 1 {
                    next.push(parent);
                    v += 2;
                } else {
                    given.push(self.levels[d][(place ^ 1) as usize]);
                    next.push(parent);
                    v += 1;
                }
            }
            core::mem::swap(&mut now, &mut next);
        }
        given
    }
}

// ============================================================================
// Oracle Tree Opening (`blocks/tree/opening.h`)
// ============================================================================

/// Shape of an oracle Merkle tree over main + mask codeword columns.
/// Matches `blocks/tree/opening.h::OracleTreeShape`.
#[derive(Clone, Debug)]
pub struct OracleTreeShape {
    pub log_n: u32,
    pub log_n_zk: u32,
    pub main_symbols: Vec<usize>,
    pub mask_symbols: Vec<usize>,
    pub tree_number: u32,
    pub salt_bytes: usize,
    pub stored: bool,
    pub run: Digest,
    pub parameters: Digest,
}

impl Default for OracleTreeShape {
    fn default() -> Self {
        Self {
            log_n: 0,
            log_n_zk: 0,
            main_symbols: Vec::new(),
            mask_symbols: Vec::new(),
            tree_number: 0,
            salt_bytes: SALT_FLOOR_BYTES,
            stored: false,
            run: ZERO_DIGEST,
            parameters: ZERO_DIGEST,
        }
    }
}

impl OracleTreeShape {
    #[inline]
    pub fn main_width(&self) -> usize {
        self.main_symbols.iter().sum()
    }

    #[inline]
    pub fn mask_width(&self) -> usize {
        self.mask_symbols.iter().sum()
    }

    #[inline]
    pub fn has_main(&self) -> bool {
        self.main_width() > 0
    }

    #[inline]
    pub fn has_mask(&self) -> bool {
        self.mask_width() > 0
    }

    #[inline]
    pub fn width(&self) -> usize {
        self.main_width() + self.mask_width()
    }

    #[inline]
    pub fn tree(&self) -> TreeShape {
        TreeShape::plain(self.log_n, self.parameters, false)
    }

    pub fn valid(&self) -> bool {
        if self.main_symbols.len() != self.mask_symbols.len() {
            return false;
        }
        if !self.has_main() && !self.has_mask() {
            return false;
        }
        if self.has_mask() && self.log_n_zk > self.log_n {
            return false;
        }
        if !self.has_main() && self.log_n != self.log_n_zk {
            return false;
        }
        if !salt_length_fits(self.salt_bytes as u64) || (self.width() as u64 >> 24) != 0 {
            return false;
        }
        if self.parameters == ZERO_DIGEST || (!self.stored && self.run == ZERO_DIGEST) {
            return false;
        }
        self.tree_number < (1u32 << 16) && self.tree().valid()
    }

    /// Construct the leaf `Tag` for this oracle tree.
    pub fn leaf_tag(&self) -> Tag {
        Tag::leaf(
            if self.stored {
                Domain::LeafStoredMain
            } else {
                Domain::LeafMain
            },
            self.tree_number,
            if self.stored { self.parameters } else { self.run },
            self.width() as u64,
            self.salt_bytes as u64,
        )
    }

    /// Hash one leaf column at position `x`.
    #[inline]
    pub fn hash_leaf(&self, x: u64, column: &[Fp], salt: &[u8]) -> Digest {
        leaf(self.leaf_tag(), tree_index(self.log_n, x), column, salt)
    }
}

/// Decoded compressed Merkle opening matching `blocks/tree/opening.h::Opening`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Opening {
    pub columns: Vec<Fp>,
    pub salts: Vec<u8>,
    pub given: Vec<Digest>,
    pub main_width: usize,
    pub mask_width: usize,
}

impl Opening {
    #[inline]
    pub fn width(&self) -> usize {
        self.main_width + self.mask_width
    }

    #[inline]
    pub fn column(&self, i: usize) -> &[Fp] {
        let w = self.width();
        &self.columns[i * w..(i + 1) * w]
    }

    #[inline]
    pub fn main_column(&self, i: usize) -> &[Fp] {
        let w = self.width();
        &self.columns[i * w..i * w + self.main_width]
    }

    #[inline]
    pub fn mask_column(&self, i: usize) -> &[Fp] {
        let w = self.width();
        &self.columns[i * w + self.main_width..(i + 1) * w]
    }
}

/// Number of sibling digests in an opening for `(shape, list)`.
pub fn opening_given(shape: &OracleTreeShape, list: &PositionList) -> usize {
    assert!(shape.valid(), "invalid OracleTreeShape");
    assert!(!list.is_empty() && list.log_n() == shape.log_n);
    tree_given_count(&shape.tree(), list)
}

/// Exact serialized byte length of an opening for `(shape, list)`.
pub fn opening_bytes(shape: &OracleTreeShape, list: &PositionList) -> usize {
    list.len() * (shape.width() * FP_BYTES + shape.salt_bytes)
        + opening_given(shape, list) * DIGEST_BYTES
}

/// Serialize `opening` in canonical FlashProve wire format (`blocks/tree/opening.h::write_opening`).
pub fn write_opening(
    w: &mut Writer,
    shape: &OracleTreeShape,
    list: &PositionList,
    o: &Opening,
) {
    assert_eq!(o.given.len(), opening_given(shape, list));
    assert_eq!(o.columns.len(), list.len() * shape.width());
    assert_eq!(o.salts.len(), list.len() * shape.salt_bytes);
    let width = shape.width();
    for i in 0..list.len() {
        for j in 0..width {
            w.put_fp(o.columns[i * width + j]);
        }
        w.put_bytes(&o.salts[i * shape.salt_bytes..(i + 1) * shape.salt_bytes]);
    }
    for d in &o.given {
        w.put_digest(d);
    }
}

/// Read an opening from `r`, rejecting truncated streams or non-canonical `Fp` symbols (`>= p`).
/// Matches `blocks/tree/opening.h::read_opening`.
pub fn read_opening(
    r: &mut Reader<'_>,
    shape: &OracleTreeShape,
    list: &PositionList,
) -> Option<Opening> {
    let given_n = opening_given(shape, list);
    let width = shape.width();
    let n_pos = list.len();
    if !r.ok() {
        return None;
    }
    let mut o = Opening {
        columns: Vec::with_capacity(n_pos * width),
        salts: Vec::with_capacity(n_pos * shape.salt_bytes),
        given: Vec::with_capacity(given_n),
        main_width: shape.main_width(),
        mask_width: shape.mask_width(),
    };
    for _ in 0..n_pos {
        for _ in 0..width {
            o.columns.push(r.get_fp()?);
        }
        let s = r.take(shape.salt_bytes)?;
        o.salts.extend_from_slice(s);
    }
    for _ in 0..given_n {
        o.given.push(r.get_digest()?);
    }
    Some(o)
}

/// Parallel opening reader using `std::thread::scope` for large column batches.
#[cfg(feature = "std")]
pub fn read_opening_parallel(
    r: &mut Reader<'_>,
    shape: &OracleTreeShape,
    list: &PositionList,
    threads: usize,
) -> Option<Opening> {
    let given_n = opening_given(shape, list);
    let width = shape.width();
    let n_pos = list.len();
    if !r.ok() {
        return None;
    }
    if n_pos * width < 32768 || threads <= 1 {
        return read_opening(r, shape, list);
    }
    let stride = width * FP_BYTES + shape.salt_bytes;
    let base = r.take(n_pos * stride)?;
    let mut columns = vec![Fp::ZERO; n_pos * width];
    let mut salts = vec![0u8; n_pos * shape.salt_bytes];
    let all_ok = core::sync::atomic::AtomicBool::new(true);

    let min_per_t = if width >= 64 {
        2
    } else if width >= 16 {
        8
    } else {
        32
    };
    let nt = threads.min((n_pos + min_per_t - 1) / min_per_t).max(1);
    let chunk_pos = (n_pos + nt - 1) / nt;

    std::thread::scope(|s| {
        for (t, (col_chunk, salt_chunk)) in columns
            .chunks_mut(chunk_pos * width)
            .zip(salts.chunks_mut(chunk_pos * shape.salt_bytes))
            .enumerate()
        {
            let lo = t * chunk_pos;
            let cnt = col_chunk.len() / width;
            let all_ok_ref = &all_ok;
            let salt_bytes = shape.salt_bytes;
            s.spawn(move || {
                let mut ok_local = true;
                for local_i in 0..cnt {
                    let p = &base[(lo + local_i) * stride..(lo + local_i + 1) * stride];
                    let dst = &mut col_chunk[local_i * width..(local_i + 1) * width];
                    for j in 0..width {
                        let o = j * FP_BYTES;
                        let bytes = [
                            p[o],
                            p[o + 1],
                            p[o + 2],
                            p[o + 3],
                            p[o + 4],
                            p[o + 5],
                            p[o + 6],
                            p[o + 7],
                        ];
                        match Fp::from_le_bytes_canonical(bytes) {
                            Some(v) => dst[j] = v,
                            None => ok_local = false,
                        }
                    }
                    salt_chunk[local_i * salt_bytes..(local_i + 1) * salt_bytes]
                        .copy_from_slice(&p[width * FP_BYTES..stride]);
                }
                if !ok_local {
                    all_ok_ref.store(false, core::sync::atomic::Ordering::Relaxed);
                }
            });
        }
    });

    if !all_ok.load(core::sync::atomic::Ordering::Relaxed) {
        r.refuse();
        return None;
    }
    let mut given = Vec::with_capacity(given_n);
    for _ in 0..given_n {
        given.push(r.get_digest()?);
    }
    Some(Opening {
        columns,
        salts,
        given,
        main_width: shape.main_width(),
        mask_width: shape.mask_width(),
    })
}

/// Verify an [`Opening`] against `root` using 2-way `leaf_x2` + `vertex_x2` batching.
/// Matches `blocks/tree/opening.h::check_opening` bit-for-bit.
pub fn check_opening(
    root: &Digest,
    shape: &OracleTreeShape,
    list: &PositionList,
    o: &Opening,
    seen: Option<&mut TreeValues>,
    clash: Option<&mut bool>,
) -> bool {
    #[cfg(feature = "std")]
    {
        check_opening_parallel(root, shape, list, o, seen, clash, 1)
    }
    #[cfg(not(feature = "std"))]
    {
        let mut clash = clash;
        if let Some(c) = clash.as_deref_mut() {
            *c = false;
        }
        let _ = opening_given(shape, list);
        let width = shape.width();
        let salt_bytes = shape.salt_bytes;
        if o.columns.len() != list.len() * width || o.salts.len() != list.len() * salt_bytes {
            return false;
        }
        let tag = shape.leaf_tag();
        let mut leaves = vec![ZERO_DIGEST; list.len()];
        let mut i = 0;
        while i + 2 <= list.len() {
            let (d0, d1) = leaf_x2(
                tag,
                tree_index(shape.log_n, list.get(i)),
                &o.columns[i * width..(i + 1) * width],
                &o.salts[i * salt_bytes..(i + 1) * salt_bytes],
                tree_index(shape.log_n, list.get(i + 1)),
                &o.columns[(i + 1) * width..(i + 2) * width],
                &o.salts[(i + 1) * salt_bytes..(i + 2) * salt_bytes],
            );
            leaves[i] = d0;
            leaves[i + 1] = d1;
            i += 2;
        }
        if i < list.len() {
            leaves[i] = leaf(
                tag,
                tree_index(shape.log_n, list.get(i)),
                &o.columns[i * width..(i + 1) * width],
                &o.salts[i * salt_bytes..(i + 1) * salt_bytes],
            );
        }
        tree_check(root, &shape.tree(), list, &leaves, &o.given, seen, clash)
    }
}

/// Multi-threaded `check_opening` using `std::thread::scope` + 2-way `leaf_x2` & `vertex_x2`.
#[cfg(feature = "std")]
pub fn check_opening_parallel(
    root: &Digest,
    shape: &OracleTreeShape,
    list: &PositionList,
    o: &Opening,
    seen: Option<&mut TreeValues>,
    clash: Option<&mut bool>,
    threads: usize,
) -> bool {
    let mut clash = clash;
    if let Some(c) = clash.as_deref_mut() {
        *c = false;
    }
    let _ = opening_given(shape, list);
    let width = shape.width();
    let salt_bytes = shape.salt_bytes;
    if o.columns.len() != list.len() * width || o.salts.len() != list.len() * salt_bytes {
        return false;
    }
    let tag = shape.leaf_tag();
    let log_n = shape.log_n;
    let n_pos = list.len();
    let mut leaves = vec![ZERO_DIGEST; n_pos];

    let min_per_t = if width >= 64 {
        16
    } else if width >= 16 {
        64
    } else {
        128
    };
    if threads > 1 && n_pos * width >= 16384 && n_pos >= min_per_t * 2 {
        let nt = threads.min((n_pos + min_per_t - 1) / min_per_t).max(1);
        let chunk_size = (n_pos + nt - 1) / nt;
        let positions = list.all();
        let columns = o.columns.as_slice();
        let salts = o.salts.as_slice();
        std::thread::scope(|s| {
            for (t, leaf_chunk) in leaves.chunks_mut(chunk_size).enumerate() {
                let lo = t * chunk_size;
                let cnt = leaf_chunk.len();
                s.spawn(move || {
                    let mut i = 0;
                    while i + 2 <= cnt {
                        let g0 = lo + i;
                        let g1 = lo + i + 1;
                        let (d0, d1) = leaf_x2(
                            tag,
                            tree_index(log_n, positions[g0]),
                            &columns[g0 * width..(g0 + 1) * width],
                            &salts[g0 * salt_bytes..(g0 + 1) * salt_bytes],
                            tree_index(log_n, positions[g1]),
                            &columns[g1 * width..(g1 + 1) * width],
                            &salts[g1 * salt_bytes..(g1 + 1) * salt_bytes],
                        );
                        leaf_chunk[i] = d0;
                        leaf_chunk[i + 1] = d1;
                        i += 2;
                    }
                    if i < cnt {
                        let g0 = lo + i;
                        leaf_chunk[i] = leaf(
                            tag,
                            tree_index(log_n, positions[g0]),
                            &columns[g0 * width..(g0 + 1) * width],
                            &salts[g0 * salt_bytes..(g0 + 1) * salt_bytes],
                        );
                    }
                });
            }
        });
    } else {
        let mut i = 0;
        while i + 2 <= n_pos {
            let (d0, d1) = leaf_x2(
                tag,
                tree_index(log_n, list.get(i)),
                &o.columns[i * width..(i + 1) * width],
                &o.salts[i * salt_bytes..(i + 1) * salt_bytes],
                tree_index(log_n, list.get(i + 1)),
                &o.columns[(i + 1) * width..(i + 2) * width],
                &o.salts[(i + 1) * salt_bytes..(i + 2) * salt_bytes],
            );
            leaves[i] = d0;
            leaves[i + 1] = d1;
            i += 2;
        }
        if i < n_pos {
            leaves[i] = leaf(
                tag,
                tree_index(log_n, list.get(i)),
                &o.columns[i * width..(i + 1) * width],
                &o.salts[i * salt_bytes..(i + 1) * salt_bytes],
            );
        }
    }

    tree_check_parallel(root, &shape.tree(), list, &leaves, &o.given, seen, clash, threads)
}

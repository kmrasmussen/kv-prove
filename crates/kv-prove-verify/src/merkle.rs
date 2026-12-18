// Copyright 2026 KV-Prove Contributors
// SPDX-License-Identifier: Apache-2.0

//! Column-oriented BLAKE2b-256 Merkle tree inclusion & multiproof verification.
//!
//! Bit-for-bit parity with:
//! - Lean 4: `kv-prove/KVProve/Crypto.lean` (`merkleHashLeaf`, `merkleHashNode`, `MerkleTree`)
//! - CUDA: `prover/tests/cuda_lean_diff_vectors.cu` (`k_test_blake_and_merkle`)
//! - C++: `blocks/tree/tree.h` (multi-position deduplicated opening verification)
//!
//! Includes 2-way batched internal node hashing (`hash_two_32_x2`) and optional
//! `#[cfg(feature = "std")]` multi-threaded verification via `std::thread::scope`
//! (zero external dependencies).

use alloc::vec;
use alloc::vec::Vec;

use crate::blake2b::{hash_two_32, hash_two_32_x2, init_state_personalized, Blake2b256};
use crate::hex_util::ct_eq;

const NODE_INIT_H: [u64; 8] = init_state_personalized(b"KVProve/Node");

/// Domain-separated BLAKE2b-256 leaf hash for column `col_index` with serialized payload.
/// Matches `KVProve/Crypto.lean::merkleHashLeaf`.
#[inline]
pub fn merkle_hash_leaf(col_index: u64, payload: &[u8]) -> [u8; 32] {
    let mut h = Blake2b256::new_personalized(b"KVProve/Leaf");
    h.update(&col_index.to_le_bytes());
    h.update(payload);
    h.finalize()
}

/// Domain-separated BLAKE2b-256 internal node hash.
/// Matches `KVProve/Crypto.lean::merkleHashNode`.
#[inline(always)]
pub fn merkle_hash_node(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    hash_two_32(&NODE_INIT_H, left, right)
}

/// 2-way batched internal node hash (`merkle_hash_node(l0, r0)` and `merkle_hash_node(l1, r1)`).
#[inline(always)]
pub fn merkle_hash_node_x2(
    l0: &[u8; 32],
    r0: &[u8; 32],
    l1: &[u8; 32],
    r1: &[u8; 32],
) -> ([u8; 32], [u8; 32]) {
    hash_two_32_x2(&NODE_INIT_H, l0, r0, l1, r1)
}

/// Single-column Merkle authentication path.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MerklePath {
    pub index: usize,
    pub siblings: Vec<[u8; 32]>,
}

/// Fold a leaf hash up the Merkle tree along `siblings` using the bits of `index`.
#[inline]
pub fn fold_merkle_path(leaf_hash: [u8; 32], mut index: usize, siblings: &[[u8; 32]]) -> [u8; 32] {
    let mut cur = leaf_hash;
    for sib in siblings {
        cur = if index & 1 == 0 {
            merkle_hash_node(&cur, sib)
        } else {
            merkle_hash_node(sib, &cur)
        };
        index >>= 1;
    }
    cur
}

/// Verify a single-column `MerklePath` for `leaf_hash` against `root`.
#[inline]
pub fn verify_merkle_path(root: &[u8; 32], leaf_hash: [u8; 32], path: &MerklePath) -> bool {
    let computed = fold_merkle_path(leaf_hash, path.index, &path.siblings);
    ct_eq(&computed, root)
}

/// Verify a batch of single-column `MerklePath`s against `root` (single-threaded, 2-way batched).
pub fn verify_merkle_paths_batch(
    root: &[u8; 32],
    queries: &[([u8; 32], MerklePath)],
) -> bool {
    let mut i = 0;
    while i + 1 < queries.len() {
        let (h0, ref p0) = queries[i];
        let (h1, ref p1) = queries[i + 1];
        if p0.siblings.len() == p1.siblings.len() {
            let mut c0 = h0;
            let mut c1 = h1;
            let mut idx0 = p0.index;
            let mut idx1 = p1.index;
            for lvl in 0..p0.siblings.len() {
                let (l0, r0) = if idx0 & 1 == 0 {
                    (&c0, &p0.siblings[lvl])
                } else {
                    (&p0.siblings[lvl], &c0)
                };
                let (l1, r1) = if idx1 & 1 == 0 {
                    (&c1, &p1.siblings[lvl])
                } else {
                    (&p1.siblings[lvl], &c1)
                };
                let (n0, n1) = merkle_hash_node_x2(l0, r0, l1, r1);
                c0 = n0;
                c1 = n1;
                idx0 >>= 1;
                idx1 >>= 1;
            }
            if !ct_eq(&c0, root) || !ct_eq(&c1, root) {
                return false;
            }
        } else if !verify_merkle_path(root, h0, p0) || !verify_merkle_path(root, h1, p1) {
            return false;
        }
        i += 2;
    }
    if i < queries.len() {
        let (h, ref p) = queries[i];
        if !verify_merkle_path(root, h, p) {
            return false;
        }
    }
    true
}

/// Multi-threaded batch verification of single-column `MerklePath`s using `std::thread::scope`.
#[cfg(feature = "std")]
pub fn verify_merkle_paths_parallel(
    root: &[u8; 32],
    queries: &[([u8; 32], MerklePath)],
    num_threads: usize,
) -> bool {
    let threads = num_threads.max(1);
    if threads == 1 || queries.len() < 16 {
        return verify_merkle_paths_batch(root, queries);
    }
    let chunk_size = (queries.len() + threads - 1) / threads;
    let ok = std::sync::atomic::AtomicBool::new(true);
    std::thread::scope(|s| {
        for chunk in queries.chunks(chunk_size) {
            let ok_ref = &ok;
            s.spawn(move || {
                if !verify_merkle_paths_batch(root, chunk) {
                    ok_ref.store(false, std::sync::atomic::Ordering::Relaxed);
                }
            });
        }
    });
    ok.load(std::sync::atomic::Ordering::Acquire)
}

/// Column-oriented binary BLAKE2b-256 Merkle tree over power-of-two padded column leaves.
#[derive(Clone, Debug)]
pub struct MerkleTree {
    pub num_cols: usize,
    pub depth: usize,
    pub levels: Vec<Vec<[u8; 32]>>,
}

impl MerkleTree {
    /// Build a column-oriented Merkle tree from column payloads, matching `MerkleTree.build`.
    pub fn build(cols: &[&[u8]]) -> Self {
        let depth = if cols.len() <= 1 {
            0
        } else {
            (usize::BITS - (cols.len() - 1).leading_zeros()) as usize
        };
        let padded_size = 1usize << depth;
        let mut leaves = Vec::with_capacity(padded_size);
        for i in 0..padded_size {
            let payload = if i < cols.len() { cols[i] } else { &[] };
            leaves.push(merkle_hash_leaf(i as u64, payload));
        }

        let mut levels = Vec::with_capacity(depth + 1);
        levels.push(leaves);
        for lvl in 0..depth {
            let prev = &levels[lvl];
            let half = prev.len() / 2;
            let mut next = vec![[0u8; 32]; half];
            let mut j = 0;
            while j + 1 < half {
                let (h0, h1) = merkle_hash_node_x2(
                    &prev[2 * j],
                    &prev[2 * j + 1],
                    &prev[2 * j + 2],
                    &prev[2 * j + 3],
                );
                next[j] = h0;
                next[j + 1] = h1;
                j += 2;
            }
            if j < half {
                next[j] = merkle_hash_node(&prev[2 * j], &prev[2 * j + 1]);
            }
            levels.push(next);
        }
        Self {
            num_cols: cols.len(),
            depth,
            levels,
        }
    }

    /// Multi-threaded column-oriented Merkle tree builder using `std::thread::scope`.
    /// Splits the tree into power-of-two independent subtrees (one per worker) so each thread
    /// hashes its entire subtree in L1/L2 cache with a single thread-scope dispatch and zero
    /// per-level barriers.
    #[cfg(feature = "std")]
    pub fn build_parallel(cols: &[&[u8]], num_threads: usize) -> Self {
        let threads = num_threads.max(1);
        let depth = if cols.len() <= 1 {
            0
        } else {
            (usize::BITS - (cols.len() - 1).leading_zeros()) as usize
        };
        let padded_size = 1usize << depth;
        // Choose power-of-two subtree count <= threads, with at least 64 leaves per subtree.
        let max_subtrees = (padded_size / 64).min(threads);
        let subtrees = if max_subtrees >= 2 {
            1usize << (usize::BITS - 1 - max_subtrees.leading_zeros())
        } else {
            1
        };
        if subtrees <= 1 {
            return Self::build(cols);
        }
        let sub_depth = depth - subtrees.trailing_zeros() as usize;
        let sub_leaves = 1usize << sub_depth;

        let mut levels: Vec<Vec<[u8; 32]>> = (0..=depth)
            .map(|lvl| vec![[0u8; 32]; padded_size >> lvl])
            .collect();

        // Build `subtrees` independent subtrees in parallel (levels 0..=sub_depth).
        let mut sub_results: Vec<Vec<Vec<[u8; 32]>>> = vec![Vec::new(); subtrees];
        std::thread::scope(|s| {
            for (t, slot) in sub_results.iter_mut().enumerate() {
                let start = t * sub_leaves;
                s.spawn(move || {
                    let mut local_levels = Vec::with_capacity(sub_depth + 1);
                    let mut leaves = Vec::with_capacity(sub_leaves);
                    for i in start..(start + sub_leaves) {
                        let payload = if i < cols.len() { cols[i] } else { &[] };
                        leaves.push(merkle_hash_leaf(i as u64, payload));
                    }
                    local_levels.push(leaves);
                    for lvl in 0..sub_depth {
                        let prev = &local_levels[lvl];
                        let half = prev.len() / 2;
                        let mut next = vec![[0u8; 32]; half];
                        let mut j = 0;
                        while j + 1 < half {
                            let (h0, h1) = merkle_hash_node_x2(
                                &prev[2 * j],
                                &prev[2 * j + 1],
                                &prev[2 * j + 2],
                                &prev[2 * j + 3],
                            );
                            next[j] = h0;
                            next[j + 1] = h1;
                            j += 2;
                        }
                        if j < half {
                            next[j] = merkle_hash_node(&prev[2 * j], &prev[2 * j + 1]);
                        }
                        local_levels.push(next);
                    }
                    *slot = local_levels;
                });
            }
        });

        for (t, local_levels) in sub_results.into_iter().enumerate() {
            for (lvl, slice) in local_levels.into_iter().enumerate() {
                let stride = sub_leaves >> lvl;
                levels[lvl][t * stride..(t + 1) * stride].copy_from_slice(&slice);
            }
        }
        // Finish the tiny top tree (levels sub_depth..depth, at most `subtrees - 1` hashes).
        for lvl in sub_depth..depth {
            let (lo, hi) = levels.split_at_mut(lvl + 1);
            let prev = &lo[lvl];
            let next = &mut hi[0];
            let half = prev.len() / 2;
            let mut j = 0;
            while j + 1 < half {
                let (h0, h1) = merkle_hash_node_x2(
                    &prev[2 * j],
                    &prev[2 * j + 1],
                    &prev[2 * j + 2],
                    &prev[2 * j + 3],
                );
                next[j] = h0;
                next[j + 1] = h1;
                j += 2;
            }
            if j < half {
                next[j] = merkle_hash_node(&prev[2 * j], &prev[2 * j + 1]);
            }
        }

        Self {
            num_cols: cols.len(),
            depth,
            levels,
        }
    }

    /// Return the 32-byte Merkle root.
    pub fn root(&self) -> [u8; 32] {
        self.levels
            .last()
            .and_then(|top| top.first().copied())
            .unwrap_or([0u8; 32])
    }

    /// Open a single column `col_idx` and return its `MerklePath`.
    pub fn open_col(&self, col_idx: usize) -> MerklePath {
        let mut siblings = Vec::with_capacity(self.depth);
        let mut idx = col_idx;
        for lvl in 0..self.depth {
            let sib_idx = idx ^ 1;
            let sib = self.levels[lvl]
                .get(sib_idx)
                .copied()
                .unwrap_or([0u8; 32]);
            siblings.push(sib);
            idx >>= 1;
        }
        MerklePath {
            index: col_idx,
            siblings,
        }
    }

    /// Produce a deduplicated multiproof (minimum set of missing sibling hashes, bottom-up,
    /// left-to-right per level) for a set of opened column indices.
    pub fn open_multi(&self, indices: &[usize]) -> MerkleMultiProof {
        let mut layer_indices: Vec<usize> = indices.to_vec();
        layer_indices.sort_unstable();
        layer_indices.dedup();

        let mut given = Vec::new();
        for lvl in 0..self.depth {
            let mut next_indices = Vec::with_capacity(layer_indices.len());
            let mut i = 0;
            while i < layer_indices.len() {
                let idx = layer_indices[i];
                let sib = idx ^ 1;
                if i + 1 < layer_indices.len() && layer_indices[i + 1] == sib {
                    next_indices.push(idx >> 1);
                    i += 2;
                } else {
                    given.push(self.levels[lvl].get(sib).copied().unwrap_or([0u8; 32]));
                    next_indices.push(idx >> 1);
                    i += 1;
                }
            }
            next_indices.dedup();
            layer_indices = next_indices;
        }

        MerkleMultiProof {
            depth: self.depth,
            given,
        }
    }
}

/// Deduplicated multi-position Merkle opening proof (analogous to `blocks/tree/tree.h::tree_walk`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MerkleMultiProof {
    pub depth: usize,
    pub given: Vec<[u8; 32]>,
}

#[inline]
fn hash_pairs_slice(pairs: &[(usize, [u8; 32], [u8; 32])], out: &mut [(usize, [u8; 32])]) {
    let mut k = 0;
    while k + 1 < pairs.len() {
        let (p0, ref l0, ref r0) = pairs[k];
        let (p1, ref l1, ref r1) = pairs[k + 1];
        let (h0, h1) = merkle_hash_node_x2(l0, r0, l1, r1);
        out[k] = (p0, h0);
        out[k + 1] = (p1, h1);
        k += 2;
    }
    if k < pairs.len() {
        let (p0, ref l0, ref r0) = pairs[k];
        out[k] = (p0, merkle_hash_node(l0, r0));
    }
}

/// Verify a deduplicated `MerkleMultiProof` for `(index, leaf_hash)` pairs against `root`.
///
/// Uses a flat double-buffered sorted array (zero `BTreeMap` allocations) and 2-way batched
/// BLAKE2b compression.
///
/// Rejects if:
/// - `leaves` is empty,
/// - any `index >= (1 << depth)` (for `depth < 64`),
/// - duplicate indices disagree on `leaf_hash`,
/// - `given` has too few or too many sibling digests,
/// - recomputed root does not match `root`.
pub fn verify_merkle_multiproof(
    root: &[u8; 32],
    leaves: &[(usize, [u8; 32])],
    proof: &MerkleMultiProof,
) -> bool {
    verify_merkle_multiproof_inner(root, leaves, proof, 1)
}

/// Multi-threaded batch verification of multiple independent `MerkleMultiProof`s
/// (e.g., across WHIR/IOPP oracle trees or transformer layer subproofs) using `std::thread::scope`.
#[cfg(feature = "std")]
pub fn verify_merkle_multiproofs_parallel(
    items: &[(&[u8; 32], &[(usize, [u8; 32])], &MerkleMultiProof)],
    num_threads: usize,
) -> bool {
    let threads = num_threads.max(1);
    if threads == 1 || items.len() <= 1 {
        return items
            .iter()
            .all(|&(root, leaves, proof)| verify_merkle_multiproof(root, leaves, proof));
    }
    let chunk = (items.len() + threads - 1) / threads;
    let ok = std::sync::atomic::AtomicBool::new(true);
    std::thread::scope(|s| {
        for group in items.chunks(chunk) {
            let ok_ref = &ok;
            s.spawn(move || {
                for &(root, leaves, proof) in group {
                    if !verify_merkle_multiproof(root, leaves, proof) {
                        ok_ref.store(false, std::sync::atomic::Ordering::Relaxed);
                        return;
                    }
                }
            });
        }
    });
    ok.load(std::sync::atomic::Ordering::Acquire)
}

/// Multi-threaded variant of `verify_merkle_multiproof` using `std::thread::scope`.
#[cfg(feature = "std")]
pub fn verify_merkle_multiproof_parallel(
    root: &[u8; 32],
    leaves: &[(usize, [u8; 32])],
    proof: &MerkleMultiProof,
    num_threads: usize,
) -> bool {
    verify_merkle_multiproof_inner(root, leaves, proof, num_threads.max(1))
}

fn verify_merkle_multiproof_inner(
    root: &[u8; 32],
    leaves: &[(usize, [u8; 32])],
    proof: &MerkleMultiProof,
    num_threads: usize,
) -> bool {
    if leaves.is_empty() || proof.depth >= usize::BITS as usize {
        return false;
    }
    let max_leaves = 1usize << proof.depth;
    let mut cur: Vec<(usize, [u8; 32])> = Vec::with_capacity(leaves.len());
    for &(idx, hash) in leaves {
        if idx >= max_leaves {
            return false;
        }
        cur.push((idx, hash));
    }
    cur.sort_unstable_by_key(|&(idx, _)| idx);

    // Deduplicate sorted leaves, rejecting conflicting hashes for the same index.
    let mut write = 0usize;
    for read in 0..cur.len() {
        if write > 0 && cur[write - 1].0 == cur[read].0 {
            if !ct_eq(&cur[write - 1].1, &cur[read].1) {
                return false;
            }
        } else {
            cur[write] = cur[read];
            write += 1;
        }
    }
    cur.truncate(write);

    let mut pairs: Vec<(usize, [u8; 32], [u8; 32])> = Vec::with_capacity(cur.len());
    let mut next: Vec<(usize, [u8; 32])> = Vec::with_capacity(cur.len());
    let mut given_pos = 0usize;

    for _lvl in 0..proof.depth {
        pairs.clear();
        let mut i = 0;
        while i < cur.len() {
            let (idx, hash) = cur[i];
            let sib = idx ^ 1;
            let (left, right) = if i + 1 < cur.len() && cur[i + 1].0 == sib {
                let r = cur[i + 1].1;
                i += 2;
                (hash, r)
            } else {
                if given_pos >= proof.given.len() {
                    return false;
                }
                let sib_hash = proof.given[given_pos];
                given_pos += 1;
                i += 1;
                if idx & 1 == 0 {
                    (hash, sib_hash)
                } else {
                    (sib_hash, hash)
                }
            };
            pairs.push((idx >> 1, left, right));
        }

        next.resize(pairs.len(), (0, [0u8; 32]));
        #[cfg(feature = "std")]
        if num_threads > 1 && pairs.len() >= 4096 {
            let chunk = (pairs.len() + num_threads - 1) / num_threads;
            std::thread::scope(|s| {
                for (p_chunk, o_chunk) in pairs.chunks(chunk).zip(next.chunks_mut(chunk)) {
                    s.spawn(move || {
                        hash_pairs_slice(p_chunk, o_chunk);
                    });
                }
            });
        } else {
            hash_pairs_slice(&pairs, &mut next);
        }
        #[cfg(not(feature = "std"))]
        {
            let _ = num_threads;
            hash_pairs_slice(&pairs, &mut next);
        }

        core::mem::swap(&mut cur, &mut next);
    }

    // Must consume every supplied sibling digest (no trailing unverified bytes).
    if given_pos != proof.given.len() {
        return false;
    }
    if cur.len() == 1 && cur[0].0 == 0 {
        ct_eq(&cur[0].1, root)
    } else {
        false
    }
}

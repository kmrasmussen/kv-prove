// Copyright 2026 KV-Prove Contributors
// SPDX-License-Identifier: Apache-2.0

//! Column-oriented BLAKE2b-256 Merkle tree inclusion & multiproof verification.
//!
//! Bit-for-bit parity with:
//! - Lean 4: `kv-prove/KVProve/Crypto.lean` (`merkleHashLeaf`, `merkleHashNode`, `MerkleTree`)
//! - CUDA: `prover/tests/cuda_lean_diff_vectors.cu` (`k_test_blake_and_merkle`)
//! - C++: `blocks/tree/tree.h` (multi-position deduplicated opening verification)

use alloc::collections::BTreeMap;
use alloc::vec::Vec;

use crate::blake2b::Blake2b256;
use crate::hex_util::ct_eq;

/// Domain-separated BLAKE2b-256 leaf hash for column `col_index` with serialized payload.
/// Matches `KVProve/Crypto.lean::merkleHashLeaf`.
pub fn merkle_hash_leaf(col_index: u64, payload: &[u8]) -> [u8; 32] {
    let mut h = Blake2b256::new_personalized(b"KVProve/Leaf");
    h.update(&col_index.to_le_bytes());
    h.update(payload);
    h.finalize()
}

/// Domain-separated BLAKE2b-256 internal node hash.
/// Matches `KVProve/Crypto.lean::merkleHashNode`.
pub fn merkle_hash_node(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    let mut h = Blake2b256::new_personalized(b"KVProve/Node");
    h.update(left);
    h.update(right);
    h.finalize()
}

/// Single-column Merkle authentication path.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MerklePath {
    pub index: usize,
    pub siblings: Vec<[u8; 32]>,
}

/// Fold a leaf hash up the Merkle tree along `siblings` using the bits of `index`.
pub fn fold_merkle_path(leaf_hash: [u8; 32], mut index: usize, siblings: &[[u8; 32]]) -> [u8; 32] {
    let mut cur = leaf_hash;
    for sib in siblings {
        cur = if index % 2 == 0 {
            merkle_hash_node(&cur, sib)
        } else {
            merkle_hash_node(sib, &cur)
        };
        index /= 2;
    }
    cur
}

/// Verify a single-column `MerklePath` for `leaf_hash` against `root`.
pub fn verify_merkle_path(root: &[u8; 32], leaf_hash: [u8; 32], path: &MerklePath) -> bool {
    let computed = fold_merkle_path(leaf_hash, path.index, &path.siblings);
    ct_eq(&computed, root)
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
        let mut cur = leaves;
        levels.push(cur.clone());
        for _ in 0..depth {
            let half = cur.len() / 2;
            let mut next = Vec::with_capacity(half);
            for j in 0..half {
                next.push(merkle_hash_node(&cur[2 * j], &cur[2 * j + 1]));
            }
            levels.push(next.clone());
            cur = next;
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
            let mut next_indices = Vec::new();
            let mut i = 0;
            while i < layer_indices.len() {
                let idx = layer_indices[i];
                let sib = idx ^ 1;
                if i + 1 < layer_indices.len() && layer_indices[i + 1] == sib {
                    // Both children are present; no sibling digest needed.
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

/// Verify a deduplicated `MerkleMultiProof` for `(index, leaf_hash)` pairs against `root`.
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
    if leaves.is_empty() || proof.depth >= usize::BITS as usize {
        return false;
    }
    let max_leaves = 1usize << proof.depth;
    let mut cur: BTreeMap<usize, [u8; 32]> = BTreeMap::new();
    for &(idx, hash) in leaves {
        if idx >= max_leaves {
            return false;
        }
        if let Some(prev) = cur.insert(idx, hash) {
            if !ct_eq(&prev, &hash) {
                return false;
            }
        }
    }

    let mut given_iter = proof.given.iter();
    for _lvl in 0..proof.depth {
        let keys: Vec<usize> = cur.keys().copied().collect();
        let mut next: BTreeMap<usize, [u8; 32]> = BTreeMap::new();
        let mut i = 0;
        while i < keys.len() {
            let idx = keys[i];
            let sib = idx ^ 1;
            let (left, right) = if i + 1 < keys.len() && keys[i + 1] == sib {
                let l = cur[&idx];
                let r = cur[&sib];
                i += 2;
                (l, r)
            } else {
                let Some(&sib_hash) = given_iter.next() else {
                    return false;
                };
                let cur_hash = cur[&idx];
                i += 1;
                if idx % 2 == 0 {
                    (cur_hash, sib_hash)
                } else {
                    (sib_hash, cur_hash)
                }
            };
            next.insert(idx >> 1, merkle_hash_node(&left, &right));
        }
        cur = next;
    }

    // Must consume every supplied sibling digest (no trailing unverified bytes).
    if given_iter.next().is_some() {
        return false;
    }
    match cur.get(&0) {
        Some(computed_root) => ct_eq(computed_root, root),
        None => false,
    }
}

// Copyright 2026 KV-Prove Contributors
// SPDX-License-Identifier: Apache-2.0

//! Domain-separated BLAKE2b-256 Fiat-Shamir Transcript.
//!
//! Bit-for-bit parity with `kv-prove/KVProve/Crypto.lean` (`Transcript`) and
//! `prover/tests/cuda_lean_diff_vectors.cu`.

use alloc::vec::Vec;

use crate::blake2b::Blake2b256;
use crate::field::Ext3;

/// Fiat-Shamir transcript backed by a 32-byte chained BLAKE2b-256 state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Transcript {
    pub state: [u8; 32],
}

impl Transcript {
    /// Initialize a transcript with a protocol label (`KVProve/Init`).
    pub fn init(label: &str) -> Self {
        Self {
            state: Blake2b256::personalized(b"KVProve/Init", label.as_bytes()),
        }
    }

    /// Absorb a tagged byte string into the transcript (`KVProve/Absorb`).
    pub fn absorb_bytes(&self, tag: &str, data: &[u8]) -> Self {
        let tag_b = tag.as_bytes();
        let mut msg = Vec::with_capacity(32 + 8 + tag_b.len() + 8 + data.len());
        msg.extend_from_slice(&self.state);
        msg.extend_from_slice(&(tag_b.len() as u64).to_le_bytes());
        msg.extend_from_slice(tag_b);
        msg.extend_from_slice(&(data.len() as u64).to_le_bytes());
        msg.extend_from_slice(data);
        Self {
            state: Blake2b256::personalized(b"KVProve/Absorb", &msg),
        }
    }

    /// Absorb a tagged `Ext3` element (24 bytes LE) into the transcript.
    pub fn absorb_ext3(&self, tag: &str, x: Ext3) -> Self {
        self.absorb_bytes(tag, &x.to_le_bytes())
    }

    /// Squeeze 32 pseudo-random bytes (`KVProve/Chal`) and advance state (`KVProve/Next`).
    pub fn challenge_bytes(&self, tag: &str) -> ([u8; 32], Self) {
        let tag_b = tag.as_bytes();
        let mut msg = Vec::with_capacity(32 + 8 + tag_b.len());
        msg.extend_from_slice(&self.state);
        msg.extend_from_slice(&(tag_b.len() as u64).to_le_bytes());
        msg.extend_from_slice(tag_b);
        let out = Blake2b256::personalized(b"KVProve/Chal", &msg);

        let mut next_msg = [0u8; 64];
        next_msg[..32].copy_from_slice(&self.state);
        next_msg[32..].copy_from_slice(&out);
        let next_state = Blake2b256::personalized(b"KVProve/Next", &next_msg);
        (out, Self { state: next_state })
    }

    /// Squeeze an `Ext3` field challenge and advance the transcript state.
    pub fn challenge_ext3(&self, tag: &str) -> (Ext3, Self) {
        let (bytes, next) = self.challenge_bytes(tag);
        (Ext3::from_le_bytes_reduced(&bytes), next)
    }

    /// Squeeze a bounded `usize` challenge in `[0, bound)` and advance the transcript state.
    pub fn challenge_usize(&self, tag: &str, bound: usize) -> (usize, Self) {
        let (bytes, next) = self.challenge_bytes(tag);
        if bound == 0 {
            return (0, next);
        }
        let mut w = [0u8; 8];
        w.copy_from_slice(&bytes[..8]);
        let val = u64::from_le_bytes(w) as usize;
        (val % bound, next)
    }

    /// Produce a 32-byte Fiat-Shamir seal chaining Turn `t - 1` into Turn `t` (`KVProve/Seal`).
    pub fn seal(&self) -> [u8; 32] {
        Blake2b256::personalized(b"KVProve/Seal", &self.state)
    }
}

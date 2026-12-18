// Copyright 2026 KV-Prove Contributors
// SPDX-License-Identifier: Apache-2.0

//! Goldilocks base field `Fp` (`p = 2^64 - 2^32 + 1`), cubic extension field
//! `Ext3 = Fp[X] / (X^3 - 2)`, multilinear extension evaluation (`eval_mle`),
//! and degree-2 multilinear sumcheck verifier (`verify_sumcheck`).
//!
//! Bit-for-bit parity with:
//! - C++ / CUDA: `blocks/field/gl64.h`, `blocks/field/field.h`, `blocks/field/mle.h`
//! - Lean 4: `lean/OnBytes/Field/Ext.lean`, `kv-prove/KVProve/Crypto.lean`, `kv-prove/KVProve/Sumcheck.lean`

use alloc::vec::Vec;
use core::ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign};

use crate::transcript::Transcript;

/// Goldilocks prime `p = 2^64 - 2^32 + 1 = 0xFFFFFFFF00000001`.
pub const GOLDILOCKS_P: u64 = 0xFFFF_FFFF_0000_0001;

/// `EPS = 2^64 mod p = 2^32 - 1 = 0xFFFFFFFF`.
pub const GOLDILOCKS_EPS: u64 = 0xFFFF_FFFF;

/// Cubic non-residue `NR = 2` (`X^3 - 2` is irreducible over `Fp`).
pub const EXT3_NR: u64 = 2;

/// Canonical byte length of `Fp` (8 bytes LE) and `Ext3` (24 bytes LE).
pub const FP_BYTES: usize = 8;
pub const EXT3_BYTES: usize = 24;

/// Rejection-sampling cap matching `blocks/chain/chain.h` (`DRAW_TRIES`).
pub const DRAW_TRIES: usize = 6;

/// Element of the Goldilocks base field `Fp = Z / pZ`, stored in canonical form (`0 <= v < p`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
#[repr(transparent)]
pub struct Fp(u64);

impl Fp {
    pub const ZERO: Self = Self(0);
    pub const ONE: Self = Self(1);

    /// Reduce any `u64` to its canonical representative `< p`.
    #[inline]
    pub const fn new(x: u64) -> Self {
        Self(if x >= GOLDILOCKS_P {
            x - GOLDILOCKS_P
        } else {
            x
        })
    }

    /// Construct from a signed `i64` (least residue mod `p`), matching `blocks/field/field.h::from_i64`.
    #[inline]
    pub const fn from_i64(v: i64) -> Self {
        if v < 0 {
            Self::new(0u64.wrapping_sub(v as u64)).neg_const()
        } else {
            Self::new(v as u64)
        }
    }

    /// Return the canonical `u64` value in `[0, p)`.
    #[inline]
    pub const fn value(self) -> u64 {
        self.0
    }

    #[inline]
    pub const fn is_zero(self) -> bool {
        self.0 == 0
    }

    /// Strict canonical decoding from 8 little-endian bytes (`None` if `w >= p`).
    /// Matches `blocks/field/field.h::F_from_bytes` and RFC 9496 canonical encoding.
    #[inline]
    pub const fn from_le_bytes_canonical(bytes: [u8; 8]) -> Option<Self> {
        let w = u64::from_le_bytes(bytes);
        if w < GOLDILOCKS_P {
            Some(Self(w))
        } else {
            None
        }
    }

    /// Rejection-sampling step: accept `w` iff `w < p`, matching `blocks/field/gl64.h::from_word`.
    #[inline]
    pub const fn from_word(w: u64) -> Option<Self> {
        if w < GOLDILOCKS_P {
            Some(Self(w))
        } else {
            None
        }
    }

    /// Encode as 8 little-endian bytes.
    #[inline]
    pub const fn to_le_bytes(self) -> [u8; 8] {
        self.0.to_le_bytes()
    }

    #[inline]
    pub const fn neg_const(self) -> Self {
        if self.0 == 0 {
            Self(0)
        } else {
            Self(GOLDILOCKS_P - self.0)
        }
    }

    /// `a + b mod p`, matching `blocks/field/gl64.h::add`.
    #[inline]
    pub const fn add_const(self, rhs: Self) -> Self {
        let nb = GOLDILOCKS_P - rhs.0;
        let d = self.0.wrapping_sub(nb);
        if self.0 < nb {
            Self(d.wrapping_sub(GOLDILOCKS_EPS))
        } else {
            Self(d)
        }
    }

    /// `a - b mod p`, matching `blocks/field/gl64.h::sub`.
    #[inline]
    pub const fn sub_const(self, rhs: Self) -> Self {
        let d = self.0.wrapping_sub(rhs.0);
        if self.0 < rhs.0 {
            Self(d.wrapping_sub(GOLDILOCKS_EPS))
        } else {
            Self(d)
        }
    }

    /// Reduce `hi * 2^64 + lo` modulo `p`, matching `blocks/field/gl64.h::reduce128`.
    #[inline]
    pub const fn reduce128(hi: u64, lo: u64) -> Self {
        let hh = hi >> 32;
        let hl = hi & GOLDILOCKS_EPS;
        let (mut t, borrow) = lo.overflowing_sub(hh);
        if borrow {
            t = t.wrapping_sub(GOLDILOCKS_EPS);
        }
        let m = (hl << 32) - hl; // EPS * hl <= EPS^2
        let (mut r, carry) = t.overflowing_add(m);
        if carry {
            r = r.wrapping_add(GOLDILOCKS_EPS);
        }
        Self::new(r)
    }

    /// `a * b mod p`, matching `blocks/field/gl64.h::mul`.
    #[inline]
    pub const fn mul_const(self, rhs: Self) -> Self {
        let prod = (self.0 as u128) * (rhs.0 as u128);
        Self::reduce128((prod >> 64) as u64, prod as u64)
    }

    /// Multiply by `NR = 2`, matching `blocks/field/gl64.h::times_nr`.
    #[inline]
    pub const fn times_nr(self) -> Self {
        self.add_const(self)
    }

    /// Lazy-reduced 3-term inner product `a0*b0 + a1*b1 + a2*b2 mod p`,
    /// matching `blocks/field/gl64.h::dot3`.
    #[inline]
    pub const fn dot3(a0: u64, b0: u64, a1: u64, b1: u64, a2: u64, b2: u64) -> Self {
        let p0 = (a0 as u128) * (b0 as u128);
        let p1 = (a1 as u128) * (b1 as u128);
        let p2 = (a2 as u128) * (b2 as u128);

        let (s1, c1) = p0.overflowing_add(p1);
        let (s2, c2) = s1.overflowing_add(p2);
        let c = (c1 as u64) + (c2 as u64);

        let hi = (s2 >> 64) as u64;
        let lo = s2 as u64;
        Self::reduce128(hi, lo).sub_const(Self::new(c << 32))
    }

    /// Exponentiation `self^e` by square-and-multiply (`0^0 = 1`).
    #[inline]
    pub const fn pow(self, mut e: u64) -> Self {
        let mut r = Self::ONE;
        let mut x = self;
        while e != 0 {
            if (e & 1) != 0 {
                r = r.mul_const(x);
            }
            x = x.mul_const(x);
            e >>= 1;
        }
        r
    }

    /// Multiplicative inverse `self^(p - 2) mod p` (returns `0` for `0`, matching `blocks/field/field.h::inv`).
    #[inline]
    pub const fn inv(self) -> Self {
        self.pow(GOLDILOCKS_P - 2)
    }
}

impl Add for Fp {
    type Output = Self;
    #[inline]
    fn add(self, rhs: Self) -> Self {
        self.add_const(rhs)
    }
}
impl Sub for Fp {
    type Output = Self;
    #[inline]
    fn sub(self, rhs: Self) -> Self {
        self.sub_const(rhs)
    }
}
impl Neg for Fp {
    type Output = Self;
    #[inline]
    fn neg(self) -> Self {
        self.neg_const()
    }
}
impl Mul for Fp {
    type Output = Self;
    #[inline]
    fn mul(self, rhs: Self) -> Self {
        self.mul_const(rhs)
    }
}
impl AddAssign for Fp {
    #[inline]
    fn add_assign(&mut self, rhs: Self) {
        *self = *self + rhs;
    }
}
impl SubAssign for Fp {
    #[inline]
    fn sub_assign(&mut self, rhs: Self) {
        *self = *self - rhs;
    }
}
impl MulAssign for Fp {
    #[inline]
    fn mul_assign(&mut self, rhs: Self) {
        *self = *self * rhs;
    }
}

/// Element of the cubic extension field `E = Fp[X] / (X^3 - 2)`.
/// Represented as `c[0] + c[1]*X + c[2]*X^2`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Ext3 {
    pub c: [Fp; 3],
}

impl Ext3 {
    pub const ZERO: Self = Self {
        c: [Fp::ZERO, Fp::ZERO, Fp::ZERO],
    };
    pub const ONE: Self = Self {
        c: [Fp::ONE, Fp::ZERO, Fp::ZERO],
    };

    #[inline]
    pub const fn new(c0: Fp, c1: Fp, c2: Fp) -> Self {
        Self { c: [c0, c1, c2] }
    }

    #[inline]
    pub const fn from_u64s(c0: u64, c1: u64, c2: u64) -> Self {
        Self {
            c: [Fp::new(c0), Fp::new(c1), Fp::new(c2)],
        }
    }

    #[inline]
    pub const fn from_fp(a: Fp) -> Self {
        Self {
            c: [a, Fp::ZERO, Fp::ZERO],
        }
    }

    #[inline]
    pub const fn is_zero(self) -> bool {
        (self.c[0].0 | self.c[1].0 | self.c[2].0) == 0
    }

    /// Encode as 24 little-endian bytes (`c[0] || c[1] || c[2]`).
    #[inline]
    pub fn to_le_bytes(self) -> [u8; 24] {
        let mut out = [0u8; 24];
        out[0..8].copy_from_slice(&self.c[0].to_le_bytes());
        out[8..16].copy_from_slice(&self.c[1].to_le_bytes());
        out[16..24].copy_from_slice(&self.c[2].to_le_bytes());
        out
    }

    /// Strict canonical decoding from 24 little-endian bytes (`None` if any limb `>= p`).
    #[inline]
    pub fn from_le_bytes_canonical(bytes: &[u8; 24]) -> Option<Self> {
        let mut b0 = [0u8; 8];
        let mut b1 = [0u8; 8];
        let mut b2 = [0u8; 8];
        b0.copy_from_slice(&bytes[0..8]);
        b1.copy_from_slice(&bytes[8..16]);
        b2.copy_from_slice(&bytes[16..24]);
        Some(Self::new(
            Fp::from_le_bytes_canonical(b0)?,
            Fp::from_le_bytes_canonical(b1)?,
            Fp::from_le_bytes_canonical(b2)?,
        ))
    }

    /// Lossy canonicalizing decoding from 24 bytes (reduces each 64-bit word mod `p`),
    /// matching `KVProve/Crypto.lean::bytesToE`.
    #[inline]
    pub fn from_le_bytes_reduced(bytes: &[u8]) -> Self {
        let word_at = |off: usize| -> u64 {
            let mut w = 0u64;
            for k in 0..8 {
                if off + k < bytes.len() {
                    w |= (bytes[off + k] as u64) << (8 * k);
                }
            }
            w
        };
        Self::new(
            Fp::new(word_at(0)),
            Fp::new(word_at(8)),
            Fp::new(word_at(16)),
        )
    }

    #[inline]
    pub const fn add_const(self, rhs: Self) -> Self {
        Self::new(
            self.c[0].add_const(rhs.c[0]),
            self.c[1].add_const(rhs.c[1]),
            self.c[2].add_const(rhs.c[2]),
        )
    }

    #[inline]
    pub const fn sub_const(self, rhs: Self) -> Self {
        Self::new(
            self.c[0].sub_const(rhs.c[0]),
            self.c[1].sub_const(rhs.c[1]),
            self.c[2].sub_const(rhs.c[2]),
        )
    }

    #[inline]
    pub const fn neg_const(self) -> Self {
        Self::new(
            self.c[0].neg_const(),
            self.c[1].neg_const(),
            self.c[2].neg_const(),
        )
    }

    /// Cubic extension multiplication with lazy reduction, matching `blocks/field/field.h::operator*`.
    #[inline]
    pub const fn mul_const(self, rhs: Self) -> Self {
        let a0 = self.c[0].0;
        let a1 = self.c[1].0;
        let a2 = self.c[2].0;
        let b0 = rhs.c[0].0;
        let b1 = rhs.c[1].0;
        let b2 = rhs.c[2].0;
        let n1 = rhs.c[1].times_nr().0;
        let n2 = rhs.c[2].times_nr().0;
        Self::new(
            Fp::dot3(a0, b0, a1, n2, a2, n1),
            Fp::dot3(a0, b1, a1, b0, a2, n2),
            Fp::dot3(a0, b2, a1, b1, a2, b0),
        )
    }

    #[inline]
    pub const fn mul_fp(self, s: Fp) -> Self {
        Self::new(
            self.c[0].mul_const(s),
            self.c[1].mul_const(s),
            self.c[2].mul_const(s),
        )
    }

    #[inline]
    pub const fn pow(self, mut e: u64) -> Self {
        let mut r = Self::ONE;
        let mut x = self;
        while e != 0 {
            if (e & 1) != 0 {
                r = r.mul_const(x);
            }
            x = x.mul_const(x);
            e >>= 1;
        }
        r
    }

    /// Multiplicative inverse in `E = Fp[X] / (X^3 - 2)` (returns `0` for `0`),
    /// matching `blocks/field/field.h::inv`.
    #[inline]
    pub const fn inv(self) -> Self {
        let a = self.c[0];
        let b = self.c[1];
        let c = self.c[2];
        let nr = Fp::new(EXT3_NR);
        let cap_a = a.mul_const(a).sub_const(nr.mul_const(b.mul_const(c)));
        let cap_b = nr.mul_const(c.mul_const(c)).sub_const(a.mul_const(b));
        let cap_c = b.mul_const(b).sub_const(a.mul_const(c));
        let norm = a
            .mul_const(cap_a)
            .add_const(nr.mul_const(b.mul_const(cap_c).add_const(c.mul_const(cap_b))));
        let inv_n = norm.inv();
        Self::new(
            cap_a.mul_const(inv_n),
            cap_b.mul_const(inv_n),
            cap_c.mul_const(inv_n),
        )
    }

    /// Linear fold `a + g * (b - a) = (1 - g) * a + g * b`,
    /// matching `blocks/field/mle.h::fold_pair` and `OnBytes.foldPairE`.
    #[inline]
    pub const fn fold_pair(a: Self, b: Self, g: Self) -> Self {
        a.add_const(g.mul_const(b.sub_const(a)))
    }
}

impl Add for Ext3 {
    type Output = Self;
    #[inline]
    fn add(self, rhs: Self) -> Self {
        self.add_const(rhs)
    }
}
impl Sub for Ext3 {
    type Output = Self;
    #[inline]
    fn sub(self, rhs: Self) -> Self {
        self.sub_const(rhs)
    }
}
impl Neg for Ext3 {
    type Output = Self;
    #[inline]
    fn neg(self) -> Self {
        self.neg_const()
    }
}
impl Mul for Ext3 {
    type Output = Self;
    #[inline]
    fn mul(self, rhs: Self) -> Self {
        self.mul_const(rhs)
    }
}
impl AddAssign for Ext3 {
    #[inline]
    fn add_assign(&mut self, rhs: Self) {
        *self = *self + rhs;
    }
}
impl SubAssign for Ext3 {
    #[inline]
    fn sub_assign(&mut self, rhs: Self) {
        *self = *self - rhs;
    }
}
impl MulAssign for Ext3 {
    #[inline]
    fn mul_assign(&mut self, rhs: Self) {
        *self = *self * rhs;
    }
}

/// Evaluate a multilinear extension `table(r)` over `Ext3`, binding coordinates
/// from LSB (`r[0]`) to MSB (`r[r.len() - 1]`), matching `KVProve.evalMLE`.
pub fn eval_mle(table: &[Ext3], r: &[Ext3]) -> Ext3 {
    if table.is_empty() {
        return Ext3::ZERO;
    }
    let mut cur: Vec<Ext3> = table.to_vec();
    for &ri in r {
        let half = cur.len() / 2;
        let mut next = Vec::with_capacity(half);
        for j in 0..half {
            next.push(Ext3::fold_pair(cur[2 * j], cur[2 * j + 1], ri));
        }
        cur = next;
    }
    cur.first().copied().unwrap_or(Ext3::ZERO)
}

/// Univariate degree-2 sumcheck round polynomial `g(X) = c0 + c1*X + c2*X^2` over `Ext3`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RoundPoly {
    pub c0: Ext3,
    pub c1: Ext3,
    pub c2: Ext3,
}

impl RoundPoly {
    pub const ZERO: Self = Self {
        c0: Ext3::ZERO,
        c1: Ext3::ZERO,
        c2: Ext3::ZERO,
    };

    /// Evaluate `g(x) = c0 + x * (c1 + x * c2)` using Horner's rule.
    #[inline]
    pub const fn eval(self, x: Ext3) -> Ext3 {
        self.c0
            .add_const(x.mul_const(self.c1.add_const(x.mul_const(self.c2))))
    }

    #[inline]
    pub const fn add(self, rhs: Self) -> Self {
        Self {
            c0: self.c0.add_const(rhs.c0),
            c1: self.c1.add_const(rhs.c1),
            c2: self.c2.add_const(rhs.c2),
        }
    }
}

/// Compute the degree-2 sumcheck round polynomial `g(X) = sum_j A_j(X) * B_j(X)`,
/// matching `KVProve.sumcheckRoundPoly`.
pub fn sumcheck_round_poly(a: &[Ext3], b: &[Ext3]) -> RoundPoly {
    let half = a.len().min(b.len()) / 2;
    let mut acc = RoundPoly::ZERO;
    for j in 0..half {
        let a0 = a[2 * j];
        let a1 = a[2 * j + 1];
        let b0 = b[2 * j];
        let b1 = b[2 * j + 1];
        let da = a1 - a0;
        let db = b1 - b0;
        acc = acc.add(RoundPoly {
            c0: a0 * b0,
            c1: a0 * db + da * b0,
            c2: da * db,
        });
    }
    acc
}

/// Verify a `num_vars`-round degree-2 multilinear sumcheck proof for `claimed_sum`,
/// matching `KVProve.verifySumcheck`.
///
/// Returns `Some((challenges, final_claim, final_transcript))` on accept, else `None`.
pub fn verify_sumcheck(
    mut tr: Transcript,
    num_vars: usize,
    mut claim: Ext3,
    rounds: &[RoundPoly],
) -> Option<(Vec<Ext3>, Ext3, Transcript)> {
    if rounds.len() != num_vars {
        return None;
    }
    let mut challenges = Vec::with_capacity(num_vars);
    for &poly in rounds {
        if poly.eval(Ext3::ZERO) + poly.eval(Ext3::ONE) != claim {
            return None;
        }
        tr = tr.absorb_ext3("sc.c0", poly.c0);
        tr = tr.absorb_ext3("sc.c1", poly.c1);
        tr = tr.absorb_ext3("sc.c2", poly.c2);
        let (r, next_tr) = tr.challenge_ext3("sc.r");
        tr = next_tr;
        claim = poly.eval(r);
        challenges.push(r);
    }
    Some((challenges, claim, tr))
}

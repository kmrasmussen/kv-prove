// Copyright 2026 KV-Prove Contributors
// SPDX-License-Identifier: Apache-2.0

//! WHIR / IOPP folding, Reed-Solomon coset evaluation, out-of-domain batching,
//! and BASE query-verification kernels.
//!
//! Bit-for-bit parity with C++ `blocks/code/` and `blocks/iop/`:
//! - `blocks/code/cosets.h` (`gl64_subgroup_log`, `gl64_point`, `gl64_factors`)
//! - `blocks/code/code.h` (`Code`, `code_ok`, `mask_position`, `symbol_at`)
//! - `blocks/iop/fold_algebra.h` (`fold_low_once`, `fold_low`, `pair_products`, `inner`,
//!   `fold_mask_columns`, `fold_mask_table`, `fold_mask_weights`)
//! - `blocks/iop/fold_rounds.h` (`FoldVerifierRounds`, `FoldProverRounds`,
//!   `fold_mask_form`, `fold_kept_factor`)
//! - `blocks/iop/bat.h` (`bat_combine_claims`)
//! - `blocks/iop/base_case.h` (`verify_base_case`, `verify_base_case_parallel`)

use alloc::vec;
use alloc::vec::Vec;

use crate::field::{Ext3, Fp};

// ============================================================================
// 1. Goldilocks Coset Reed-Solomon Code (blocks/code/cosets.h & code.h)
// ============================================================================

/// Multiplicative generator of `Fp*` (order `2^32 * (2^32 - 1)`).
pub const GL64_GENERATOR: u64 = 7;

/// Primitive `2^32`-th root of unity in Goldilocks `Fp`: `7^(5 * (2^32 - 1))`.
pub const GL64_ROOT_32: u64 = 0xE2AF_7063_5744_FD26;

/// Maximum two-power subgroup log order (`2^32`).
pub const GL64_SUBGROUP_LOG: u32 = 32;

/// Maximum supported `log_n` (`2^28` cosets of `2^32` points).
pub const CODE_MOST_LOG_N: u32 = 60;

/// Subgroup log order `s = min(log_n, 32)`.
#[inline(always)]
pub const fn gl64_subgroup_log(log_n: u32) -> u32 {
    if log_n < GL64_SUBGROUP_LOG {
        log_n
    } else {
        GL64_SUBGROUP_LOG
    }
}

/// Evaluation point `z_pos` at codeword index `pos` in a coset Reed-Solomon code of length `2^log_n`.
/// Matches `blocks/code/cosets.h::gl64_point`.
#[inline]
pub fn gl64_point(log_n: u32, pos: u64) -> Fp {
    let s = gl64_subgroup_log(log_n);
    let mut z = Fp::new(GL64_GENERATOR).pow(1 + (pos >> s));
    let mut root = Fp::new(GL64_ROOT_32);
    for i in (0..32u32).rev() {
        if i < s && ((pos >> i) & 1) != 0 {
            z *= root;
        }
        root *= root;
    }
    z
}

/// Write `f[i] = z_pos^(2^i)` for `i < count` (`count <= 64`).
/// Matches `blocks/code/cosets.h::gl64_factors`.
#[inline]
pub fn gl64_factors(log_n: u32, pos: u64, f: &mut [Fp]) {
    if f.is_empty() {
        return;
    }
    f[0] = gl64_point(log_n, pos);
    for i in 1..f.len() {
        f[i] = f[i - 1] * f[i - 1];
    }
}

/// Ceiling `log2(x)` for `x >= 1` (`0` for `x <= 1`).
#[inline(always)]
pub const fn ceil_log2(x: u64) -> u32 {
    if x <= 1 {
        0
    } else {
        64 - (x - 1).leading_zeros()
    }
}

/// Zero-knowledge Reed-Solomon code parameters (`blocks/code/code.h::Code`).
///
/// A codeword of length `n = 2^log_n` encodes `ell` message elements (at polynomial degrees
/// `r .. r + ell`) and `r` random tail elements (at degrees `0 .. r`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RsCode {
    pub log_n: u32,
    pub ell: usize,
    pub r: usize,
}

impl RsCode {
    #[inline(always)]
    pub const fn n(&self) -> u64 {
        1u64 << self.log_n
    }

    #[inline(always)]
    pub const fn dim(&self) -> u64 {
        (self.ell as u64) + (self.r as u64)
    }

    #[inline(always)]
    pub const fn log_dim(&self) -> u32 {
        ceil_log2(self.dim())
    }

    /// Validate code parameters, matching `blocks/code/code.h::code_ok`.
    #[inline]
    pub const fn is_valid(&self) -> bool {
        if self.log_n < 1 || self.log_n > CODE_MOST_LOG_N || self.ell < 1 {
            return false;
        }
        let n = self.n();
        let ell = self.ell as u64;
        let r = self.r as u64;
        let dim = match ell.checked_add(r) {
            Some(d) => d,
            None => return false,
        };
        if ell > n || r > n || dim > n {
            return false;
        }
        let s = gl64_subgroup_log(self.log_n);
        dim <= (1u64 << s)
    }

    /// Position in a shorter mask code corresponding to main-code position `x`:
    /// `x mod 2^mask.log_n`, matching `blocks/code/short_position.h::short_position`.
    #[inline(always)]
    pub const fn mask_position(&self, mask: &RsCode, x: u64) -> u64 {
        x & ((1u64 << mask.log_n) - 1)
    }

    /// Evaluate a codeword symbol at position `x` over `Fp` (zero-allocation 4-way unrolled Horner).
    /// Bit-for-bit identical to `blocks/code/code.h::symbol_at<F>`.
    #[inline]
    pub fn symbol_at_fp(&self, x: u64, message: &[Fp], tail: &[Fp]) -> Fp {
        debug_assert_eq!(message.len(), self.ell);
        debug_assert_eq!(tail.len(), self.r);
        let z = gl64_point(self.log_n, x);
        let msg_eval = eval_poly_horner4_fp(message, z);
        let tail_eval = eval_poly_horner4_fp(tail, z);
        let msg_scale = z.pow(self.r as u64);
        msg_eval * msg_scale + tail_eval
    }

    /// Evaluate a codeword symbol at position `x` over `Ext3` (zero-allocation 4-way unrolled Horner
    /// using cheap `Ext3 * Fp` scalar multiplications).
    /// Bit-for-bit identical to `blocks/code/code.h::symbol_at<E>`.
    #[inline]
    pub fn symbol_at_ext3(&self, x: u64, message: &[Ext3], tail: &[Ext3]) -> Ext3 {
        debug_assert_eq!(message.len(), self.ell);
        debug_assert_eq!(tail.len(), self.r);
        let z = gl64_point(self.log_n, x);
        let msg_eval = eval_poly_horner4_ext3(message, z);
        let tail_eval = eval_poly_horner4_ext3(tail, z);
        let msg_scale = z.pow(self.r as u64);
        msg_eval.mul_fp(msg_scale) + tail_eval
    }
}

/// Build the fast Goldilocks coset-RS transform table for length `2^log_n` and `layers` layers.
/// Matches `blocks/code/cosets.h::gl64_table` bit-for-bit.
pub fn gl64_table(log_n: u32, layers: u32) -> Vec<Fp> {
    let n = 1usize << log_n;
    let s = gl64_subgroup_log(log_n);
    let mut tw = vec![Fp::ZERO; n];
    if layers == 0 {
        return tw;
    }
    let half = n / 2;
    tw[half] = Fp::new(GL64_GENERATOR);
    for b in 0..(log_n - 1) {
        let i = b + 1;
        let step = if i < s {
            Fp::new(GL64_ROOT_32).pow(1u64 << (31 - i))
        } else {
            Fp::new(GL64_GENERATOR).pow(1u64 << (i - s))
        };
        let span = 1usize << b;
        for m in 0..span {
            tw[half + m + span] = tw[half + m] * step;
        }
    }
    for l in 1..layers {
        let at = n >> (l + 1);
        for h in 0..at {
            let v = tw[2 * at + 2 * h];
            tw[at + h] = v * v;
        }
    }
    tw
}

/// Fast coset Reed-Solomon encoder and codeword decoder over `Fp` and `Ext3`.
/// Matches `blocks/code/code.h::Encoder` bit-for-bit.
#[derive(Clone, Debug)]
pub struct RsEncoder {
    code: RsCode,
    tw: Vec<Fp>,
}

impl RsEncoder {
    /// Construct an `RsEncoder` for a valid [`RsCode`]. Returns `None` if `!code.is_valid()`.
    pub fn new(code: RsCode) -> Option<Self> {
        if !code.is_valid() {
            return None;
        }
        let tw = gl64_table(code.log_n, gl64_subgroup_log(code.log_n));
        Some(Self { code, tw })
    }

    #[inline(always)]
    pub const fn code(&self) -> RsCode {
        self.code
    }

    /// Encode `(message[0..ell], tail[0..r])` into a codeword of length `2^log_n` over `Fp`.
    pub fn encode_fp(&self, message: &[Fp], tail: &[Fp]) -> Vec<Fp> {
        debug_assert_eq!(message.len(), self.code.ell);
        debug_assert_eq!(tail.len(), self.code.r);
        let n = self.code.n() as usize;
        let mut word = vec![Fp::ZERO; n];
        word[..self.code.r].copy_from_slice(tail);
        word[self.code.r..self.code.r + self.code.ell].copy_from_slice(message);
        self.evaluate_fp(&mut word);
        word
    }

    /// In-place butterfly evaluation of `word[0..n)` over `Fp`.
    pub fn evaluate_fp(&self, word: &mut [Fp]) {
        let n = self.code.n() as usize;
        let ld = self.code.log_dim();
        let mut at = 1usize << ld;
        while at < n {
            for j in 0..at {
                word[at + j] = word[j];
            }
            at <<= 1;
        }
        for l in (0..ld).rev() {
            let st = 1usize << l;
            let t_off = n >> (l + 1);
            for h in 0..t_off {
                let th = self.tw[t_off + h];
                let base = 2 * st * h;
                for j in 0..st {
                    let u = word[base + j];
                    let v = word[base + st + j] * th;
                    word[base + j] = u + v;
                    word[base + st + j] = u - v;
                }
            }
        }
    }

    /// Encode `(message[0..ell], tail[0..r])` into a codeword of length `2^log_n` over `Ext3`.
    pub fn encode_ext3(&self, message: &[Ext3], tail: &[Ext3]) -> Vec<Ext3> {
        debug_assert_eq!(message.len(), self.code.ell);
        debug_assert_eq!(tail.len(), self.code.r);
        let n = self.code.n() as usize;
        let mut word = vec![Ext3::ZERO; n];
        word[..self.code.r].copy_from_slice(tail);
        word[self.code.r..self.code.r + self.code.ell].copy_from_slice(message);
        self.evaluate_ext3(&mut word);
        word
    }

    /// In-place butterfly evaluation of `word[0..n)` over `Ext3`.
    pub fn evaluate_ext3(&self, word: &mut [Ext3]) {
        let n = self.code.n() as usize;
        let ld = self.code.log_dim();
        let mut at = 1usize << ld;
        while at < n {
            for j in 0..at {
                word[at + j] = word[j];
            }
            at <<= 1;
        }
        for l in (0..ld).rev() {
            let st = 1usize << l;
            let t_off = n >> (l + 1);
            for h in 0..t_off {
                let th = self.tw[t_off + h];
                let base = 2 * st * h;
                for j in 0..st {
                    let u = word[base + j];
                    let v = word[base + st + j].mul_fp(th);
                    word[base + j] = u + v;
                    word[base + st + j] = u - v;
                }
            }
        }
    }

    /// Decode `word[0..n)` over `Fp`, returning `Some((message, tail))` iff `word` is an exact RS codeword.
    pub fn decode_fp(&self, word: &[Fp]) -> Option<(Vec<Fp>, Vec<Fp>)> {
        let n = self.code.n() as usize;
        if word.len() != n {
            return None;
        }
        let top = gl64_subgroup_log(self.code.log_n);
        let block = 1usize << top;
        let mut a = word[..block].to_vec();
        let half = (Fp::ONE + Fp::ONE).inv();
        for l in 0..top {
            let st = 1usize << l;
            let t_off = n >> (l + 1);
            for h in 0..(block >> (l + 1)) {
                let back = half * self.tw[t_off + h].inv();
                let base = 2 * st * h;
                for j in 0..st {
                    let u = a[base + j];
                    let v = a[base + st + j];
                    a[base + j] = (u + v) * half;
                    a[base + st + j] = (u - v) * back;
                }
            }
        }
        let message = a[self.code.r..self.code.r + self.code.ell].to_vec();
        let tail = a[..self.code.r].to_vec();
        let again = self.encode_fp(&message, &tail);
        if again != word {
            return None;
        }
        Some((message, tail))
    }

    /// Decode `word[0..n)` over `Ext3`, returning `Some((message, tail))` iff `word` is an exact RS codeword.
    pub fn decode_ext3(&self, word: &[Ext3]) -> Option<(Vec<Ext3>, Vec<Ext3>)> {
        let n = self.code.n() as usize;
        if word.len() != n {
            return None;
        }
        let top = gl64_subgroup_log(self.code.log_n);
        let block = 1usize << top;
        let mut a = word[..block].to_vec();
        let half = (Fp::ONE + Fp::ONE).inv();
        for l in 0..top {
            let st = 1usize << l;
            let t_off = n >> (l + 1);
            for h in 0..(block >> (l + 1)) {
                let back = half * self.tw[t_off + h].inv();
                let base = 2 * st * h;
                for j in 0..st {
                    let u = a[base + j];
                    let v = a[base + st + j];
                    a[base + j] = (u + v).mul_fp(half);
                    a[base + st + j] = (u - v).mul_fp(back);
                }
            }
        }
        let message = a[self.code.r..self.code.r + self.code.ell].to_vec();
        let tail = a[..self.code.r].to_vec();
        let again = self.encode_ext3(&message, &tail);
        if again != word {
            return None;
        }
        Some((message, tail))
    }
}

/// 4-way unrolled Horner evaluation of `sum_{j < len} coeffs[j] * z^j` over `Fp`.
#[inline]
pub fn eval_poly_horner4_fp(coeffs: &[Fp], z: Fp) -> Fp {
    let n = coeffs.len();
    if n == 0 {
        return Fp::ZERO;
    }
    let z2 = z * z;
    let z4 = z2 * z2;

    let mut a0 = Fp::ZERO;
    let mut a1 = Fp::ZERO;
    let mut a2 = Fp::ZERO;
    let mut a3 = Fp::ZERO;

    let rem = n & 3;
    let full = n - rem;
    if rem > 0 {
        if rem >= 1 {
            a0 = coeffs[full];
        }
        if rem >= 2 {
            a1 = coeffs[full + 1];
        }
        if rem >= 3 {
            a2 = coeffs[full + 2];
        }
    }

    let mut i = full;
    while i >= 4 {
        i -= 4;
        a0 = a0 * z4 + coeffs[i];
        a1 = a1 * z4 + coeffs[i + 1];
        a2 = a2 * z4 + coeffs[i + 2];
        a3 = a3 * z4 + coeffs[i + 3];
    }

    a0 + z * (a1 + z * (a2 + z * a3))
}

/// 4-way unrolled Horner evaluation of `sum_{j < len} coeffs[j] * z^j` for `coeffs: &[Ext3]`, `z: Fp`.
/// Each term performs only 1 `Ext3 * Fp` (3 `Fp` muls) with 4x ILP and zero heap allocations.
#[inline]
pub fn eval_poly_horner4_ext3(coeffs: &[Ext3], z: Fp) -> Ext3 {
    let n = coeffs.len();
    if n == 0 {
        return Ext3::ZERO;
    }
    let z2 = z * z;
    let z4 = z2 * z2;

    let mut a0 = Ext3::ZERO;
    let mut a1 = Ext3::ZERO;
    let mut a2 = Ext3::ZERO;
    let mut a3 = Ext3::ZERO;

    let rem = n & 3;
    let full = n - rem;
    if rem > 0 {
        if rem >= 1 {
            a0 = coeffs[full];
        }
        if rem >= 2 {
            a1 = coeffs[full + 1];
        }
        if rem >= 3 {
            a2 = coeffs[full + 2];
        }
    }

    let mut i = full;
    while i >= 4 {
        i -= 4;
        a0 = a0.mul_fp(z4) + coeffs[i];
        a1 = a1.mul_fp(z4) + coeffs[i + 1];
        a2 = a2.mul_fp(z4) + coeffs[i + 2];
        a3 = a3.mul_fp(z4) + coeffs[i + 3];
    }

    a0 + (a1 + (a2 + a3.mul_fp(z)).mul_fp(z)).mul_fp(z)
}

// ============================================================================
// 2. IOPP / WHIR Fold Algebra & Sumcheck Rounds (blocks/iop/fold_*.h)
// ============================================================================

/// Fold the lowest variable of a table in place:
/// `v'[i] = (1 - g) * v[2i] + g * v[2i + 1] = v[2i] + g * (v[2i + 1] - v[2i])`.
/// Matches `blocks/iop/fold_algebra.h::fold_low_once`.
#[inline]
pub fn fold_low_once(v: &mut Vec<Ext3>, g: Ext3) {
    debug_assert_eq!(v.len() % 2, 0);
    let half = v.len() / 2;
    for i in 0..half {
        let even = v[2 * i];
        let odd = v[2 * i + 1];
        v[i] = even + g * (odd - even);
    }
    v.truncate(half);
}

/// Fold the first `g.len()` variables of `v`.
/// Matches `blocks/iop/fold_algebra.h::fold_low`.
pub fn fold_low(mut v: Vec<Ext3>, g: &[Ext3]) -> Vec<Ext3> {
    for &chal in g {
        fold_low_once(&mut v, chal);
    }
    v
}

/// Compute the three coefficients `[q0, q1, q2]` of `q(X) = <a(X), m(X)>` for one FOLD round.
/// Matches `blocks/iop/fold_algebra.h::pair_products`.
#[inline]
pub fn pair_products(a: &[Ext3], m: &[Ext3]) -> [Ext3; 3] {
    debug_assert_eq!(a.len(), m.len());
    debug_assert_eq!(a.len() % 2, 0);
    let mut q0 = Ext3::ZERO;
    let mut q1 = Ext3::ZERO;
    let mut q2 = Ext3::ZERO;
    let mut i = 0;
    while i < a.len() {
        let a0 = a[i];
        let a1 = a[i + 1] - a0;
        let m0 = m[i];
        let m1 = m[i + 1] - m0;
        q0 += a0 * m0;
        q1 += a0 * m1 + a1 * m0;
        q2 += a1 * m1;
        i += 2;
    }
    [q0, q1, q2]
}

/// Inner product `<a, b>` over `Ext3` (4-way unrolled).
/// Matches `blocks/iop/fold_algebra.h::inner`.
#[inline]
pub fn inner_ext3(a: &[Ext3], b: &[Ext3]) -> Ext3 {
    debug_assert_eq!(a.len(), b.len());
    let mut s0 = Ext3::ZERO;
    let mut s1 = Ext3::ZERO;
    let mut s2 = Ext3::ZERO;
    let mut s3 = Ext3::ZERO;
    let n = a.len();
    let full = n & !3;
    let mut i = 0;
    while i < full {
        s0 += a[i] * b[i];
        s1 += a[i + 1] * b[i + 1];
        s2 += a[i + 2] * b[i + 2];
        s3 += a[i + 3] * b[i + 3];
        i += 4;
    }
    let mut s = (s0 + s1) + (s2 + s3);
    for j in full..n {
        s += a[j] * b[j];
    }
    s
}

/// Minimum columns in FOLD's fresh mask table (`2*k + 1 - h`).
/// Matches `blocks/iop/fold_algebra.h::fold_mask_columns`.
#[inline(always)]
pub const fn fold_mask_columns(k: usize, h: usize) -> usize {
    2 * k + 1 - h
}

/// Index into the `2*k + 1` hiding-polynomial coefficients `w` for variable `l` (`0..k`) and
/// degree `t` (`0..3`, with `t >= 1` for `l + 1 < k`). Matches `blocks/iop/hp.h::hp_place`
/// for `Weight::plain(3)`.
#[inline(always)]
pub const fn hp_place_plain3(k: usize, l: usize, t: usize) -> usize {
    let last = l + 1 == k;
    2 * l + if last { t } else { t - 1 }
}

/// Pack FOLD's `2*k + 1` hiding-polynomial coefficients `w` into `2^h` rows of length `len`.
/// Matches `blocks/iop/fold_algebra.h::fold_mask_table`.
pub fn fold_mask_table(k: usize, h: usize, len: usize, w: &[Ext3]) -> Option<Vec<Ext3>> {
    if k < 1 || h > k || len < fold_mask_columns(k, h) || w.len() != 2 * k + 1 {
        return None;
    }
    let coeff = |l: usize, t: usize| -> Ext3 { w[hp_place_plain3(k, l - 1, t)] };
    let rows = 1usize << h;
    let mut table = vec![Ext3::ZERO; rows * len];
    for b in 0..rows {
        table[b] = if h < k { coeff(h + 1, 1) } else { coeff(k, 0) };
        let mut l = h;
        while l >= 1 && ((b >> (l - 1)) & 1) != 0 {
            table[b] += coeff(l, 1);
            table[b + rows * l] = coeff(l, 2);
            l -= 1;
        }
        let mut col = h + 1;
        for l_idx in (h + 1)..=k {
            let t_start = if l_idx == h + 1 { 2 } else { 1 };
            for t in t_start..=2 {
                table[b + rows * col] = coeff(l_idx, t);
                col += 1;
            }
        }
        if h < k {
            table[b + rows * col] = coeff(k, 0);
        }
    }
    Some(table)
}

/// Public weights `u(g)` such that `U(g) = <u(g), fold_low(fold_mask_table(w), g[..h])>`.
/// Matches `blocks/iop/fold_algebra.h::fold_mask_weights`.
pub fn fold_mask_weights(k: usize, h: usize, len: usize, g: &[Ext3]) -> Option<Vec<Ext3>> {
    if k < 1 || h > k || g.len() != k || len < fold_mask_columns(k, h) {
        return None;
    }
    let mut after = vec![Ext3::ONE; k + 1];
    for l in (0..k).rev() {
        after[l] = after[l + 1] * g[l];
    }
    let mut u = vec![Ext3::ZERO; len];
    u[0] = after[h];
    for l in 1..=h {
        u[l] = g[l - 1] * after[h];
    }
    let mut col = h + 1;
    for l in (h + 1)..=k {
        let t_start = if l == h + 1 { 2 } else { 1 };
        for t in t_start..=2 {
            let gl = if t == 1 { g[l - 1] } else { g[l - 1] * g[l - 1] };
            u[col] = gl * after[l];
            col += 1;
        }
    }
    if h < k {
        u[col] = Ext3::ONE;
    }
    Some(u)
}

/// Fold mask linear form `d` at `g[..h]` and scale by `eps * prod_{t = h..k} g[t]`.
/// Matches `blocks/iop/fold_rounds.h::fold_mask_form`.
pub fn fold_mask_form(k: usize, h: usize, d: Vec<Ext3>, eps: Ext3, g: &[Ext3]) -> Option<Vec<Ext3>> {
    if g.len() != k || h > k {
        return None;
    }
    let mut folded = fold_low(d, &g[..h]);
    let mut s = eps;
    for &gt in &g[h..k] {
        s *= gt;
    }
    for x in &mut folded {
        *x *= s;
    }
    Some(folded)
}

/// Factor `s = eps * prod_i (1 - g_i)` on kept rows' coefficients in the new claim.
/// Matches `blocks/iop/fold_rounds.h::fold_kept_factor`.
#[inline]
pub fn fold_kept_factor(eps: Ext3, g: &[Ext3]) -> Ext3 {
    let mut s = eps;
    for &x in g {
        s *= Ext3::ONE - x;
    }
    s
}

/// Verifier state for FOLD's `k`-round sumcheck (`blocks/iop/fold_rounds.h::FoldVerifierRounds`).
///
/// Each round receives only `(c0, c2)`; the linear coefficient `c1` is uniquely determined by
/// `q(0) + q(1) = 2*c0 + c1 + c2 = claim`, and the running claim updates to `q(g)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FoldVerifierRounds {
    claim: Ext3,
}

impl FoldVerifierRounds {
    #[inline(always)]
    pub fn new(mask_sum: Ext3, eps: Ext3, target: Ext3) -> Self {
        Self {
            claim: mask_sum + eps * target,
        }
    }

    /// Process one FOLD round with prover coefficients `(c0, c2)` and verifier challenge `g`.
    #[inline(always)]
    pub fn round(&mut self, c0: Ext3, c2: Ext3, g: Ext3) {
        // Weight::plain(3): moment = [2, 1, 1], fixed = 1, fixed_inv = 1.
        // c1 = claim - (2*c0 + c2).
        let c1 = self.claim - (c0 + c0 + c2);
        // Horner evaluation: q(g) = c0 + g * (c1 + g * c2).
        self.claim = c0 + g * (c1 + g * c2);
    }

    /// Verify all `k` rounds at once and return the final reduced claim.
    #[inline]
    pub fn verify_rounds(&mut self, round_polys: &[(Ext3, Ext3)], challenges: &[Ext3]) -> Option<Ext3> {
        if round_polys.len() != challenges.len() {
            return None;
        }
        for (&(c0, c2), &g) in round_polys.iter().zip(challenges.iter()) {
            self.round(c0, c2, g);
        }
        Some(self.claim)
    }

    #[inline(always)]
    pub const fn claim(&self) -> Ext3 {
        self.claim
    }
}

/// Evaluate a FOLD hiding polynomial `U(g)` directly from its `2*k + 1` coefficients `w`
/// (`Weight::plain(3)` per variable), and compute its Boolean-hypercube sum `sum_{x in {0,1}^k} U(x)`.
pub fn fold_hiding_sum_and_eval(k: usize, w: &[Ext3], g: &[Ext3]) -> Option<(Ext3, Ext3)> {
    if k < 1 || w.len() != 2 * k + 1 || g.len() != k {
        return None;
    }
    // U(X_1..X_k) = sum_{l=0..k-1} w_l(X_l) * prod_{j>l} X_j, where phi_j(p) = p(0) + p(1), phi_j(X_j) = 1.
    // For variable l: phi_l(w_l) = 2*w_{l,0} + w_{l,1} + w_{l,2}, and prod_{j<l} phi_j(1) = 2^l.
    let two = Ext3::from_u64s(2, 0, 0);
    let mut after = vec![Ext3::ZERO; k];
    for i in (0..k - 1).rev() {
        let l = i + 1;
        let last = l + 1 == k;
        let c0 = if last { w[hp_place_plain3(k, l, 0)] } else { Ext3::ZERO };
        let c1 = w[hp_place_plain3(k, l, 1)];
        let c2 = w[hp_place_plain3(k, l, 2)];
        let phi_wl = c0 + c0 + c1 + c2;
        after[i] = phi_wl + two * after[i + 1];
    }
    let last0 = k == 1;
    let c0_0 = if last0 { w[hp_place_plain3(k, 0, 0)] } else { Ext3::ZERO };
    let c1_0 = w[hp_place_plain3(k, 0, 1)];
    let c2_0 = w[hp_place_plain3(k, 0, 2)];
    let sum = (c0_0 + c0_0 + c1_0 + c2_0) + two * after[0];

    // Eval U(g)
    let mut tail = Ext3::ONE;
    let mut eval = Ext3::ZERO;
    for l in (0..k).rev() {
        let last = l + 1 == k;
        let c0 = if last { w[hp_place_plain3(k, l, 0)] } else { Ext3::ZERO };
        let c1 = w[hp_place_plain3(k, l, 1)];
        let c2 = w[hp_place_plain3(k, l, 2)];
        let wl_g = c0 + g[l] * (c1 + g[l] * c2);
        eval += wl_g * tail;
        tail *= g[l];
    }
    Some((sum, eval))
}

// ============================================================================
// 3. Out-of-Domain (OOD) & Linear Claim Batching (blocks/iop/bat.h)
// ============================================================================

/// Combine `J` linear claims `(forms[i], targets[i])` into a single batched claim
/// `sum_{i=0..J-1} x^i * (forms[i], targets[i])`.
/// Matches `blocks/iop/bat.h::Bat::combine`.
pub fn bat_combine_claims(forms: &[&[Ext3]], targets: &[Ext3], x: Ext3) -> Option<(Vec<Ext3>, Ext3)> {
    if forms.is_empty() || forms.len() != targets.len() {
        return None;
    }
    let len = forms[0].len();
    for f in forms {
        if f.len() != len {
            return None;
        }
    }
    let mut out_form = vec![Ext3::ZERO; len];
    let mut out_target = Ext3::ZERO;
    let mut power = Ext3::ONE;
    for (form, &target) in forms.iter().zip(targets.iter()) {
        for (dst, &src) in out_form.iter_mut().zip(form.iter()) {
            *dst += power * src;
        }
        out_target += power * target;
        power *= x;
    }
    Some((out_form, out_target))
}

// ============================================================================
// 4. BASE Reed-Solomon Query Verification (blocks/iop/base_case.h)
// ============================================================================

/// Inputs to BASE verification (`blocks/iop/base_case.h::base_verify`).
///
/// Verifies:
/// 1. Linear claim: `<c_main, m_prime[0]> + sum_j <d_mask[j], m_prime[1 + j]> == target_star + lambda * target`
/// 2. Reed-Solomon proximity at every queried position `at[i]` and every row `j`:
///    `symbol_at_ext3(code_j, pos_ij, &m_prime[j], &r_prime[j]) == opened_star[i][j] + lambda * opened_folded[i][j]`
pub struct BaseVerifyInput<'a> {
    pub main_code: RsCode,
    pub mask_code: RsCode,
    pub c_main: &'a [Ext3],
    pub d_mask: &'a [&'a [Ext3]],
    pub target: Ext3,
    pub target_star: Ext3,
    pub lambda: Ext3,
    pub m_prime: &'a [&'a [Ext3]],
    pub r_prime: &'a [&'a [Ext3]],
    pub positions: &'a [u64],
    /// Flat row-major `[positions.len() * rows]` opened symbols for the masking oracle `g*`.
    pub opened_star: &'a [Ext3],
    /// Flat row-major `[positions.len() * rows]` opened folded symbols for the input complex.
    pub opened_folded: &'a [Ext3],
}

#[inline]
fn check_base_query_range(
    input: &BaseVerifyInput<'_>,
    start: usize,
    end: usize,
    rows: usize,
) -> bool {
    for i in start..end {
        let base_off = i * rows;
        let pos = input.positions[i];
        // Row 0: main row
        let masked0 = input.opened_star[base_off] + input.lambda * input.opened_folded[base_off];
        if input.main_code.symbol_at_ext3(pos, input.m_prime[0], input.r_prime[0]) != masked0 {
            return false;
        }
        // Rows 1..rows: mask rows (at short_position = pos mod 2^mask.log_n)
        if rows > 1 {
            let mpos = input.main_code.mask_position(&input.mask_code, pos);
            for j in 1..rows {
                let masked = input.opened_star[base_off + j]
                    + input.lambda * input.opened_folded[base_off + j];
                if input.mask_code.symbol_at_ext3(mpos, input.m_prime[j], input.r_prime[j]) != masked
                {
                    return false;
                }
            }
        }
    }
    true
}

/// Verify a BASE proximity-test proof (single-threaded, `no_std` compatible).
pub fn verify_base_case(input: &BaseVerifyInput<'_>) -> bool {
    verify_base_case_inner(input, 1)
}

/// Multi-threaded BASE proximity-test verifier using `std::thread::scope`
/// (matching `parallel_for(at.size(), 16, ...)` in `blocks/iop/base_case.h`).
#[cfg(feature = "std")]
pub fn verify_base_case_parallel(input: &BaseVerifyInput<'_>, num_threads: usize) -> bool {
    verify_base_case_inner(input, num_threads.max(1))
}

fn verify_base_case_inner(input: &BaseVerifyInput<'_>, num_threads: usize) -> bool {
    let rows = 1 + input.d_mask.len();
    if !input.main_code.is_valid() {
        return false;
    }
    if rows > 1 && (!input.mask_code.is_valid() || input.mask_code.log_n > input.main_code.log_n) {
        return false;
    }
    if input.m_prime.len() != rows
        || input.r_prime.len() != rows
        || input.c_main.len() != input.main_code.ell
        || input.m_prime[0].len() != input.main_code.ell
        || input.r_prime[0].len() != input.main_code.r
    {
        return false;
    }
    for j in 1..rows {
        if input.d_mask[j - 1].len() != input.mask_code.ell
            || input.m_prime[j].len() != input.mask_code.ell
            || input.r_prime[j].len() != input.mask_code.r
        {
            return false;
        }
    }
    let n_pos = input.positions.len();
    if n_pos == 0
        || input.opened_star.len() != n_pos * rows
        || input.opened_folded.len() != n_pos * rows
    {
        return false;
    }
    let max_pos = input.main_code.n();
    for &p in input.positions {
        if p >= max_pos {
            return false;
        }
    }

    // 1. Check linear claim: <c, M'> + sum_j <d_j, M'_mask_j> == target* + lambda * target.
    let mut left = inner_ext3(input.c_main, input.m_prime[0]);
    for j in 1..rows {
        left += inner_ext3(input.d_mask[j - 1], input.m_prime[j]);
    }
    if left != input.target_star + input.lambda * input.target {
        return false;
    }

    // 2. Check Reed-Solomon encoding at every queried position.
    #[cfg(feature = "std")]
    if num_threads > 1 && n_pos >= 16 {
        let chunk = (n_pos + num_threads - 1) / num_threads;
        let ok = std::sync::atomic::AtomicBool::new(true);
        std::thread::scope(|s| {
            let mut start = 0;
            while start < n_pos {
                let end = (start + chunk).min(n_pos);
                let ok_ref = &ok;
                s.spawn(move || {
                    if !check_base_query_range(input, start, end, rows) {
                        ok_ref.store(false, std::sync::atomic::Ordering::Relaxed);
                    }
                });
                start = end;
            }
        });
        return ok.load(std::sync::atomic::Ordering::Acquire);
    }
    #[cfg(not(feature = "std"))]
    let _ = num_threads;

    check_base_query_range(input, 0, n_pos, rows)
}

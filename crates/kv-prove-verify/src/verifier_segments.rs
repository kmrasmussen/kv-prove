// Copyright 2026 KV-Prove Contributors
// SPDX-License-Identifier: Apache-2.0

//! FlashProve subproof segment equation assembly (`verifier/src/vf_subproof_segment.h`),
//! attention subproof shape & Bet-4 long-context verification (`verifier/src/vf_attention_shape.h`),
//! and `cp_verify` policy/plan accounting (`blocks/frame/parameters.h`, `verifier/src/cp_verify.cpp`).
//!
//! 100% `#![forbid(unsafe_code)]` and `no_std`-compatible (`alloc` only).

use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;

use crate::field::{Ext3, Fp};
use crate::frame::{IndexShape, LayoutLines, ShP, KCAP, SERVED_VERSION};
use crate::iop::ceil_log2;

// ============================================================================
// Pure-Rust `no_std` IEEE-754 `exp_f64` & `nearbyint_f64` (for softmax table Tt)
// ============================================================================

/// Round to nearest integer, ties to even (IEEE-754 `nearbyint` under default rounding mode).
#[inline]
pub fn nearbyint_f64(x: f64) -> f64 {
    if !x.is_finite() {
        return x;
    }
    let abs = if x < 0.0 { -x } else { x };
    if abs >= 4_503_599_627_370_496.0 {
        // >= 2^52: already an exact integer
        return x;
    }
    // Standard IEEE-754 two-step rounding trick: adding and subtracting 2^52 rounds ties to even.
    const TWO52: f64 = 4_503_599_627_370_496.0;
    if x >= 0.0 {
        (x + TWO52) - TWO52
    } else {
        (x - TWO52) + TWO52
    }
}

/// Pure-Rust `no_std` `exp(x)` accurate to < 1 ULP for `x <= 0.0` (used for `exp(-u / 2^rx)`).
#[inline]
pub fn exp_f64(x: f64) -> f64 {
    if x < -745.0 {
        return 0.0;
    }
    if x == 0.0 {
        return 1.0;
    }
    const INV_LN2: f64 = 1.442_695_040_888_963_4;
    const LN2_HI: f64 = 0.693_147_180_369_123_8;
    const LN2_LO: f64 = 1.908_214_929_270_587_7e-10;

    let kf = nearbyint_f64(x * INV_LN2);
    let k = kf as i32;
    let r = (x - kf * LN2_HI) - kf * LN2_LO;

    // Degree-12 Taylor polynomial on |r| <= ln(2)/2 ~= 0.3466 (error < 2^-56).
    let mut p = 1.0 / 479_001_600.0; // 1/12!
    p = p * r + 1.0 / 39_916_800.0; // 1/11!
    p = p * r + 1.0 / 3_628_800.0; // 1/10!
    p = p * r + 1.0 / 362_880.0; // 1/9!
    p = p * r + 1.0 / 40_320.0; // 1/8!
    p = p * r + 1.0 / 5_040.0; // 1/7!
    p = p * r + 1.0 / 720.0; // 1/6!
    p = p * r + 1.0 / 120.0; // 1/5!
    p = p * r + 1.0 / 24.0; // 1/4!
    p = p * r + 1.0 / 6.0; // 1/3!
    p = p * r + 0.5; // 1/2!
    p = p * r + 1.0; // 1/1!
    p = p * r + 1.0; // 1/0!

    ldexp_f64(p, k)
}

/// Scale `x * 2^exp` in pure `no_std` IEEE-754 arithmetic.
#[inline]
pub fn ldexp_f64(x: f64, exp: i32) -> f64 {
    if x == 0.0 || !x.is_finite() || exp == 0 {
        return x;
    }
    let mut v = x;
    let mut e = exp;
    while e > 1023 {
        v *= f64::from_bits(0x7fe0_0000_0000_0000); // 2^1023
        e -= 1023;
    }
    while e < -1022 {
        v *= f64::from_bits(0x0010_0000_0000_0000); // 2^-1022
        e += 1022;
    }
    let scale = f64::from_bits(((e + 1023) as u64) << 52);
    v * scale
}

// ============================================================================
// 1. Attention Subproof Shape (`verifier/src/vf_attention_shape.h`)
// ============================================================================

/// 12-bit signed clamp bound for Q, K, V (`[-2047, 2047]`).
pub const CLAMP: i32 = 2047;
/// Bound on a clamped cell in no-overflow conditions (`CLAMP + 1 = 2048`).
pub const CLAMPED_CELL_BOUND: u32 = (CLAMP as u32) + 1;
/// Words per `Ext3` element in C++ `tableWords()`.
pub const WPE: usize = 3;

/// Tensor placement in a committed matrix (`vf_attention_shape.h::TenAt`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct TenAt {
    pub off: u64,
    pub nl: u64,
    pub cnt: u64,
    pub j: u64,
}

#[inline(always)]
pub const fn ten_cell(x: &TenAt, l: u64, i: u64, j: u64) -> u64 {
    x.off + (l * x.cnt + i) * x.j + j
}

#[inline(always)]
pub const fn block_row(c2: usize, t: usize, t_len: usize) -> usize {
    c2 * t_len + t
}

pub fn block_rows(low: &[Ext3], tok: &[Ext3]) -> Vec<Ext3> {
    let mut v = vec![Ext3::ZERO; low.len() * tok.len()];
    for (c2, &l) in low.iter().enumerate() {
        for (t, &tk) in tok.iter().enumerate() {
            v[block_row(c2, t, tok.len())] = l * tk;
        }
    }
    v
}

/// Evaluate the full Boolean-hypercube equality table `eq(z, idx)` for `idx in 0..2^z.len()`.
/// Coordinate `z[0]` is the MSB, matching `eqAt` / `eqTab` in `vf_common.h`.
pub fn eq_tab(z: &[Ext3]) -> Vec<Ext3> {
    let mut v = vec![Ext3::ONE];
    for &zi in z {
        let one_minus = Ext3::ONE - zi;
        let prev_len = v.len();
        let mut next = Vec::with_capacity(prev_len * 2);
        for &cur in &v {
            next.push(cur * one_minus);
            next.push(cur * zi);
        }
        v = next;
    }
    v
}

pub fn long_point(low: &[Ext3], tok: &[Ext3]) -> Vec<Ext3> {
    let mut p = Vec::with_capacity(low.len() + tok.len());
    p.extend_from_slice(low);
    p.extend_from_slice(tok);
    p
}

pub fn long_phi(p: &[Ext3], ls: usize, lt: usize) -> Vec<Ext3> {
    block_rows(&eq_tab(&p[..ls]), &eq_tab(&p[ls..ls + lt]))
}

pub fn cut_last(z: &[Ext3], k: usize) -> Result<(&[Ext3], &[Ext3]), &'static str> {
    if k > z.len() {
        return Err("plan-tensor-layout");
    }
    let split = z.len() - k;
    Ok((&z[..split], &z[split..]))
}

pub fn last_of(z: &[Ext3], k: usize) -> Result<Vec<Ext3>, &'static str> {
    let (_, lo) = cut_last(z, k)?;
    Ok(lo.to_vec())
}

pub fn hi_tab(z: &[Ext3], la: usize, want: usize) -> Result<Vec<Ext3>, &'static str> {
    let (hi, _) = cut_last(z, la)?;
    if hi.len() != want {
        return Err("plan-tensor-layout");
    }
    Ok(eq_tab(hi))
}

#[inline]
pub fn head_feat(x: &TenAt, hd: u64, dh: u64) -> Result<u64, &'static str> {
    if dh == 0 || x.j % dh != 0 || hd >= x.j / dh {
        return Err("plan-tensor-layout");
    }
    Ok(hd * dh)
}

/// Multilinear equality polynomial `eq(z, idx)` (MSB-first `z[0]`).
pub fn eq_at(z: &[Ext3], idx: u64) -> Ext3 {
    let n = z.len();
    let mut p = Ext3::ONE;
    for (v, &zv) in z.iter().enumerate() {
        let bit = (idx >> (n - 1 - v)) & 1;
        p *= if bit != 0 { zv } else { Ext3::ONE - zv };
    }
    p
}

/// Multilinear equality polynomial `eq(x, y)`.
pub fn eq_pts(x: &[Ext3], y: &[Ext3]) -> Ext3 {
    debug_assert_eq!(x.len(), y.len());
    let mut p = Ext3::ONE;
    for (&xv, &yv) in x.iter().zip(y.iter()) {
        p *= xv * yv + (Ext3::ONE - xv) * (Ext3::ONE - yv);
    }
    p
}

/// Product of all coordinates `prod_v z[v]`.
pub fn ones_of(z: &[Ext3]) -> Ext3 {
    let mut p = Ext3::ONE;
    for &zv in z {
        p *= zv;
    }
    p
}

/// Multilinear extension of `id(idx) = sum_v 2^(n-1-v) * z[v]`.
pub fn id_of(z: &[Ext3]) -> Ext3 {
    let n = z.len();
    let mut s = Ext3::ZERO;
    for (v, &zv) in z.iter().enumerate() {
        s += zv.mul_fp(Fp::new(1u64 << (n - 1 - v)));
    }
    s
}

/// Multilinear extension of non-strict integer comparison `x <= y` (MSB-first).
pub fn le_of(x: &[Ext3], y: &[Ext3]) -> Ext3 {
    debug_assert_eq!(x.len(), y.len());
    let mut le = Ext3::ONE;
    for v in (0..x.len()).rev() {
        let eq_v = x[v] * y[v] + (Ext3::ONE - x[v]) * (Ext3::ONE - y[v]);
        le = (Ext3::ONE - x[v]) * y[v] + eq_v * le;
    }
    le
}

/// Attention lookup segment kinds (`vf_attention_shape.h`: `sRM..sIX`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum AttSeg {
    Rm = 0,
    Rd = 1,
    Fm = 2,
    Fd = 3,
    Wl = 4,
    Wh = 5,
    Ix = 6,
}

impl AttSeg {
    pub fn from_name(s: &str) -> Option<Self> {
        match s {
            "RM" => Some(Self::Rm),
            "RD" => Some(Self::Rd),
            "FM" => Some(Self::Fm),
            "FD" => Some(Self::Fd),
            "WL" => Some(Self::Wl),
            "WH" => Some(Self::Wh),
            "IX" => Some(Self::Ix),
            _ => None,
        }
    }
}

/// One `callA` line from `policy.txt`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ACallLine {
    pub name: String,
    pub kind: String,
    pub segs: Vec<AttSeg>,
}

/// Public parameters for one layer group's attention sub-proof (`vf_attention_shape.h::ACfg`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ACfg {
    pub lt: u32,
    pub l_b: u32,
    pub lgk: u32,
    pub ldh: u32,
    pub ll: u32,
    pub s: u32,
    pub rx: u32,
    pub k_fd: u32,
    pub lm_s: u32,
    pub la: u32,
    pub lmb: u32,
    pub nmin: u32,
    pub iota: u32,
    pub p: u64,
    pub h: u64,
    pub sh: Vec<u32>,
    pub wc_h: u64,
    pub wc_o: u64,
    pub wc_q: u64,
    pub n_as: u64,
    pub ty: u128,
    pub o_in_qa: bool,
    pub lines: Vec<ACallLine>,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct APiece {
    pub seg: u8,
    pub lam: u64,
    pub a: u64,
    pub b: u32,
    pub off: u64,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ACall {
    pub name: String,
    pub kind: String,
    pub sh: u32,
    pub n: u32,
    pub k: u32,
    pub kappa: u32,
    pub fn_kind: u32,
    pub t0: u64,
    pub segs: Vec<AttSeg>,
    pub pcs: Vec<APiece>,
    pub tot: u64,
    pub tau: Vec<u64>,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ShD {
    pub c: u64,
    pub rho: u64,
    pub n_hd: u64,
    pub om: u64,
}

/// Derived shape of one layer group's attention sub-proof (`vf_attention_shape.h::AFork`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct AFork {
    pub cf: ACfg,
    pub t: u64,
    pub b: u64,
    pub n_t: u64,
    pub h_p: u64,
    pub g: u64,
    pub ha: u64,
    pub dh: u64,
    pub dq: u64,
    pub dkv: u64,
    pub lam: u64,
    pub u0: u64,
    pub p: u64,
    pub t_kv: u64,
    pub n_p: u64,
    pub n_tkv: u64,
    pub valid_m: u64,
    pub n_sm: u64,
    pub ln_t: u32,
    pub lt_kv: u32,
    pub ln_sm: u32,
    pub lsl_m: u32,
    pub n_m: u32,
    pub n_d: u32,
    pub ls: u32,
    pub wd: u32,
    pub n_as_eff: u64,
    pub tt: Vec<u64>,
    pub calls: Vec<ACall>,
    pub k_as: u64,
    pub kb_a: u64,
    pub feat_h: u64,
    pub feat_o: u64,
    pub feat_q: u64,
    pub fill_h: u64,
    pub fill_o: u64,
    pub fill_q: u64,
    pub o_mr: u64,
    pub o_zr: u64,
    pub o_ib: u64,
    pub o_rh: u64,
    pub o_rhp: u64,
    pub o_rh4: u64,
    pub o_rhp4: u64,
    pub o_q: u64,
    pub o_k: u64,
    pub o_v: u64,
    pub o_o: u64,
    pub at_q: TenAt,
    pub at_k: TenAt,
    pub at_v: TenAt,
    pub at_o: TenAt,
    pub s_max: u64,
}

impl AFork {
    pub fn shd(&self, sh: u32) -> ShD {
        let c = self.u0 << sh;
        let rho = 65536u64 - (1u64 << sh);
        let n_hd = (4 * self.s_max + 1 + rho - 1) / rho;
        let om = 2 * self.s_max + c;
        ShD { c, rho, n_hd, om }
    }

    pub fn seg_b(&self, s: AttSeg) -> u32 {
        match s {
            AttSeg::Rm | AttSeg::Fm => self.n_m,
            AttSeg::Rd | AttSeg::Fd => self.n_d,
            AttSeg::Wl => 1 + self.cf.lgk + self.cf.lt + self.cf.ldh,
            AttSeg::Wh => self.cf.lgk + self.cf.lt + self.cf.ldh + if self.wd == 4 { 1 } else { 0 },
            AttSeg::Ix => self.cf.lgk + self.cf.lt,
        }
    }

    /// Derive sizes, lookup tables, calls, Bet-4 `NAs_eff` auto-partitioning, `wd = 4`
    /// 4-byte softmax remainders (up to `T_kv = 524,288`), and verify all no-overflow
    /// conditions `N1..N9`. Matches `verifier/src/vf_attention_shape.h::AFork::shape()`.
    pub fn shape(&mut self) -> Result<(), &'static str> {
        let lt = self.cf.lt;
        if lt < 2 || lt > 16 || self.cf.l_b > lt - 2 {
            return Err("af-shape-tiles");
        }
        if self.cf.n_as == 0 || self.cf.wc_h == 0 || self.cf.wc_o == 0 || self.cf.wc_q == 0 {
            return Err("af-shape-zero-divisor");
        }
        self.t = 1u64 << lt;
        self.b = 1u64 << self.cf.l_b;
        self.ln_t = lt - self.cf.l_b;
        self.n_t = 1u64 << self.ln_t;
        self.h_p = self.n_t / 2;
        self.p = self.cf.p;
        if self.p % self.b != 0 {
            return Err("af-shape-prefix");
        }
        self.n_p = self.p / self.b;
        self.t_kv = self.p + self.t;
        self.n_tkv = self.n_p + self.n_t;
        self.lt_kv = if self.p == 0 { lt } else { ceil_log2(self.t_kv) };
        // Support standard lt_kv <= 16 and Bet-4 long-context up to T_kv = 524,288 (lt_kv <= 19) with wd = 4.
        let max_lt_kv = if self.p > 0 { 19 } else { 16 };
        if self.lt_kv > max_lt_kv {
            return Err("af-shape-tiles");
        }
        self.wd = if self.p > 0 && self.lt_kv + self.cf.s + 1 > 24 {
            4
        } else {
            3
        };
        self.valid_m = 2 * self.n_p + self.n_t - 1;
        self.ln_sm = ceil_log2(self.valid_m + 1);
        self.n_sm = 1u64 << self.ln_sm;
        self.lsl_m = (self.ln_t - 1) + self.ln_sm;
        self.g = 1u64 << self.cf.lgk;
        if self.cf.h == 0 || self.cf.h % self.g != 0 {
            return Err("af-shape-heads");
        }
        self.ha = self.cf.h / self.g;
        self.dh = 1u64 << self.cf.ldh;
        self.dq = self.cf.h * self.dh;
        self.dkv = self.g * self.dh;
        self.lam = 1u64 << self.cf.ll;
        if self.cf.sh.len() as u64 != self.lam {
            return Err("af-shape-sh");
        }
        if self.cf.la < lt {
            return Err("af-shape-la");
        }
        self.ls = self.cf.la - lt;
        if self.ls > self.cf.ldh || self.cf.la > 16 {
            return Err("af-shape-la");
        }
        if self.cf.s < 1
            || self.cf.s > 14
            || self.cf.rx < 1
            || self.cf.rx > 12
            || self.lt_kv + self.cf.s + 1 > 8 * self.wd
        {
            return Err("af-policy-softmax");
        }

        // Softmax lookup table Tt[u] = nearbyint(2^S * exp(-u / 2^rx))
        self.tt.clear();
        let scale_s = ldexp_f64(1.0, self.cf.s as i32);
        let inv_rx = ldexp_f64(1.0, -(self.cf.rx as i32));
        for u in 0u64.. {
            let v = nearbyint_f64(scale_s * exp_f64(-(u as f64) * inv_rx));
            if v == 0.0 {
                self.u0 = u;
                break;
            }
            self.tt.push(v as u64);
            if u > (1u64 << 20) {
                return Err("af-policy-softmax");
            }
        }

        self.s_max = self.dh * (CLAMP as u64) * (CLAMP as u64);
        self.n_m = self.cf.lgk + self.lsl_m + 2 * self.cf.l_b;
        self.n_d = self.cf.lgk + lt + self.cf.l_b;
        if self.cf.lm_s > self.n_d || self.cf.lm_s < 1 {
            return Err("af-shape-lmS");
        }

        // No-overflow conditions N1..N9 in exact u128 arithmetic
        let p2: u128 = 1u128 << 60;
        let p_mod: u128 = (1u128 << 61) - 1;
        let ty: u128 = self.cf.ty;
        let ty2: u128 = ty * 257;
        let ty4: u128 = ty * 16_843_009;

        let mut shs = self.cf.sh.clone();
        shs.sort_unstable();
        shs.dedup();

        if self.cf.k_fd < 8 || self.cf.k_fd > 16 {
            return Err("af-policy-kF");
        }
        for &sh in &shs {
            if sh < 4 || sh > 12 {
                return Err("af-policy-sh");
            }
            let d = self.shd(sh);
            let rows = 1u64 << self.cf.k_fd;
            if rows < self.u0 + d.n_hd || rows - self.u0 - d.n_hd > d.n_hd {
                return Err("af-policy-kF");
            }
            if d.c + 65536 > (1u64 << 24) {
                return Err("af-policy-C");
            }
            let n3_lhs = 6u128 * (self.s_max as u128)
                + 2u128 * (d.c as u128)
                + 3u128 * 65536
                + (1u128 << 32)
                + ((1u128 << 33) * (ty2 + 128 + (1u128 << self.cf.s)));
            if n3_lhs >= p_mod {
                return Err("af-no-wrap-N3");
            }
            let n4_lhs = 6u128 * (self.s_max as u128) + 2u128 * (d.c as u128) + 3u128 * 65536;
            if n4_lhs >= (1u128 << 32) {
                return Err("af-no-wrap-N4");
            }
        }
        if ty4 + (self.s_max as u128) >= p2 {
            return Err("af-no-wrap-N1");
        }
        if ((1u128 << 40) * ty + (1u128 << 20) * (ty + 128) + ty + 128 + (1u128 << 41) >= p_mod)
            || (ty + 128 + 256 >= (1u128 << 20))
        {
            return Err("af-no-wrap-N2");
        }
        let ts: u128 = (self.t_kv as u128) << self.cf.s;
        if ts + ty4 >= p2 {
            return Err("af-no-wrap-N5");
        }
        let n6_lhs = 2 * ts * (CLAMP as u128)
            + ts
            + 2 * ts * ty2
            + 2 * ts
            + 1
            + 65536 * (ty + 128)
            + 65536;
        if n6_lhs >= p2 {
            return Err("af-no-wrap-N6");
        }
        let n9_shift = 16u32.saturating_sub(self.lt_kv);
        if ((1u128 << n9_shift) * 2 * (1u128 << self.lt_kv)) >= p2 {
            return Err("af-no-wrap-N9");
        }

        // Validate callA list & expand calls
        if self.cf.lines.iter().any(|l| l.segs.is_empty()) {
            return Err("af-policy-call-list");
        }
        let mut seen = [0u32; 7];
        for l in &self.cf.lines {
            for &s in &l.segs {
                let ok = (l.kind == "KR" && (s == AttSeg::Rm || s == AttSeg::Rd))
                    || (l.kind == "KFD" && (s == AttSeg::Fm || s == AttSeg::Fd))
                    || (l.kind == "R16" && (s == AttSeg::Wl || s == AttSeg::Ix))
                    || (l.kind == "WH" && s == AttSeg::Wh);
                if !ok || seen[s as usize] != 0 {
                    return Err("af-policy-call-list");
                }
                seen[s as usize] += 1;
            }
        }
        if seen.iter().any(|&c| c == 0) {
            return Err("af-policy-call-list");
        }

        self.calls.clear();
        let one_sh = shs.len() == 1;
        for l in &self.cf.lines {
            if l.kind.starts_with('K') {
                for &sh in &shs {
                    let mut name = l.name.clone();
                    if !one_sh {
                        name.push_str(&sh.to_string());
                    }
                    self.calls.push(ACall {
                        name,
                        kind: l.kind.clone(),
                        sh,
                        segs: l.segs.clone(),
                        ..ACall::default()
                    });
                }
            } else {
                self.calls.push(ACall {
                    name: l.name.clone(),
                    kind: l.kind.clone(),
                    sh: 0,
                    segs: l.segs.clone(),
                    ..ACall::default()
                });
            }
        }

        if self.cf.nmin < 10 {
            return Err("af-policy-nmin");
        }
        if (1u64 << self.cf.la) > self.cf.wc_o * self.t
            || (1u64 << self.cf.la) > self.cf.wc_q * self.t
            || self.cf.wc_o % (1u64 << self.ls) != 0
            || self.cf.wc_q % (1u64 << self.ls) != 0
        {
            return Err("af-shape-la");
        }
        if self.calls.len() > 12 {
            return Err("af-policy-call-list");
        }

        for ci in 0..self.calls.len() {
            let by_sh = self.calls[ci].kind.starts_with('K');
            let c_sh = self.calls[ci].sh;
            let segs = self.calls[ci].segs.clone();
            let mut pcs = Vec::new();
            for s in segs {
                let b = self.seg_b(s);
                for lam in 0..self.lam {
                    if by_sh && self.cf.sh[lam as usize] != c_sh {
                        continue;
                    }
                    for a in 0..self.ha {
                        pcs.push(APiece {
                            seg: s as u8,
                            lam,
                            a,
                            b,
                            off: 0,
                        });
                    }
                }
            }
            pcs.sort_by(|x, y| y.b.cmp(&x.b));
            let mut off = 0u64;
            for pc in &mut pcs {
                pc.off = off;
                off += 1u64 << pc.b;
            }
            let mut n_bits = ceil_log2(off);
            if n_bits < self.cf.nmin {
                n_bits = self.cf.nmin;
            }
            if n_bits < 10 || n_bits > 44 {
                return Err("af-shape-call");
            }
            let kind = self.calls[ci].kind.clone();
            let (k_bits, fn_kind, t0, tau) = if kind == "KR" {
                let mut tau = Vec::with_capacity(65536);
                for t in 0..65536u64 {
                    tau.push((t & 255) + ((t >> 8) << 20) + ((u64::from(t >= (1u64 << c_sh))) << 40));
                }
                (16, 2, 0, tau)
            } else if kind == "WH" {
                let mut tau = Vec::with_capacity(65536);
                for t in 0..65536u64 {
                    tau.push((t & 255) + ((t >> 8) << 20));
                }
                (16, 2, 0, tau)
            } else if kind == "R16" {
                (16, 0, 0, Vec::new())
            } else {
                let d = self.shd(c_sh);
                let n_h = d.n_hd;
                let k_bits = self.cf.k_fd;
                let mut tau = Vec::with_capacity(1usize << k_bits);
                for t in 0..(1u64 << k_bits) {
                    let v = if t < self.u0 {
                        (t << c_sh) + (self.tt[t as usize] << 33)
                    } else if t < self.u0 + n_h {
                        d.c - (1u64 << c_sh) + d.rho * (t - self.u0) + (1u64 << 32)
                    } else {
                        d.c - (1u64 << c_sh) + d.rho * (t - self.u0 - n_h) + d.rho / 2 + (1u64 << 32)
                    };
                    tau.push(v);
                }
                (k_bits, 1, self.u0, tau)
            };

            let c = &mut self.calls[ci];
            c.pcs = pcs;
            c.tot = off;
            c.n = n_bits;
            c.k = k_bits;
            c.kappa = 5;
            c.fn_kind = fn_kind;
            c.t0 = t0;
            c.tau = tau;
        }

        // Bet-4 auto-partitioning for `as`: keep each part's columns <= KCAP (8191).
        let cells = 5 * self.lam * self.ha * ((1u64 << self.n_m) + (1u64 << self.n_d));
        let mut n_as_eff = self.cf.n_as;
        if self.p > 0 {
            let m0 = 1u64 << self.cf.lm_s;
            let ktot = (cells + m0 - 1) / m0;
            let min_n_as = (ktot + KCAP - 1) / KCAP;
            if n_as_eff < min_n_as {
                n_as_eff = min_n_as;
            }
        }
        self.cf.n_as = n_as_eff;
        self.n_as_eff = n_as_eff;
        let unit = n_as_eff << self.cf.lm_s;
        self.k_as = ((cells + unit - 1) / unit) * n_as_eff;

        self.o_mr = 0;
        self.o_zr = 4 * self.lam * self.cf.h;
        self.o_ib = 8 * self.lam * self.cf.h;
        self.feat_h = self.o_ib + self.lam * (self.lt_kv as u64) * self.cf.h;
        self.o_rh = 0;
        self.o_rhp = self.lam * self.dq;
        self.o_rh4 = 2 * self.lam * self.dq;
        self.o_rhp4 = 3 * self.lam * self.dq;
        self.feat_o = (if self.wd == 4 { 4 } else { 2 }) * self.lam * self.dq;
        self.o_q = 0;
        self.o_k = 2 * self.lam * self.dq;
        self.o_v = self.o_k + 2 * self.lam * self.dkv;
        self.o_o = self.o_v + 2 * self.lam * self.dkv;
        self.feat_q = self.o_o + if self.cf.o_in_qa { 2 * self.lam * self.dq } else { 0 };

        self.at_q = TenAt { off: self.o_q, nl: 2, cnt: self.lam, j: self.dq };
        self.at_k = TenAt { off: self.o_k, nl: 2, cnt: self.lam, j: self.dkv };
        self.at_v = TenAt { off: self.o_v, nl: 2, cnt: self.lam, j: self.dkv };
        self.at_o = TenAt { off: self.o_o, nl: 2, cnt: self.lam, j: self.dq };

        self.fill_h = (self.feat_h + self.cf.wc_h - 1) / self.cf.wc_h * self.cf.wc_h;
        self.fill_o = (self.feat_o + self.cf.wc_o - 1) / self.cf.wc_o * self.cf.wc_o;
        self.fill_q = (self.feat_q + self.cf.wc_q - 1) / self.cf.wc_q * self.cf.wc_q;
        Ok(())
    }

    /// Score tile `(I, J)` (`J < nP + I`) in slot `sg` of slot row `pp`.
    #[inline]
    pub const fn cover(&self, pp: u64, sg: u64) -> (u64, u64) {
        if sg < self.n_p + pp {
            (pp, sg)
        } else {
            (self.n_t - 1 - pp, sg - (self.n_p + pp))
        }
    }

    /// Total verifier table words (`as`, `ah`, `ao`, `qa`, `bA`).
    pub fn table_words(&self) -> usize {
        let mut n_kf = 0usize;
        for c in &self.calls {
            if c.kind == "KFD" {
                n_kf += c.segs.len();
            }
        }
        let terms = 3 * (self.k_as as usize)
            + (n_kf + 6) * (self.fill_h as usize)
            + (((self.fill_o * self.t) >> self.cf.la) as usize)
            + (2 * n_kf + 5) * (((self.fill_q * self.t) >> self.cf.la) as usize)
            + 3 * (self.kb_a as usize);
        WPE * terms
    }
}

// ============================================================================
// 2. Subproof Segment & Equation Assembly (`verifier/src/vf_subproof_segment.h`)
// ============================================================================

/// Per-array metadata alongside `HTree` (`vf_subproof_segment.h::N2`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct N2 {
    pub ec: u32,
    pub a: u32,
    pub foreign: bool,
    pub outside: bool,
    pub is_p: bool,
    pub p: ShP,
}

/// One virtual row on an array (`coef` on rows, `l` on columns).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct HRow {
    pub coef: Vec<Ext3>,
    pub l: Vec<Ext3>,
    pub l0: u64,
    pub row_form: bool,
    pub row_ones: bool,
    pub row_first: u64,
    pub row_point: Vec<Ext3>,
    pub row_lo: Vec<Ext3>,
    pub row_hi: Vec<Ext3>,
}

/// One committed array tracked by a sub-proof (`vf_subproof_engine.h::HTree`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct HTree {
    pub name: String,
    pub kind: u8, // b'N' or b'P'
    pub r: u64,
    pub k: u64,
    pub owner: bool,
    pub committed: bool,
    pub rows: Vec<HRow>,
}

/// Affine form over mask slots `c0 + sum_i coef_i * mask[slot_i]`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Aff {
    pub c0: Ext3,
    pub terms: Vec<(u32, Ext3)>,
}

/// Subproof linear-claim accumulator (`HFork` + `Tail2` from `vf_subproof_segment.h`).
#[derive(Clone, Debug, Default)]
pub struct SegmentState {
    pub prefix: String,
    pub trees: Vec<HTree>,
    pub nt: Vec<N2>,
    pub link: bool,
    pub planned: bool,
    pub walked: bool,
    pub handed: bool,
    pub ns: u32,
    pub used: u32,
    pub plan_claims: u32,
    pub n_claim: u32,
    pub theta: Ext3,
    pub kap_cur: Ext3,
    pub ls_acc: Vec<Ext3>,
    pub c0_acc: Ext3,
}

/// Compare owner and reader plans for a foreign array (`t2SameShape`).
pub fn t2_same_shape(a: &N2, at: &HTree, b: &N2, bt: &HTree) -> bool {
    at.r == bt.r
        && at.k == bt.k
        && a.ec == b.ec
        && a.a == b.a
        && a.is_p == b.is_p
        && (!a.is_p || a.p == b.p)
}

impl SegmentState {
    pub fn new(prefix: &str, ns: u32, plan_claims: u32) -> Self {
        Self {
            prefix: prefix.to_string(),
            link: true,
            ns,
            plan_claims,
            theta: Ext3::ONE,
            kap_cur: Ext3::ONE,
            ls_acc: vec![Ext3::ZERO; ns as usize],
            c0_acc: Ext3::ZERO,
            ..Self::default()
        }
    }

    /// Add a plain array (`t2AddN`).
    pub fn add_n(
        &mut self,
        name: &str,
        r: u64,
        k: u64,
        ec: u32,
        a: u32,
        foreign: bool,
        nv: usize,
    ) -> Result<u32, &'static str> {
        if !self.link || self.planned || self.trees.len() != self.nt.len() {
            return Err("internal-t2-order");
        }
        self.trees.push(HTree {
            name: name.to_string(),
            kind: b'N',
            r,
            k,
            owner: !foreign,
            committed: false,
            rows: vec![HRow::default(); nv],
        });
        self.nt.push(N2 {
            ec,
            a,
            foreign,
            outside: false,
            is_p: false,
            p: ShP::default(),
        });
        Ok((self.trees.len() - 1) as u32)
    }

    /// Add a 3-lane packed symbol tree for the smallness check (`t2AddP`).
    pub fn add_p(
        &mut self,
        name: &str,
        m: u64,
        k: u64,
        w: u32,
        a: u32,
        foreign: bool,
    ) -> Result<u32, &'static str> {
        if !self.link || self.planned || self.trees.len() != self.nt.len() {
            return Err("internal-t2-order");
        }
        if w != 0 {
            return Err("plan-w-zero");
        }
        let m_s = (m + 2) / 3;
        let shp = ShP {
            m,
            k,
            m_s,
            j: 1,
            c_j: 0,
            r: m_s,
            rr: m_s,
            rd: 0,
            a_x: ceil_log2(m_s) as i32,
            k1: k,
            kc: k,
            a,
            ..ShP::default()
        };
        self.trees.push(HTree {
            name: name.to_string(),
            kind: b'P',
            r: shp.rr,
            k: shp.kc,
            owner: !foreign,
            committed: false,
            rows: vec![HRow::default(); 1],
        });
        self.nt.push(N2 {
            ec: 1,
            a,
            foreign,
            outside: false,
            is_p: true,
            p: shp,
        });
        Ok((self.trees.len() - 1) as u32)
    }

    /// Close the array list to further additions (`t2Plan`).
    pub fn finish_plan(&mut self) -> Result<(), &'static str> {
        if !self.link || self.planned || self.trees.len() != self.nt.len() {
            return Err("internal-t2-order");
        }
        self.planned = true;
        Ok(())
    }

    /// Allocate zero column weights `L` for every virtual row (`t2FillL`).
    pub fn fill_l(&mut self) {
        for tree in &mut self.trees {
            let k = tree.k as usize;
            for row in &mut tree.rows {
                if row.l.len() != k {
                    row.l.clear();
                    row.l.resize(k, Ext3::ZERO);
                }
            }
        }
    }

    /// Draw the batching element `theta` and prepare column weights (`t2Batch`).
    pub fn batch(&mut self, theta: Ext3, used: u32) -> Result<(), &'static str> {
        if !self.planned || used != self.ns {
            return Err("internal-slot-count");
        }
        if !self.link || self.handed {
            return Err("plan-link");
        }
        if self.plan_claims == 0 {
            return Err("internal-f-draws");
        }
        self.fill_l();
        self.used = used;
        self.theta = theta;
        self.kap_cur = Ext3::ONE;
        self.handed = true;
        Ok(())
    }

    /// Accumulate one batched linear claim (`t2Lin`).
    pub fn add_lin(&mut self, a: &Aff, runs: &[Run2<'_>]) -> Result<(), &'static str> {
        if !self.handed || self.walked {
            return Err("internal-t2-order");
        }
        let k = self.kap_cur;
        self.kap_cur *= self.theta;
        self.n_claim += 1;

        self.c0_acc += k * a.c0;
        for &(slot, coef) in &a.terms {
            if (slot as usize) >= self.ls_acc.len() {
                return Err("internal-slot-count");
            }
            self.ls_acc[slot as usize] += k * coef;
        }

        for r in runs {
            if (r.tree as usize) >= self.trees.len()
                || (r.row as usize) >= self.trees[r.tree as usize].rows.len()
            {
                return Err("internal-L-row");
            }
            let row = &mut self.trees[r.tree as usize].rows[r.row as usize];
            if r.w0 > r.w.len()
                || r.n > (r.w.len() - r.w0) as u64
                || r.first < row.l0
                || (r.first - row.l0) > row.l.len() as u64
                || r.n > (row.l.len() as u64) - (r.first - row.l0)
            {
                return Err("internal-L-index");
            }
            let kc = k * r.coef;
            let dst_off = (r.first - row.l0) as usize;
            for i in 0..(r.n as usize) {
                let wi = r.w[r.w0 + i];
                if wi != Ext3::ZERO {
                    row.l[dst_off + i] += kc * wi;
                }
            }
        }
        Ok(())
    }

    /// Assemble the final frame equation (`doorH`).
    pub fn door_h(
        &mut self,
        array_of: &[(usize, String)],
    ) -> Result<ReqEquation, &'static str> {
        if !self.link || self.walked || !self.handed {
            return Err("internal-t2-order");
        }
        self.walked = true;
        if self.plan_claims == 0 || self.n_claim != self.plan_claims {
            return Err("internal-f-door");
        }
        if array_of.len() != self.nt.len() {
            return Err("plan-link");
        }

        let mut eq = ReqEquation::default();
        for (ti, tree) in self.trees.iter().enumerate() {
            if self.nt[ti].outside {
                return Err("internal-t2-order");
            }
            for row in &tree.rows {
                if row.coef.len() as u64 != tree.r || row.l.len() as u64 != tree.k || row.l0 != 0 {
                    return Err("internal-coef");
                }
                if row.row_form {
                    let rw = row_weights(tree, row)?;
                    eq.terms.push(ReqTerm {
                        born: array_of[ti].0,
                        array: array_of[ti].1.clone(),
                        scale: Ext3::ONE,
                        on_rows: rw,
                        on_columns: IndexWeights::written(row.l.clone()),
                    });
                } else {
                    let bits = ceil_log2(tree.r);
                    for i in 0..tree.r {
                        let ci = row.coef[i as usize];
                        if ci == Ext3::ZERO {
                            continue;
                        }
                        let mut lo = Vec::with_capacity(bits as usize);
                        let mut hi = Vec::with_capacity(bits as usize);
                        for b in 0..bits {
                            let one = ((i >> b) & 1) != 0;
                            lo.push(if one { Ext3::ZERO } else { Ext3::ONE });
                            hi.push(if one { Ext3::ONE } else { Ext3::ZERO });
                        }
                        eq.terms.push(ReqTerm {
                            born: array_of[ti].0,
                            array: array_of[ti].1.clone(),
                            scale: ci,
                            on_rows: IndexWeights::product(lo, hi),
                            on_columns: IndexWeights::written(row.l.clone()),
                        });
                    }
                }
            }
        }
        eq.on_masks = self.ls_acc[..(self.used as usize)].to_vec();
        eq.target = -self.c0_acc;
        Ok(eq)
    }
}

/// One run of entries in a linear claim (`vf_subproof_segment.h::Run2`).
pub struct Run2<'a> {
    pub tree: u32,
    pub row: u32,
    pub first: u64,
    pub coef: Ext3,
    pub w: &'a [Ext3],
    pub w0: usize,
    pub n: u64,
}

/// Incremental `lead * eq(zp, idx)` evaluator (`vf_subproof_segment.h::EqRun`).
#[derive(Clone, Debug)]
pub struct EqRun {
    zp: Vec<Ext3>,
    om: Vec<Ext3>,
    pre: Vec<Ext3>,
    n: usize,
    idx: u64,
}

impl EqRun {
    pub fn new(zp: &[Ext3], idx: u64, lead: Ext3) -> Self {
        let n = zp.len();
        let om: Vec<Ext3> = zp.iter().map(|&z| Ext3::ONE - z).collect();
        let mut pre = vec![Ext3::ZERO; n + 1];
        pre[0] = lead;
        let mut s = Self {
            zp: zp.to_vec(),
            om,
            pre,
            n,
            idx,
        };
        s.from(0);
        s
    }

    fn from(&mut self, v0: usize) {
        for v in v0..self.n {
            let bit = ((self.idx >> (self.n - 1 - v)) & 1) != 0;
            self.pre[v + 1] = self.pre[v] * if bit { self.zp[v] } else { self.om[v] };
        }
    }

    #[inline(always)]
    pub fn at(&self) -> Ext3 {
        self.pre[self.n]
    }

    #[inline]
    pub fn next_idx(&mut self) {
        let diff = self.idx ^ self.idx.wrapping_add(1);
        let j = 63 - diff.leading_zeros() as usize;
        self.idx = self.idx.wrapping_add(1);
        let v0 = if j >= self.n { 0 } else { self.n - 1 - j };
        self.from(v0);
    }
}

/// Product-form or written-out weights passed to the frame (`blk::IndexWeights`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct IndexWeights {
    pub lo: Vec<Ext3>,
    pub hi: Vec<Ext3>,
    pub written: Option<Vec<Ext3>>,
}

impl IndexWeights {
    pub fn product(lo: Vec<Ext3>, hi: Vec<Ext3>) -> Self {
        Self {
            lo,
            hi,
            written: None,
        }
    }

    pub fn written(w: Vec<Ext3>) -> Self {
        Self {
            lo: Vec::new(),
            hi: Vec::new(),
            written: Some(w),
        }
    }
}

/// One rank-one term in a segment's closing equation (`blk::ReqTerm`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ReqTerm {
    pub born: usize,
    pub array: String,
    pub scale: Ext3,
    pub on_rows: IndexWeights,
    pub on_columns: IndexWeights,
}

/// Final batched linear equation emitted by a subproof segment (`blk::ReqEquation`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ReqEquation {
    pub terms: Vec<ReqTerm>,
    pub on_masks: Vec<Ext3>,
    pub target: Ext3,
}

/// Verify and construct product-form row weights (`vf_subproof_segment.h::rowWeights`).
pub fn row_weights(tree: &HTree, row: &HRow) -> Result<IndexWeights, &'static str> {
    let bits = ceil_log2(tree.r);
    let np = row.row_point.len() as u32;
    let given = !row.row_lo.is_empty() || !row.row_hi.is_empty();
    if np > bits
        || ((row.row_ones || given) && (np != 0 || row.row_first != 0))
        || (np < 64 && (row.row_first & ((1u64 << np) - 1)) != 0)
        || row.row_first >= tree.r
        || (given
            && (row.row_ones
                || row.row_lo.len() != bits as usize
                || row.row_hi.len() != bits as usize))
    {
        return Err("internal-row-form");
    }

    let mut lo = Vec::with_capacity(bits as usize);
    let mut hi = Vec::with_capacity(bits as usize);
    for t in 0..bits {
        if given {
            lo.push(row.row_lo[t as usize]);
            hi.push(row.row_hi[t as usize]);
        } else if row.row_ones {
            lo.push(Ext3::ONE);
            hi.push(Ext3::ONE);
        } else if t < np {
            let z = row.row_point[(np - 1 - t) as usize];
            lo.push(Ext3::ONE - z);
            hi.push(z);
        } else {
            let one = ((row.row_first >> t) & 1) != 0;
            lo.push(if one { Ext3::ZERO } else { Ext3::ONE });
            hi.push(if one { Ext3::ONE } else { Ext3::ZERO });
        }
    }

    let mut all = vec![Ext3::ONE];
    for t in 0..(bits as usize) {
        let half = all.len();
        all.resize(half * 2, Ext3::ZERO);
        for i in (0..half).rev() {
            all[i + half] = all[i] * hi[t];
            all[i] = all[i] * lo[t];
        }
    }
    for i in 0..(tree.r as usize) {
        if all[i] != row.coef[i] {
            return Err("internal-row-form");
        }
    }
    Ok(IndexWeights::product(lo, hi))
}

// ============================================================================
// 3. Policy Parser & Plan Accounting (`parameters.h` + `cp_verify.cpp -plan`)
// ============================================================================

pub const MOST_GROUP_LOG_N: u64 = 32;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct StageChoice {
    pub k: u32,
    pub h: u32,
    pub log_n: u32,
    pub mask_log_n: u32,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct GroupLine {
    pub log_n: u32,
    pub log_ell: u32,
    pub mask_log_n: u32,
    pub mask_log_ell: u32,
    pub stages: Vec<StageChoice>,
}

/// Frame parameters parsed from the top of `policy.txt` (`blocks/frame/parameters.h::Parameters`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FrameParameters {
    pub version: u32,
    pub sec: u32,
    pub slots: u64,
    pub answers: u32,
    pub work: [[u32; 3]; 5],
    pub salt: u32,
    pub link: GroupLine,
    pub folded: GroupLine,
    pub omega: GroupLine,
    pub own: GroupLine,
    pub once_folded: GroupLine,
    pub once_omega: GroupLine,
    pub once_own: GroupLine,
    pub once_ranges: GroupLine,
    pub ranges_part: u32,
    pub table_rows_log: u32,
    pub table_log_n: u32,
    pub table_data: u64,
    pub table_random: u64,
    pub block_log: u32,
    pub rest: String,
}

impl FrameParameters {
    pub fn table_shape(&self) -> IndexShape {
        IndexShape {
            log_n: self.table_log_n,
            ell: self.table_data,
            r: self.table_random,
            v: self.table_rows_log,
            answers: self.answers,
            salt_bytes: self.salt as u64,
        }
    }
}

fn parse_strict_u64(w: &str) -> Result<u64, &'static str> {
    if w.is_empty() || w.len() > 15 || (w.len() > 1 && w.starts_with('0')) {
        return Err("parameter-number-spelling");
    }
    let mut x = 0u64;
    for b in w.bytes() {
        if !b.is_ascii_digit() {
            return Err("parameter-number-spelling");
        }
        x = x * 10 + (b - b'0') as u64;
    }
    Ok(x)
}

struct StrictLines<'a> {
    text: &'a str,
    at: usize,
}

impl<'a> StrictLines<'a> {
    fn new(text: &'a str) -> Self {
        Self { text, at: 0 }
    }

    fn words(&mut self, head: &str, count: Option<usize>) -> Result<Vec<&'a str>, &'static str> {
        let rest = &self.text[self.at..];
        let nl = rest.find('\n').ok_or("parameter-line-missing")?;
        let line = &rest[..nl];
        self.at += nl + 1;
        if !line.starts_with(head) || line.as_bytes().get(head.len()) != Some(&b' ') {
            return Err("parameter-line-order");
        }
        let body = &line[head.len() + 1..];
        let mut vals = Vec::new();
        for tok in body.split(' ') {
            if tok.is_empty() {
                return Err("parameter-line-blanks");
            }
            vals.push(tok);
        }
        if let Some(c) = count {
            if vals.len() != c {
                return Err("parameter-line-values");
            }
        }
        Ok(vals)
    }

    fn numbers(&mut self, head: &str, count: Option<usize>) -> Result<Vec<u64>, &'static str> {
        let ws = self.words(head, count)?;
        let mut out = Vec::with_capacity(ws.len());
        for w in ws {
            out.push(parse_strict_u64(w)?);
        }
        Ok(out)
    }

    fn one(&mut self, head: &str, lo: u64, hi: u64) -> Result<u64, &'static str> {
        let x = self.numbers(head, Some(1))?[0];
        if x < lo || x > hi {
            return Err("parameter-range");
        }
        Ok(x)
    }

    fn read_group(&mut self, name: &str) -> Result<GroupLine, &'static str> {
        let g_head = alloc::format!("group {name}");
        let a = self.numbers(&g_head, Some(5))?;
        if a[0] != 1
            || a[1] > MOST_GROUP_LOG_N
            || a[2] >= a[1]
            || a[3] > a[1]
            || a[4] >= a[3]
        {
            return Err("parameter-group-shape");
        }
        let s_head = alloc::format!("stages {name}");
        let s = self.numbers(&s_head, None)?;
        if s.len() % 4 != 0 || s.len() > 32 {
            return Err("parameter-stages-count");
        }
        let mut stages = Vec::with_capacity(s.len() / 4);
        for i in (0..s.len()).step_by(4) {
            let last = i + 4 == s.len();
            if s[i] > 8
                || s[i + 1] > s[i]
                || s[i + 2] > MOST_GROUP_LOG_N
                || s[i + 3] > s[i + 2]
                || (if last { s[i] != 0 } else { s[i] == 0 })
            {
                return Err("parameter-stages-shape");
            }
            stages.push(StageChoice {
                k: s[i] as u32,
                h: s[i + 1] as u32,
                log_n: s[i + 2] as u32,
                mask_log_n: s[i + 3] as u32,
            });
        }
        Ok(GroupLine {
            log_n: a[1] as u32,
            log_ell: a[2] as u32,
            mask_log_n: a[3] as u32,
            mask_log_ell: a[4] as u32,
            stages,
        })
    }

    fn rest(&self) -> &'a str {
        &self.text[self.at..]
    }
}

/// Strictly parse the frame prefix of `policy.txt` (`blocks/frame/parameters.h::read_parameters`).
pub fn read_frame_parameters(text: &str) -> Result<FrameParameters, &'static str> {
    let mut input = StrictLines::new(text);
    let ver_w = input.words("version", Some(1))?[0];
    let vb = ver_w.as_bytes();
    if vb.len() != 4 {
        return Err("version-unknown");
    }
    let version = u32::from_le_bytes([vb[0], vb[1], vb[2], vb[3]]);
    if version != SERVED_VERSION {
        return Err("version-unknown");
    }
    let sec = input.one("sec", 1, 256)? as u32;
    input.one("reading", 1, 1)?;
    input.one("rowcost", 1, 1)?;
    let slots = input.one("slots", 1, 1u64 << 20)?;
    if slots & (slots - 1) != 0 {
        return Err("parameter-range");
    }
    let answers = input.one("answers", 1, 1)? as u32;
    input.one("record", 1, 1)?;
    let work_names = [
        "work field",
        "work sample",
        "work closeness",
        "work positions",
        "work smallness",
    ];
    let mut work = [[0u32; 3]; 5];
    for (k, &name) in work_names.iter().enumerate() {
        let w = input.numbers(name, Some(3))?;
        for s in 0..3 {
            if w[s] > 58 || w[s] >= sec as u64 {
                return Err("parameter-range");
            }
            work[k][s] = w[s] as u32;
        }
    }
    let salt = input.one("salt", 40, 64)? as u32;
    if salt % 8 != 0 {
        return Err("parameter-range");
    }
    input.one("listed", 0, 0)?;
    let link = input.read_group("link")?;
    let folded = input.read_group("folded")?;
    let omega = input.read_group("omega")?;
    let own = input.read_group("own")?;
    let once_folded = input.read_group("once-folded")?;
    let once_omega = input.read_group("once-omega")?;
    let once_own = input.read_group("once-own")?;
    let once_ranges = input.read_group("once-ranges")?;
    let ranges_part = input.one("ranges-part", 1, 40)? as u32;
    if own.log_n != omega.log_n
        || own.log_ell != omega.log_ell
        || once_own.log_n != once_omega.log_n
        || once_own.log_ell != once_omega.log_ell
    {
        return Err("parameter-own-code");
    }
    if folded.mask_log_n != omega.mask_log_n
        || folded.mask_log_ell != omega.mask_log_ell
        || once_folded.mask_log_n != once_omega.mask_log_n
        || once_folded.mask_log_ell != once_omega.mask_log_ell
    {
        return Err("parameter-one-mask-code");
    }
    let t = input.numbers("table", Some(6))?;
    if t[0] > 20
        || t[1] > 32
        || t[2] == 0
        || t[2] + t[3] >= (1u64 << t[1])
        || t[4] != 0
        || t[5] > 40
        || t[5] < t[0]
    {
        return Err("parameter-table-shape");
    }
    Ok(FrameParameters {
        version,
        sec,
        slots,
        answers,
        work,
        salt,
        link,
        folded,
        omega,
        own,
        once_folded,
        once_omega,
        once_own,
        once_ranges,
        ranges_part,
        table_rows_log: t[0] as u32,
        table_log_n: t[1] as u32,
        table_data: t[2],
        table_random: t[3],
        block_log: t[5] as u32,
        rest: input.rest().to_string(),
    })
}

/// Parsed model, attention, and head parameters from `policy.txt`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ModelPolicy {
    pub frame: FrameParameters,
    pub prof: u32,
    pub lt: u32,
    pub l: u32,
    pub ll: u32,
    pub d: u64,
    pub h: u64,
    pub g: u64,
    pub dh: u64,
    pub f: u64,
    pub fe: u64,
    pub ne: u64,
    pub v: u64,
    pub la: u32,
    pub nmin: u32,
    pub l_b: u32,
    pub s: u32,
    pub rx: u32,
    pub k_fd: u32,
    pub lm_s: u32,
    pub n_as: u64,
    pub lmh: u32,
    pub lmo: u32,
    pub lmq: u32,
    pub lmb_a: u32,
    pub iota_a0: u32,
    pub call_lines: usize,
    pub call_a_lines: Vec<ACallLine>,
    pub call_h_lines: usize,
}

/// Parse an entire FlashProve `policy.txt` file (frame + model + attention + head sections).
pub fn parse_policy_txt(text: &str) -> Result<ModelPolicy, &'static str> {
    let frame = read_frame_parameters(text)?;
    let mut mp = ModelPolicy {
        frame: frame.clone(),
        ..ModelPolicy::default()
    };
    for raw in frame.rest.split('\n') {
        let line = raw.trim();
        if line.is_empty() {
            continue;
        }
        let mut parts = line.split_ascii_whitespace();
        let key = match parts.next() {
            Some(k) => k,
            None => continue,
        };
        let rest_tokens: Vec<&str> = parts.collect();
        match key {
            "call" => mp.call_lines += 1,
            "callH" => mp.call_h_lines += 1,
            "callA" => {
                if rest_tokens.len() < 3 {
                    return Err("af-policy-call-list");
                }
                let mut segs = Vec::with_capacity(rest_tokens.len() - 2);
                for &sn in &rest_tokens[2..] {
                    segs.push(AttSeg::from_name(sn).ok_or("af-policy-call-list")?);
                }
                mp.call_a_lines.push(ACallLine {
                    name: rest_tokens[0].to_string(),
                    kind: rest_tokens[1].to_string(),
                    segs,
                });
            }
            _ => {
                if rest_tokens.len() == 1 {
                    if let Ok(val) = rest_tokens[0].parse::<u64>() {
                        match key {
                            "prof" => mp.prof = val as u32,
                            "lt" => mp.lt = val as u32,
                            "L" => mp.l = val as u32,
                            "ll" => mp.ll = val as u32,
                            "d" => mp.d = val,
                            "H" => mp.h = val,
                            "G" => mp.g = val,
                            "dh" => mp.dh = val,
                            "f" => mp.f = val,
                            "fe" => mp.fe = val,
                            "NE" => mp.ne = val,
                            "V" => mp.v = val,
                            "la" => mp.la = val as u32,
                            "nmin" => mp.nmin = val as u32,
                            "lB" => mp.l_b = val as u32,
                            "S" => mp.s = val as u32,
                            "rx" => mp.rx = val as u32,
                            "kFD" => mp.k_fd = val as u32,
                            "lmS" => mp.lm_s = val as u32,
                            "NAs" => mp.n_as = val,
                            "lmh" => mp.lmh = val as u32,
                            "lmo" => mp.lmo = val as u32,
                            "lmq" => mp.lmq = val as u32,
                            "lmbA" => mp.lmb_a = val as u32,
                            "iotaA_0" => mp.iota_a0 = val as u32,
                            _ => {}
                        }
                    }
                }
            }
        }
    }
    Ok(mp)
}

/// Complete `-plan accounting` summary for a FlashProve configuration (`policy.txt` + `layout.txt`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PlanAccounting {
    pub sec: u32,
    pub slots: u64,
    pub table_shape: IndexShape,
    pub num_layers: u32,
    pub group_layers: u64,
    pub num_groups: u64,
    pub num_links: u32,
    pub layout_links: u32,
    pub layout_groups: usize,
    pub layout_blocks: usize,
    pub total_oracle_rows: u64,
    pub attention_forks: Vec<AFork>,
    pub has_pow_work: bool,
}

/// Derive and verify the FlashProve `-plan` accounting from `(policy.txt, layout.txt)` and
/// optional KV prefix length `prefix_p` (0 for standard single-turn, `> 0` for incremental KV).
pub fn verify_plan_accounting(
    policy: &ModelPolicy,
    layout: &LayoutLines,
    prefix_p: u64,
    default_sh: u32,
) -> Result<PlanAccounting, &'static str> {
    if policy.prof >> 4 != 1 || (policy.prof & 15) != 4 {
        return Err("policy-profile");
    }
    if policy.lt < 4 || policy.lt > 16 || policy.ll < 1 || policy.ll > 6 {
        return Err("shape-words");
    }
    let lam = 1u64 << policy.ll;
    if policy.l == 0 || (policy.l as u64) % lam != 0 {
        return Err("shape-L");
    }
    let n_gr = (policy.l as u64) / lam;
    if 2 + 2 * n_gr > 59 {
        return Err("plan-groups-base");
    }
    if policy.g == 0 || (policy.g & (policy.g - 1)) != 0 || policy.dh == 0 || (policy.dh & (policy.dh - 1)) != 0 {
        return Err("af-shape-heads");
    }
    let num_links = (1 + 2 * n_gr) as u32;

    // Cross-check layout.txt links against 1 + 2*NGr
    let mut max_link = 0u32;
    let mut total_oracle_rows = 0u64;
    for g in &layout.groups {
        if g.link + 1 > max_link {
            max_link = g.link + 1;
        }
        total_oracle_rows += g.rows;
    }
    if max_link != num_links {
        return Err("plan-layout-link-count");
    }

    // Build and verify AFork::shape() for each layer group
    let t = 1u64 << policy.lt;
    let wc_h = (1u64 << policy.lmh) / t;
    let wc_o = (1u64 << policy.lmo) / t;
    let wc_q = (1u64 << policy.lmq) / t;
    let ty_bound: u128 = 1u128 << 18; // conservative bound satisfying N1..N6 (Ty <= 2^18)

    let mut attention_forks = Vec::with_capacity(n_gr as usize);
    for _ in 0..n_gr {
        let mut af = AFork {
            cf: ACfg {
                lt: policy.lt,
                l_b: policy.l_b,
                lgk: policy.g.trailing_zeros(),
                ldh: policy.dh.trailing_zeros(),
                ll: policy.ll,
                s: policy.s,
                rx: policy.rx,
                k_fd: policy.k_fd,
                lm_s: policy.lm_s,
                la: policy.la,
                lmb: policy.lmb_a,
                nmin: policy.nmin,
                iota: policy.iota_a0,
                p: prefix_p,
                h: policy.h,
                sh: vec![default_sh; lam as usize],
                wc_h,
                wc_o,
                wc_q,
                n_as: policy.n_as,
                ty: ty_bound,
                o_in_qa: true,
                lines: policy.call_a_lines.clone(),
            },
            ..AFork::default()
        };
        af.shape()?;
        attention_forks.push(af);
    }

    let has_pow_work = policy
        .frame
        .work
        .iter()
        .any(|row| row.iter().any(|&w| w > 0));

    Ok(PlanAccounting {
        sec: policy.frame.sec,
        slots: policy.frame.slots,
        table_shape: policy.frame.table_shape(),
        num_layers: policy.l,
        group_layers: lam,
        num_groups: n_gr,
        num_links,
        layout_links: max_link,
        layout_groups: layout.groups.len(),
        layout_blocks: layout.blocks.len(),
        total_oracle_rows,
        attention_forks,
        has_pow_work,
    })
}

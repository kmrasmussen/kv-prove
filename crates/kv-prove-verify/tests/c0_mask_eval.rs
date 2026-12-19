//! C0: forgery and leak tests for the cleartext mask evaluations in the Rust `KVPRV002` verifier.
//!
//! These mirror `blocks/frame/tests/kv_blinded_test.cpp` (`c0_tests`). Every blinded opening sends a
//! mask evaluation `mu` in the clear next to the masked evaluation `p_hat = p + mu`. No verifier ties
//! `mu` to the block's `mask_row_commit`:
//!
//! * soundness: `mu` is free. It is absorbed only after the evaluation challenges are squeezed, and
//!   it only feeds the column-query challenges, which an honest commitment answers for any query set;
//! * zero knowledge: `p = p_hat - mu` is in the proof, and all folds of a block share one message-row
//!   mask, so decoded masked codewords differ by unmasked combinations of real rows.
//!
//! Each test asserts the property the protocol needs. Today the property is false, so the test is
//! named `expected_fail_until_c1_*`, prints the demonstration and passes. The marker is strict: if the
//! property starts to hold, the test panics with XPASS, so node C1 must turn it into a plain check.

use kv_prove_verify::field::{Ext3, Fp, GOLDILOCKS_P};
use kv_prove_verify::iop::RsEncoder;
use kv_prove_verify::kv_blinded::*;

const L: u32 = 2;
const DKV: u32 = 16;
const NT: u32 = 2;
const Q: u32 = 4;

fn expect_fail_until_c1(name: &str, property_holds: bool, property: &str) {
    if property_holds {
        panic!(
            "XPASS {name}: property now holds (\"{property}\"). The bug is fixed: remove the \
             expected_fail_until_c1 marker and make this a plain assertion."
        );
    }
    println!("EXPECTED_FAIL_UNTIL_C1 {name}: property violated: \"{property}\"");
}

fn signed(x: Fp) -> i64 {
    let v = x.value();
    if v > GOLDILOCKS_P / 2 {
        v as i64 - GOLDILOCKS_P as i64
    } else {
        v as i64
    }
}

fn slab(turn: u32) -> (Vec<i16>, Vec<i16>) {
    let n = (L * NT * DKV) as usize;
    let (mut k, mut v) = (vec![0i16; n], vec![0i16; n]);
    for l in 0..L {
        for t in 0..NT {
            for c in 0..DKV {
                let i = ((l * NT + t) * DKV + c) as usize;
                k[i] = (((turn + 1) * 137 + l * 311 + t * 53 + c * 19) % 4000) as i16 - 2000;
                v[i] = (((turn + 1) * 173 + l * 227 + t * 71 + c * 29) % 4000) as i16 - 2000;
            }
        }
    }
    (k, v)
}

fn seed(tag: u8) -> [u8; 32] {
    core::array::from_fn(|i| {
        tag.wrapping_mul(31)
            .wrapping_add((i as u8).wrapping_mul(7))
            .wrapping_add(1)
    })
}

struct Fixture {
    k0: Vec<i16>,
    v0: Vec<i16>,
    a: KvBlindedProverBlock,
    b: KvBlindedProverBlock,
}

fn fixture() -> Fixture {
    let (k0, v0) = slab(0);
    let (k1, v1) = slab(1);
    let a = kv_blinded_commit_turn_slab(L, DKV, NT, &k0, &v0, 0, 0, Q, seed(1));
    let b = kv_blinded_commit_turn_slab(L, DKV, NT, &k1, &v1, 1, NT, Q, seed(2));
    Fixture { k0, v0, a, b }
}

fn query_weights(domain: &str, n_tok: usize) -> (Vec<Ext3>, Vec<Ext3>) {
    let mut tr = KvTranscript::new(domain);
    let tok_w = (0..n_tok).map(|_| tr.challenge_ext3("tokW")).collect();
    let gc_w = (0..DKV).map(|_| tr.challenge_ext3("gcW")).collect();
    (tok_w, gc_w)
}

/// Adversarial merge prover: mirrors `kv_lsm_prove_reblind_merge`, but the merged block is supplied
/// (honestly committed, any rows) and, if `solve_mu`, sends
/// `mu_M' = p_hat_M - (p_hat_L - mu_L) - alpha (p_hat_R - mu_R)`, computed after alpha is squeezed
/// and absorbed where the honest prover absorbs `mu_M`.
fn adversarial_merge(
    tr: &mut KvTranscript,
    lb: &KvBlindedProverBlock,
    rb: &KvBlindedProverBlock,
    mb: &KvBlindedProverBlock,
    solve_mu: bool,
) -> KvLsmMergeProof {
    let (lvl, q, dkv) = (
        lb.desc.level,
        lb.desc.queries_per_turn,
        lb.desc.message_width as usize,
    );
    tr.absorb_u64("lsm.rb.lvl", lvl as u64);
    tr.absorb_digest("lsm.rb.left", &lb.desc.merkle_root);
    tr.absorb_digest("lsm.rb.right", &rb.desc.merkle_root);
    tr.absorb_digest("lsm.rb.merged", &mb.desc.merkle_root);
    tr.absorb_digest("lsm.rb.mL", &lb.desc.mask_row_commit);
    tr.absorb_digest("lsm.rb.mR", &rb.desc.mask_row_commit);
    tr.absorb_digest("lsm.rb.mM", &mb.desc.mask_row_commit);
    let gamma = tr.challenge_ext3("lsm.rb.gamma");
    let delta = tr.challenge_ext3("lsm.rb.delta");
    let alpha = tr.challenge_ext3("lsm.rb.alpha");

    let (lr, rr) = (
        lb.desc.num_real_rows as usize,
        rb.desc.num_real_rows as usize,
    );
    let mu_l = kv_lsm_row_eval_fp(delta, &lb.mask_row_msg, dkv);
    let mu_r = kv_lsm_row_eval_fp(delta, &rb.mask_row_msg, dkv);
    let mu_m = kv_lsm_row_eval_fp(delta, &mb.mask_row_msg, dkv);
    let p_l = kv_lsm_rows_slice_eval(gamma, delta, &lb.real_rows, dkv, 0, lr);
    let p_r = kv_lsm_rows_slice_eval(gamma, delta, &rb.real_rows, dkv, 0, rr);
    let p_m = kv_lsm_rows_slice_eval(gamma, delta, &mb.real_rows, dkv, 0, lr)
        + kv_lsm_rows_slice_eval(gamma, delta, &mb.real_rows, dkv, lr, rr) * alpha;
    let (hat_l, hat_r, hat_m) = (p_l + mu_l, p_r + mu_r, p_m + mu_m);
    let mu_m_sent = if solve_mu {
        hat_m - (hat_l - mu_l) - alpha * (hat_r - mu_r)
    } else {
        mu_m
    };

    let cw = |blk: &KvBlindedProverBlock, f: &dyn Fn(&Vec<Fp>) -> Ext3| -> Vec<Ext3> {
        (0..blk.desc.codeword_width() as usize)
            .map(|x| Ext3::from_fp(blk.cols[x][0]) + f(&blk.cols[x]))
            .collect()
    };
    let cw_l = cw(lb, &|c| kv_lsm_col_slice_fold(gamma, c, 0, lr));
    let cw_r = cw(rb, &|c| kv_lsm_col_slice_fold(gamma, c, 0, rr));
    let cw_m = cw(mb, &|c| {
        kv_lsm_col_slice_fold(gamma, c, 0, lr) + kv_lsm_col_slice_fold(gamma, c, lr, rr) * alpha
    });

    tr.absorb_ext3("lsm.rb.eL", hat_l);
    tr.absorb_ext3("lsm.rb.eR", hat_r);
    tr.absorb_ext3("lsm.rb.eM", hat_m);
    tr.absorb_ext3("lsm.rb.meL", mu_l);
    tr.absorb_ext3("lsm.rb.meR", mu_r);
    tr.absorb_ext3("lsm.rb.meM", mu_m_sent);
    tr.absorb_ext3_vec("lsm.rb.cwL", &cw_l);
    tr.absorb_ext3_vec("lsm.rb.cwR", &cw_r);
    tr.absorb_ext3_vec("lsm.rb.cwM", &cw_m);
    let q_l = tr.challenge_cols("lsm.rb.qL", cw_l.len() as u64, q);
    let q_r = tr.challenge_cols("lsm.rb.qR", cw_r.len() as u64, q);
    let q_m = tr.challenge_cols("lsm.rb.qM", cw_m.len() as u64, q);

    KvLsmMergeProof {
        level: lvl,
        left_block: lb.desc,
        right_block: rb.desc,
        merged_block: mb.desc,
        left_mask_row_commit: lb.desc.mask_row_commit,
        right_mask_row_commit: rb.desc.mask_row_commit,
        merged_mask_row_commit: mb.desc.mask_row_commit,
        left_mask_eval: mu_l,
        right_mask_eval: mu_r,
        merged_mask_eval: mu_m_sent,
        masked_eval_left: hat_l,
        masked_eval_right: hat_r,
        masked_eval_merged: hat_m,
        masked_codeword_left: cw_l,
        masked_codeword_right: cw_r,
        masked_codeword_merged: cw_m,
        left_opening: lb.open_cols(&q_l),
        right_opening: rb.open_cols(&q_r),
        merged_opening: mb.open_cols(&q_m),
    }
}

/// Adversarial prefEval prover: mirrors `kv_blinded_prove_pref_eval`, sending block 0's mask
/// evaluation as `mu - shift` and claiming `truth + shift`. `shift = 0` is the honest prover.
fn adversarial_pref_eval(
    blocks: &mut [KvBlindedProverBlock],
    layer: u32,
    is_v: bool,
    tok_w: &[Ext3],
    gc_w: &[Ext3],
    shift: Ext3,
) -> KvBlindedPrefEvalProof {
    let mut tr = KvTranscript::new("kv-prove-pref-eval-v2");
    tr.absorb_u64("layer", layer as u64);
    tr.absorb_u64("is_v", is_v as u64);
    tr.absorb_ext3_vec("tokW", tok_w);
    tr.absorb_ext3_vec("gcW", gc_w);
    let mut claimed = Ext3::ZERO;
    let mut block_proofs = Vec::new();
    for (bi, pb) in blocks.iter_mut().enumerate() {
        let (q, dkv, nt, sp) = (
            pb.desc.queries_per_turn,
            pb.desc.message_width as usize,
            pb.desc.num_tokens,
            pb.desc.start_pos as usize,
        );
        let nl = pb.desc.num_real_rows / (2 * nt);
        let n = pb.desc.codeword_width() as usize;
        let mut mu = Ext3::ZERO;
        for c in 0..dkv {
            mu += gc_w[c].mul_fp(pb.mask_row_msg[c]);
        }
        let mut payload = Ext3::ZERO;
        for t in 0..nt {
            let r = kv_block_row_index(layer, t, nl, is_v);
            let mut dot = Ext3::ZERO;
            for c in 0..dkv {
                dot += gc_w[c].mul_fp(pb.real_rows[r][c]);
            }
            payload += tok_w[sp + t as usize] * dot;
        }
        let s = if bi == 0 { shift } else { Ext3::ZERO };
        let masked_codeword: Vec<Ext3> = (0..n)
            .map(|x| {
                let mut v = Ext3::from_fp(pb.cols[x][0]);
                for t in 0..nt {
                    v += tok_w[sp + t as usize]
                        .mul_fp(pb.cols[x][1 + kv_block_row_index(layer, t, nl, is_v)]);
                }
                v
            })
            .collect();
        let (mask_eval, masked_eval) = (mu - s, payload + mu);
        tr.absorb_digest("blk.root", &pb.desc.merkle_root);
        tr.absorb_digest("blk.mask_c", &pb.desc.mask_row_commit);
        tr.absorb_ext3("blk.me", mask_eval);
        tr.absorb_ext3("blk.mxe", masked_eval);
        tr.absorb_ext3_vec("blk.cw", &masked_codeword);
        let opening = pb.open_cols(&tr.challenge_cols("blk.q", n as u64, q));
        pb.desc.used_queries += q as u64;
        claimed += payload + s;
        block_proofs.push(KvBlindedBlockEvalProof {
            merkle_root: pb.desc.merkle_root,
            mask_eval,
            masked_eval,
            masked_codeword,
            opening,
        });
    }
    KvBlindedPrefEvalProof {
        layer,
        is_v,
        claimed_eval: claimed,
        block_proofs,
    }
}

#[test]
fn expected_fail_until_c1_merge_forgery() {
    let f = fixture();
    // Sanity: honest merge verifies.
    let (honest_m, honest) = {
        let (mut l, mut r) = (f.a.clone(), f.b.clone());
        kv_lsm_prove_reblind_merge(&mut KvTranscript::new("c0-merge"), &mut l, &mut r, seed(3))
            .unwrap()
    };
    kv_lsm_verify_reblind_merge(
        &mut KvTranscript::new("c0-merge"),
        &f.a.desc,
        &f.b.desc,
        0,
        &honest,
    )
    .unwrap();

    // Forged merged block: left || right with layer-0 token-0 K replaced, committed honestly.
    let mut rows: Vec<Vec<Fp>> =
        f.a.real_rows
            .iter()
            .chain(f.b.real_rows.iter())
            .cloned()
            .collect();
    let victim = kv_block_row_index(0, 0, L, false);
    for c in 0..DKV as usize {
        rows[victim][c] = Fp::from_i64(1000 + c as i64);
    }
    let forged = kv_blinded_commit_rows(
        rows,
        1,
        f.a.desc.start_turn,
        f.a.desc.start_pos,
        2 * NT,
        DKV,
        Q,
        seed(4),
    );
    assert_ne!(forged.desc.merkle_root, honest_m.desc.merkle_root);
    assert_ne!(forged.real_rows[victim], f.a.real_rows[victim]);

    let control = adversarial_merge(
        &mut KvTranscript::new("c0-merge"),
        &f.a,
        &f.b,
        &forged,
        false,
    );
    let e = kv_lsm_verify_reblind_merge(
        &mut KvTranscript::new("c0-merge"),
        &f.a.desc,
        &f.b.desc,
        0,
        &control,
    );
    assert_eq!(
        e,
        Err("kv-lsm-merge-payload-identity-failed"),
        "control: true mu_M must be caught"
    );
    println!("    control (true mu_M):  verifier rejects: {:?}", e);

    let attack = adversarial_merge(
        &mut KvTranscript::new("c0-merge"),
        &f.a,
        &f.b,
        &forged,
        true,
    );
    let res = kv_lsm_verify_reblind_merge(
        &mut KvTranscript::new("c0-merge"),
        &f.a.desc,
        &f.b.desc,
        0,
        &attack,
    );
    println!(
        "    attack (solved mu_M): verifier result {:?} (Ok = forged merge ACCEPTED)",
        res
    );
    expect_fail_until_c1(
        "C0.1 merge-forgery (Rust)",
        res.is_err(),
        "verifier rejects a merge whose merged rows != left || right",
    );
}

#[test]
fn expected_fail_until_c1_merge_leak() {
    let f = fixture();
    let (mut l, mut r) = (f.a.clone(), f.b.clone());
    let (hm, pf) =
        kv_lsm_prove_reblind_merge(&mut KvTranscript::new("c0-merge"), &mut l, &mut r, seed(3))
            .unwrap();
    let mut v = KvTranscript::new("c0-merge");
    v.absorb_u64("lsm.rb.lvl", 0);
    v.absorb_digest("lsm.rb.left", &f.a.desc.merkle_root);
    v.absorb_digest("lsm.rb.right", &f.b.desc.merkle_root);
    v.absorb_digest("lsm.rb.merged", &pf.merged_block.merkle_root);
    v.absorb_digest("lsm.rb.mL", &pf.left_mask_row_commit);
    v.absorb_digest("lsm.rb.mR", &pf.right_mask_row_commit);
    v.absorb_digest("lsm.rb.mM", &pf.merged_mask_row_commit);
    let (gamma, delta, alpha) = (
        v.challenge_ext3("lsm.rb.gamma"),
        v.challenge_ext3("lsm.rb.delta"),
        v.challenge_ext3("lsm.rb.alpha"),
    );
    let (lr, rr, d) = (
        f.a.desc.num_real_rows as usize,
        f.b.desc.num_real_rows as usize,
        DKV as usize,
    );
    let leak_l = pf.masked_eval_left - pf.left_mask_eval
        == kv_lsm_rows_slice_eval(gamma, delta, &f.a.real_rows, d, 0, lr);
    let leak_r = pf.masked_eval_right - pf.right_mask_eval
        == kv_lsm_rows_slice_eval(gamma, delta, &f.b.real_rows, d, 0, rr);
    let leak_m = pf.masked_eval_merged - pf.merged_mask_eval
        == kv_lsm_rows_slice_eval(gamma, delta, &hm.real_rows, d, 0, lr)
            + kv_lsm_rows_slice_eval(gamma, delta, &hm.real_rows, d, lr, rr) * alpha;
    println!("    p_L leaked: {leak_l}, p_R leaked: {leak_r}, p_M leaked: {leak_m}");
    expect_fail_until_c1(
        "C0.2 merge-leak (Rust)",
        !(leak_l || leak_r || leak_m),
        "proof reveals no de-masking pair",
    );
}

#[test]
fn expected_fail_until_c1_pref_eval_forgery() {
    let f = fixture();
    let (tok_w, gc_w) = query_weights("c0-query", (2 * NT) as usize);
    let mut hb = vec![f.a.clone(), f.b.clone()];
    let honest = kv_blinded_prove_pref_eval(&mut hb, 0, false, &tok_w, &gc_w).unwrap();
    let truth =
        kv_blinded_verify_pref_eval(&mut [f.a.desc, f.b.desc], 0, false, &tok_w, &gc_w, &honest)
            .unwrap();
    let zero = adversarial_pref_eval(
        &mut [f.a.clone(), f.b.clone()],
        0,
        false,
        &tok_w,
        &gc_w,
        Ext3::ZERO,
    );
    assert_eq!(
        zero, honest,
        "adversarial prover with shift 0 reproduces the honest proof"
    );

    let shift = Ext3::from_u64s(0xC0FFEE, 7, 0);
    let pf = adversarial_pref_eval(
        &mut [f.a.clone(), f.b.clone()],
        0,
        false,
        &tok_w,
        &gc_w,
        shift,
    );
    let res = kv_blinded_verify_pref_eval(&mut [f.a.desc, f.b.desc], 0, false, &tok_w, &gc_w, &pf);
    println!(
        "    verifier result: {:?}; output == truth + shift: {}",
        res.map(|_| "Ok"),
        res == Ok(truth + shift)
    );
    expect_fail_until_c1(
        "C0.3 prefEval-forgery (Rust)",
        !matches!(res, Ok(out) if out != truth),
        "verifier never outputs a prefix evaluation other than the committed one",
    );
}

#[test]
fn expected_fail_until_c1_pref_eval_leak() {
    let f = fixture();
    let (tok_w, gc_w) = query_weights("c0-query", (2 * NT) as usize);
    let pf = kv_blinded_prove_pref_eval(&mut [f.a.clone(), f.b.clone()], 0, false, &tok_w, &gc_w)
        .unwrap();
    let mut any = false;
    for (bi, b) in [&f.a, &f.b].into_iter().enumerate() {
        let mut truth = Ext3::ZERO;
        for t in 0..NT {
            let mut dot = Ext3::ZERO;
            for c in 0..DKV as usize {
                dot += gc_w[c].mul_fp(b.real_rows[kv_block_row_index(0, t, L, false)][c]);
            }
            truth += tok_w[(b.desc.start_pos + t) as usize] * dot;
        }
        let leak = pf.block_proofs[bi].masked_eval - pf.block_proofs[bi].mask_eval == truth;
        println!("    block {bi}: payload recovered == secret per-block evaluation: {leak}");
        any |= leak;
    }
    expect_fail_until_c1(
        "C0.4 prefEval-leak (Rust)",
        !any,
        "proof reveals no de-masking pair",
    );
}

#[test]
fn expected_fail_until_c1_shared_mask_row_leak() {
    let f = fixture();
    let mut pb = vec![f.a.clone()];
    let mut pubs = [f.a.desc];
    let enc = RsEncoder::new(f.a.desc.code()).unwrap();
    let mut msgs = Vec::new();
    let mut tws = Vec::new();
    for i in 0..3 {
        let (tw, gw) = query_weights(&format!("c0-query-shared-{i}"), NT as usize);
        let pf = kv_blinded_prove_pref_eval(&mut pb, 0, false, &tw, &gw).unwrap();
        kv_blinded_verify_pref_eval(&mut pubs, 0, false, &tw, &gw, &pf).unwrap();
        msgs.push(
            enc.decode_ext3(&pf.block_proofs[0].masked_codeword)
                .unwrap()
                .0,
        );
        tws.push(tw);
    }
    assert_eq!(
        pubs[0].used_queries, pubs[0].mask_budget,
        "three openings use exactly the level-0 budget"
    );
    let (a, b) = (tws[0][0] - tws[1][0], tws[0][1] - tws[1][1]);
    let (c, d) = (tws[0][0] - tws[2][0], tws[0][1] - tws[2][1]);
    let inv_det = (a * d - b * c).inv();
    let mut ok = true;
    let mut rec0 = Vec::new();
    for col in 0..DKV as usize {
        let (d1, d2) = (msgs[0][col] - msgs[1][col], msgs[0][col] - msgs[2][col]);
        let k0 = (d * d1 - b * d2) * inv_det;
        let k1 = (a * d2 - c * d1) * inv_det;
        ok &= k0 == Ext3::from_fp(Fp::from_i64(f.k0[col] as i64))
            && k1 == Ext3::from_fp(Fp::from_i64(f.k0[DKV as usize + col] as i64));
        rec0.push(signed(k0.c[0]));
    }
    println!("    recovered K[layer 0][token 0][0..7]: {:?}", &rec0[..8]);
    println!("    secret    K[layer 0][token 0][0..7]: {:?}", &f.k0[..8]);
    println!(
        "    all {} x 2 K values of layer 0 recovered exactly: {ok}",
        DKV
    );
    expect_fail_until_c1(
        "C0.5 shared-mask-row-leak (Rust)",
        !ok,
        "openings within a block's mask budget reveal no linear combination of real rows",
    );
}

#[test]
fn expected_fail_until_c1_kv_out_forgery() {
    let f = fixture();
    let h_in = seed(9);
    let honest =
        kv_prove_out_algebraic_binding(&h_in, &mut f.a.clone(), L, DKV, NT, &f.k0, &f.v0).unwrap();
    // Forge from the honest proof: shift trace_eval_K and mask_eval by opposite amounts, then redo the
    // transcript tail (mask_eval is absorbed before the column challenges) and open honestly.
    let shift = Ext3::from_u64s(424242, 0, 0);
    let mut pf = honest.clone();
    pf.trace_eval_k = honest.trace_eval_k + shift;
    pf.mask_eval = honest.mask_eval - shift;
    let mut tr = KvTranscript::new("kv-prove-out-bind-v2");
    tr.absorb_bytes("h_kv_in", &h_in);
    tr.absorb_digest("new.root", &f.a.desc.merkle_root);
    tr.absorb_digest("new.mask_c", &f.a.desc.mask_row_commit);
    tr.absorb_u64("L", L as u64);
    tr.absorb_u64("dkv", DKV as u64);
    tr.absorb_u64("nt", NT as u64);
    let _ = tr.challenge_ext3("gamma_L");
    let _ = tr.challenge_ext3("alpha_kv");
    for _ in 0..NT {
        let _ = tr.challenge_ext3("tokW");
    }
    for _ in 0..DKV {
        let _ = tr.challenge_ext3("gcW");
    }
    tr.absorb_ext3("eval_K", pf.trace_eval_k);
    tr.absorb_ext3("eval_V", pf.trace_eval_v);
    tr.absorb_ext3("mask_eval", pf.mask_eval);
    tr.absorb_ext3("masked_eval", pf.masked_eval);
    tr.absorb_ext3_vec("masked_cw", &pf.masked_codeword);
    pf.opening =
        f.a.open_cols(&tr.challenge_cols("q_out", pf.masked_codeword.len() as u64, Q));
    let mut d = f.a.desc;
    let res = kv_verify_out_algebraic_binding(
        &h_in,
        &mut d,
        &pf,
        Some(pf.trace_eval_k),
        Some(pf.trace_eval_v),
    );
    println!(
        "    verifier result for trace_eval_K shifted by a chosen amount: {:?} (Ok = ACCEPTED)",
        res
    );
    expect_fail_until_c1(
        "C0.6 kv_out-forgery (Rust)",
        res.is_err(),
        "verifier binds the new block only to the trace evaluation it commits",
    );
}

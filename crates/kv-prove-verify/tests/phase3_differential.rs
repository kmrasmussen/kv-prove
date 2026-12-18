// Copyright 2026 KV-Prove Contributors
// SPDX-License-Identifier: Apache-2.0

//! Phase 3 bit-for-bit differential tests:
//! - `KVPRV002` blinded ZK-RS KV commitments + algebraic `kv_out` binding + 8-turn binary LSM
//!   re-blinding (exact parity with C++ `blocks/frame/tests/kv_blinded_test.cpp`: 0 B clear KV,
//!   212 B public checkpoint, 7 merges L0->L3, and 5/5 adversarial tamper rejections).
//! - `verifier_segments`: `AFork::shape()` (standard + Bet-4 `NAs_eff` auto-partitioning +
//!   `wd=4` 4-byte softmax remainders up to `T_kv = 524,288`), `SegmentState`/`door_h` equation
//!   assembly, and `cp_verify` `-plan accounting` parity against `examples/accepted-proof/`.

use kv_prove_verify::field::{Ext3, Fp};
use kv_prove_verify::frame::{
    configuration_digest, index_name, layout_read, published_id, read_key_table_unproved,
    read_proof_header, Reader, KCAP,
};
use kv_prove_verify::hex_util::encode_hex;
use kv_prove_verify::iop::{RsCode, RsEncoder};
use kv_prove_verify::kv_blinded::{
    kv_blinded_commit_turn_slab, kv_blinded_prove_pref_eval, kv_blinded_state_hash,
    kv_blinded_verify_pref_eval, kv_checkpoint_is_blinded_bytes, kv_clamp_12bit,
    kv_lsm_append_and_reblind, kv_lsm_derive_merge_seed, kv_lsm_mask_budget,
    kv_lsm_verify_and_reblind, kv_lsm_verify_reblind_merge, kv_prove_out_algebraic_binding,
    kv_verify_out_algebraic_binding, parse_kv_blinded_checkpoint, parse_kv_blinded_turn_proof,
    serialize_kv_blinded_checkpoint, serialize_kv_blinded_turn_proof, KvBlindedCheckpoint,
    KvBlindedTurnProof, KvTranscript,
};
use kv_prove_verify::verifier_segments::{
    eq_at, le_of, parse_policy_txt, t2_same_shape, verify_plan_accounting, ACallLine, ACfg, AFork,
    Aff, AttSeg, EqRun, Run2, SegmentState,
};

fn ground_truth_pref_eval(
    dkv: u32,
    p: u32,
    x: &[i16],
    layer: u32,
    tok_w: &[Ext3],
    gc_w: &[Ext3],
) -> Ext3 {
    let mut sum = Ext3::ZERO;
    for t in 0..p {
        let off = ((layer as usize) * (p as usize) + (t as usize)) * (dkv as usize);
        let mut dot = Ext3::ZERO;
        for c in 0..(dkv as usize) {
            dot += gc_w[c].mul_fp(Fp::from_i64(kv_clamp_12bit(x[off + c]) as i64));
        }
        sum += tok_w[t as usize] * dot;
    }
    sum
}

#[test]
fn diff_rs_encoder_matches_symbol_at_and_rejects_tamper() {
    let code = RsCode {
        log_n: 8,
        ell: 16,
        r: 12,
    };
    let enc = RsEncoder::new(code).expect("valid code");
    let msg_fp: Vec<Fp> = (0..16).map(|i| Fp::new(100 + i * 37)).collect();
    let tail_fp: Vec<Fp> = (0..12).map(|i| Fp::new(500 + i * 73)).collect();
    let cw_fp = enc.encode_fp(&msg_fp, &tail_fp);
    for x in 0..code.n() {
        assert_eq!(cw_fp[x as usize], code.symbol_at_fp(x, &msg_fp, &tail_fp));
    }
    let (dec_m, dec_t) = enc.decode_fp(&cw_fp).expect("valid Fp codeword");
    assert_eq!(dec_m, msg_fp);
    assert_eq!(dec_t, tail_fp);

    let mut bad_fp = cw_fp.clone();
    bad_fp[7] += Fp::ONE;
    assert!(enc.decode_fp(&bad_fp).is_none());

    let msg_e: Vec<Ext3> = (0..16)
        .map(|i| Ext3::new(Fp::new(i + 1), Fp::new(i * 3 + 2), Fp::new(i * 7 + 3)))
        .collect();
    let tail_e: Vec<Ext3> = (0..12)
        .map(|i| Ext3::new(Fp::new(i + 9), Fp::new(i * 5 + 4), Fp::new(i * 11 + 5)))
        .collect();
    let cw_e = enc.encode_ext3(&msg_e, &tail_e);
    for x in 0..code.n() {
        assert_eq!(cw_e[x as usize], code.symbol_at_ext3(x, &msg_e, &tail_e));
    }
    let (dm_e, dt_e) = enc.decode_ext3(&cw_e).expect("valid Ext3 codeword");
    assert_eq!(dm_e, msg_e);
    assert_eq!(dt_e, tail_e);

    let mut bad_e = cw_e.clone();
    bad_e[13] += Ext3::ONE;
    assert!(enc.decode_ext3(&bad_e).is_none());
}

#[test]
fn diff_cpp_kv_blinded_8turn_lsm_zero_clear_kv_and_5_of_5_tampers() {
    let (l, dkv, tok_per_turn, q, num_turns) = (2u32, 16u32, 2u32, 4u32, 8u32);

    // Exact mask budget formula r_l = (2^l + 2) * q
    assert_eq!(kv_lsm_mask_budget(0, q), 3 * q as u64);
    assert_eq!(kv_lsm_mask_budget(1, q), 4 * q as u64);
    assert_eq!(kv_lsm_mask_budget(2, q), 6 * q as u64);
    assert_eq!(kv_lsm_mask_budget(3, q), 10 * q as u64);

    let mut warm_blocks = Vec::new();
    let mut prover_ckpt = KvBlindedCheckpoint {
        l,
        dkv,
        p: 0,
        total_turns: 0,
        queries_per_turn: q,
        h_kv: [0u8; 32],
        blocks: Vec::new(),
    };
    prover_ckpt.h_kv = kv_blinded_state_hash(&prover_ckpt);
    let mut verifier_ckpt = prover_ckpt.clone();
    let mut prover_lsm_tr = KvTranscript::new("kv-test-lsm-8turns");
    let mut verifier_lsm_tr = KvTranscript::new("kv-test-lsm-8turns");

    let mut full_k: Vec<i16> = Vec::new();
    let mut full_v: Vec<i16> = Vec::new();
    let base_seed: [u8; 32] = [
        0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99, 0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff,
        0x01, 0x10, 0x20, 0x30, 0x40, 0x50, 0x60, 0x70, 0x80, 0x90, 0xa0, 0xb0, 0xc0, 0xd0, 0xe0,
        0xf0, 0x02,
    ];

    let mut saved_pref_proof = None;
    let mut saved_pref_blocks = Vec::new();
    let mut saved_tok_w = Vec::new();
    let mut saved_gc_w = Vec::new();
    let mut saved_out_proof = None;
    let mut saved_new_blk_desc = None;
    let mut saved_h_kv_in = [0u8; 32];
    let mut saved_trace_k = Ext3::ZERO;
    let mut saved_trace_v = Ext3::ZERO;
    let mut saved_merge = None;

    let expected_block_counts = [1usize, 1, 2, 1, 2, 2, 3, 1];
    let expected_merge_counts = [0usize, 1, 0, 2, 0, 1, 0, 3];
    let mut total_merges_verified = 0usize;

    for turn in 0..num_turns {
        let p_in = turn * tok_per_turn;

        if p_in > 0 {
            let mut qtr = KvTranscript::new("kv-test-query");
            qtr.absorb_u64("turn", turn as u64);
            let tok_w: Vec<Ext3> = (0..p_in).map(|_| qtr.challenge_ext3("tokW")).collect();
            let gc_w: Vec<Ext3> = (0..dkv).map(|_| qtr.challenge_ext3("gcW")).collect();

            let mut warm_copy = warm_blocks.clone();
            let mut pub_copy = verifier_ckpt.blocks.clone();
            let pe_k = kv_blinded_prove_pref_eval(&mut warm_copy, 0, false, &tok_w, &gc_w)
                .expect("prove prefEval K");
            let verified_k =
                kv_blinded_verify_pref_eval(&mut pub_copy, 0, false, &tok_w, &gc_w, &pe_k)
                    .expect("verify prefEval K");
            let expected_k = ground_truth_pref_eval(dkv, p_in, &full_k, 0, &tok_w, &gc_w);
            assert_eq!(verified_k, expected_k, "blinded prefEval K == clear MLE");

            let mut warm_copy_v = warm_blocks.clone();
            let mut pub_copy_v = verifier_ckpt.blocks.clone();
            let pe_v = kv_blinded_prove_pref_eval(&mut warm_copy_v, 1, true, &tok_w, &gc_w)
                .expect("prove prefEval V");
            let verified_v =
                kv_blinded_verify_pref_eval(&mut pub_copy_v, 1, true, &tok_w, &gc_w, &pe_v)
                    .expect("verify prefEval V");
            let expected_v = ground_truth_pref_eval(dkv, p_in, &full_v, 1, &tok_w, &gc_w);
            assert_eq!(verified_v, expected_v, "blinded prefEval V == clear MLE");

            if turn == num_turns - 1 {
                saved_pref_proof = Some(pe_k);
                saved_pref_blocks = verifier_ckpt.blocks.clone();
                saved_tok_w = tok_w;
                saved_gc_w = gc_w;
            }
        }

        let n_elems = (l * tok_per_turn * dkv) as usize;
        let mut k_new = vec![0i16; n_elems];
        let mut v_new = vec![0i16; n_elems];
        for layer in 0..l {
            for t in 0..tok_per_turn {
                for c in 0..dkv {
                    let idx = ((layer * tok_per_turn + t) * dkv + c) as usize;
                    k_new[idx] = ((turn + 1) * 137 + layer * 311 + t * 53 + c * 19) as i16 - 1024;
                    v_new[idx] = ((turn + 1) * 173 + layer * 227 + t * 71 + c * 29) as i16 - 900;
                }
            }
        }
        let p_out = p_in + tok_per_turn;
        let mut next_k = vec![0i16; (l * p_out * dkv) as usize];
        let mut next_v = vec![0i16; (l * p_out * dkv) as usize];
        for layer in 0..l {
            let l_u = layer as usize;
            let p_in_u = p_in as usize;
            let p_out_u = p_out as usize;
            let dkv_u = dkv as usize;
            let nt_u = tok_per_turn as usize;
            if p_in > 0 {
                next_k[l_u * p_out_u * dkv_u..l_u * p_out_u * dkv_u + p_in_u * dkv_u]
                    .copy_from_slice(&full_k[l_u * p_in_u * dkv_u..(l_u + 1) * p_in_u * dkv_u]);
                next_v[l_u * p_out_u * dkv_u..l_u * p_out_u * dkv_u + p_in_u * dkv_u]
                    .copy_from_slice(&full_v[l_u * p_in_u * dkv_u..(l_u + 1) * p_in_u * dkv_u]);
            }
            next_k[(l_u * p_out_u + p_in_u) * dkv_u..(l_u * p_out_u + p_out_u) * dkv_u]
                .copy_from_slice(&k_new[l_u * nt_u * dkv_u..(l_u + 1) * nt_u * dkv_u]);
            next_v[(l_u * p_out_u + p_in_u) * dkv_u..(l_u * p_out_u + p_out_u) * dkv_u]
                .copy_from_slice(&v_new[l_u * nt_u * dkv_u..(l_u + 1) * nt_u * dkv_u]);
        }
        full_k = next_k;
        full_v = next_v;

        let turn_seed = kv_lsm_derive_merge_seed(&base_seed, turn, 99);
        let mut new_blk = kv_blinded_commit_turn_slab(
            l,
            dkv,
            tok_per_turn,
            &k_new,
            &v_new,
            turn,
            p_in,
            q,
            turn_seed,
        );
        assert_eq!(new_blk.desc.level, 0);
        assert_eq!(new_blk.desc.mask_budget, 3 * q as u64);
        assert_eq!(new_blk.desc.used_queries, 0);

        let new_blk_pub_before_out = new_blk.desc;
        let out_proof = kv_prove_out_algebraic_binding(
            &prover_ckpt.h_kv,
            &mut new_blk,
            l,
            dkv,
            tok_per_turn,
            &k_new,
            &v_new,
        )
        .expect("prove kv_out");
        assert_eq!(new_blk.desc.used_queries, q as u64);

        let mut verify_new_blk = new_blk_pub_before_out;
        kv_verify_out_algebraic_binding(
            &verifier_ckpt.h_kv,
            &mut verify_new_blk,
            &out_proof,
            Some(out_proof.trace_eval_k),
            Some(out_proof.trace_eval_v),
        )
        .expect("verify kv_out");
        assert_eq!(verify_new_blk.used_queries, q as u64);

        if turn == num_turns - 1 {
            saved_out_proof = Some(out_proof);
            saved_new_blk_desc = Some(new_blk_pub_before_out);
            saved_h_kv_in = verifier_ckpt.h_kv;
            saved_trace_k = saved_out_proof.as_ref().unwrap().trace_eval_k;
            saved_trace_v = saved_out_proof.as_ref().unwrap().trace_eval_v;
        }

        let tr_before_lsm = verifier_lsm_tr.clone();
        let ckpt_before_lsm = verifier_ckpt.clone();
        let merges = kv_lsm_append_and_reblind(
            &mut prover_lsm_tr,
            &mut warm_blocks,
            &mut prover_ckpt,
            new_blk,
            &base_seed,
            true,
        )
        .expect("prover lsm");
        assert_eq!(merges.len(), expected_merge_counts[turn as usize]);

        if turn == 1 && !merges.is_empty() {
            let mut left = *ckpt_before_lsm.blocks.last().unwrap();
            left.used_queries += q as u64;
            saved_merge = Some((merges[0].clone(), left, verify_new_blk, tr_before_lsm));
        }

        kv_lsm_verify_and_reblind(
            &mut verifier_lsm_tr,
            &mut verifier_ckpt,
            verify_new_blk,
            &merges,
            true,
        )
        .expect("verifier lsm");
        total_merges_verified += merges.len();

        assert_eq!(verifier_ckpt.blocks.len(), expected_block_counts[turn as usize]);
        assert_eq!(prover_ckpt.h_kv, verifier_ckpt.h_kv);
        for b in &verifier_ckpt.blocks {
            assert_eq!(b.mask_budget, kv_lsm_mask_budget(b.level, q));
            assert!(b.used_queries + q as u64 <= b.mask_budget);
        }
    }

    // After 8 turns: single L3 block, used_queries == 0, mask_budget == 10*q, 7 merges
    assert_eq!(verifier_ckpt.total_turns, 8);
    assert_eq!(verifier_ckpt.blocks.len(), 1);
    assert_eq!(verifier_ckpt.blocks[0].level, 3);
    assert_eq!(verifier_ckpt.blocks[0].used_queries, 0);
    assert_eq!(verifier_ckpt.blocks[0].mask_budget, 10 * q as u64);
    assert_eq!(total_merges_verified, 7);
    // Bit-for-bit golden H_kv emitted by C++ blocks/frame/tests/kv_blinded_test & cpp_compare!
    assert_eq!(
        encode_hex(&verifier_ckpt.h_kv),
        "8dc293b5be016e22ae0613e6d1fb5f96472b976e530af828b36fcc78d97c1250",
        "Rust 8-turn LSM H_kv MUST match C++ kv_blinded_test bit-for-bit"
    );

    // Serialize KVPRV002 public checkpoint: exact 212 B (0 B clear KV)
    let mut ckpt_to_write = verifier_ckpt.clone();
    let raw_ckpt_bytes = serialize_kv_blinded_checkpoint(&mut ckpt_to_write);
    assert!(kv_checkpoint_is_blinded_bytes(&raw_ckpt_bytes));
    assert_eq!(raw_ckpt_bytes.len(), 64 + 148);

    // Confirm raw K/V payload bytes do NOT appear in serialized KVPRV002 checkpoint
    let k_needle: Vec<u8> = full_k[..8]
        .iter()
        .flat_map(|v| v.to_le_bytes())
        .collect();
    assert!(
        !raw_ckpt_bytes.windows(16).any(|w| w == k_needle.as_slice()),
        "0 B clear KV in serialized KVPRV002 checkpoint"
    );

    let ckpt_back = parse_kv_blinded_checkpoint(&raw_ckpt_bytes).expect("round-trip ckpt");
    assert_eq!(ckpt_back.h_kv, ckpt_to_write.h_kv);

    // Round-trip KvBlindedTurnProof
    let saved_pe = saved_pref_proof.unwrap();
    let saved_ob = saved_out_proof.unwrap();
    let (saved_mp, saved_m_left, saved_m_right, saved_m_tr) = saved_merge.unwrap();
    let tp_out = KvBlindedTurnProof {
        pref_evals: vec![saved_pe.clone()],
        out_binding: Some(saved_ob.clone()),
        lsm_merges: vec![saved_mp.clone()],
        expected_h_kv_out: verifier_ckpt.h_kv,
    };
    let tp_bytes = serialize_kv_blinded_turn_proof(&tp_out);
    let tp_in = parse_kv_blinded_turn_proof(&tp_bytes).expect("round-trip KVPRF002");
    assert_eq!(tp_in, tp_out);

    // =========================================================================
    // 5/5 Adversarial Tamper Rejections (matching kv_blinded_test.cpp)
    // =========================================================================

    // Tamper 1: Forged prefEval
    let mut bad_pe = saved_pe.clone();
    bad_pe.claimed_eval += Ext3::ONE;
    bad_pe.block_proofs[0].masked_eval += Ext3::ONE;
    let mut pub_b = saved_pref_blocks.clone();
    assert!(
        kv_blinded_verify_pref_eval(&mut pub_b, 0, false, &saved_tok_w, &saved_gc_w, &bad_pe)
            .is_err()
    );

    // Tamper 2: Forged kv_out commitment / trace eval
    let mut d = saved_new_blk_desc.unwrap();
    assert!(kv_verify_out_algebraic_binding(
        &saved_h_kv_in,
        &mut d,
        &saved_ob,
        Some(saved_trace_k + Ext3::ONE),
        Some(saved_trace_v),
    )
    .is_err());
    let mut bad_out = saved_ob.clone();
    bad_out.masked_eval += Ext3::ONE;
    let mut d2 = saved_new_blk_desc.unwrap();
    assert!(
        kv_verify_out_algebraic_binding(&saved_h_kv_in, &mut d2, &bad_out, None, None).is_err()
    );

    // Tamper 3: 1-bit flip in LSM merge opening & merged codeword
    let mut bad_mp = saved_mp.clone();
    bad_mp.merged_opening.col_syms[0][0] += Fp::ONE;
    let mut tr_c = saved_m_tr.clone();
    assert!(kv_lsm_verify_reblind_merge(&mut tr_c, &saved_m_left, &saved_m_right, 0, &bad_mp).is_err());
    let mut bad_mp2 = saved_mp.clone();
    bad_mp2.masked_codeword_merged[0] += Ext3::ONE;
    let mut tr_c2 = saved_m_tr.clone();
    assert!(
        kv_lsm_verify_reblind_merge(&mut tr_c2, &saved_m_left, &saved_m_right, 0, &bad_mp2).is_err()
    );

    // Tamper 4: Exceeded (2^l + 2)*q mask budget
    let mut exhausted = saved_pref_blocks.clone();
    exhausted[0].used_queries = exhausted[0].mask_budget;
    assert!(
        kv_blinded_verify_pref_eval(&mut exhausted, 0, false, &saved_tok_w, &saved_gc_w, &saved_pe)
            .is_err()
    );
    let mut exhausted_left = saved_m_left;
    exhausted_left.used_queries = exhausted_left.mask_budget;
    let mut tr_c3 = saved_m_tr.clone();
    assert!(
        kv_lsm_verify_reblind_merge(&mut tr_c3, &exhausted_left, &saved_m_right, 0, &saved_mp)
            .is_err()
    );

    // Tamper 5: Forged Merkle root in-memory & on-disk KVPRV002 checkpoint
    let mut forged_root = saved_pref_blocks.clone();
    forged_root[0].merkle_root[0] ^= 1;
    assert!(kv_blinded_verify_pref_eval(
        &mut forged_root,
        0,
        false,
        &saved_tok_w,
        &saved_gc_w,
        &saved_pe
    )
    .is_err());
    let mut corrupt_ckpt = raw_ckpt_bytes.clone();
    let last = corrupt_ckpt.len() - 10;
    corrupt_ckpt[last] ^= 0x01;
    assert!(parse_kv_blinded_checkpoint(&corrupt_ckpt).is_err());
}

#[test]
fn verifier_segments_attention_shape_bet4_and_wd4_up_to_524288() {
    let base = concat!(env!("CARGO_MANIFEST_DIR"), "/../../examples/accepted-proof");
    let policy_str =
        std::fs::read_to_string(format!("{base}/config/policy.txt")).expect("policy.txt");
    let layout_str =
        std::fs::read_to_string(format!("{base}/config/layout.txt")).expect("layout.txt");

    let policy = parse_policy_txt(&policy_str).expect("parse policy.txt");
    let layout = layout_read(&layout_str).expect("parse layout.txt");

    // 1. Standard P = 0 plan accounting against examples/accepted-proof/
    let plan0 = verify_plan_accounting(&policy, &layout, 0, 8).expect("plan P=0");
    assert_eq!(plan0.sec, 128);
    assert_eq!(plan0.slots, 64);
    assert_eq!(plan0.num_layers, 8);
    assert_eq!(plan0.group_layers, 4);
    assert_eq!(plan0.num_groups, 2);
    assert_eq!(plan0.num_links, 5);
    assert_eq!(plan0.layout_links, 5);
    assert!(plan0.has_pow_work);
    assert_eq!(plan0.attention_forks[0].wd, 3);
    assert_eq!(plan0.attention_forks[0].t, 64);
    assert_eq!(plan0.attention_forks[0].t_kv, 64);
    assert_eq!(plan0.attention_forks[0].calls.len(), 4);

    // 2. Bet-4 long-context P > 0: auto-upgrade to wd = 4 (32-bit remainders) & NAs_eff auto-partitioning
    //    T = 64, P = 524,224 -> T_kv = 524,288 (lt_kv = 19, lt_kv + S + 1 = 32 == 8 * 4!)
    let mut af_long = AFork {
        cf: ACfg {
            lt: 6,
            l_b: 4,
            lgk: 1,
            ldh: 7,
            ll: 2,
            s: 12,
            rx: 8,
            k_fd: 16,
            lm_s: 11,
            la: 8,
            lmb: 13,
            nmin: 20,
            iota: 52,
            p: 524_288 - 64,
            h: 4,
            sh: vec![8, 8, 8, 8],
            wc_h: 64,
            wc_o: 128,
            wc_q: 128,
            n_as: 1,
            ty: 1u128 << 16,
            o_in_qa: true,
            lines: vec![
                ACallLine {
                    name: "KR".into(),
                    kind: "KR".into(),
                    segs: vec![AttSeg::Rm, AttSeg::Rd],
                },
                ACallLine {
                    name: "KFD".into(),
                    kind: "KFD".into(),
                    segs: vec![AttSeg::Fm, AttSeg::Fd],
                },
                ACallLine {
                    name: "R16".into(),
                    kind: "R16".into(),
                    segs: vec![AttSeg::Wl, AttSeg::Ix],
                },
                ACallLine {
                    name: "WH".into(),
                    kind: "WH".into(),
                    segs: vec![AttSeg::Wh],
                },
            ],
        },
        ..AFork::default()
    };
    af_long.shape().expect("Bet-4 T_kv=524,288 wd=4 shape");
    assert_eq!(af_long.t_kv, 524_288);
    assert_eq!(af_long.lt_kv, 19);
    assert_eq!(af_long.wd, 4, "must auto-upgrade to 4-byte softmax remainders");
    assert!(
        af_long.n_as_eff > 1,
        "Bet-4 NAs_eff must auto-partition large `as` matrix"
    );
    assert!(
        af_long.k_as / af_long.n_as_eff <= KCAP,
        "each `as` part must stay <= KCAP (8191) columns"
    );
    assert_eq!(af_long.feat_o, 4 * af_long.lam * af_long.dq);

    // 3. Verify complete key.bin + ID.txt + example.proof binding matches plan.table_shape
    let policy_bytes = std::fs::read(format!("{base}/config/policy.txt")).unwrap();
    let layout_bytes = std::fs::read(format!("{base}/config/layout.txt")).unwrap();
    let kl_bytes = std::fs::read(format!("{base}/config/KL.bin")).unwrap();
    let key_bytes = std::fs::read(format!("{base}/ivk/key.bin")).unwrap();
    let proof_bytes = std::fs::read(format!("{base}/example.proof")).unwrap();
    let expected_id = std::fs::read_to_string(format!("{base}/ID.txt"))
        .unwrap()
        .trim()
        .to_string();

    let key_hdr = read_key_table_unproved(&mut Reader::new(&key_bytes), &plan0.table_shape).unwrap();
    let cfg_d = configuration_digest(&[&policy_bytes, &layout_bytes, &kl_bytes]);
    let t_name = index_name(&key_hdr.root, &plan0.table_shape, &cfg_d);
    let seeds = kv_prove_verify::chain::record_seeds(
        &t_name,
        plan0.table_shape.cube_bits() as usize,
        plan0.table_shape.answers as usize,
    );
    let pid = published_id(&cfg_d, &t_name, &seeds, &key_hdr.record);
    assert_eq!(encode_hex(&pid), expected_id);
    let phdr = read_proof_header(&mut Reader::new(&proof_bytes)).unwrap();
    assert_eq!(phdr.entry, 0);
}

#[test]
fn verifier_segments_subproof_equation_and_eqrun_identities() {
    // 1. EqRun matches eq_at across all 2^4 = 16 indices
    let zp = [
        Ext3::new(Fp::new(3), Fp::new(5), Fp::new(7)),
        Ext3::new(Fp::new(11), Fp::new(13), Fp::new(17)),
        Ext3::new(Fp::new(19), Fp::new(23), Fp::new(29)),
        Ext3::new(Fp::new(31), Fp::new(37), Fp::new(41)),
    ];
    let lead = Ext3::new(Fp::new(9), Fp::new(2), Fp::new(4));
    let mut er = EqRun::new(&zp, 0, lead);
    for idx in 0..16u64 {
        assert_eq!(er.at(), lead * eq_at(&zp, idx));
        er.next_idx();
    }

    // 2. LEof on Boolean inputs matches integer x <= y
    for x in 0..8u64 {
        for y in 0..8u64 {
            let xb: Vec<Ext3> = (0..3)
                .map(|v| if ((x >> (2 - v)) & 1) != 0 { Ext3::ONE } else { Ext3::ZERO })
                .collect();
            let yb: Vec<Ext3> = (0..3)
                .map(|v| if ((y >> (2 - v)) & 1) != 0 { Ext3::ONE } else { Ext3::ZERO })
                .collect();
            let want = if x <= y { Ext3::ONE } else { Ext3::ZERO };
            assert_eq!(le_of(&xb, &yb), want);
        }
    }

    // 3. SegmentState (t2AddN, t2AddP, t2Plan, t2Batch, t2Lin, doorH)
    let mut seg = SegmentState::new("G0:", 2, 2);
    let t0 = seg.add_n("af", 4, 8, 1, 1, false, 1).expect("add_n");
    let t1 = seg.add_p("tail", 9, 4, 0, 1, false).expect("add_p");
    assert_eq!(t0, 0);
    assert_eq!(t1, 1);
    assert!(t2_same_shape(&seg.nt[0], &seg.trees[0], &seg.nt[0], &seg.trees[0]));
    assert!(!t2_same_shape(&seg.nt[0], &seg.trees[0], &seg.nt[1], &seg.trees[1]));

    // Setting row_form with exact eq_tab coef on tree 0, and raw coef on tree 1
    let rpt = [
        Ext3::new(Fp::new(5), Fp::new(6), Fp::new(7)),
        Ext3::new(Fp::new(8), Fp::new(9), Fp::new(10)),
    ];
    seg.trees[0].rows[0].row_form = true;
    seg.trees[0].rows[0].row_point = rpt.to_vec();
    seg.trees[0].rows[0].coef = (0..4).map(|i| eq_at(&rpt, i)).collect();

    seg.trees[1].rows[0].row_form = false;
    seg.trees[1].rows[0].coef = vec![Ext3::ONE, Ext3::ZERO, Ext3::from_fp(Fp::new(3))];

    seg.finish_plan().expect("t2Plan");
    // Adding after plan must fail
    assert!(seg.add_n("late", 4, 4, 1, 1, false, 1).is_err());

    let theta = Ext3::new(Fp::new(13), Fp::new(17), Fp::new(19));
    // Wrong slot count must fail
    assert!(seg.batch(theta, 1).is_err());
    seg.batch(theta, 2).expect("t2Batch");

    let w0 = vec![Ext3::from_fp(Fp::new(2)); 4];
    let w1 = vec![Ext3::from_fp(Fp::new(5)); 4];
    seg.add_lin(
        &Aff {
            c0: Ext3::from_fp(Fp::new(11)),
            terms: vec![(0, Ext3::from_fp(Fp::new(3)))],
        },
        &[Run2 {
            tree: 0,
            row: 0,
            first: 2,
            coef: Ext3::ONE,
            w: &w0,
            w0: 0,
            n: 4,
        }],
    )
    .expect("claim 0");
    seg.add_lin(
        &Aff {
            c0: Ext3::from_fp(Fp::new(7)),
            terms: vec![(1, Ext3::from_fp(Fp::new(4)))],
        },
        &[Run2 {
            tree: 1,
            row: 0,
            first: 0,
            coef: Ext3::from_fp(Fp::new(2)),
            w: &w1,
            w0: 0,
            n: 4,
        }],
    )
    .expect("claim 1");

    let eq = seg
        .door_h(&[(0, "af".into()), (0, "tail".into())])
        .expect("door_h");
    // 1 product-form term for tree 0 + 2 non-zero-row terms for tree 1
    assert_eq!(eq.terms.len(), 3);
    assert_eq!(eq.on_masks.len(), 2);
    assert_eq!(eq.on_masks[0], Ext3::from_fp(Fp::new(3)));
    assert_eq!(eq.on_masks[1], theta * Ext3::from_fp(Fp::new(4)));
    assert_eq!(
        eq.target,
        -(Ext3::from_fp(Fp::new(11)) + theta * Ext3::from_fp(Fp::new(7)))
    );
}

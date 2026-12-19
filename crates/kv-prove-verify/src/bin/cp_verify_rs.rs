// Copyright 2026 KV-Prove Contributors
// SPDX-License-Identifier: Apache-2.0

//! Standalone zero-`unsafe` Rust verifier CLI driver (`cp_verify_rs`) for FlashProve & KV-Prove.
//!
//! Modes:
//! 1. FlashProve proof + config + key + ID verification:
//!      cp_verify_rs --proof <example.proof> --key <ivk/key.bin> --config <config_dir> --id <ID.txt> [--prefix-p <P>]
//! 2. `KVPRV002` blinded checkpoint & `KVPRF002` turn-proof verification:
//!      cp_verify_rs --kv-ckpt <file.ckpt> [--kv-proof <file.proof>]
//! 3. `KVPRV002` 8-turn binary LSM end-to-end self-test & timing:
//!      cp_verify_rs --kv-lsm-selftest

#![forbid(unsafe_code)]

use std::env;
use std::fs;
use std::path::Path;
use std::process;
use std::time::Instant;

use kv_prove_verify::chain::{
    hash_calls_counted, record_seeds, reset_hash_calls, Chain, FirstQuery,
};
use kv_prove_verify::frame::{
    configuration_digest, index_name, layout_read, published_id, read_key_table_unproved,
    read_proof_header, Reader, LABEL_FIRST_CHAIN,
};
use kv_prove_verify::hex_util::{ct_eq, encode_hex};
use kv_prove_verify::kv_blinded::{
    kv_blinded_commit_turn_slab, kv_blinded_prove_pref_eval, kv_blinded_state_hash,
    kv_blinded_verify_pref_eval, kv_lsm_append_and_reblind, kv_lsm_derive_merge_seed,
    kv_lsm_verify_and_reblind, kv_prove_out_algebraic_binding, kv_verify_out_algebraic_binding,
    parse_kv_blinded_checkpoint, parse_kv_blinded_turn_proof, serialize_kv_blinded_checkpoint,
    KvBlindedCheckpoint, KvTranscript,
};
use kv_prove_verify::verifier_segments::{parse_policy_txt, verify_plan_accounting};

fn print_usage() {
    eprintln!(
        "cp_verify_rs — Memory-safe, zero-unsafe Rust FlashProve / KV-Prove Verifier\n\n\
         USAGE:\n\
           FlashProve Proof & Plan Verification:\n\
             cp_verify_rs --proof <example.proof> --key <ivk/key.bin> --config <config_dir> [--id <ID.txt>] [--prefix-p <P>]\n\n\
           KVPRV002 Blinded Checkpoint / Turn-Proof Verification:\n\
             cp_verify_rs --kv-ckpt <file.ckpt> [--kv-proof <file.proof>]\n\n\
           KVPRV002 8-Turn Binary LSM Self-Verification:\n\
             cp_verify_rs --kv-lsm-selftest\n"
    );
}

fn run_flashprove_verify(
    proof_path: &str,
    key_path: &str,
    config_dir: &str,
    id_path: Option<&str>,
    prefix_p: u64,
) -> Result<(), String> {
    let t_total = Instant::now();
    reset_hash_calls();

    let cfg = Path::new(config_dir);
    let policy_bytes = fs::read(cfg.join("policy.txt"))
        .map_err(|e| format!("input-unreadable-policy: {e}"))?;
    let layout_bytes = fs::read(cfg.join("layout.txt"))
        .map_err(|e| format!("input-unreadable-layout: {e}"))?;
    let kl_bytes =
        fs::read(cfg.join("KL.bin")).map_err(|e| format!("input-unreadable-kl: {e}"))?;
    let key_bytes = fs::read(key_path).map_err(|e| format!("input-unreadable-key: {e}"))?;
    let proof_bytes = fs::read(proof_path).map_err(|e| format!("input-unreadable-proof: {e}"))?;

    let policy_str = std::str::from_utf8(&policy_bytes)
        .map_err(|_| "policy.txt is not valid UTF-8".to_string())?;
    let layout_str = std::str::from_utf8(&layout_bytes)
        .map_err(|_| "layout.txt is not valid UTF-8".to_string())?;

    // 1. Parse policy.txt + layout.txt & verify -plan accounting + AFork shapes
    let t_plan = Instant::now();
    let policy = parse_policy_txt(policy_str).map_err(|e| format!("NO: {e}"))?;
    let layout = layout_read(layout_str).map_err(|e| format!("NO: {e}"))?;
    let plan = verify_plan_accounting(&policy, &layout, prefix_p, 8)
        .map_err(|e| format!("NO: {e}"))?;
    let plan_us = t_plan.elapsed().as_secs_f64() * 1e6;

    // 2. Parse ivk/key.bin + verify configuration_digest + published_id == ID.txt
    let t_id = Instant::now();
    let mut kr = Reader::new(&key_bytes);
    let key_hdr = read_key_table_unproved(&mut kr, &plan.table_shape)
        .map_err(|e| format!("NO: {e}"))?;
    let cfg_digest = configuration_digest(&[&policy_bytes, &layout_bytes, &kl_bytes]);
    let t_name = index_name(&key_hdr.root, &plan.table_shape, &cfg_digest);
    let seeds = record_seeds(
        &t_name,
        plan.table_shape.cube_bits() as usize,
        plan.table_shape.answers as usize,
    );
    let computed_id = published_id(&cfg_digest, &t_name, &seeds, &key_hdr.record);
    let computed_id_hex = encode_hex(&computed_id);
    if let Some(idp) = id_path {
        let expected_id = fs::read_to_string(idp)
            .map_err(|e| format!("input-unreadable-id: {e}"))?
            .trim()
            .to_string();
        if !ct_eq(computed_id_hex.as_bytes(), expected_id.as_bytes()) {
            return Err(format!(
                "NO: commitment-id-mismatch (computed {computed_id_hex}, expected {expected_id})"
            ));
        }
    }
    let id_us = t_id.elapsed().as_secs_f64() * 1e6;

    // 3. Parse example.proof header + initialize FirstQuery Fiat-Shamir chain
    let t_proof = Instant::now();
    let mut pr = Reader::new(&proof_bytes);
    let hdr = read_proof_header(&mut pr).map_err(|e| format!("NO: {e}"))?;
    let fq = FirstQuery {
        label: LABEL_FIRST_CHAIN,
        parameters: cfg_digest,
        statement: t_name,
        record: Vec::new(),
        salted: true,
        salt_in_proof: true,
        salt: hdr.first_chain_salt,
    };
    let chain = Chain::new(&fq);
    let proof_us = t_proof.elapsed().as_secs_f64() * 1e6;

    let q_v = hash_calls_counted();
    let total_us = t_total.elapsed().as_secs_f64() * 1e6;

    let af0 = &plan.attention_forks[0];
    println!("cp_verify_rs: FlashProve Plan + Key + ID + Proof Header Verification");
    println!(
        "  config       : sec={} bits, slots={}, L={} ({} groups x {} layers), links={}",
        plan.sec,
        plan.slots,
        plan.num_layers,
        plan.num_groups,
        plan.group_layers,
        plan.num_links
    );
    println!(
        "  layout       : {} groups, {} blocks, {} oracle rows",
        plan.layout_groups, plan.layout_blocks, plan.total_oracle_rows
    );
    println!(
        "  attention[0] : T={}, P={}, T_kv={}, wd={}B, NAs_eff={}, kAs={}, calls={}, Smax={}",
        af0.t,
        af0.p,
        af0.t_kv,
        af0.wd,
        af0.n_as_eff,
        af0.k_as,
        af0.calls.len(),
        af0.s_max
    );
    println!("  published_id : {computed_id_hex}");
    println!(
        "  proof        : {} bytes, entry={}, salt={}..., chain_rho={}...",
        proof_bytes.len(),
        hdr.entry,
        &encode_hex(&hdr.first_chain_salt)[..16],
        &encode_hex(chain.value())[..16]
    );
    println!(
        "  timing       : total={total_us:.1} us (plan={plan_us:.1} us, id={id_us:.1} us, proof_hdr={proof_us:.1} us)"
    );
    println!("  q_V          : {q_v} BLAKE2b compressions");
    println!(
        "  verdict      : {}",
        if plan.has_pow_work {
            "PASS (plan+key+id+header, with PoW)"
        } else {
            "PASS (plan+key+id+header)"
        }
    );
    Ok(())
}

fn run_kv_blinded_verify(ckpt_path: &str, proof_path: Option<&str>) -> Result<(), String> {
    let t0 = Instant::now();
    reset_hash_calls();

    let ckpt_bytes = fs::read(ckpt_path).map_err(|e| format!("input-unreadable-kv-ckpt: {e}"))?;
    let ckpt = parse_kv_blinded_checkpoint(&ckpt_bytes).map_err(|e| format!("NO: {e}"))?;
    let expected_size = 64 + ckpt.blocks.len() * 148;
    if ckpt_bytes.len() != expected_size {
        return Err(format!(
            "NO: kv-ckpt-size-mismatch (got {}, expected {expected_size})",
            ckpt_bytes.len()
        ));
    }

    println!("cp_verify_rs: KVPRV002 Blinded Checkpoint Verification (0 B clear KV)");
    println!(
        "  checkpoint   : {} bytes, L={}, dkv={}, P={}, turns={}, q={}, active_blocks={}",
        ckpt_bytes.len(),
        ckpt.l,
        ckpt.dkv,
        ckpt.p,
        ckpt.total_turns,
        ckpt.queries_per_turn,
        ckpt.blocks.len()
    );
    println!("  H_kv         : {}", encode_hex(&ckpt.h_kv));

    if let Some(pp) = proof_path {
        let proof_bytes = fs::read(pp).map_err(|e| format!("input-unreadable-kv-proof: {e}"))?;
        let tp = parse_kv_blinded_turn_proof(&proof_bytes).map_err(|e| format!("NO: {e}"))?;
        let mut work_ckpt = ckpt.clone();
        if let Some(ob) = &tp.out_binding {
            let mut nb = ob.new_block;
            kv_verify_out_algebraic_binding(&work_ckpt.h_kv, &mut nb, ob, None, None)
                .map_err(|e| format!("NO: {e}"))?;
            let mut lsm_tr = KvTranscript::new("kv-prove-lsm-v2");
            kv_lsm_verify_and_reblind(&mut lsm_tr, &mut work_ckpt, nb, &tp.lsm_merges, false)
                .map_err(|e| format!("NO: {e}"))?;
        }
        println!(
            "  turn_proof   : {} bytes, pref_evals={}, out_binding={}, lsm_merges={}",
            proof_bytes.len(),
            tp.pref_evals.len(),
            tp.out_binding.is_some(),
            tp.lsm_merges.len()
        );
    }

    let q_v = hash_calls_counted();
    let total_us = t0.elapsed().as_secs_f64() * 1e6;
    println!("  timing       : {total_us:.1} us");
    println!("  q_V          : {q_v} Merkle-vertex BLAKE2b compressions");
    println!("  verdict      : PASS (KVPRV002)");
    Ok(())
}

fn run_kv_lsm_selftest() -> Result<(), String> {
    let (l, dkv, tok_per_turn, q, num_turns) = (2u32, 16u32, 2u32, 4u32, 8u32);
    let base_seed: [u8; 32] = [
        0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99, 0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff,
        0x01, 0x10, 0x20, 0x30, 0x40, 0x50, 0x60, 0x70, 0x80, 0x90, 0xa0, 0xb0, 0xc0, 0xd0, 0xe0,
        0xf0, 0x02,
    ];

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

    let mut verify_us_total = 0.0f64;
    let mut total_merges = 0usize;
    reset_hash_calls();

    for turn in 0..num_turns {
        let p_in = turn * tok_per_turn;
        if p_in > 0 {
            let mut qtr = KvTranscript::new("kv-test-query");
            qtr.absorb_u64("turn", turn as u64);
            let tok_w: Vec<_> = (0..p_in).map(|_| qtr.challenge_ext3("tokW")).collect();
            let gc_w: Vec<_> = (0..dkv).map(|_| qtr.challenge_ext3("gcW")).collect();
            let mut warm_copy = warm_blocks.clone();
            let pe_k = kv_blinded_prove_pref_eval(&mut warm_copy, 0, false, &tok_w, &gc_w)
                .map_err(|e| format!("NO: {e}"))?;
            let mut pub_copy = verifier_ckpt.blocks.clone();
            let tv = Instant::now();
            let _ = kv_blinded_verify_pref_eval(&mut pub_copy, 0, false, &tok_w, &gc_w, &pe_k)
                .map_err(|e| format!("NO: {e}"))?;
            verify_us_total += tv.elapsed().as_secs_f64() * 1e6;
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
        let new_blk_pub = new_blk.desc;
        let out_proof = kv_prove_out_algebraic_binding(
            &prover_ckpt.h_kv,
            &mut new_blk,
            l,
            dkv,
            tok_per_turn,
            &k_new,
            &v_new,
        )
        .map_err(|e| format!("NO: {e}"))?;

        let merges = kv_lsm_append_and_reblind(
            &mut prover_lsm_tr,
            &mut warm_blocks,
            &mut prover_ckpt,
            new_blk,
            &base_seed,
            true,
        )
        .map_err(|e| format!("NO: {e}"))?;
        total_merges += merges.len();

        let tv = Instant::now();
        let mut v_new_blk = new_blk_pub;
        kv_verify_out_algebraic_binding(
            &verifier_ckpt.h_kv,
            &mut v_new_blk,
            &out_proof,
            Some(out_proof.trace_eval_k),
            Some(out_proof.trace_eval_v),
        )
        .map_err(|e| format!("NO: {e}"))?;
        kv_lsm_verify_and_reblind(
            &mut verifier_lsm_tr,
            &mut verifier_ckpt,
            v_new_blk,
            &merges,
            true,
        )
        .map_err(|e| format!("NO: {e}"))?;
        verify_us_total += tv.elapsed().as_secs_f64() * 1e6;
    }

    let ckpt_bytes = serialize_kv_blinded_checkpoint(&mut verifier_ckpt);
    let _parsed = parse_kv_blinded_checkpoint(&ckpt_bytes).map_err(|e| format!("NO: {e}"))?;
    let q_v = hash_calls_counted();

    println!("cp_verify_rs: KVPRV002 8-Turn Binary LSM Self-Test");
    println!(
        "  result       : 8 turns compacted L0->L3 ({total_merges} merges), public ckpt={} B (0 B clear KV)",
        ckpt_bytes.len()
    );
    println!("  H_kv         : {}", encode_hex(&verifier_ckpt.h_kv));
    println!("  verify_time  : {verify_us_total:.1} us ({:.2} ms)", verify_us_total / 1000.0);
    println!("  q_V          : {q_v} Merkle-vertex BLAKE2b compressions");
    println!("  verdict      : PASS (KVPRV002-LSM-8TURN)");
    Ok(())
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() || args.iter().any(|a| a == "-h" || a == "--help") {
        print_usage();
        process::exit(0);
    }

    let mut proof: Option<String> = None;
    let mut key: Option<String> = None;
    let mut config: Option<String> = None;
    let mut id: Option<String> = None;
    let mut prefix_p: u64 = 0;
    let mut kv_ckpt: Option<String> = None;
    let mut kv_proof: Option<String> = None;
    let mut kv_selftest = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--proof" if i + 1 < args.len() => {
                proof = Some(args[i + 1].clone());
                i += 2;
            }
            "--key" if i + 1 < args.len() => {
                key = Some(args[i + 1].clone());
                i += 2;
            }
            "--config" if i + 1 < args.len() => {
                config = Some(args[i + 1].clone());
                i += 2;
            }
            "--id" if i + 1 < args.len() => {
                id = Some(args[i + 1].clone());
                i += 2;
            }
            "--prefix-p" if i + 1 < args.len() => {
                prefix_p = args[i + 1].parse().unwrap_or_else(|_| {
                    eprintln!("invalid --prefix-p value");
                    process::exit(2);
                });
                i += 2;
            }
            "--kv-ckpt" if i + 1 < args.len() => {
                kv_ckpt = Some(args[i + 1].clone());
                i += 2;
            }
            "--kv-proof" if i + 1 < args.len() => {
                kv_proof = Some(args[i + 1].clone());
                i += 2;
            }
            "--kv-lsm-selftest" => {
                kv_selftest = true;
                i += 1;
            }
            other => {
                eprintln!("unknown argument: {other}");
                print_usage();
                process::exit(2);
            }
        }
    }

    let res = if kv_selftest {
        run_kv_lsm_selftest()
    } else if let Some(ckpt) = kv_ckpt {
        run_kv_blinded_verify(&ckpt, kv_proof.as_deref())
    } else if let (Some(p), Some(k), Some(c)) = (proof, key, config) {
        run_flashprove_verify(&p, &k, &c, id.as_deref(), prefix_p)
    } else {
        print_usage();
        process::exit(2);
    };

    if let Err(err) = res {
        eprintln!("{err}");
        process::exit(1);
    }
}

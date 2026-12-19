// Copyright 2026 KV-Prove Contributors
// SPDX-License-Identifier: Apache-2.0

//! Head-to-head `--release` performance benchmark suite for `kv-prove-verify`.
//!
//! Run:
//!   cargo run --release --example bench_verify
//!
//! Compare directly against C++ `blocks/`:
//!   g++ -O3 -march=native -std=c++20 -pthread -DBLK_FIELD=2 -I../../blocks \
//!       benches/cpp_compare.cpp -o /tmp/cpp_compare && /tmp/cpp_compare --bench

use std::hint::black_box;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use kv_prove_verify::blake2b::{
    compress_f, compress_f_x2, compress_f_x4, hash_two_32, hash_two_32_x2, Blake2b256, IV,
};
use kv_prove_verify::chain::{record_seeds, Chain, ChainKind, FirstQuery};
use kv_prove_verify::checkpoint::{
    kv_pack_first_bind, kv_pack_second_bind, kv_state_hash, parse_kv_checkpoint,
    serialize_kv_checkpoint, verify_kv_turn_chain, TurnChainBinding,
};
use kv_prove_verify::field::{
    sumcheck_round_poly, verify_sumcheck, Ext3, Fp, GOLDILOCKS_P,
};
use kv_prove_verify::frame::{
    configuration_digest, index_name, layout_read, published_id, read_key_table_unproved,
    read_proof_header, Reader, Writer, LABEL_FIRST_CHAIN,
};
use kv_prove_verify::iop::{
    fold_low, inner_ext3, verify_base_case, verify_base_case_parallel, BaseVerifyInput,
    FoldVerifierRounds, RsCode,
};
use kv_prove_verify::kv_blinded::{
    kv_blinded_commit_turn_slab, kv_blinded_prove_pref_eval, kv_blinded_state_hash,
    kv_blinded_verify_pref_eval, kv_lsm_append_and_reblind, kv_lsm_derive_merge_seed,
    kv_lsm_verify_and_reblind, kv_prove_out_algebraic_binding, kv_verify_out_algebraic_binding,
    KvBlindedBlockDesc, KvBlindedCheckpoint, KvBlindedPrefEvalProof, KvLsmMergeProof,
    KvOutAlgebraicProof, KvTranscript,
};
use kv_prove_verify::verifier_segments::{parse_policy_txt, verify_plan_accounting};
use kv_prove_verify::merkle::{
    merkle_hash_leaf, verify_merkle_multiproof, verify_merkle_multiproofs_parallel,
    verify_merkle_paths_batch, verify_merkle_paths_parallel, MerkleTree,
};
use kv_prove_verify::opening::{
    check_opening_parallel, read_opening, read_opening_parallel, write_opening, FlashMerkleTree,
    Opening, OracleTreeShape, PositionList,
};
use kv_prove_verify::pki::{
    parse_utc_iso8601, verify_trust_chain, ModelManifest, ProviderCert, RootCATrustStore,
};
use kv_prove_verify::receipt::{
    hash_tool_args_from_canonical_json, verify_input_receipt, InputReceipt,
};
use kv_prove_verify::transcript::Transcript;

#[inline]
fn splitmix64(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

#[inline]
fn det_fp(rng: &mut u64) -> Fp {
    Fp::new(splitmix64(rng) % GOLDILOCKS_P)
}

#[inline]
fn det_ext3(rng: &mut u64) -> Ext3 {
    let f0 = det_fp(rng);
    let f1 = det_fp(rng);
    let f2 = det_fp(rng);
    Ext3::new(f0, f1, f2)
}

fn time_ms<F: FnMut()>(mut f: F) -> f64 {
    let t0 = Instant::now();
    f();
    t0.elapsed().as_secs_f64() * 1e3
}

/// Minimal JSON helpers for `tests/python_diff_vectors.json` (zero external deps).
fn json_object_slice<'a>(json: &'a str, key: &str) -> &'a str {
    let pat = format!("\"{}\":", key);
    let idx = json.find(&pat).expect("missing json object key") + pat.len();
    let rest = &json[idx..];
    let open = rest.find('{').expect("missing '{'");
    let mut depth = 0usize;
    let mut end = open;
    for (i, ch) in rest[open..].char_indices() {
        match ch {
            '{' => depth += 1,
            '}' => {
                depth -= 1;
                if depth == 0 {
                    end = open + i + 1;
                    break;
                }
            }
            _ => {}
        }
    }
    &rest[open..end]
}

fn json_str_field(json: &str, key: &str) -> String {
    let pat = format!("\"{}\": \"", key);
    let start = json.find(&pat).expect("missing json key") + pat.len();
    let rest = &json[start..];
    let mut out = String::new();
    let mut chars = rest.chars();
    while let Some(c) = chars.next() {
        if c == '"' {
            break;
        }
        if c == '\\' {
            if let Some(esc) = chars.next() {
                match esc {
                    '"' => out.push('"'),
                    '\\' => out.push('\\'),
                    'n' => out.push('\n'),
                    other => out.push(other),
                }
            }
        } else {
            out.push(c);
        }
    }
    out
}

fn json_u64_field(json: &str, key: &str) -> u64 {
    let pat = format!("\"{}\": ", key);
    let start = json.find(&pat).expect("missing json u64 key") + pat.len();
    let rest = &json[start..];
    let num_str: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
    num_str.parse().expect("u64")
}

fn bench_blake2b() {
    let total_blocks_1t: usize = 4_000_000; // 4M blocks = 512 MB
    let mut m0 = [0u64; 16];
    let mut m1 = [0u64; 16];
    for i in 0..16 {
        m0[i] = 0x0123_4567_89AB_CDEFu64.wrapping_add(i as u64);
        m1[i] = 0xFEDC_BA98_7654_3210u64.wrapping_sub(i as u64);
    }
    let init_h = [
        IV[0] ^ 0x0101_0020,
        IV[1],
        IV[2],
        IV[3],
        IV[4],
        IV[5],
        IV[6],
        IV[7],
    ];

    // 1T scalar compress_f
    let mut sink = 0u64;
    let ms_1t_f = time_ms(|| {
        let mut h = init_h;
        let mut m = m0;
        for i in 0..total_blocks_1t {
            m[0] = i as u64;
            compress_f(&mut h, &m, 128, 0, true);
        }
        sink ^= black_box(h[0]);
    });
    let mb_1t_f = (total_blocks_1t as f64 * 128.0 / 1e6) / (ms_1t_f / 1e3);
    let ns_1t_f = (ms_1t_f * 1e6) / total_blocks_1t as f64;

    // 1T 2-way compress_f_x2
    let ms_1t_x2 = time_ms(|| {
        let mut h0 = init_h;
        let mut h1 = init_h;
        let mut lm0 = m0;
        let mut lm1 = m1;
        for i in 0..(total_blocks_1t / 2) {
            lm0[0] = i as u64;
            lm1[0] = (i + 1) as u64;
            compress_f_x2(&mut h0, &mut h1, &lm0, &lm1, 128, 0, true);
        }
        sink ^= black_box(h0[0] ^ h1[0]);
    });
    let mb_1t_x2 = (total_blocks_1t as f64 * 128.0 / 1e6) / (ms_1t_x2 / 1e3);
    let ns_1t_x2 = (ms_1t_x2 * 1e6) / total_blocks_1t as f64;

    // 1T 4-way compress_f_x4
    let ms_1t_x4 = time_ms(|| {
        let mut h = [init_h; 4];
        let mut m = [m0, m1, m0, m1];
        for i in 0..(total_blocks_1t / 4) {
            m[0][0] = i as u64;
            m[1][0] = (i + 1) as u64;
            m[2][0] = (i + 2) as u64;
            m[3][0] = (i + 3) as u64;
            compress_f_x4(&mut h, &m, 128, 0, true);
        }
        sink ^= black_box(h[0][0] ^ h[1][0] ^ h[2][0] ^ h[3][0]);
    });
    let mb_1t_x4 = (total_blocks_1t as f64 * 128.0 / 1e6) / (ms_1t_x4 / 1e3);
    let ns_1t_x4 = (ms_1t_x4 * 1e6) / total_blocks_1t as f64;

    // 16T 2-way compress_f_x2 (16M blocks = 2048 MB)
    let threads = 16usize;
    let blocks_per_thread = 1_000_000usize;
    let acc = AtomicU64::new(0);
    let ms_16t_x2 = time_ms(|| {
        std::thread::scope(|s| {
            for t in 0..threads {
                let acc_ref = &acc;
                s.spawn(move || {
                    let mut h0 = init_h;
                    let mut h1 = init_h;
                    let mut lm0 = m0;
                    let mut lm1 = m1;
                    for i in 0..(blocks_per_thread / 2) {
                        lm0[0] = ((t as u64) << 32) | (i as u64);
                        lm1[0] = ((t as u64) << 32) | ((i + 1) as u64);
                        compress_f_x2(&mut h0, &mut h1, &lm0, &lm1, 128, 0, true);
                    }
                    acc_ref.fetch_xor(h0[0] ^ h1[0], Ordering::Relaxed);
                });
            }
        });
    });
    sink ^= black_box(acc.load(Ordering::Relaxed));
    let total_16t = (threads * blocks_per_thread) as f64;
    let mb_16t_x2 = (total_16t * 128.0 / 1e6) / (ms_16t_x2 / 1e3);
    let ns_16t_x2 = (ms_16t_x2 * 1e6) / total_16t;

    println!("[BLAKE2b-256] 1T F     : {:7.1} MB/s  ({:6.2} ns/block)", mb_1t_f, ns_1t_f);
    println!("[BLAKE2b-256] 1T F_x2  : {:7.1} MB/s  ({:6.2} ns/block)", mb_1t_x2, ns_1t_x2);
    println!("[BLAKE2b-256] 1T F_x4  : {:7.1} MB/s  ({:6.2} ns/block)", mb_1t_x4, ns_1t_x4);
    println!("[BLAKE2b-256] 16T F_x2 : {:7.1} MB/s  ({:6.2} ns/block)", mb_16t_x2, ns_16t_x2);
    black_box(sink);
}

fn bench_merkle() {
    let init_h = [
        IV[0] ^ 0x0101_0020,
        IV[1],
        IV[2],
        IV[3],
        IV[4],
        IV[5],
        IV[6],
        IV[7],
    ];
    // 1. 64k-leaf internal Merkle tree (65,535 node hashes, apples-to-apples with C++ cpp_compare)
    let n_leaves = 65536usize;
    let leaves: Vec<[u8; 32]> = (0..n_leaves)
        .map(|i| {
            let mut out = [0u8; 32];
            for k in 0..4 {
                let w = ((i * 4 + k) as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15);
                out[8 * k..8 * k + 8].copy_from_slice(&w.to_le_bytes());
            }
            out
        })
        .collect();

    let iters = 10usize;
    let mut sink = 0u8;
    let ms_nodes_1t = time_ms(|| {
        for _ in 0..iters {
            let mut cur = leaves.clone();
            let mut nxt = Vec::with_capacity(n_leaves / 2);
            while cur.len() > 1 {
                let pairs = cur.len() / 2;
                nxt.resize(pairs, [0u8; 32]);
                let mut j = 0;
                while j + 1 < pairs {
                    let (h0, h1) = hash_two_32_x2(
                        &init_h,
                        &cur[2 * j],
                        &cur[2 * j + 1],
                        &cur[2 * j + 2],
                        &cur[2 * j + 3],
                    );
                    nxt[j] = h0;
                    nxt[j + 1] = h1;
                    j += 2;
                }
                if j < pairs {
                    nxt[j] = hash_two_32(&init_h, &cur[2 * j], &cur[2 * j + 1]);
                }
                std::mem::swap(&mut cur, &mut nxt);
            }
            sink ^= black_box(cur[0][0]);
        }
    }) / iters as f64;

    let threads = 16usize;
    let sub_leaves = n_leaves / threads;
    let ms_nodes_16t = time_ms(|| {
        for _ in 0..iters {
            // Subtree-parallel: 16 independent 4096-leaf subtrees in 1 single thread::scope!
            let mut sub_roots = [[0u8; 32]; 16];
            std::thread::scope(|s| {
                for (t, root_slot) in sub_roots.iter_mut().enumerate() {
                    let start = t * sub_leaves;
                    let leaf_slice = &leaves[start..start + sub_leaves];
                    s.spawn(move || {
                        let mut cur = leaf_slice.to_vec();
                        let mut nxt = Vec::with_capacity(sub_leaves / 2);
                        while cur.len() > 1 {
                            let pairs = cur.len() / 2;
                            nxt.resize(pairs, [0u8; 32]);
                            let mut j = 0;
                            while j + 1 < pairs {
                                let (h0, h1) = hash_two_32_x2(
                                    &init_h,
                                    &cur[2 * j],
                                    &cur[2 * j + 1],
                                    &cur[2 * j + 2],
                                    &cur[2 * j + 3],
                                );
                                nxt[j] = h0;
                                nxt[j + 1] = h1;
                                j += 2;
                            }
                            if j < pairs {
                                nxt[j] = hash_two_32(&init_h, &cur[2 * j], &cur[2 * j + 1]);
                            }
                            std::mem::swap(&mut cur, &mut nxt);
                        }
                        *root_slot = cur[0];
                    });
                }
            });
            // Final 16-leaf top tree (15 hashes)
            let mut cur = sub_roots.to_vec();
            let mut nxt = Vec::with_capacity(8);
            while cur.len() > 1 {
                let pairs = cur.len() / 2;
                nxt.resize(pairs, [0u8; 32]);
                let mut j = 0;
                while j + 1 < pairs {
                    let (h0, h1) = hash_two_32_x2(
                        &init_h,
                        &cur[2 * j],
                        &cur[2 * j + 1],
                        &cur[2 * j + 2],
                        &cur[2 * j + 3],
                    );
                    nxt[j] = h0;
                    nxt[j + 1] = h1;
                    j += 2;
                }
                if j < pairs {
                    nxt[j] = hash_two_32(&init_h, &cur[2 * j], &cur[2 * j + 1]);
                }
                std::mem::swap(&mut cur, &mut nxt);
            }
            sink ^= black_box(cur[0][0]);
        }
    }) / iters as f64;

    println!(
        "[Merkle 64k nodes] 1T  : {:7.3} ms ({:7.1} us)",
        ms_nodes_1t,
        ms_nodes_1t * 1000.0
    );
    println!(
        "[Merkle 64k nodes] 16T : {:7.3} ms ({:7.1} us)",
        ms_nodes_16t,
        ms_nodes_16t * 1000.0
    );

    // 2. Real KVProve MerkleTree multiproof & batch-path verification (16k & 64k leaves)
    for &(n, n_q) in &[(16384usize, 256usize), (65536usize, 512usize)] {
        let payloads: Vec<[u8; 32]> = (0..n)
            .map(|i| {
                let mut b = [0u8; 32];
                b[0..8].copy_from_slice(&(i as u64).to_le_bytes());
                b
            })
            .collect();
        let refs: Vec<&[u8]> = payloads.iter().map(|b| b.as_slice()).collect();
        let tree = MerkleTree::build_parallel(&refs, 16);
        let root = tree.root();

        let indices: Vec<usize> = (0..n_q).map(|i| (i * 127 + 19) % n).collect();
        let mp = tree.open_multi(&indices);
        let opened_leaves: Vec<(usize, [u8; 32])> = indices
            .iter()
            .map(|&idx| (idx, merkle_hash_leaf(idx as u64, &payloads[idx])))
            .collect();
        let paths: Vec<([u8; 32], _)> = indices
            .iter()
            .map(|&idx| (merkle_hash_leaf(idx as u64, &payloads[idx]), tree.open_col(idx)))
            .collect();

        let mp_iters = 20usize;
        let batch_items: Vec<_> = (0..16).map(|_| (&root, opened_leaves.as_slice(), &mp)).collect();
        let us_mp_1t = time_ms(|| {
            for _ in 0..mp_iters {
                assert!(black_box(verify_merkle_multiproof(&root, &opened_leaves, &mp)));
            }
        }) * 1000.0
            / mp_iters as f64;
        let us_mp_batch_16t = time_ms(|| {
            for _ in 0..mp_iters {
                assert!(black_box(verify_merkle_multiproofs_parallel(&batch_items, 16)));
            }
        }) * 1000.0
            / (mp_iters as f64 * 16.0);

        let us_paths_1t = time_ms(|| {
            for _ in 0..mp_iters {
                assert!(black_box(verify_merkle_paths_batch(&root, &paths)));
            }
        }) * 1000.0
            / mp_iters as f64;
        let us_paths_16t = time_ms(|| {
            for _ in 0..mp_iters {
                assert!(black_box(verify_merkle_paths_parallel(&root, &paths, 16)));
            }
        }) * 1000.0
            / mp_iters as f64;

        println!(
            "[Merkle {}k multiproof ({}q)] 1T: {:7.1} us/tree | 16T (16 trees): {:7.1} us/tree",
            n / 1024,
            n_q,
            us_mp_1t,
            us_mp_batch_16t
        );
        println!(
            "[Merkle {}k batch-path ({}q)] 1T: {:7.1} us | 16T: {:7.1} us",
            n / 1024,
            n_q,
            us_paths_1t,
            us_paths_16t
        );
    }
    black_box(sink);
}

fn bench_field_and_sumcheck() {
    let n = 50_000_000usize;
    let mut rng = 42u64;
    let mut a = det_fp(&mut rng);
    let b = det_fp(&mut rng);
    let ms_fp = time_ms(|| {
        for _ in 0..n {
            a = a * b + Fp::ONE;
        }
        black_box(a);
    });
    let mut ea = det_ext3(&mut rng);
    let eb = det_ext3(&mut rng);
    let ms_ext3 = time_ms(|| {
        for _ in 0..(n / 4) {
            ea = ea * eb + Ext3::ONE;
        }
        black_box(ea);
    });
    println!(
        "[Goldilocks Fp mul+add]   1T : {:7.1} Mops/s ({:5.2} ns/op)",
        (n as f64 / 1e6) / (ms_fp / 1e3),
        (ms_fp * 1e6) / n as f64
    );
    println!(
        "[Goldilocks Ext3 mul+add] 1T : {:7.1} Mops/s ({:5.2} ns/op)",
        ((n / 4) as f64 / 1e6) / (ms_ext3 / 1e3),
        (ms_ext3 * 1e6) / (n / 4) as f64
    );

    // 4-round Sumcheck verification (including Fiat-Shamir transcript absorption & challenges)
    let mut p_evals: Vec<Ext3> = (0..16).map(|_| det_ext3(&mut rng)).collect();
    let mut q_evals: Vec<Ext3> = (0..16).map(|_| det_ext3(&mut rng)).collect();
    let claimed_sum = inner_ext3(&p_evals, &q_evals);
    let mut tr_prover = Transcript::init("bench-sc");
    let mut round_polys = Vec::with_capacity(4);
    for _ in 0..4 {
        let poly = sumcheck_round_poly(&p_evals, &q_evals);
        round_polys.push(poly);
        tr_prover = tr_prover.absorb_ext3("sc.c0", poly.c0);
        tr_prover = tr_prover.absorb_ext3("sc.c1", poly.c1);
        tr_prover = tr_prover.absorb_ext3("sc.c2", poly.c2);
        let (r, next_tr) = tr_prover.challenge_ext3("sc.r");
        tr_prover = next_tr;
        let half = p_evals.len() / 2;
        let mut pn = Vec::with_capacity(half);
        let mut qn = Vec::with_capacity(half);
        for i in 0..half {
            pn.push(p_evals[2 * i] + r * (p_evals[2 * i + 1] - p_evals[2 * i]));
            qn.push(q_evals[2 * i] + r * (q_evals[2 * i + 1] - q_evals[2 * i]));
        }
        p_evals = pn;
        q_evals = qn;
    }
    let sc_iters = 50_000usize;
    let ms_sc = time_ms(|| {
        for _ in 0..sc_iters {
            let res = verify_sumcheck(Transcript::init("bench-sc"), 4, claimed_sum, &round_polys);
            assert!(black_box(res).is_some());
        }
    });
    println!(
        "[4-round Sumcheck verify] 1T : {:7.3} us/proof ({:6.1} ns/proof)",
        (ms_sc * 1e3) / sc_iters as f64,
        (ms_sc * 1e6) / sc_iters as f64
    );
}

fn bench_iop() {
    // 1. IOP BASE Reed-Solomon Query Check (2048 queries, ell=512, r=64, log_n=16) 1T & 16T
    let code = RsCode {
        log_n: 16,
        ell: 512,
        r: 64,
    };
    let mut rng = 0xDEAD_BEEF_1234_5678u64;
    let msg: Vec<Ext3> = (0..code.ell).map(|_| det_ext3(&mut rng)).collect();
    let tail: Vec<Ext3> = (0..code.r).map(|_| det_ext3(&mut rng)).collect();
    let n_queries = 2048usize;
    let pos: Vec<u64> = (0..n_queries)
        .map(|i| ((i * 251 + 17) as u64) & ((1u64 << code.log_n) - 1))
        .collect();

    let iters = 10usize;
    let mut sink = 0u64;
    let ms_1t = time_ms(|| {
        for _ in 0..iters {
            let mut acc = Ext3::ZERO;
            for &p in &pos {
                acc += code.symbol_at_ext3(p, &msg, &tail);
            }
            sink ^= black_box(acc.c[0].value());
        }
    }) / iters as f64;

    let threads = 16usize;
    let ms_16t = time_ms(|| {
        for _ in 0..iters {
            let acc = AtomicU64::new(0);
            let chunk = (n_queries + threads - 1) / threads;
            std::thread::scope(|s| {
                for p_chunk in pos.chunks(chunk) {
                    let acc_ref = &acc;
                    let msg_ref = &msg;
                    let tail_ref = &tail;
                    s.spawn(move || {
                        let mut local = Ext3::ZERO;
                        for &p in p_chunk {
                            local += code.symbol_at_ext3(p, msg_ref, tail_ref);
                        }
                        acc_ref.fetch_xor(local.c[0].value(), Ordering::Relaxed);
                    });
                }
            });
            sink ^= black_box(acc.load(Ordering::Relaxed));
        }
    }) / iters as f64;

    println!(
        "[IOP BASE RS 2048q (ell=512,r=64)] 1T  : {:7.3} ms ({:7.1} us, {:5.2} us/query)",
        ms_1t,
        ms_1t * 1000.0,
        (ms_1t * 1000.0) / n_queries as f64
    );
    println!(
        "[IOP BASE RS 2048q (ell=512,r=64)] 16T : {:7.3} ms ({:7.1} us, {:5.2} us/query)",
        ms_16t,
        ms_16t * 1000.0,
        (ms_16t * 1000.0) / n_queries as f64
    );

    // Full verify_base_case / verify_base_case_parallel end-to-end (256 queries, main + 1 mask row)
    let mask_code = RsCode {
        log_n: 12,
        ell: 64,
        r: 16,
    };
    let c_main: Vec<Ext3> = (0..code.ell).map(|_| det_ext3(&mut rng)).collect();
    let d_mask: Vec<Ext3> = (0..mask_code.ell).map(|_| det_ext3(&mut rng)).collect();
    let m1: Vec<Ext3> = (0..mask_code.ell).map(|_| det_ext3(&mut rng)).collect();
    let r1: Vec<Ext3> = (0..mask_code.r).map(|_| det_ext3(&mut rng)).collect();
    let m0_star: Vec<Ext3> = (0..code.ell).map(|_| det_ext3(&mut rng)).collect();
    let r0_star: Vec<Ext3> = (0..code.r).map(|_| det_ext3(&mut rng)).collect();
    let m1_star: Vec<Ext3> = (0..mask_code.ell).map(|_| det_ext3(&mut rng)).collect();
    let r1_star: Vec<Ext3> = (0..mask_code.r).map(|_| det_ext3(&mut rng)).collect();
    let target = inner_ext3(&c_main, &msg) + inner_ext3(&d_mask, &m1);
    let target_star = inner_ext3(&c_main, &m0_star) + inner_ext3(&d_mask, &m1_star);
    let lambda = det_ext3(&mut rng);
    let m0_p: Vec<Ext3> = m0_star.iter().zip(&msg).map(|(&s, &x)| s + lambda * x).collect();
    let r0_p: Vec<Ext3> = r0_star.iter().zip(&tail).map(|(&s, &x)| s + lambda * x).collect();
    let m1_p: Vec<Ext3> = m1_star.iter().zip(&m1).map(|(&s, &x)| s + lambda * x).collect();
    let r1_p: Vec<Ext3> = r1_star.iter().zip(&r1).map(|(&s, &x)| s + lambda * x).collect();
    let mut opened_star = Vec::with_capacity(n_queries * 2);
    let mut opened_folded = Vec::with_capacity(n_queries * 2);
    for &p in &pos {
        let mp = code.mask_position(&mask_code, p);
        opened_star.push(code.symbol_at_ext3(p, &m0_star, &r0_star));
        opened_star.push(mask_code.symbol_at_ext3(mp, &m1_star, &r1_star));
        opened_folded.push(code.symbol_at_ext3(p, &msg, &tail));
        opened_folded.push(mask_code.symbol_at_ext3(mp, &m1, &r1));
    }
    let base_in = BaseVerifyInput {
        main_code: code,
        mask_code,
        c_main: &c_main,
        d_mask: &[&d_mask],
        target,
        target_star,
        lambda,
        m_prime: &[&m0_p, &m1_p],
        r_prime: &[&r0_p, &r1_p],
        positions: &pos,
        opened_star: &opened_star,
        opened_folded: &opened_folded,
    };
    let ms_bv_1t = time_ms(|| {
        for _ in 0..iters {
            assert!(black_box(verify_base_case(&base_in)));
        }
    }) / iters as f64;
    let ms_bv_16t = time_ms(|| {
        for _ in 0..iters {
            assert!(black_box(verify_base_case_parallel(&base_in, 16)));
        }
    }) / iters as f64;
    println!(
        "[IOP verify_base_case 2048q (2r)]  1T: {:7.3} ms | 16T: {:7.3} ms",
        ms_bv_1t,
        ms_bv_16t
    );

    // 2. IOP FOLD Table Fold (2^14 Ext3 elements, 14 rounds) 1T
    let k = 14usize;
    let n = 1usize << k;
    let mut rng2 = 0xCAFE_BABEu64;
    let orig: Vec<Ext3> = (0..n).map(|_| det_ext3(&mut rng2)).collect();
    let g: Vec<Ext3> = (0..k).map(|_| det_ext3(&mut rng2)).collect();
    let fold_iters = 50usize;
    let ms_fold = time_ms(|| {
        for _ in 0..fold_iters {
            let out = fold_low(orig.clone(), &g);
            sink ^= black_box(out[0].c[0].value());
        }
    }) / fold_iters as f64;
    println!(
        "[IOP FOLD 2^14 Ext3 (14 rounds)]  1T  : {:7.3} ms ({:7.1} us)",
        ms_fold,
        ms_fold * 1000.0
    );

    // 3. FoldVerifierRounds (14 rounds)
    let rounds: Vec<(Ext3, Ext3)> = (0..k).map(|_| (det_ext3(&mut rng2), det_ext3(&mut rng2))).collect();
    let fvr_iters = 500_000usize;
    let ms_fvr = time_ms(|| {
        for _ in 0..fvr_iters {
            let mut v = FoldVerifierRounds::new(Ext3::ONE, Ext3::ONE, Ext3::ONE);
            let c = v.verify_rounds(&rounds, &g).unwrap();
            sink ^= black_box(c.c[0].value());
        }
    });
    println!(
        "[IOP FoldVerifierRounds (14r)]    1T  : {:7.3} us/proof ({:6.1} ns/proof)",
        (ms_fvr * 1e3) / fvr_iters as f64,
        (ms_fvr * 1e6) / fvr_iters as f64
    );
    black_box(sink);
}

fn bench_checkpoint_pki_receipt() {
    // 1. KVPRV001 parse + 4-turn checkpoint chain verification (L=4, dkv=128, P=4 -> 8KB KV payload)
    let (l, dkv, p) = (4u32, 128u32, 4u32);
    let n = (l * dkv * p) as usize;
    let k_vec: Vec<i16> = (0..n).map(|i| (((i * 137) % 1000) as i16) - 500).collect();
    let v_vec: Vec<i16> = (0..n).map(|i| (((i * 251) % 1000) as i16) - 500).collect();
    let (wire, h_kv) = serialize_kv_checkpoint(l, dkv, p, &k_vec, &v_vec).expect("serialize");
    let _ = kv_state_hash(l, dkv, p, &k_vec, &v_vec);
    let h0 = Blake2b256::digest(b"turn-0");
    let h1 = Blake2b256::digest(b"turn-1");
    let h2 = Blake2b256::digest(b"turn-2");
    let turns = [
        TurnChainBinding {
            pos_offset: 0,
            new_tokens: 1,
            first_bind: kv_pack_first_bind(0, &[0u8; 32]),
            second_bind: kv_pack_second_bind(&h0),
        },
        TurnChainBinding {
            pos_offset: 1,
            new_tokens: 1,
            first_bind: kv_pack_first_bind(1, &h0),
            second_bind: kv_pack_second_bind(&h1),
        },
        TurnChainBinding {
            pos_offset: 2,
            new_tokens: 1,
            first_bind: kv_pack_first_bind(2, &h1),
            second_bind: kv_pack_second_bind(&h2),
        },
        TurnChainBinding {
            pos_offset: 3,
            new_tokens: 1,
            first_bind: kv_pack_first_bind(3, &h2),
            second_bind: kv_pack_second_bind(&h_kv),
        },
    ];
    let cp_iters = 20_000usize;
    let ms_cp = time_ms(|| {
        for _ in 0..cp_iters {
            let parsed = parse_kv_checkpoint(&wire).expect("parse");
            assert!(black_box(verify_kv_turn_chain(&turns, Some(&parsed)).is_ok()));
        }
    });
    println!(
        "[KVPRV001 parse+4-turn chain]     1T  : {:7.3} us/chain ({:6.3} us/turn)",
        (ms_cp * 1e3) / cp_iters as f64,
        (ms_cp * 1e3) / (cp_iters * 4) as f64
    );

    // 2. 2-tier PQ PKI Trust Chain (Root CA -> ProviderCert -> ModelManifest) + InputReceipt
    let json = include_str!("../tests/python_diff_vectors.json");
    let ca_id = json_str_field(json, "ca_id");
    let ca_pubkey = json_str_field(json, "ca_pubkey");
    let policy_hash = json_str_field(json, "policy_hash");

    let cert_obj = json_object_slice(json, "cert");
    let cert = ProviderCert {
        ca_id: json_str_field(cert_obj, "ca_id"),
        provider_id: json_str_field(cert_obj, "provider_id"),
        provider_pq_pubkey: json_str_field(cert_obj, "provider_pq_pubkey"),
        valid_from: json_str_field(cert_obj, "valid_from"),
        valid_until: json_str_field(cert_obj, "valid_until"),
        ca_signature: json_str_field(cert_obj, "ca_signature"),
        sig_scheme: json_str_field(cert_obj, "sig_scheme"),
    };

    let man_obj = json_object_slice(json, "manifest");
    let manifest = ModelManifest {
        model_id: json_str_field(man_obj, "model_id"),
        weight_merkle_root: json_str_field(man_obj, "weight_merkle_root"),
        policy_hash: json_str_field(man_obj, "policy_hash"),
        provider_id: json_str_field(man_obj, "provider_id"),
        provider_signature: json_str_field(man_obj, "provider_signature"),
        issued_at: json_str_field(man_obj, "issued_at"),
        sig_scheme: json_str_field(man_obj, "sig_scheme"),
    };

    let mut store = RootCATrustStore::new();
    store.add_root_ca(&ca_id, &ca_pubkey).expect("add root");
    let now_ok = parse_utc_iso8601("2026-06-15T12:31:00Z").expect("ts");

    let pki_iters = 500usize;
    let ms_pki = time_ms(|| {
        for _ in 0..pki_iters {
            assert!(black_box(
                verify_trust_chain(
                    &cert,
                    &manifest,
                    &store,
                    now_ok,
                    Some("qwen2.5-7b-int16"),
                    Some(&policy_hash)
                )
                .is_ok()
            ));
        }
    });
    println!(
        "[2-tier PQ PKI Trust Chain]       1T  : {:7.1} us/chain ({:6.3} ms/chain)",
        (ms_pki * 1e3) / pki_iters as f64,
        ms_pki / pki_iters as f64
    );

    // 3. InputReceipt verification (pq_hash_sig & blake2b_mac)
    let tool_pubkey = json_str_field(json, "tool_pubkey");
    let mac_key = b"kv-prove-test-mac-key-32-bytes!!";
    let prev_seal = "e2abf892388f78d269801be659e76a4ed50cd2b8f8c37e8dd4664ae5039eec0e";
    let expected_args_hash =
        hash_tool_args_from_canonical_json("calculator", r#"{"expr":"21 * 2"}"#);
    let result_bytes = b"42";

    let pq_obj = json_object_slice(json, "rcpt_pq");
    let rcpt_pq = InputReceipt {
        turn_id: json_u64_field(pq_obj, "turn_id"),
        prev_turn_seal: json_str_field(pq_obj, "prev_turn_seal"),
        tool_name: json_str_field(pq_obj, "tool_name"),
        args_hash: json_str_field(pq_obj, "args_hash"),
        result_hash: json_str_field(pq_obj, "result_hash"),
        signer_id: json_str_field(pq_obj, "signer_id"),
        mac: json_str_field(pq_obj, "mac"),
        auth_mode: json_str_field(pq_obj, "auth_mode"),
        signature_hex: json_str_field(pq_obj, "signature_hex"),
        signer_pubkey_hex: json_str_field(pq_obj, "signer_pubkey_hex"),
    };

    let rcpt_iters = 1_000usize;
    let ms_rcpt_pq = time_ms(|| {
        for _ in 0..rcpt_iters {
            assert!(black_box(
                verify_input_receipt(
                    &rcpt_pq,
                    2,
                    prev_seal,
                    "calculator",
                    &expected_args_hash,
                    result_bytes,
                    None,
                    Some(&tool_pubkey)
                )
                .is_ok()
            ));
        }
    });
    println!(
        "[InputReceipt (pq_hash_sig)]      1T  : {:7.1} us/turn",
        (ms_rcpt_pq * 1e3) / rcpt_iters as f64
    );

    let mac_obj = json_object_slice(json, "rcpt_mac");
    let rcpt_mac = InputReceipt {
        turn_id: json_u64_field(mac_obj, "turn_id"),
        prev_turn_seal: json_str_field(mac_obj, "prev_turn_seal"),
        tool_name: json_str_field(mac_obj, "tool_name"),
        args_hash: json_str_field(mac_obj, "args_hash"),
        result_hash: json_str_field(mac_obj, "result_hash"),
        signer_id: json_str_field(mac_obj, "signer_id"),
        mac: json_str_field(mac_obj, "mac"),
        auth_mode: json_str_field(mac_obj, "auth_mode"),
        signature_hex: json_str_field(mac_obj, "signature_hex"),
        signer_pubkey_hex: json_str_field(mac_obj, "signer_pubkey_hex"),
    };
    let mac_iters = 100_000usize;
    let ms_rcpt_mac = time_ms(|| {
        for _ in 0..mac_iters {
            assert!(black_box(
                verify_input_receipt(
                    &rcpt_mac,
                    1,
                    prev_seal,
                    "calculator",
                    &expected_args_hash,
                    result_bytes,
                    Some(mac_key),
                    None
                )
                .is_ok()
            ));
        }
    });
    println!(
        "[InputReceipt (blake2b_mac)]      1T  : {:7.3} us/turn",
        (ms_rcpt_mac * 1e3) / mac_iters as f64
    );
}

fn bench_chain_opening_frame() {
    // 1. Chain::draw_words (262,144 words = 2 MB) 1T & 16T
    let mut params = [0u8; 32];
    for i in 0..8 {
        let w = 0x1111_1111u32 * (i as u32 + 1);
        params[4 * i..4 * i + 4].copy_from_slice(&w.to_le_bytes());
    }
    let q = FirstQuery {
        label: LABEL_FIRST_CHAIN,
        parameters: params,
        statement: b"bench".to_vec(),
        record: Vec::new(),
        salted: false,
        salt_in_proof: false,
        salt: [0u8; 32],
    };
    let n_words = 262_144usize;
    let mut buf = vec![0u64; n_words];
    let iters = 20usize;
    let mut sink = 0u64;

    let ms_chain_1t = time_ms(|| {
        for _ in 0..iters {
            let mut c = Chain::new(&q);
            c.round_empty(ChainKind::Bits);
            c.draw_words(&mut buf);
            sink ^= black_box(buf[n_words - 1]);
        }
    }) / iters as f64;

    let ms_chain_16t = time_ms(|| {
        for _ in 0..iters {
            let mut c = Chain::new(&q);
            c.round_empty(ChainKind::Bits);
            c.draw_words_parallel(&mut buf, 16);
            sink ^= black_box(buf[n_words - 1]);
        }
    }) / iters as f64;

    println!(
        "[Chain::draw_words 262k (2 MB)]   1T  : {:7.3} ms ({:7.1} MB/s)",
        ms_chain_1t,
        (n_words as f64 * 8.0 / 1e6) / (ms_chain_1t / 1e3)
    );
    println!(
        "[Chain::draw_words 262k (2 MB)]   16T : {:7.3} ms ({:7.1} MB/s)",
        ms_chain_16t,
        (n_words as f64 * 8.0 / 1e6) / (ms_chain_16t / 1e3)
    );

    // 2. read_opening + check_opening (log_n=12, width=32, 256q) 1T & 16T
    let mut run_d = [0u8; 32];
    let mut par_d = [0u8; 32];
    for i in 0..8 {
        run_d[4 * i..4 * i + 4].copy_from_slice(&(0x3333_3333u32 * (i as u32 + 1)).to_le_bytes());
        par_d[4 * i..4 * i + 4].copy_from_slice(&(0x4444_4444u32 * (i as u32 + 1)).to_le_bytes());
    }
    let os = OracleTreeShape {
        log_n: 12,
        log_n_zk: 10,
        main_symbols: vec![24],
        mask_symbols: vec![8],
        tree_number: 1,
        salt_bytes: 40,
        stored: false,
        run: run_d,
        parameters: par_d,
    };
    let n_leaves = 1usize << os.log_n;
    let mut cols = vec![vec![Fp::ZERO; os.width()]; n_leaves];
    let mut salts = vec![vec![0u8; os.salt_bytes]; n_leaves];
    let mut leaves = vec![[0u8; 32]; n_leaves];
    let mut rng = 0x1234_ABCD_5678_EF01u64;
    for x in 0..n_leaves {
        for j in 0..os.width() {
            cols[x][j] = det_fp(&mut rng);
        }
        for j in 0..os.salt_bytes {
            salts[x][j] = ((x + j) & 0xFF) as u8;
        }
        leaves[x] = os.hash_leaf(x as u64, &cols[x], &salts[x]);
    }
    let tree = FlashMerkleTree::build(os.tree(), leaves);
    let root = tree.root();
    let draws: Vec<u64> = (0..256)
        .map(|i| ((i * 157 + 13) & (n_leaves - 1)) as u64)
        .collect();
    let plist = PositionList::from_draws(draws, os.log_n);
    let mut op = Opening {
        columns: Vec::new(),
        salts: Vec::new(),
        given: tree.open(&plist),
        main_width: os.main_width(),
        mask_width: os.mask_width(),
    };
    for &x in plist.all() {
        op.columns.extend_from_slice(&cols[x as usize]);
        op.salts.extend_from_slice(&salts[x as usize]);
    }
    let mut wr = Writer::new();
    write_opening(&mut wr, &os, &plist, &op);
    let wire = wr.into_bytes();

    let op_iters = 30usize;
    let ms_op_1t = time_ms(|| {
        for _ in 0..op_iters {
            let mut rd = Reader::new(&wire);
            let dec = read_opening(&mut rd, &os, &plist).expect("read");
            assert!(black_box(check_opening_parallel(
                &root, &os, &plist, &dec, None, None, 1
            )));
        }
    }) / op_iters as f64;

    let ms_op_16t = time_ms(|| {
        for _ in 0..op_iters {
            let mut rd = Reader::new(&wire);
            let dec = read_opening_parallel(&mut rd, &os, &plist, 16).expect("read");
            assert!(black_box(check_opening_parallel(
                &root, &os, &plist, &dec, None, None, 16
            )));
        }
    }) / op_iters as f64;

    println!(
        "[Opening read+check 4k/w32/256q]  1T  : {:7.3} ms ({:7.1} us)",
        ms_op_1t,
        ms_op_1t * 1000.0
    );
    println!(
        "[Opening read+check 4k/w32/256q]  16T : {:7.3} ms ({:7.1} us)",
        ms_op_16t,
        ms_op_16t * 1000.0
    );

    // 3. Proof-frame parsing (layout_read on real 27 KB examples/accepted-proof/config/layout.txt) 1T
    let layout_path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/accepted-proof/config/layout.txt"
    );
    if let Ok(layout_txt) = std::fs::read_to_string(layout_path) {
        let lay_iters = 200usize;
        let ms_lay = time_ms(|| {
            for _ in 0..lay_iters {
                let parsed = layout_read(&layout_txt).expect("layout_read");
                sink ^= black_box((parsed.blocks.len() + parsed.groups.len()) as u64);
            }
        }) / lay_iters as f64;
        println!(
            "[Frame layout_read (27 KB real)]  1T  : {:7.3} ms ({:7.1} us)",
            ms_lay,
            ms_lay * 1000.0
        );
    }
    black_box(sink);
}

fn bench_phase3_kv_lsm_and_plan() {
    // 1. KVPRV002 8-Turn Binary LSM Verification (L=2, dkv=16, 2 tok/turn, q=4, 8 turns) 1T & 16T
    let (l, dkv, tok_per_turn, q, num_turns) = (2u32, 16u32, 2u32, 4u32, 8u32);
    let base_seed: [u8; 32] = [
        0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99, 0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff,
        0x01, 0x10, 0x20, 0x30, 0x40, 0x50, 0x60, 0x70, 0x80, 0x90, 0xa0, 0xb0, 0xc0, 0xd0, 0xe0,
        0xf0, 0x02,
    ];

    struct TurnArtifacts {
        pref: Option<(Vec<Ext3>, Vec<Ext3>, KvBlindedPrefEvalProof)>,
        new_blk_pub: KvBlindedBlockDesc,
        out_proof: KvOutAlgebraicProof,
        merges: Vec<KvLsmMergeProof>,
    }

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
    let init_ckpt = prover_ckpt.clone();
    let mut prover_lsm_tr = KvTranscript::new("kv-test-lsm-8turns");
    let mut turns_art: Vec<TurnArtifacts> = Vec::with_capacity(num_turns as usize);

    for turn in 0..num_turns {
        let p_in = turn * tok_per_turn;
        let pref = if p_in > 0 {
            let mut qtr = KvTranscript::new("kv-test-query");
            qtr.absorb_u64("turn", turn as u64);
            let tok_w: Vec<Ext3> = (0..p_in).map(|_| qtr.challenge_ext3("tokW")).collect();
            let gc_w: Vec<Ext3> = (0..dkv).map(|_| qtr.challenge_ext3("gcW")).collect();
            let mut warm_copy = warm_blocks.clone();
            let pe_k =
                kv_blinded_prove_pref_eval(&mut warm_copy, 0, false, &tok_w, &gc_w).unwrap();
            Some((tok_w, gc_w, pe_k))
        } else {
            None
        };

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
        .unwrap();
        let merges = kv_lsm_append_and_reblind(
            &mut prover_lsm_tr,
            &mut warm_blocks,
            &mut prover_ckpt,
            new_blk,
            &base_seed,
            true,
        )
        .unwrap();
        turns_art.push(TurnArtifacts {
            pref,
            new_blk_pub,
            out_proof,
            merges,
        });
    }

    let verify_one_session = || -> [u8; 32] {
        let mut v_ckpt = init_ckpt.clone();
        let mut v_tr = KvTranscript::new("kv-test-lsm-8turns");
        for ta in &turns_art {
            if let Some((ref tok_w, ref gc_w, ref pe_k)) = ta.pref {
                let mut pub_copy = v_ckpt.blocks.clone();
                let _ = kv_blinded_verify_pref_eval(&mut pub_copy, 0, false, tok_w, gc_w, pe_k)
                    .unwrap();
            }
            let mut nb = ta.new_blk_pub;
            kv_verify_out_algebraic_binding(
                &v_ckpt.h_kv,
                &mut nb,
                &ta.out_proof,
                Some(ta.out_proof.trace_eval_k),
                Some(ta.out_proof.trace_eval_v),
            )
            .unwrap();
            kv_lsm_verify_and_reblind(&mut v_tr, &mut v_ckpt, nb, &ta.merges, true).unwrap();
        }
        v_ckpt.h_kv
    };

    let iters = 20usize;
    let mut sink = 0u64;
    let ms_kv_1t = time_ms(|| {
        for _ in 0..iters {
            let h = verify_one_session();
            sink ^= black_box(h[0] as u64);
        }
    }) / iters as f64;

    let threads = 16usize;
    let iters_16t = 8usize;
    let acc = AtomicU64::new(0);
    let ms_kv_16t = time_ms(|| {
        for _ in 0..iters_16t {
            std::thread::scope(|s| {
                for _ in 0..threads {
                    let acc_ref = &acc;
                    let verify_ref = &verify_one_session;
                    s.spawn(move || {
                        let h = verify_ref();
                        acc_ref.fetch_xor(h[0] as u64, Ordering::Relaxed);
                    });
                }
            });
        }
    }) / (iters_16t * threads) as f64;
    sink ^= black_box(acc.load(Ordering::Relaxed));

    println!(
        "[KVPRV002 8-turn LSM verify]      1T  : {:7.3} ms/session ({:6.1} us/turn)",
        ms_kv_1t,
        ms_kv_1t * 1000.0 / 8.0
    );
    println!(
        "[KVPRV002 8-turn LSM verify]      16T : {:7.3} ms/session ({:6.1} us/turn, {:.2}x scaling)",
        ms_kv_16t,
        ms_kv_16t * 1000.0 / 8.0,
        ms_kv_1t / ms_kv_16t
    );

    // 2. Real examples/accepted-proof/ Plan + Key + ID + Proof Header Verification (1T & 16T)
    let base = concat!(env!("CARGO_MANIFEST_DIR"), "/../../examples/accepted-proof");
    if let (Ok(policy_bytes), Ok(layout_bytes), Ok(kl_bytes), Ok(key_bytes), Ok(proof_bytes)) = (
        std::fs::read(format!("{base}/config/policy.txt")),
        std::fs::read(format!("{base}/config/layout.txt")),
        std::fs::read(format!("{base}/config/KL.bin")),
        std::fs::read(format!("{base}/ivk/key.bin")),
        std::fs::read(format!("{base}/example.proof")),
    ) {
        let policy_str = std::str::from_utf8(&policy_bytes).unwrap();
        let layout_str = std::str::from_utf8(&layout_bytes).unwrap();

        let verify_one_plan = || -> u64 {
            let pol = parse_policy_txt(policy_str).unwrap();
            let lay = layout_read(layout_str).unwrap();
            let plan = verify_plan_accounting(&pol, &lay, 0, 8).unwrap();
            let kh = read_key_table_unproved(&mut Reader::new(&key_bytes), &plan.table_shape)
                .unwrap();
            let cfg_d = configuration_digest(&[&policy_bytes, &layout_bytes, &kl_bytes]);
            let t_name = index_name(&kh.root, &plan.table_shape, &cfg_d);
            let seeds = record_seeds(
                &t_name,
                plan.table_shape.cube_bits() as usize,
                plan.table_shape.answers as usize,
            );
            let pid = published_id(&cfg_d, &t_name, &seeds, &kh.record);
            let phdr = read_proof_header(&mut Reader::new(&proof_bytes)).unwrap();
            let fq = FirstQuery {
                label: LABEL_FIRST_CHAIN,
                parameters: cfg_d,
                statement: t_name,
                record: Vec::new(),
                salted: true,
                salt_in_proof: true,
                salt: phdr.first_chain_salt,
            };
            let ch = Chain::new(&fq);
            (pid[0] as u64) ^ (ch.value()[0] as u64)
        };

        let p_iters = 50usize;
        let ms_plan_1t = time_ms(|| {
            for _ in 0..p_iters {
                sink ^= black_box(verify_one_plan());
            }
        }) / p_iters as f64;

        let p_iters_16t = 10usize;
        let p_acc = AtomicU64::new(0);
        let ms_plan_16t = time_ms(|| {
            for _ in 0..p_iters_16t {
                std::thread::scope(|s| {
                    for _ in 0..threads {
                        let acc_ref = &p_acc;
                        let v_ref = &verify_one_plan;
                        s.spawn(move || {
                            acc_ref.fetch_xor(v_ref(), Ordering::Relaxed);
                        });
                    }
                });
            }
        }) / (p_iters_16t * threads) as f64;
        sink ^= black_box(p_acc.load(Ordering::Relaxed));

        println!(
            "[Accepted-Proof Plan+ID+Hdr]      1T  : {:7.3} ms ({:7.1} us)",
            ms_plan_1t,
            ms_plan_1t * 1000.0
        );
        println!(
            "[Accepted-Proof Plan+ID+Hdr]      16T : {:7.3} ms ({:7.1} us, {:.2}x scaling)",
            ms_plan_16t,
            ms_plan_16t * 1000.0,
            ms_plan_1t / ms_plan_16t
        );
    }
    black_box(sink);
}

fn main() {
    println!("=== Rust kv-prove-verify Head-to-Head Benchmarks (zero-unsafe, release LTO) ===");
    bench_blake2b();
    bench_merkle();
    bench_field_and_sumcheck();
    bench_iop();
    bench_checkpoint_pki_receipt();
    bench_chain_opening_frame();
    bench_phase3_kv_lsm_and_plan();
}

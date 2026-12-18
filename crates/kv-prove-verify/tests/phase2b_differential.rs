// Copyright 2026 KV-Prove Contributors
// SPDX-License-Identifier: Apache-2.0

//! Phase 2B bit-for-bit differential tests against C++ `blocks/` + real `examples/accepted-proof/`
//! files + adversarial 1-bit tamper tests.
//!
//! Reference vectors emitted by `benches/cpp_compare.cpp --dump-vectors` compiled with
//! `-DBLK_FIELD=2 -DBLK_COUNT_HASH_CALLS=1`, `blocks/frame/tests/frame_test.cpp`, and
//! `examples/accepted-proof/{example.proof, ivk/key.bin, ID.txt, config/*}`.

use std::sync::Mutex;

use kv_prove_verify::chain::{
    hash_calls_counted, record_seeds, reset_hash_calls, search_nonce, Chain, ChainKind, Digest,
    FirstQuery, SampleSeed,
};
use kv_prove_verify::field::{Ext3, Fp, GOLDILOCKS_P};
use kv_prove_verify::frame::{
    configuration_digest, eq_plain_f, index_name, layout_read, parameter_file_digest, place_p,
    published_id, read_head, read_key_table_unproved, read_proof_header, same_place_f, tie_left,
    tie_right, IndexShape, PlaceF, Reader, ShP, Writer, LABEL_FIRST_CHAIN, RADB, SERVED_VERSION,
    TAG_KEY, TAG_PROOF,
};
use kv_prove_verify::hex_util::encode_hex;
use kv_prove_verify::opening::{
    check_opening, check_opening_parallel, opening_bytes, opening_given, read_opening,
    read_opening_parallel, write_opening, FlashMerkleTree, Opening, OracleTreeShape, PositionList,
    TreeValues,
};

/// Serialize tests that assert exact global `hash_calls_counted()` `q_V` totals.
static QV_LOCK: Mutex<()> = Mutex::new(());

fn splitmix64(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

fn det_fp(rng: &mut u64) -> Fp {
    Fp::new(splitmix64(rng) % GOLDILOCKS_P)
}

fn u32_words_to_digest(words: [u32; 8]) -> Digest {
    let mut d = [0u8; 32];
    for (i, w) in words.iter().enumerate() {
        d[4 * i..4 * i + 4].copy_from_slice(&w.to_le_bytes());
    }
    d
}

#[test]
fn diff_cpp_chain_pow_trits_and_exact_qv() {
    let _guard = QV_LOCK.lock().unwrap();
    reset_hash_calls();

    let params = u32_words_to_digest(core::array::from_fn(|i| 0x1111_1111u32 * (i as u32 + 1)));
    let salt = u32_words_to_digest(core::array::from_fn(|i| 0x2222_2222u32 * (i as u32 + 1)));
    let q = FirstQuery {
        label: LABEL_FIRST_CHAIN,
        parameters: params,
        statement: b"kv-prove-2b".to_vec(),
        record: vec![1, 2, 3, 4],
        salted: true,
        salt_in_proof: true,
        salt,
    };
    let mut c = Chain::new(&q);
    assert_eq!(
        encode_hex(c.value()),
        "d8b6e2ac282d53c99aaeab138325c00da3fc319d857bd16da61b5cdd4bf5d03d"
    );
    assert_eq!(hash_calls_counted(), 2, "q_V after FirstQuery init");

    // Round 1 (no PoW)
    let mut m1 = c.message();
    m1.push_u64(0x1122_3344_5566_7788);
    m1.push_ext3(Ext3::new(Fp::new(7), Fp::new(8), Fp::new(9)));
    c.close(m1, ChainKind::Algebraic);
    assert_eq!(
        encode_hex(c.value()),
        "6985ae479ad8ffaa92875f41166126131a4447949e5af273547e55345a3ce1ac"
    );

    let mut w1 = [0u64; 12];
    c.draw_words(&mut w1);
    assert_eq!(w1[0], 13526488931973826791);
    assert_eq!(w1[11], 349273014314286383);

    let f1 = c.draw_fp();
    let e1 = c.draw_ext3();
    let e1_nz = c.draw_ext3_nonzero();
    let p1 = c.draw_position(16);
    assert_eq!(f1.value(), 12259357199060936977);
    assert_eq!(p1, 51887);
    assert_eq!(
        e1,
        Ext3::new(
            Fp::new(14355502393984973697),
            Fp::new(8993841050040447306),
            Fp::new(926475166218059969)
        )
    );
    assert_eq!(
        e1_nz,
        Ext3::new(
            Fp::new(5412826086137819067),
            Fp::new(14734574701586173091),
            Fp::new(9070700108148094656)
        )
    );
    assert_eq!(hash_calls_counted(), 5, "q_V after Round 1");

    // Round 2 (8-bit PoW)
    let mut m2 = c.message();
    m2.push_u64(0xCAFE_BABE_DEAD_BEEF);
    let p2 = Chain::prefix(m2, ChainKind::Bits, 8);
    let nonce = search_nonce(&p2, 8, 0);
    assert_eq!(nonce, 112);

    // Adversarial PoW tamper: bad nonce must fail and leave chain state untouched
    let rho_before = *c.value();
    let rounds_before = c.rounds();
    assert!(!c.step(&p2, nonce ^ 1, 8));
    assert_eq!(*c.value(), rho_before);
    assert_eq!(c.rounds(), rounds_before);

    // Valid PoW verification & exact q_V
    reset_hash_calls();
    assert!(c.step(&p2, nonce, 8));
    assert_eq!(
        encode_hex(c.value()),
        "6df70a4e47a6f23ad9b2deebb99564cd563ef8e787ce74a2de7d7f15c67828c2"
    );
    let trits = c.draw_trits(40);
    assert_eq!(
        &trits[..16],
        &[1, 0, 0, 0, 0, -1, -1, 0, 0, -1, 0, 0, 0, 0, -1, -1]
    );
    assert_eq!(hash_calls_counted(), 2, "q_V for Round 2 PoW verify + 2 words");
}

#[test]
fn chain_draw_words_parallel_matches_serial_bit_for_bit() {
    let _guard = QV_LOCK.lock().unwrap();
    let q = FirstQuery {
        label: LABEL_FIRST_CHAIN,
        parameters: [0x5Au8; 32],
        statement: b"par-test".to_vec(),
        record: Vec::new(),
        salted: false,
        salt_in_proof: false,
        salt: [0u8; 32],
    };
    let mut c1 = Chain::new(&q);
    let mut c2 = Chain::new(&q);
    c1.round_empty(ChainKind::Bits);
    c2.round_empty(ChainKind::Bits);
    let mut out1 = vec![0u64; 4099];
    let mut out2 = vec![0u64; 4099];
    c1.draw_words(&mut out1);
    c2.draw_words_parallel(&mut out2, 16);
    assert_eq!(out1, out2);
    assert_eq!(c1.next_word(), c2.next_word());
}

#[test]
fn diff_cpp_opening_exact_qv_and_adversarial_1bit_tamper() {
    let _guard = QV_LOCK.lock().unwrap();

    let params = u32_words_to_digest(core::array::from_fn(|i| 0x1111_1111u32 * (i as u32 + 1)));
    let run = {
        let mut out = [0u8; 32];
        let hex = "6df70a4e47a6f23ad9b2deebb99564cd563ef8e787ce74a2de7d7f15c67828c2";
        for i in 0..32 {
            out[i] = u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).unwrap();
        }
        out
    };
    let os = OracleTreeShape {
        log_n: 8,
        log_n_zk: 6,
        main_symbols: vec![6],
        mask_symbols: vec![2],
        tree_number: 3,
        salt_bytes: 40,
        stored: false,
        run,
        parameters: params,
    };
    assert!(os.valid());

    let n_leaves = 1usize << os.log_n;
    let mut cols = vec![vec![Fp::ZERO; os.width()]; n_leaves];
    let mut salts = vec![vec![0u8; os.salt_bytes]; n_leaves];
    let mut leaves = vec![[0u8; 32]; n_leaves];
    let mut orng = 0x5555_AAAA_1234_5678u64;
    for x in 0..n_leaves {
        for j in 0..os.width() {
            cols[x][j] = det_fp(&mut orng);
        }
        for j in 0..os.salt_bytes {
            salts[x][j] = ((x * 31 + j * 17) & 0xFF) as u8;
        }
        leaves[x] = os.hash_leaf(x as u64, &cols[x], &salts[x]);
    }

    let tree = FlashMerkleTree::build(os.tree(), leaves);
    let root = tree.root();
    assert_eq!(
        encode_hex(&root),
        "d7dcd47be28f166aaf2e29c0d57b136407902f2cd121e413c9aace3caa3e4ff9"
    );

    let plist = PositionList::from_draws(vec![3, 17, 17, 42, 128, 255], os.log_n);
    assert_eq!(plist.len(), 5);
    assert_eq!(opening_given(&os, &plist), 26);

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
    assert_eq!(wire.len(), 1352);
    assert_eq!(wire.len(), opening_bytes(&os, &plist));

    // Verify exact q_V compression count matching C++ (35)
    reset_hash_calls();
    let mut rd = Reader::new(&wire);
    let dec = read_opening(&mut rd, &os, &plist).expect("valid opening");
    assert!(rd.at_end());
    let mut seen = TreeValues::new();
    let mut clash = false;
    assert!(check_opening(&root, &os, &plist, &dec, Some(&mut seen), Some(&mut clash)));
    assert!(!clash);
    assert_eq!(hash_calls_counted(), 35, "q_V for check_opening");

    // Parallel reader + verifier match
    let mut rd_p = Reader::new(&wire);
    let dec_p = read_opening_parallel(&mut rd_p, &os, &plist, 8).expect("parallel read");
    assert_eq!(dec_p, dec);
    assert!(check_opening_parallel(&root, &os, &plist, &dec_p, None, None, 8));

    // Adversarial 1-bit tamper test across EVERY byte of the 1,352-byte opening!
    for byte_idx in 0..wire.len() {
        let mut tampered = wire.clone();
        tampered[byte_idx] ^= 0x01;
        let mut r = Reader::new(&tampered);
        let ok = match read_opening(&mut r, &os, &plist) {
            Some(o) => check_opening(&root, &os, &plist, &o, None, None),
            None => false,
        };
        assert!(!ok, "1-bit flip at byte {byte_idx} MUST be rejected");
    }

    // Non-canonical Fp (>= GOLDILOCKS_P) must be rejected by read_opening
    let mut bad_fp = wire.clone();
    bad_fp[0..8].copy_from_slice(&GOLDILOCKS_P.to_le_bytes());
    let mut r_bad = Reader::new(&bad_fp);
    assert!(read_opening(&mut r_bad, &os, &plist).is_none());
    assert!(!r_bad.ok());

    // Cross-opening TreeValues clash detection
    let mut bad_op = dec.clone();
    bad_op.given[0][0] ^= 0x80;
    let mut clash2 = false;
    assert!(!check_opening(
        &root,
        &os,
        &plist,
        &bad_op,
        Some(&mut seen),
        Some(&mut clash2)
    ));
    assert!(clash2, "conflicting sibling digest under same root must flag clash");
}

#[test]
fn diff_cpp_frame_test_published_id_vectors() {
    let _guard = QV_LOCK.lock().unwrap();
    // Golden vectors directly from `blocks/frame/tests/frame_test.cpp` lines 296-311!
    let config = configuration_digest(&[b"toy\n"]);
    assert_eq!(
        encode_hex(&config),
        "e7b508817ead50bb3f386f68d442b114119e93e8ef2b14a7d70190075348db5f"
    );
    let mut root = [0u8; 32];
    for i in 0..32 {
        root[i] = ((13 * i + 4) % 251) as u8;
    }
    let shape = IndexShape {
        log_n: 10,
        ell: 512,
        r: 40,
        v: 9,
        answers: 1,
        salt_bytes: 40,
    };
    let name = index_name(&root, &shape, &config);
    assert_eq!(name.len(), 112);

    let id_empty = published_id(&config, &name, &[], &[]);
    assert_eq!(
        encode_hex(&id_empty),
        "80d59c8b07aaa71829c9765057082a108618402daf661caf2c390c09dfafddd3"
    );

    let seed = SampleSeed {
        z: vec![
            Ext3::new(Fp::new(7), Fp::new(8), Fp::new(9)),
            Ext3::new(Fp::new(10), Fp::new(11), Fp::new(12)),
        ],
        beta: Ext3::new(Fp::new(13), Fp::new(14), Fp::new(15)),
    };
    let ans = vec![
        Ext3::new(Fp::new(1), Fp::new(2), Fp::new(3)),
        Ext3::new(Fp::new(4), Fp::new(5), Fp::new(6)),
    ];
    let id_full = published_id(&config, &name, &[seed], &ans);
    assert_eq!(
        encode_hex(&id_full),
        "4fb918a30faa7643cf8e6bc431c6643d7b5b4cc298dd0531cc0206bb4f756a0b"
    );

    // Distinctness checks matching frame_test.cpp
    assert_ne!(
        configuration_digest(&[b"ab", b"c"]),
        configuration_digest(&[b"a", b"bc"])
    );
    assert_ne!(
        configuration_digest(&[b"ab"]),
        parameter_file_digest(b"ab")
    );
}

#[test]
fn real_accepted_proof_header_layout_key_and_commitment_id() {
    let _guard = QV_LOCK.lock().unwrap();
    let base = concat!(env!("CARGO_MANIFEST_DIR"), "/../../examples/accepted-proof");

    // 1. Real example.proof (4.1 MB): header ("CPPF" | "H821" | entry=0) + 32-byte first-chain salt
    let proof_bytes = std::fs::read(format!("{base}/example.proof")).expect("read example.proof");
    let mut pr = Reader::new(&proof_bytes);
    let hdr = read_proof_header(&mut pr).expect("valid example.proof header");
    assert_eq!(hdr.entry, 0);
    assert_eq!(
        &encode_hex(&hdr.first_chain_salt)[..16],
        "c0f94ed1108d55a8"
    );

    // Adversarial 1-bit flips on proof header tag and version
    let mut bad_tag = proof_bytes[..64].to_vec();
    bad_tag[0] ^= 1;
    assert_eq!(
        read_proof_header(&mut Reader::new(&bad_tag)),
        Err("file-of-another-kind")
    );
    let mut bad_ver = proof_bytes[..64].to_vec();
    bad_ver[7] ^= 1;
    assert_eq!(
        read_proof_header(&mut Reader::new(&bad_ver)),
        Err("version-unknown")
    );

    // 2. Real config/layout.txt (27 KB): parse all subproof segment groups & array blocks
    let policy_bytes = std::fs::read(format!("{base}/config/policy.txt")).expect("policy.txt");
    let layout_bytes = std::fs::read(format!("{base}/config/layout.txt")).expect("layout.txt");
    let kl_bytes = std::fs::read(format!("{base}/config/KL.bin")).expect("KL.bin");
    let layout_str = core::str::from_utf8(&layout_bytes).expect("utf8 layout");
    let parsed_layout = layout_read(layout_str).expect("valid layout.txt");
    assert!(!parsed_layout.groups.is_empty());
    assert!(!parsed_layout.blocks.is_empty());
    assert_eq!(parsed_layout.groups[0].cls, b'N');
    assert_eq!(parsed_layout.groups[0].rows, 61);

    // 3. Real ivk/key.bin + config/* -> configuration_digest -> index_name -> record_seeds -> published_id == ID.txt!
    let key_bytes = std::fs::read(format!("{base}/ivk/key.bin")).expect("key.bin");
    let expected_id = std::fs::read_to_string(format!("{base}/ID.txt"))
        .expect("ID.txt")
        .trim()
        .to_string();

    // From examples/accepted-proof/config/policy.txt:
    //   table 8 23 524288 65535 0 11   (v=8, log_n=23, ell=524288, r=65535), answers=1, salt=40
    let table_shape = IndexShape {
        log_n: 23,
        ell: 524288,
        r: 65535,
        v: 8,
        answers: 1,
        salt_bytes: 40,
    };
    let mut kr = Reader::new(&key_bytes);
    let key_hdr = read_key_table_unproved(&mut kr, &table_shape).expect("valid key.bin table");
    assert_eq!(key_hdr.record.len(), 256);

    let config_digest = configuration_digest(&[&policy_bytes, &layout_bytes, &kl_bytes]);
    let t_name = index_name(&key_hdr.root, &table_shape, &config_digest);
    let seeds = record_seeds(&t_name, table_shape.cube_bits() as usize, table_shape.answers as usize);
    let computed_id = published_id(&config_digest, &t_name, &seeds, &key_hdr.record);
    assert_eq!(
        encode_hex(&computed_id),
        expected_id,
        "computed published_id MUST match examples/accepted-proof/ID.txt bit-for-bit!"
    );

    // Tamper 1 bit in key.bin root -> published_id MUST change
    let mut tampered_key = key_bytes[..128].to_vec();
    tampered_key[8] ^= 1;
    let mut tkr = Reader::new(&tampered_key);
    assert!(read_head(&mut tkr, TAG_KEY).is_ok());
    let bad_root = tkr.get_digest().unwrap();
    let bad_name = index_name(&bad_root, &table_shape, &config_digest);
    let bad_seeds = record_seeds(&bad_name, table_shape.cube_bits() as usize, table_shape.answers as usize);
    let bad_id = published_id(&config_digest, &bad_name, &bad_seeds, &key_hdr.record);
    assert_ne!(encode_hex(&bad_id), expected_id);

    let _ = (SERVED_VERSION, TAG_PROOF);
}

#[test]
fn smallness_packing_place_and_tie_identities() {
    // Verify tie_left / tie_right algebraic identity:
    //   sum_{r=0..m-1, c=0..k-1} wl[r] * gam[c] * X[r, c]
    //   == sum_{iS=0..mS-1, c=0..k-1} (rows[iS/J] * lo[iS%J]) * gam[c] * packed[iS, c]
    // where packed[iS, c] = sum_{l=0..2} X[3*iS + l, c] * B^l (B = RADB = 2^20).
    let mut rng = 0x7777_8888_9999_AAAAu64;
    for &(m, k, j) in &[(7u64, 5u64, 1u64), (11u64, 4u64, 2u64)] {
        let m_s = (m + 2) / 3;
        let rr = (m_s + j - 1) / j;
        let sh = ShP {
            m,
            k,
            m_s,
            j,
            r: rr,
            rr,
            ..ShP::default()
        };
        let rows: Vec<Ext3> = (0..rr)
            .map(|_| Ext3::new(det_fp(&mut rng), det_fp(&mut rng), det_fp(&mut rng)))
            .collect();
        let lo: Vec<Ext3> = if j == 1 {
            vec![Ext3::ONE]
        } else {
            (0..j)
                .map(|_| Ext3::new(det_fp(&mut rng), det_fp(&mut rng), det_fp(&mut rng)))
                .collect()
        };
        let gam: Vec<Ext3> = (0..k)
            .map(|_| Ext3::new(det_fp(&mut rng), det_fp(&mut rng), det_fp(&mut rng)))
            .collect();

        let wl = tie_left(&sh, &rows, &lo).expect("tie_left");
        let wr = tie_right(&sh, &lo, &gam).expect("tie_right");

        // Random cell matrix X[m][k]
        let mut x_mat = vec![vec![Fp::ZERO; k as usize]; m as usize];
        for r in 0..m as usize {
            for c in 0..k as usize {
                x_mat[r][c] = Fp::new((splitmix64(&mut rng) % 1000) as u64);
            }
        }

        // LHS: sum_{r, c} wl[r] * gam[c] * X[r][c]
        let mut lhs = Ext3::ZERO;
        for r in 0..m as usize {
            for c in 0..k as usize {
                lhs += (wl[r] * gam[c]).mul_fp(x_mat[r][c]);
            }
        }

        // RHS using tree row packing and place_p + wr
        let mut rhs = Ext3::ZERO;
        for i_s in 0..m_s {
            for c in 0..k {
                let mut packed = Fp::ZERO;
                let mut sc = 1u64;
                for l in 0..3u64 {
                    let r_idx = 3 * i_s + l;
                    if r_idx < m {
                        packed += x_mat[r_idx as usize][c as usize] * Fp::new(sc);
                    }
                    sc *= RADB;
                }
                let pl = place_p(&sh, i_s, c);
                rhs += (rows[pl.row as usize] * wr[pl.place as usize]).mul_fp(packed);
            }
        }
        assert_eq!(lhs, rhs, "tie_left / tie_right packing identity failed for j={j}");
    }

    // PlaceF agreement & mismatch diagnostics
    let p_ok = PlaceF {
        owner: 1,
        root_index: 0,
        sh: ShP { m: 9, k: 4, m_s: 3, j: 1, rr: 3, ..ShP::default() },
        have_shape: true,
        col0: 0,
        k: 4,
        m: 9,
        have_matrix: true,
        hb: 108,
        m_s: 3,
        lanes: 3,
        pad_rows: 3,
        j: 1,
        cap_k: 4,
        off: 0,
        w: 2,
    };
    assert!(p_ok.whole());
    assert_eq!(same_place_f(&p_ok, &p_ok), Ok(()));
    let mut p_bad = p_ok;
    p_bad.owner = 2;
    assert_eq!(same_place_f(&p_ok, &p_bad), Err("P0"));
    p_bad = p_ok;
    p_bad.hb = 100;
    assert_eq!(same_place_f(&p_ok, &p_bad), Err("P6"));

    // eq_plain_f sums to 1 over the Boolean hypercube {0, 1}^n
    let z = [
        Ext3::new(Fp::new(3), Fp::new(5), Fp::new(7)),
        Ext3::new(Fp::new(11), Fp::new(13), Fp::new(17)),
        Ext3::new(Fp::new(19), Fp::new(23), Fp::new(29)),
    ];
    let mut sum = Ext3::ZERO;
    for idx in 0..8u64 {
        sum += eq_plain_f(&z, idx);
    }
    assert_eq!(sum, Ext3::ONE);
}

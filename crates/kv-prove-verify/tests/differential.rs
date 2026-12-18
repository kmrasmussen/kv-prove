// Copyright 2026 KV-Prove Contributors
// SPDX-License-Identifier: Apache-2.0

//! Differential & Adversarial Tamper Test Suite for `kv-prove-verify` (Phase 1).
//!
//! Verifies 100% bit-for-bit parity across:
//! 1. NVIDIA L4 CUDA (`prover/tests/cuda_lean_diff_vectors.cu`) <-> Lean 4 (`KVProve/DiffTest.lean`) <-> Rust
//! 2. C++ (`blocks/frame/kv_checkpoint.h`) <-> Python <-> Rust (`KVPRV001` & `FirstQuery`/`SecondChain`)
//! 3. Python (`kv-prove/harness/pq_pki.py`, `tools.py`, `crypto_pq_sig.py`) <-> Rust (2-tier PQ PKI & InputReceipts)
//! 4. 100% rejection on adversarial 1-bit flip tamper vectors across every primitive.

use kv_prove_verify::blake2b::Blake2b256;
use kv_prove_verify::checkpoint::{
    format_hex32, kv_pack_first_bind, kv_pack_second_bind, kv_state_hash, kv_unpack_first_bind,
    parse_kv_checkpoint, serialize_kv_checkpoint, verify_kv_turn_chain, CheckpointError,
    TurnChainBinding,
};
use kv_prove_verify::field::{
    eval_mle, sumcheck_round_poly, verify_sumcheck, Ext3, Fp, RoundPoly, GOLDILOCKS_P,
};
use kv_prove_verify::hex_util::{decode_hex32, encode_hex};
use kv_prove_verify::merkle::{
    merkle_hash_leaf, merkle_hash_node, verify_merkle_multiproof, verify_merkle_path, MerklePath,
    MerkleTree,
};
use kv_prove_verify::pki::{
    parse_utc_iso8601, verify_provider_manifest, verify_trust_chain, ModelManifest, PkiError,
    ProviderCert, ProviderManifest, RootCATrustStore,
};
use kv_prove_verify::pq_sig::PQ_SIG_SCHEME_NAME;
use kv_prove_verify::receipt::{
    hash_result_bytes, hash_tool_args_from_canonical_json, verify_input_receipt, InputReceipt,
    ReceiptError, AUTH_MODE_BLAKE2B_MAC,
};
use kv_prove_verify::transcript::Transcript;

const PYTHON_VECTORS_JSON: &str = include_str!("python_diff_vectors.json");

/// Minimal zero-dependency helper to extract `"key": "value"` from a JSON object slice.
fn json_str_field(json: &str, key: &str) -> String {
    let needle = format!("\"{key}\": \"");
    let start = json
        .find(&needle)
        .unwrap_or_else(|| panic!("missing JSON key {key}"))
        + needle.len();
    let rest = &json[start..];
    let end = rest.find('"').expect("unterminated JSON string");
    rest[..end].to_string()
}

fn json_u64_field(json: &str, key: &str) -> u64 {
    let needle = format!("\"{key}\": ");
    let start = json
        .find(&needle)
        .unwrap_or_else(|| panic!("missing JSON key {key}"))
        + needle.len();
    let rest = &json[start..];
    let end = rest
        .find(|c: char| !c.is_ascii_digit())
        .unwrap_or(rest.len());
    rest[..end].parse::<u64>().expect("valid u64")
}

fn json_object_slice<'a>(json: &'a str, key: &str) -> &'a str {
    let needle = format!("\"{key}\": {{");
    let start = json
        .find(&needle)
        .unwrap_or_else(|| panic!("missing JSON object {key}"))
        + needle.len()
        - 1;
    let rest = &json[start..];
    let end = rest.find('}').expect("unterminated JSON object") + 1;
    &rest[..end]
}

/// Flip bit 0 of the first hex byte in a lowercase hex string.
fn flip_first_hex_bit(hex: &str) -> String {
    let mut bytes = kv_prove_verify::hex_util::decode_hex(hex).expect("valid hex");
    bytes[0] ^= 1;
    encode_hex(&bytes)
}

// ============================================================================
// 1. CUDA L4 (sm_89) <-> Lean 4 <-> Rust: Goldilocks Fp (8 vectors x 3 ops)
// ============================================================================

#[test]
fn diff_l4_goldilocks_fp_exact() {
    let vectors: [(u64, u64, u64, u64, u64); 8] = [
        (0, 0, 0, 0, 0),
        (1, 18446744069414584320, 0, 2, 18446744069414584320),
        (18446744069414584320, 18446744069414584320, 18446744069414584319, 0, 1),
        (18446744069414584319, 5, 3, 18446744069414584314, 18446744069414584311),
        (4294967296, 4294967296, 8589934592, 0, 4294967295),
        (4294967295, 18446744069414584320, 4294967294, 4294967296, 18446744065119617026),
        (1311768467463790321, 1147797409030816545, 2459565876494606866, 163971058432973776, 16112889333931638479),
        (18364758544493064720, 81985529216486895, 4294967294, 18282773015276577825, 14965091924900821934),
    ];

    for (idx, (a, b, exp_add, exp_sub, exp_mul)) in vectors.iter().enumerate() {
        let fa = Fp::new(*a);
        let fb = Fp::new(*b);
        assert_eq!((fa + fb).value(), *exp_add, "fp[{idx}].add");
        assert_eq!((fa - fb).value(), *exp_sub, "fp[{idx}].sub");
        assert_eq!((fa * fb).value(), *exp_mul, "fp[{idx}].mul");
        if !fa.is_zero() {
            assert_eq!(fa * fa.inv(), Fp::ONE, "fp[{idx}].inv");
        }
    }

    // Negative control: 1-bit flip in Fp mul output rejected
    let v = vectors[6];
    assert_ne!((Fp::new(v.0) * Fp::new(v.1)).value(), v.4 ^ 1);

    // Canonical decoding rejects >= p
    assert!(Fp::from_le_bytes_canonical(GOLDILOCKS_P.to_le_bytes()).is_none());
    assert!(Fp::from_le_bytes_canonical(u64::MAX.to_le_bytes()).is_none());
    assert_eq!(
        Fp::from_le_bytes_canonical((GOLDILOCKS_P - 1).to_le_bytes()),
        Some(Fp::new(GOLDILOCKS_P - 1))
    );
}

// ============================================================================
// 2. CUDA L4 (sm_89) <-> Lean 4 <-> Rust: Cubic Extension Ext3 (4 vectors x 2 ops)
// ============================================================================

fn l4_ext3_challenges() -> [Ext3; 4] {
    [
        Ext3::from_u64s(10, 11, 12),
        Ext3::from_u64s(18446744069414584320, 1, 18446744069414584319),
        Ext3::from_u64s(6148914691236517205, 12297829382473034410, 3689348814741910323),
        Ext3::from_u64s(2, 3, 5),
    ]
}

#[test]
fn diff_l4_ext3_exact() {
    let vectors: [(Ext3, Ext3, Ext3, Ext3, Ext3); 4] = [
        (
            Ext3::from_u64s(1, 2, 3),
            Ext3::from_u64s(4, 5, 6),
            Ext3::from_u64s(10, 11, 12),
            Ext3::from_u64s(58, 49, 28),
            Ext3::from_u64s(169, 137, 102),
        ),
        (
            Ext3::from_u64s(18446744069414584320, 18446744069414584319, 18446744069414584318),
            Ext3::from_u64s(7, 8, 9),
            Ext3::from_u64s(18446744069414584320, 1, 18446744069414584319),
            Ext3::from_u64s(18446744069414584230, 18446744069414584245, 18446744069414584275),
            Ext3::from_u64s(18446744069414584296, 18446744069414584269, 18446744069414584300),
        ),
        (
            Ext3::from_u64s(1311768467463790321, 2541551405711093505, 3771334343958392850),
            Ext3::from_u64s(18364758544493064720, 17134975606245761295, 15905192667998458110),
            Ext3::from_u64s(6148914691236517205, 12297829382473034410, 3689348814741910323),
            Ext3::from_u64s(1038446762092634394, 1322666758385613924, 5214259915819573615),
            Ext3::from_u64s(3689375901562080832, 4509212531273241135, 10904082863525516843),
        ),
        (
            Ext3::from_u64s(4294967296, 4294967295, 16045690984503098046),
            Ext3::from_u64s(18446744069414584320, 0, 1),
            Ext3::from_u64s(2, 3, 5),
            Ext3::from_u64s(4294967294, 13644637895296644476, 2401053089206453571),
            Ext3::from_u64s(14406318462224277408, 5563786762520409253, 2401053050551747907),
        ),
    ];

    for (idx, (a, b, g, exp_mul, exp_fold)) in vectors.iter().enumerate() {
        assert_eq!(*a * *b, *exp_mul, "ext3[{idx}].mul");
        assert_eq!(Ext3::fold_pair(*a, *b, *g), *exp_fold, "ext3[{idx}].fold_pair");
        assert_eq!(*a * a.inv(), Ext3::ONE, "ext3[{idx}].inv");
        let bytes = a.to_le_bytes();
        assert_eq!(Ext3::from_le_bytes_canonical(&bytes), Some(*a));
    }

    // Negative control: 1-bit flip in Ext3 fold output rejected
    let v = vectors[2];
    let tampered = Ext3::from_u64s(v.4.c[0].value() ^ 1, v.4.c[1].value(), v.4.c[2].value());
    assert_ne!(Ext3::fold_pair(v.0, v.1, v.2), tampered);
}

// ============================================================================
// 3 & 4. CUDA L4 <-> Lean 4 <-> Rust: 16-Element MLE & Sumcheck Round-0 + Full Sumcheck
// ============================================================================

#[test]
fn diff_l4_mle_and_sumcheck_exact() {
    let table_p: Vec<Ext3> = (0u64..16)
        .map(|i| Ext3::from_u64s((i + 1) * 1000003, (i + 7) * 999983, (i + 13) * 123457))
        .collect();
    let table_q: Vec<Ext3> = (0u64..16)
        .map(|i| Ext3::from_u64s((17 - i) * 7654321, (i + 3) * 111111, (29 - i) * 65537))
        .collect();
    let challenges = l4_ext3_challenges();

    // 16-element MLE matches L4 GPU bit-for-bit
    let mle = eval_mle(&table_p, &challenges);
    assert_eq!(
        mle,
        Ext3::from_u64s(8623907003754580966, 9856291699994320688, 1245378965308764367)
    );

    // 16-element Sumcheck Round-0 matches L4 GPU bit-for-bit
    let poly0 = sumcheck_round_poly(&table_p, &table_q);
    assert_eq!(
        poly0.eval(Ext3::ZERO),
        Ext3::from_u64s(3962295973488840, 7430809745247936, 1577585313933288)
    );
    assert_eq!(
        poly0.eval(Ext3::ONE),
        Ext3::from_u64s(4037674590050688, 7141660488875376, 1523464807926096)
    );
    assert_eq!(
        poly0.eval(Ext3::from_fp(Fp::new(2))),
        Ext3::from_u64s(3988925512640520, 6731563047766368, 1454953780427784)
    );

    // Full 4-round sumcheck prove & verify + tamper test
    let claimed_sum: Ext3 = table_p
        .iter()
        .zip(table_q.iter())
        .fold(Ext3::ZERO, |acc, (&a, &b)| acc + a * b);
    let mut cur_a = table_p.clone();
    let mut cur_b = table_q.clone();
    let mut tr_prover = Transcript::init("Rust-Sumcheck-Test");
    let mut rounds: Vec<RoundPoly> = Vec::new();
    for _ in 0..4 {
        let poly = sumcheck_round_poly(&cur_a, &cur_b);
        rounds.push(poly);
        tr_prover = tr_prover.absorb_ext3("sc.c0", poly.c0);
        tr_prover = tr_prover.absorb_ext3("sc.c1", poly.c1);
        tr_prover = tr_prover.absorb_ext3("sc.c2", poly.c2);
        let (r, next_tr) = tr_prover.challenge_ext3("sc.r");
        tr_prover = next_tr;
        let half = cur_a.len() / 2;
        cur_a = (0..half).map(|j| Ext3::fold_pair(cur_a[2 * j], cur_a[2 * j + 1], r)).collect();
        cur_b = (0..half).map(|j| Ext3::fold_pair(cur_b[2 * j], cur_b[2 * j + 1], r)).collect();
    }

    let (rs, final_claim, tr_ver) =
        verify_sumcheck(Transcript::init("Rust-Sumcheck-Test"), 4, claimed_sum, &rounds)
            .expect("honest sumcheck must verify");
    assert_eq!(tr_ver.seal(), tr_prover.seal());
    assert_eq!(final_claim, eval_mle(&table_p, &rs) * eval_mle(&table_q, &rs));

    // Tamper 1 bit in round 2 polynomial -> MUST reject
    let mut bad_rounds = rounds.clone();
    bad_rounds[2].c0 = Ext3::from_u64s(
        bad_rounds[2].c0.c[0].value() ^ 1,
        bad_rounds[2].c0.c[1].value(),
        bad_rounds[2].c0.c[2].value(),
    );
    assert!(verify_sumcheck(
        Transcript::init("Rust-Sumcheck-Test"),
        4,
        claimed_sum,
        &bad_rounds
    )
    .is_none());
}

// ============================================================================
// 5 & 6. CUDA L4 <-> Lean 4 <-> Rust: BLAKE2b Transcript & 16-Leaf Merkle Tree
// ============================================================================

#[test]
fn diff_l4_blake2b_transcript_and_merkle16_exact() {
    let tr = Transcript::init("M6-Diff-L4-Test");
    assert_eq!(
        encode_hex(&tr.state),
        "aec9872c605e8f8b5435baeea9f9b0c71597dce166c6c6aa7a69c10f997dfaaf"
    );
    assert_eq!(
        encode_hex(&tr.seal()),
        "e2abf892388f78d269801be659e76a4ed50cd2b8f8c37e8dd4664ae5039eec0e"
    );

    // 16-leaf Merkle tree over u64ToLEBytes(1000 + i)
    let payloads: Vec<[u8; 8]> = (0u64..16).map(|i| (1000 + i).to_le_bytes()).collect();
    let slices: Vec<&[u8]> = payloads.iter().map(|p| p.as_slice()).collect();
    let tree = MerkleTree::build(&slices);

    let expected_root_hex = "324f7732dd7e826565fcbe3afc12b67b1e494fa2b283a5f2c372f2274ae73156";
    assert_eq!(encode_hex(&tree.root()), expected_root_hex);

    let expected_path5_hex = [
        "ace43e8349d845368801e92641248320d40c5361f25978037bde4cce76252ebc",
        "484b434b465bf49f35d45b29f8226aa126d8f045c71af06bcb28edb2deb32fd5",
        "6a580857e40f829d3d2dabd5749e0a5f6b9372b8d3f4e1b991d47e53e4a76611",
        "669feb0c39b5b3f44456df26647f9bd108f47a5fc3e1bb61307d43559e1e69df",
    ];
    let path5 = tree.open_col(5);
    for (d, exp) in expected_path5_hex.iter().enumerate() {
        assert_eq!(encode_hex(&path5.siblings[d]), *exp, "path5[{d}]");
    }

    let leaf4 = merkle_hash_leaf(4, &1004u64.to_le_bytes());
    let leaf5 = merkle_hash_leaf(5, &1005u64.to_le_bytes());
    let leaf6 = merkle_hash_leaf(6, &1006u64.to_le_bytes());
    let leaf7 = merkle_hash_leaf(7, &1007u64.to_le_bytes());
    assert_eq!(encode_hex(&leaf4), expected_path5_hex[0]);
    assert_eq!(encode_hex(&merkle_hash_node(&leaf6, &leaf7)), expected_path5_hex[1]);

    let root = decode_hex32(expected_root_hex).unwrap();
    assert!(verify_merkle_path(&root, leaf5, &path5));

    // Negative tamper controls on Merkle path
    let mut bad_root = root;
    bad_root[0] ^= 1;
    assert!(!verify_merkle_path(&bad_root, leaf5, &path5));

    let mut bad_path = path5.clone();
    bad_path.siblings[0][0] ^= 1;
    assert!(!verify_merkle_path(&root, leaf5, &bad_path));

    let mut bad_leaf = leaf5;
    bad_leaf[31] ^= 1;
    assert!(!verify_merkle_path(&root, bad_leaf, &path5));

    // Deduplicated multiproof verification across columns [1, 5, 6, 13]
    let opened = [1usize, 5, 6, 13];
    let mp = tree.open_multi(&opened);
    let opened_leaves: Vec<(usize, [u8; 32])> = opened
        .iter()
        .map(|&idx| (idx, merkle_hash_leaf(idx as u64, &payloads[idx])))
        .collect();
    assert!(verify_merkle_multiproof(&root, &opened_leaves, &mp));

    // Tamper 1 bit in multiproof sibling -> MUST reject
    let mut bad_mp = mp.clone();
    bad_mp.given[0][0] ^= 1;
    assert!(!verify_merkle_multiproof(&root, &opened_leaves, &bad_mp));

    // Trailing unverified digest in multiproof -> MUST reject
    let mut extra_mp = mp.clone();
    extra_mp.given.push([0u8; 32]);
    assert!(!verify_merkle_multiproof(&root, &opened_leaves, &extra_mp));

    // Single-path tamper with wrong index -> MUST reject
    let wrong_idx_path = MerklePath {
        index: 4,
        siblings: path5.siblings.clone(),
    };
    assert!(!verify_merkle_path(&root, leaf5, &wrong_idx_path));
}

// ============================================================================
// 7. C++ (blocks/frame/kv_checkpoint.h) <-> Python <-> Rust: KVPRV001 & Chain Binding
// ============================================================================

#[test]
fn diff_kv_checkpoint_and_turn_chain_exact() {
    let expected_hash_hex = json_str_field(PYTHON_VECTORS_JSON, "kv_ckpt_hash");
    let (l, dkv, p) = (2u32, 4u32, 3u32);
    let n = (l * dkv * p) as usize;
    let k: Vec<i16> = (0..n).map(|i| (((i * 137) % 1000) as i16) - 500).collect();
    let v: Vec<i16> = (0..n).map(|i| (((i * 251) % 1000) as i16) - 500).collect();

    let h_kv = kv_state_hash(l, dkv, p, &k, &v);
    assert_eq!(format_hex32(&h_kv), expected_hash_hex);

    // Serialize -> parse round-trip
    let (wire, h_ser) = serialize_kv_checkpoint(l, dkv, p, &k, &v).expect("serialize");
    assert_eq!(h_ser, h_kv);
    let parsed = parse_kv_checkpoint(&wire).expect("parse honest KVPRV001");
    assert_eq!(parsed.layers, l);
    assert_eq!(parsed.dkv, dkv);
    assert_eq!(parsed.prefix_len, p);
    assert_eq!(parsed.h_kv, h_kv);
    assert_eq!(parsed.k, k);
    assert_eq!(parsed.v, v);

    // Adversarial KVPRV001 tamper tests
    // 1. Bad magic
    let mut bad_magic = wire.clone();
    bad_magic[7] = b'2';
    assert!(matches!(
        parse_kv_checkpoint(&bad_magic),
        Err(CheckpointError::BadMagic(_))
    ));

    // 2. Truncated header
    assert!(matches!(
        parse_kv_checkpoint(&wire[..32]),
        Err(CheckpointError::TruncatedHeader)
    ));

    // 3. Truncated payload
    assert!(matches!(
        parse_kv_checkpoint(&wire[..wire.len() - 1]),
        Err(CheckpointError::TruncatedPayload { .. })
    ));

    // 4. Trailing byte
    let mut trailing = wire.clone();
    trailing.push(0);
    assert!(matches!(
        parse_kv_checkpoint(&trailing),
        Err(CheckpointError::TrailingBytes { .. })
    ));

    // 5. 1-bit flip in K_prefix[0] (simulates KV_TAMPER_PREFIX_K=1)
    let mut bad_k = wire.clone();
    bad_k[56] ^= 1;
    assert!(matches!(
        parse_kv_checkpoint(&bad_k),
        Err(CheckpointError::HashMismatch { .. })
    ));

    // 6. 1-bit flip in H_kv header field
    let mut bad_hash = wire.clone();
    bad_hash[24] ^= 1;
    assert!(matches!(
        parse_kv_checkpoint(&bad_hash),
        Err(CheckpointError::HashMismatch { .. })
    ));

    // Multi-turn FirstQuery -> SecondChain verification
    let h0_out = Blake2b256::digest(b"turn-0-kv-out");
    let h1_out = Blake2b256::digest(b"turn-1-kv-out");
    let h2_out = h_kv; // matches final checkpoint with P = 3

    let turns = [
        TurnChainBinding {
            pos_offset: 0,
            new_tokens: 1,
            first_bind: kv_pack_first_bind(0, &[0u8; 32]),
            second_bind: kv_pack_second_bind(&h0_out),
        },
        TurnChainBinding {
            pos_offset: 1,
            new_tokens: 1,
            first_bind: kv_pack_first_bind(1, &h0_out),
            second_bind: kv_pack_second_bind(&h1_out),
        },
        TurnChainBinding {
            pos_offset: 2,
            new_tokens: 1,
            first_bind: kv_pack_first_bind(2, &h1_out),
            second_bind: kv_pack_second_bind(&h2_out),
        },
    ];
    let (u_pos, u_h) = kv_unpack_first_bind(&turns[1].first_bind);
    assert_eq!(u_pos, 1);
    assert_eq!(u_h, h0_out);

    let final_h = verify_kv_turn_chain(&turns, Some(&parsed)).expect("honest 3-turn chain");
    assert_eq!(final_h, h2_out);

    // Broken link: flip 1 bit in Turn 2's H_kv_in -> MUST reject
    let mut broken = turns.clone();
    broken[2].first_bind[8] ^= 1;
    assert!(matches!(
        verify_kv_turn_chain(&broken, Some(&parsed)),
        Err(CheckpointError::ChainLinkBroken { turn: 2, .. })
    ));

    // Discontinuity in RoPE pos_offset -> MUST reject
    let mut bad_pos = turns.clone();
    bad_pos[1].pos_offset = 2;
    bad_pos[1].first_bind = kv_pack_first_bind(2, &h0_out);
    assert!(matches!(
        verify_kv_turn_chain(&bad_pos, Some(&parsed)),
        Err(CheckpointError::ChainLinkBroken { turn: 1, .. })
    ));
}

// ============================================================================
// 8. Python (kv-prove/harness/pq_pki.py + tools.py) <-> Rust: 2-Tier PQ PKI
// ============================================================================

#[test]
fn diff_python_2tier_pq_pki_and_tampers() {
    let ca_id = json_str_field(PYTHON_VECTORS_JSON, "ca_id");
    let ca_pubkey = json_str_field(PYTHON_VECTORS_JSON, "ca_pubkey");
    let prov_pubkey = json_str_field(PYTHON_VECTORS_JSON, "prov_pubkey");
    let policy_hash = json_str_field(PYTHON_VECTORS_JSON, "policy_hash");

    let cert_obj = json_object_slice(PYTHON_VECTORS_JSON, "cert");
    let cert = ProviderCert {
        ca_id: json_str_field(cert_obj, "ca_id"),
        provider_id: json_str_field(cert_obj, "provider_id"),
        provider_pq_pubkey: json_str_field(cert_obj, "provider_pq_pubkey"),
        valid_from: json_str_field(cert_obj, "valid_from"),
        valid_until: json_str_field(cert_obj, "valid_until"),
        ca_signature: json_str_field(cert_obj, "ca_signature"),
        sig_scheme: json_str_field(cert_obj, "sig_scheme"),
    };

    let man_obj = json_object_slice(PYTHON_VECTORS_JSON, "manifest");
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
    store.add_root_ca(&ca_id, &ca_pubkey).expect("add Root CA");
    assert!(store.has_ca(&ca_id));

    let now_ok = parse_utc_iso8601("2026-06-15T12:31:00Z").expect("valid ts");
    verify_trust_chain(
        &cert,
        &manifest,
        &store,
        now_ok,
        Some("qwen2.5-7b-int16"),
        Some(&policy_hash),
    )
    .expect("honest Python-generated 2-tier PQ PKI chain MUST verify in Rust");

    // 1-tier ProviderManifest from tools.py
    let pm_obj = json_object_slice(PYTHON_VECTORS_JSON, "pmanifest");
    let pmanifest = ProviderManifest {
        model_id: json_str_field(pm_obj, "model_id"),
        weight_root: json_str_field(pm_obj, "weight_root"),
        config_hash: json_str_field(pm_obj, "config_hash"),
        provider_pubkey_hex: json_str_field(pm_obj, "provider_pubkey_hex"),
        issued_at: json_str_field(pm_obj, "issued_at"),
        signature_hex: json_str_field(pm_obj, "signature_hex"),
        sig_scheme: json_str_field(pm_obj, "sig_scheme"),
    };
    verify_provider_manifest(
        &pmanifest,
        &pmanifest.weight_root,
        &prov_pubkey,
        Some("qwen2.5-7b-int16"),
        Some(&pmanifest.config_hash),
    )
    .expect("honest Python-generated ProviderManifest MUST verify in Rust");

    // Adversarial PKI tamper controls
    // 1. Expired cert
    let expired_now = parse_utc_iso8601("2027-01-01T00:00:01Z").unwrap();
    assert_eq!(
        verify_trust_chain(&cert, &manifest, &store, expired_now, None, None),
        Err(PkiError::CertExpired)
    );

    // 2. Not yet valid cert
    let early_now = parse_utc_iso8601("2025-12-31T23:59:59Z").unwrap();
    assert_eq!(
        verify_trust_chain(&cert, &manifest, &store, early_now, None, None),
        Err(PkiError::CertNotYetValid)
    );

    // 3. Untrusted Root CA
    let empty_store = RootCATrustStore::new();
    assert!(matches!(
        verify_trust_chain(&cert, &manifest, &empty_store, now_ok, None, None),
        Err(PkiError::UntrustedRootCa(_))
    ));

    // 4. 1-bit flip in ProviderCert CA signature
    let mut bad_cert = cert.clone();
    bad_cert.ca_signature = flip_first_hex_bit(&cert.ca_signature);
    assert_eq!(
        verify_trust_chain(&bad_cert, &manifest, &store, now_ok, None, None),
        Err(PkiError::ProviderCertSignatureInvalid)
    );

    // 5. 1-bit flip in ModelManifest provider signature
    let mut bad_man = manifest.clone();
    bad_man.provider_signature = flip_first_hex_bit(&manifest.provider_signature);
    assert_eq!(
        verify_trust_chain(&cert, &bad_man, &store, now_ok, None, None),
        Err(PkiError::ModelManifestSignatureInvalid)
    );

    // 6. Model ID mismatch
    assert_eq!(
        verify_trust_chain(&cert, &manifest, &store, now_ok, Some("wrong-model"), None),
        Err(PkiError::ModelIdMismatch)
    );

    // 7. Policy hash mismatch
    assert_eq!(
        verify_trust_chain(
            &cert,
            &manifest,
            &store,
            now_ok,
            None,
            Some(&flip_first_hex_bit(&policy_hash))
        ),
        Err(PkiError::PolicyHashMismatch)
    );

    // 8. 1-bit flip in 1-tier ProviderManifest signature
    let mut bad_pm = pmanifest.clone();
    bad_pm.signature_hex = flip_first_hex_bit(&pmanifest.signature_hex);
    assert_eq!(
        verify_provider_manifest(&bad_pm, &pmanifest.weight_root, &prov_pubkey, None, None),
        Err(PkiError::ProviderManifestSignatureInvalid)
    );
}

// ============================================================================
// 9. Python (kv-prove/harness/tools.py) <-> Rust: Agentic Harness InputReceipts
// ============================================================================

#[test]
fn diff_python_input_receipts_and_tampers() {
    let tool_pubkey = json_str_field(PYTHON_VECTORS_JSON, "tool_pubkey");
    let mac_key = b"kv-prove-test-mac-key-32-bytes!!";
    let prev_seal = "e2abf892388f78d269801be659e76a4ed50cd2b8f8c37e8dd4664ae5039eec0e";
    let expected_args_hash = hash_tool_args_from_canonical_json("calculator", r#"{"expr":"21 * 2"}"#);
    let result_bytes = b"42";

    // A. Symmetric keyed BLAKE2b MAC receipt
    let mac_obj = json_object_slice(PYTHON_VECTORS_JSON, "rcpt_mac");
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
    assert_eq!(rcpt_mac.auth_mode, AUTH_MODE_BLAKE2B_MAC);
    assert_eq!(rcpt_mac.args_hash, expected_args_hash);
    assert_eq!(rcpt_mac.result_hash, hash_result_bytes(result_bytes));

    verify_input_receipt(
        &rcpt_mac,
        1,
        prev_seal,
        "calculator",
        &expected_args_hash,
        result_bytes,
        Some(mac_key),
        None,
    )
    .expect("honest Python-generated blake2b_mac InputReceipt MUST verify in Rust");

    // B. Asymmetric Post-Quantum Merkle-WOTS+ (`pq_hash_sig`) receipt
    let pq_obj = json_object_slice(PYTHON_VECTORS_JSON, "rcpt_pq");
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
    assert_eq!(rcpt_pq.auth_mode, PQ_SIG_SCHEME_NAME);

    verify_input_receipt(
        &rcpt_pq,
        2,
        prev_seal,
        "calculator",
        &expected_args_hash,
        result_bytes,
        None,
        Some(&tool_pubkey),
    )
    .expect("honest Python-generated pq_hash_sig InputReceipt MUST verify in Rust");

    // Adversarial InputReceipt tamper controls
    // 1. 1-bit flip in MAC
    let mut bad_mac = rcpt_mac.clone();
    bad_mac.mac = flip_first_hex_bit(&rcpt_mac.mac);
    assert_eq!(
        verify_input_receipt(&bad_mac, 1, prev_seal, "calculator", &expected_args_hash, result_bytes, Some(mac_key), None),
        Err(ReceiptError::MacVerificationFailed)
    );

    // 2. 1-bit flip in PQ signature
    let mut bad_pq = rcpt_pq.clone();
    bad_pq.signature_hex = flip_first_hex_bit(&rcpt_pq.signature_hex);
    assert_eq!(
        verify_input_receipt(&bad_pq, 2, prev_seal, "calculator", &expected_args_hash, result_bytes, None, Some(&tool_pubkey)),
        Err(ReceiptError::PqSignatureVerificationFailed)
    );

    // 3. Tampered tool output bytes
    assert_eq!(
        verify_input_receipt(&rcpt_pq, 2, prev_seal, "calculator", &expected_args_hash, b"43", None, Some(&tool_pubkey)),
        Err(ReceiptError::ResultHashMismatch)
    );

    // 4. Tampered tool arguments
    let wrong_args_hash = hash_tool_args_from_canonical_json("calculator", r#"{"expr":"21 * 3"}"#);
    assert_eq!(
        verify_input_receipt(&rcpt_pq, 2, prev_seal, "calculator", &wrong_args_hash, result_bytes, None, Some(&tool_pubkey)),
        Err(ReceiptError::ArgsHashMismatch)
    );

    // 5. Wrong turn_id (replay across turns)
    assert_eq!(
        verify_input_receipt(&rcpt_pq, 3, prev_seal, "calculator", &expected_args_hash, result_bytes, None, Some(&tool_pubkey)),
        Err(ReceiptError::TurnIdMismatch { expected: 3, actual: 2 })
    );

    // 6. Wrong prev_turn_seal (cross-session replay)
    assert_eq!(
        verify_input_receipt(&rcpt_pq, 2, &flip_first_hex_bit(prev_seal), "calculator", &expected_args_hash, result_bytes, None, Some(&tool_pubkey)),
        Err(ReceiptError::PrevTurnSealMismatch)
    );

    // 7. Mismatched expected signer pubkey
    assert_eq!(
        verify_input_receipt(&rcpt_pq, 2, prev_seal, "calculator", &expected_args_hash, result_bytes, None, Some(&flip_first_hex_bit(&tool_pubkey))),
        Err(ReceiptError::SignerPubkeyMismatch)
    );
}


// ============================================================================
// Phase 2A: C++ blocks/ Differential Tests (IOP / WHIR / RS / Batched BLAKE2b / Parallel Merkle)
// ============================================================================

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

fn det_ext3(rng: &mut u64) -> Ext3 {
    let f0 = det_fp(rng);
    let f1 = det_fp(rng);
    let f2 = det_fp(rng);
    Ext3::new(f0, f1, f2)
}

#[test]
fn diff_cpp_blocks_rs_code_and_fold_exact() {
    use kv_prove_verify::iop::{
        bat_combine_claims, fold_hiding_sum_and_eval, fold_low, fold_low_once, fold_mask_form,
        fold_mask_table, fold_mask_weights, gl64_point, inner_ext3, verify_base_case,
        verify_base_case_parallel, BaseVerifyInput, FoldVerifierRounds, RsCode,
    };

    // 1. gl64_point exact parity with C++ blocks/code/cosets.h
    assert_eq!(gl64_point(16, 0).value(), 7);
    assert_eq!(gl64_point(16, 1).value(), 18446744069414584314);
    assert_eq!(gl64_point(16, 7).value(), 18446736372833191681);
    assert_eq!(gl64_point(16, 42).value(), 9223372049739677693);
    assert_eq!(gl64_point(16, 12345).value(), 4649013750641269600);
    assert_eq!(gl64_point(16, 65535).value(), 18434472407976230014);
    assert_eq!(gl64_point(36, 0x1_0000_0007).value(), 18446690193344835841);

    // 2. symbol_at_fp and symbol_at_ext3 exact parity with C++ blocks/code/code.h
    let code = RsCode { log_n: 14, ell: 64, r: 16 };
    assert!(code.is_valid());
    let mut rng = 0x1234_5678_9ABC_DEF0u64;
    let msg_f: Vec<Fp> = (0..code.ell).map(|_| det_fp(&mut rng)).collect();
    let tail_f: Vec<Fp> = (0..code.r).map(|_| det_fp(&mut rng)).collect();

    assert_eq!(code.symbol_at_fp(0, &msg_f, &tail_f).value(), 9830165675571514598);
    assert_eq!(code.symbol_at_fp(1, &msg_f, &tail_f).value(), 4042332671251961769);
    assert_eq!(code.symbol_at_fp(137, &msg_f, &tail_f).value(), 11677259668192509566);
    assert_eq!(code.symbol_at_fp(16383, &msg_f, &tail_f).value(), 2730408605151938243);

    let msg_e: Vec<Ext3> = (0..code.ell).map(|_| det_ext3(&mut rng)).collect();
    let tail_e: Vec<Ext3> = (0..code.r).map(|_| det_ext3(&mut rng)).collect();
    assert_eq!(
        code.symbol_at_ext3(0, &msg_e, &tail_e),
        Ext3::from_u64s(14010661510025528293, 1455366946972690200, 15605115824896127447)
    );
    assert_eq!(
        code.symbol_at_ext3(1, &msg_e, &tail_e),
        Ext3::from_u64s(17169488366000973646, 5252288690368270857, 388084662125454238)
    );
    assert_eq!(
        code.symbol_at_ext3(137, &msg_e, &tail_e),
        Ext3::from_u64s(10501952532140852061, 3244274382783839891, 11692808814735640504)
    );
    assert_eq!(
        code.symbol_at_ext3(16383, &msg_e, &tail_e),
        Ext3::from_u64s(8791391483305927576, 7591565870643026643, 5634397134605329559)
    );

    // 3. FOLD algebra & FoldVerifierRounds exact parity with C++ blocks/iop/fold_rounds.h
    let k = 4usize;
    let h = 2usize;
    let len_main = 8usize;
    let len_zk = 8usize;
    let c_main: Vec<Ext3> = (0..(1 << k) * len_main).map(|_| det_ext3(&mut rng)).collect();
    let m_main: Vec<Ext3> = (0..(1 << k) * len_main).map(|_| det_ext3(&mut rng)).collect();
    let d_mask: Vec<Ext3> = (0..(1 << h) * len_zk).map(|_| det_ext3(&mut rng)).collect();
    let mu_mask: Vec<Ext3> = (0..(1 << h) * len_zk).map(|_| det_ext3(&mut rng)).collect();
    let w: Vec<Ext3> = (0..2 * k + 1).map(|_| det_ext3(&mut rng)).collect();
    let eps = det_ext3(&mut rng);
    let g: Vec<Ext3> = (0..k).map(|_| det_ext3(&mut rng)).collect();

    let target = inner_ext3(&c_main, &m_main) + inner_ext3(&d_mask, &mu_mask);
    assert_eq!(
        target,
        Ext3::from_u64s(10964751829485849675, 15689615460481372961, 1632154461658493561)
    );
    let (mask_sum, u_eval) = fold_hiding_sum_and_eval(k, &w, &g).unwrap();
    assert_eq!(
        mask_sum,
        Ext3::from_u64s(15917181499746157188, 17456641197624636330, 10473142959868380568)
    );

    // Verify fold_mask_table + fold_mask_weights identity: U(g) == <u(g), fold_low(table, g[..h])>
    let fresh_table = fold_mask_table(k, h, len_zk, &w).unwrap();
    let fresh_folded = fold_low(fresh_table, &g[..h]);
    let u_weights = fold_mask_weights(k, h, len_zk, &g).unwrap();
    assert_eq!(inner_ext3(&u_weights, &fresh_folded), u_eval);

    // Feed C++ prover's exact round polynomials into Rust FoldVerifierRounds
    let cpp_rounds = [
        (
            Ext3::from_u64s(7777666931307477336, 13375575302802769318, 4688148903553540930),
            Ext3::from_u64s(11188687717923726896, 7472469486332110709, 14868423573846824927),
        ),
        (
            Ext3::from_u64s(8979814560366311580, 15279211626798123356, 10742844597100291342),
            Ext3::from_u64s(11677532814640566338, 2179943345817034956, 10546444237898397901),
        ),
        (
            Ext3::from_u64s(17180072639245514142, 993927856646740778, 3783973689985364915),
            Ext3::from_u64s(6894841742971512805, 3444242242836631997, 9598861614911215508),
        ),
        (
            Ext3::from_u64s(1259508501017547959, 2170336502035364599, 18364680036192300424),
            Ext3::from_u64s(6616421092369713388, 1282100596964819251, 16081907348466717622),
        ),
    ];
    let mut verifier = FoldVerifierRounds::new(mask_sum, eps, target);
    let final_claim = verifier.verify_rounds(&cpp_rounds, &g).unwrap();
    assert_eq!(
        final_claim,
        Ext3::from_u64s(11530281919123719094, 3585649772313856051, 11885914439096959787)
    );

    // Check folded RHS matches verifier claim identically
    let mut cur_c = c_main.clone();
    let mut cur_m = m_main.clone();
    for &gi in &g {
        fold_low_once(&mut cur_c, gi);
        fold_low_once(&mut cur_m, gi);
    }
    let folded_d = fold_mask_form(k, h, d_mask.clone(), eps, &g).unwrap();
    let folded_mu = fold_low(mu_mask.clone(), &g[..h]);
    let rhs = inner_ext3(&cur_c, &cur_m) * eps
        + inner_ext3(&folded_d, &folded_mu)
        + inner_ext3(&u_weights, &fresh_folded);
    assert_eq!(final_claim, rhs);

    // Adversarial 1-bit tamper on round 2 c0 -> claim MUST mismatch
    let mut bad_rounds = cpp_rounds;
    bad_rounds[2].0 = bad_rounds[2].0 + Ext3::ONE;
    let mut bad_verifier = FoldVerifierRounds::new(mask_sum, eps, target);
    assert_ne!(bad_verifier.verify_rounds(&bad_rounds, &g).unwrap(), rhs);

    // 4. OOD / BAT claim batching (honest YES + tamper NO)
    let f0: Vec<Ext3> = (0..16).map(|_| det_ext3(&mut rng)).collect();
    let f1: Vec<Ext3> = (0..16).map(|_| det_ext3(&mut rng)).collect();
    let msg16: Vec<Ext3> = (0..16).map(|_| det_ext3(&mut rng)).collect();
    let t0 = inner_ext3(&f0, &msg16);
    let t1 = inner_ext3(&f1, &msg16);
    let bat_x = det_ext3(&mut rng);
    let (bat_form, bat_target) = bat_combine_claims(&[&f0, &f1], &[t0, t1], bat_x).unwrap();
    assert_eq!(inner_ext3(&bat_form, &msg16), bat_target);
    assert_ne!(inner_ext3(&bat_form, &msg16), bat_target + Ext3::ONE);

    // 5. BASE Reed-Solomon query verification (honest YES + 1-bit tampers NO, 1T & 16T)
    let main_code = RsCode { log_n: 14, ell: 64, r: 16 };
    let mask_code = RsCode { log_n: 10, ell: 16, r: 8 };
    let c_base: Vec<Ext3> = (0..main_code.ell).map(|_| det_ext3(&mut rng)).collect();
    let d_base: Vec<Ext3> = (0..mask_code.ell).map(|_| det_ext3(&mut rng)).collect();
    let m0: Vec<Ext3> = (0..main_code.ell).map(|_| det_ext3(&mut rng)).collect();
    let r0: Vec<Ext3> = (0..main_code.r).map(|_| det_ext3(&mut rng)).collect();
    let m1: Vec<Ext3> = (0..mask_code.ell).map(|_| det_ext3(&mut rng)).collect();
    let r1: Vec<Ext3> = (0..mask_code.r).map(|_| det_ext3(&mut rng)).collect();

    let m0_star: Vec<Ext3> = (0..main_code.ell).map(|_| det_ext3(&mut rng)).collect();
    let r0_star: Vec<Ext3> = (0..main_code.r).map(|_| det_ext3(&mut rng)).collect();
    let m1_star: Vec<Ext3> = (0..mask_code.ell).map(|_| det_ext3(&mut rng)).collect();
    let r1_star: Vec<Ext3> = (0..mask_code.r).map(|_| det_ext3(&mut rng)).collect();

    let base_target = inner_ext3(&c_base, &m0) + inner_ext3(&d_base, &m1);
    let base_target_star = inner_ext3(&c_base, &m0_star) + inner_ext3(&d_base, &m1_star);
    let lambda = det_ext3(&mut rng);

    let m0_prime: Vec<Ext3> = m0_star.iter().zip(&m0).map(|(&s, &x)| s + lambda * x).collect();
    let r0_prime: Vec<Ext3> = r0_star.iter().zip(&r0).map(|(&s, &x)| s + lambda * x).collect();
    let m1_prime: Vec<Ext3> = m1_star.iter().zip(&m1).map(|(&s, &x)| s + lambda * x).collect();
    let r1_prime: Vec<Ext3> = r1_star.iter().zip(&r1).map(|(&s, &x)| s + lambda * x).collect();

    let positions: Vec<u64> = (0..64).map(|i| (i * 197 + 13) % main_code.n()).collect();
    let mut opened_star = Vec::with_capacity(positions.len() * 2);
    let mut opened_folded = Vec::with_capacity(positions.len() * 2);
    for &p in &positions {
        let mp = main_code.mask_position(&mask_code, p);
        opened_star.push(main_code.symbol_at_ext3(p, &m0_star, &r0_star));
        opened_star.push(mask_code.symbol_at_ext3(mp, &m1_star, &r1_star));
        opened_folded.push(main_code.symbol_at_ext3(p, &m0, &r0));
        opened_folded.push(mask_code.symbol_at_ext3(mp, &m1, &r1));
    }

    let input = BaseVerifyInput {
        main_code,
        mask_code,
        c_main: &c_base,
        d_mask: &[&d_base],
        target: base_target,
        target_star: base_target_star,
        lambda,
        m_prime: &[&m0_prime, &m1_prime],
        r_prime: &[&r0_prime, &r1_prime],
        positions: &positions,
        opened_star: &opened_star,
        opened_folded: &opened_folded,
    };
    assert!(verify_base_case(&input));
    assert!(verify_base_case_parallel(&input, 16));

    // Tamper 1: flip 1 field element in opened_folded at the last query
    let mut bad_opened = opened_folded.clone();
    *bad_opened.last_mut().unwrap() += Ext3::ONE;
    let bad_input = BaseVerifyInput { opened_folded: &bad_opened, ..input };
    assert!(!verify_base_case(&bad_input));
    assert!(!verify_base_case_parallel(&bad_input, 16));

    // Tamper 2: flip target_star by 1
    let bad_target_input = BaseVerifyInput { target_star: base_target_star + Ext3::ONE, ..input };
    assert!(!verify_base_case(&bad_target_input));
}

#[test]
fn diff_batched_blake2b_and_parallel_merkle_exact() {
    use kv_prove_verify::blake2b::{compress_f, compress_f_x2, compress_f_x4, IV};
    use kv_prove_verify::merkle::{
        merkle_hash_leaf, verify_merkle_multiproof, verify_merkle_multiproof_parallel,
        verify_merkle_paths_parallel, MerkleTree,
    };

    // 1. compress_f_x2 and compress_f_x4 match scalar compress_f bit-for-bit
    let mut rng = 0x55AA_1234_9876_FEDC;
    let mut h_scalar = [IV; 4];
    let mut m_blocks = [[0u64; 16]; 4];
    for lane in 0..4 {
        for i in 0..8 {
            h_scalar[lane][i] ^= splitmix64(&mut rng);
        }
        for i in 0..16 {
            m_blocks[lane][i] = splitmix64(&mut rng);
        }
    }
    let mut h_x2 = h_scalar;
    let mut h_x4 = h_scalar;
    for lane in 0..4 {
        compress_f(&mut h_scalar[lane], &m_blocks[lane], 128, 7, true);
    }
    let (h0_s, h1_s) = h_x2.split_at_mut(1);
    compress_f_x2(&mut h0_s[0], &mut h1_s[0], &m_blocks[0], &m_blocks[1], 128, 7, true);
    compress_f_x4(&mut h_x4, &m_blocks, 128, 7, true);
    assert_eq!(h_x2[0], h_scalar[0]);
    assert_eq!(h_x2[1], h_scalar[1]);
    assert_eq!(h_x4, h_scalar);

    // 2. Parallel MerkleTree::build_parallel, verify_merkle_multiproof_parallel, verify_merkle_paths_parallel
    let payloads: Vec<Vec<u8>> = (0..1024u32)
        .map(|i| i.to_le_bytes().repeat(8))
        .collect();
    let refs: Vec<&[u8]> = payloads.iter().map(|v| v.as_slice()).collect();
    let tree_seq = MerkleTree::build(&refs);
    let tree_par = MerkleTree::build_parallel(&refs, 8);
    assert_eq!(tree_seq.root(), tree_par.root());

    let indices: Vec<usize> = (0..256).map(|i| (i * 3 + 5) % 1024).collect();
    let mp = tree_seq.open_multi(&indices);
    let leaves: Vec<(usize, [u8; 32])> = indices
        .iter()
        .map(|&idx| (idx, merkle_hash_leaf(idx as u64, &payloads[idx])))
        .collect();
    assert!(verify_merkle_multiproof(&tree_seq.root(), &leaves, &mp));
    assert!(verify_merkle_multiproof_parallel(&tree_seq.root(), &leaves, &mp, 8));

    // Tamper 1 bit in a leaf -> MUST reject
    let mut bad_leaves = leaves.clone();
    bad_leaves[17].1[0] ^= 1;
    assert!(!verify_merkle_multiproof(&tree_seq.root(), &bad_leaves, &mp));
    assert!(!verify_merkle_multiproof_parallel(&tree_seq.root(), &bad_leaves, &mp, 8));

    // Batch paths parallel check
    let paths: Vec<([u8; 32], _)> = indices
        .iter()
        .map(|&idx| (merkle_hash_leaf(idx as u64, &payloads[idx]), tree_seq.open_col(idx)))
        .collect();
    assert!(verify_merkle_paths_parallel(&tree_seq.root(), &paths, 8));
    let mut bad_paths = paths.clone();
    bad_paths[100].0[31] ^= 0x80;
    assert!(!verify_merkle_paths_parallel(&tree_seq.root(), &bad_paths, 8));
}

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

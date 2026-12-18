// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Unit test for P2-M2B Offline Pre-Committed Static Activation Lookup Tables (`OFFTBL01`).
// Verifies:
//   1. Canonical `OFFTBL01` offline commitment & serialization round-trip for all 4 static tables
//      (SiLU, RMSNorm, Softmax, RoPE) bound into C_M.
//   2. Honest multi-turn reuse across 8 turns with zero online table re-commitments.
//   3. 3/3 adversarial tamper rejections:
//      (a) forged table entry,
//      (b) mismatched multiplicity sum (both sum-breaking and sum-preserving LogUp pole attack),
//      (c) forged offline table root (in-memory C_M and serialized OFFTBL01 blob).

#include "frame/offline_tables.h"

#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>

namespace {

using namespace blk;

std::array<std::vector<TableEntry>, OFFTBL_NUM_TABLES> make_static_activation_tables() {
  std::array<std::vector<TableEntry>, OFFTBL_NUM_TABLES> tabs;

  // 0. SiLU table: 256 quantized entries x in [-128, 127], y = round(x * sigmoid(x/16))
  tabs[(size_t)StaticTableId::SiLU].reserve(256);
  for (int i = -128; i < 128; i++) {
    double xf = (double)i / 16.0;
    double sig = 1.0 / (1.0 + std::exp(-xf));
    int64_t y = (int64_t)std::llround((double)i * sig);
    tabs[(size_t)StaticTableId::SiLU].push_back({offtbl_signed_to_gf(i), offtbl_signed_to_gf(y)});
  }

  // 1. RMSNorm rsqrt table: 128 positive variance buckets x in [1, 128], y = round(4096 / sqrt(x))
  tabs[(size_t)StaticTableId::RMSNorm].reserve(128);
  for (int i = 1; i <= 128; i++) {
    int64_t y = (int64_t)std::llround(4096.0 / std::sqrt((double)i));
    tabs[(size_t)StaticTableId::RMSNorm].push_back({(u64)i, (u64)y});
  }

  // 2. Softmax EX table: 64 distance buckets d in [0, 63], y = round(1024 * exp(-d/8))
  tabs[(size_t)StaticTableId::Softmax].reserve(64);
  for (int d = 0; d < 64; d++) {
    int64_t y = (int64_t)std::llround(1024.0 * std::exp(-(double)d / 8.0));
    tabs[(size_t)StaticTableId::Softmax].push_back({(u64)d, (u64)y});
  }

  // 3. RoPE cos/sin table: 128 quantized angle buckets theta in [0, 127]
  tabs[(size_t)StaticTableId::RoPE].reserve(128);
  for (int idx = 0; idx < 128; idx++) {
    double angle = (double)idx * 0.04908738521234052; // pi / 64
    int64_t c = (int64_t)std::llround(1024.0 * std::cos(angle));
    tabs[(size_t)StaticTableId::RoPE].push_back({(u64)idx, offtbl_signed_to_gf(c)});
  }

  return tabs;
}

std::array<std::vector<TableEntry>, OFFTBL_NUM_TABLES> make_turn_lookups(
    const std::array<std::vector<TableEntry>, OFFTBL_NUM_TABLES> &tabs, u32 turn) {
  std::array<std::vector<TableEntry>, OFFTBL_NUM_TABLES> lookups;
  for (size_t k = 0; k < OFFTBL_NUM_TABLES; k++) {
    const auto &tab = tabs[k];
    const size_t n_queries = 24 + (size_t)(turn * 3);
    lookups[k].reserve(n_queries);
    // Deterministic sparse subset of active entries per turn (with repeated multiplicities).
    for (size_t q = 0; q < n_queries; q++) {
      const size_t idx = ((turn * 17u + (u32)k * 11u + (u32)(q % 7) * 5u) % tab.size());
      lookups[k].push_back(tab[idx]);
    }
  }
  return lookups;
}

void require(bool cond, const std::string &msg) {
  if (!cond) {
    std::cerr << "FAIL: " << msg << "\n";
    std::exit(1);
  }
}

} // namespace

int main() {
  // 1. Offline commitment once (cp_commit) + OFFTBL01 serialization round-trip.
  std::array<u8, 32> weight_root{};
  for (size_t i = 0; i < 32; i++) weight_root[i] = (u8)(0xA0u + i);

  const auto raw_tables = make_static_activation_tables();
  const ProverOfflineTables pt = ProverOfflineTables::commit_once(weight_root, raw_tables);
  require(pt.offline_commit_count == 1, "expected exactly 1 offline table commitment");
  require(offtbl_verify_commitment_binding(pt.commitment), "offline C_M binding check failed");

  const std::vector<u8> serialized = offline_tables_serialize(pt.commitment);
  require(serialized.size() == OFFTBL_SERIALIZED_BYTES, "unexpected OFFTBL01 byte length");
  require(std::memcmp(serialized.data(), "OFFTBL01", 8) == 0, "bad OFFTBL01 magic");

  OfflineTableCommitment verifier_cm{};
  std::string err;
  require(offline_tables_deserialize(serialized, verifier_cm, err),
          "OFFTBL01 deserialize failed: " + err);
  require(verifier_cm.model_root == pt.commitment.model_root, "model_root round-trip mismatch");

  std::cout << "[PASS] OFFTBL01 offline commitment & serialization round-trip ("
            << serialized.size() << " bytes, C_M="
            << kv_format_hex32(verifier_cm.model_root.data()).substr(0, 16) << "...)\n";

  // 2. Honest multi-turn reuse across 8 turns (0 online table re-commitments!).
  constexpr u32 NUM_TURNS = 8;
  OnlineTurnTablesProof turn0_proof{};
  std::array<std::vector<TableEntry>, OFFTBL_NUM_TABLES> turn0_lookups{};

  for (u32 turn = 0; turn < NUM_TURNS; turn++) {
    auto lookups = make_turn_lookups(raw_tables, turn);
    OnlineTurnTablesProof proof{};
    require(prove_offline_tables_turn(pt, turn, lookups, proof, err),
            "honest prove failed on turn " + std::to_string(turn) + ": " + err);
    require(verify_offline_tables_turn(verifier_cm, lookups, proof, err),
            "honest verify failed on turn " + std::to_string(turn) + ": " + err);
    if (turn == 0) {
      turn0_proof = proof;
      turn0_lookups = lookups;
    }
  }
  require(pt.offline_commit_count == 1, "tables must never be re-committed online");
  std::cout << "[PASS] Honest multi-turn reuse across " << NUM_TURNS
            << "/" << NUM_TURNS << " turns (offline_commit_count=" << pt.offline_commit_count
            << ")\n";

  // 3. Adversarial tamper rejection 1/3: Forged table entry.
  {
    OnlineTurnTablesProof tampered = turn0_proof;
    tampered.table_proofs[(size_t)StaticTableId::SiLU].openings[0].entry.y ^= 1ULL;
    err.clear();
    const bool accepted = verify_offline_tables_turn(verifier_cm, turn0_lookups, tampered, err);
    require(!accepted, "tamper 1 (forged table entry) was unexpectedly accepted");
    std::cout << "[PASS] Adversarial tamper 1/3 rejected (forged table entry): " << err << "\n";
  }

  // 4. Adversarial tamper rejection 2/3: Mismatched multiplicity sum
  //    (tests BOTH direct sum mismatch AND sum-preserving multiplicity shift caught by LogUp!).
  {
    // 2a: Direct multiplicity sum mismatch (even after recomputing mult_commitment).
    OnlineTurnTablesProof tampered = turn0_proof;
    auto &tp = tampered.table_proofs[(size_t)StaticTableId::RMSNorm];
    tp.openings[0].multiplicity += 1ULL;
    offtbl_commit_multiplicities(StaticTableId::RMSNorm, tp.openings, tp.mult_commitment.data());
    err.clear();
    const bool accepted_a = verify_offline_tables_turn(verifier_cm, turn0_lookups, tampered, err);
    require(!accepted_a, "tamper 2a (mismatched multiplicity sum) was unexpectedly accepted");

    // 2b: Sum-preserving multiplicity shift (m_0 += 1, m_1 -= 1) -> caught by LogUp pole sum!
    OnlineTurnTablesProof tampered_b = turn0_proof;
    auto &tp_b = tampered_b.table_proofs[(size_t)StaticTableId::Softmax];
    require(tp_b.openings.size() >= 2 && tp_b.openings[1].multiplicity >= 2,
            "need at least 2 active softmax openings with mult >= 2");
    tp_b.openings[0].multiplicity += 1ULL;
    tp_b.openings[1].multiplicity -= 1ULL;
    offtbl_commit_multiplicities(StaticTableId::Softmax, tp_b.openings, tp_b.mult_commitment.data());
    std::string err_b;
    const bool accepted_b = verify_offline_tables_turn(verifier_cm, turn0_lookups, tampered_b, err_b);
    require(!accepted_b, "tamper 2b (LogUp pole mismatch) was unexpectedly accepted");
    std::cout << "[PASS] Adversarial tamper 2/3 rejected (mismatched multiplicity sum & LogUp): "
              << err << " / " << err_b << "\n";
  }

  // 5. Adversarial tamper rejection 3/3: Forged offline table root
  //    (tests BOTH in-memory verifier_cm tamper AND serialized OFFTBL01 blob tamper!).
  {
    OfflineTableCommitment forged_cm = verifier_cm;
    forged_cm.table_roots[(size_t)StaticTableId::RoPE][0] ^= 0xFFu;
    err.clear();
    const bool accepted_mem = verify_offline_tables_turn(forged_cm, turn0_lookups, turn0_proof, err);
    require(!accepted_mem, "tamper 3a (forged offline table root) was unexpectedly accepted");

    std::vector<u8> forged_blob = serialized;
    forged_blob[32] ^= 0x01u; // flip bit in SiLU root inside OFFTBL01 blob
    OfflineTableCommitment parsed{};
    std::string err_blob;
    const bool parsed_ok = offline_tables_deserialize(forged_blob, parsed, err_blob);
    require(!parsed_ok, "tamper 3b (forged OFFTBL01 blob) was unexpectedly accepted");
    std::cout << "[PASS] Adversarial tamper 3/3 rejected (forged offline table root): "
              << err << " / " << err_blob << "\n";
  }

  std::cout << "ALL OFFLINE_TABLES_TEST CHECKS PASSED (8/8 honest turns, 3/3 tamper rejections)\n";
  return 0;
}

// Copyright 2026 KV-Prove Contributors
// SPDX-License-Identifier: Apache-2.0
//
// Host C++20 Unit, Parity & Adversarial Tamper Test Suite for Project 2 (P2-M2C):
//   - Multi-turn fused exact-integer decoding (4 turns) writing directly into SharedKVSlab
//     (host_to_device_copy_bytes == 0) -> KVPRV002 blinded checkpoints (0 B clear KV) ->
//     kv_blinded_verify_pref_eval YES on every turn + FusedOverlapScheduler overlap.
//   - Bit-for-bit parity between fused shared-slab decoding and standalone full-prefix
//     integer inference (0 logit diffs, 0 KV diffs, 0% false refusals at cap = 0).
//   - Adversarial 1-bit tamper in SharedKVSlab caught NO by KVPRV002 verifier.

#include "p2_fused/fused_int_decoder.h"

#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <unistd.h>
#include <vector>

using namespace blk;
using namespace kvprove::p2;

static void check(bool cond, const char *msg) {
  if (!cond) {
    std::fprintf(stderr, "FAIL: %s\n", msg);
    std::exit(1);
  }
}

static size_t file_size_bytes(const std::string &path) {
  FILE *f = std::fopen(path.c_str(), "rb");
  check(f != nullptr, "open file for size");
  std::fseek(f, 0, SEEK_END);
  const long sz = std::ftell(f);
  std::fclose(f);
  return sz > 0 ? (size_t)sz : 0u;
}

static std::vector<E> make_eval_weights(KvTranscript &tr, const char *tag, size_t count) {
  std::vector<E> w(count);
  for (size_t i = 0; i < count; i++) w[i] = tr.challenge_E(tag);
  return w;
}

int main() {
  // --------------------------------------------------------------------------
  // Model & Slab Setup (GQA: 4 Q heads, 2 KV heads, head_dim=4 -> dkv=8, L=2)
  // --------------------------------------------------------------------------
  FusedModelConfig cfg;
  cfg.num_layers = 2;
  cfg.d_model = 16;
  cfg.num_q_heads = 4;
  cfg.num_kv_heads = 2;
  cfg.head_dim = 4;
  cfg.d_ff = 32;
  cfg.vocab_size = 64;
  cfg.max_seq = 64;
  check(cfg.valid(), "model config valid");

  const FusedIntWeights weights = FusedIntWeights::make_deterministic(cfg, 20260418ULL);
  const FusedIntDecoder decoder(weights);

  // Use q = 4 queries per turn; binary LSM mask budgets r_l = (2^l + 2) * q.
  const u32 q = 4;
  check(kv_lsm_mask_budget(0, q) == 3u * q, "r_0 = 3q");
  check(kv_lsm_mask_budget(1, q) == 4u * q, "r_1 = 4q");
  check(kv_lsm_mask_budget(2, q) == 6u * q, "r_2 = 6q");

  const u8 base_seed[32] = {
      0x42, 0x19, 0xa7, 0x3c, 0x88, 0x05, 0xf1, 0x2d,
      0x6e, 0x91, 0xbc, 0x44, 0x73, 0x10, 0xde, 0x5a,
      0x03, 0x8f, 0x62, 0xc9, 0x17, 0x55, 0xe4, 0x3b,
      0x99, 0x20, 0xab, 0x6d, 0x4e, 0x77, 0x12, 0xfe};

  SharedKVSlab fused_slab(cfg.num_layers, cfg.dkv(), cfg.max_seq);
  FusedKVProverBridge prover_bridge;
  prover_bridge.init(cfg.num_layers, cfg.dkv(), q, base_seed, "kv-p2-test-lsm");

  // Verifier holds ONLY the public KVPRV002 checkpoint (0 B clear KV) and LSM transcript.
  KvBlindedCheckpoint verifier_ckpt = prover_bridge.public_ckpt;
  KvTranscript verifier_lsm_tr("kv-p2-test-lsm");

  // --------------------------------------------------------------------------
  // TEST 1: 4-Turn Fused Exact-Integer Decode + SharedKVSlab + KVPRV002 + Overlap
  // --------------------------------------------------------------------------
  const std::vector<std::vector<u32>> turn_inputs = {
      {3, 17, 42},
      {11, 29},
      {5, 61, 14},
      {8, 22},
  };
  const u32 gen_per_turn = 2;

  std::vector<u32> all_tokens_history;
  std::vector<std::vector<int64_t>> fused_all_logits;
  std::vector<u32> fused_all_choices;
  u32 total_cap0_checked = 0;
  u32 total_cap0_false_refusals = 0;

  FusedOverlapScheduler scheduler({25u, 75u, true});
  check(scheduler.init(), "overlap scheduler init");

  // Store pending turn info so Turn t's decode overlaps with Turn t-1's proof finalization.
  struct PendingProve {
    u32 turn_idx = 0;
    u32 start_pos = 0;
    u32 num_tokens = 0;
  };
  bool has_pending = false;
  PendingProve pending{};

  // Saved artifacts from final turn for adversarial tamper tests.
  KvBlindedTurnProof last_turn_proof;
  KvBlindedPrefEvalProof last_pref_eval_proof;
  std::vector<E> last_tokW;
  std::vector<E> last_gcW;
  KvBlindedCheckpoint last_pub_before_eval;
  u8 last_h_kv_in[32] = {0};

  auto finalize_and_verify_turn = [&](const PendingProve &p) -> bool {
    std::string err;
    u8 h_kv_in[32];
    std::memcpy(h_kv_in, verifier_ckpt.H_kv, 32);

    // 1. Prover commits Turn p's slice directly from SharedKVSlab (0 B H2D copy).
    KvBlindedTurnProof tp;
    if (!prover_bridge.commit_turn_from_slab(fused_slab, p.start_pos, p.num_tokens, tp, err, false)) {
      std::fprintf(stderr, "commit_turn_from_slab failed: %s\n", err.c_str());
      return false;
    }

    // 2. Verifier checks algebraic kv_out binding against public H_kv_in.
    KvBlindedBlockDesc new_desc = tp.out_binding.new_block;
    new_desc.used_queries = 0; // Fresh level-0 block before algebraic kv_out opening
    if (!kv_verify_out_algebraic_binding(h_kv_in, new_desc, tp.out_binding, nullptr, nullptr, err)) {
      std::fprintf(stderr, "kv_verify_out_algebraic_binding failed: %s\n", err.c_str());
      return false;
    }

    // 3. Verifier checks binary LSM compaction & re-blinding on public checkpoint.
    if (!kv_lsm_verify_and_reblind(verifier_lsm_tr, verifier_ckpt, new_desc, tp.lsm_merges, err, false)) {
      std::fprintf(stderr, "kv_lsm_verify_and_reblind failed: %s\n", err.c_str());
      return false;
    }
    if (std::memcmp(verifier_ckpt.H_kv, prover_bridge.public_ckpt.H_kv, 32) != 0) {
      std::fprintf(stderr, "H_kv mismatch between prover and verifier on turn %u\n", p.turn_idx);
      return false;
    }
    if (std::memcmp(verifier_ckpt.H_kv, tp.expected_H_kv_out, 32) != 0) {
      std::fprintf(stderr, "expected_H_kv_out mismatch on turn %u\n", p.turn_idx);
      return false;
    }

    // 4. Serialize public KVPRV002 checkpoint and verify 0 B clear KV!
    const std::string ckpt_path = "/tmp/p2_m2c_fused_ckpt_" + std::to_string(::getpid()) +
                                  "_t" + std::to_string(p.turn_idx) + ".bin";
    KvBlindedCheckpoint ckpt_to_write = prover_bridge.public_ckpt;
    check(kv_blinded_checkpoint_write(ckpt_path, ckpt_to_write, err), "write KVPRV002 ckpt");
    check(kv_checkpoint_is_blinded(ckpt_path), "ckpt has KVPRV002 magic");

    // Exact serialized size of KVPRV002 public checkpoint:
    //   8 B magic + 24 B header + 32 B H_kv + nblocks * (9*4 + 2*8 + 3*32 = 148 B)
    // Contains strictly 0 B of clear (K, V) prefix activations!
    const size_t expected_sz = 8u + 24u + 32u + ckpt_to_write.blocks.size() * 148u;
    const size_t actual_sz = file_size_bytes(ckpt_path);
    check(actual_sz == expected_sz, "KVPRV002 public checkpoint contains exactly 0 B clear KV");

    KvBlindedCheckpoint read_back;
    check(kv_blinded_checkpoint_read(ckpt_path, read_back, err), "read back KVPRV002 ckpt");
    check(std::memcmp(read_back.H_kv, verifier_ckpt.H_kv, 32) == 0, "read-back H_kv matches");
    std::remove(ckpt_path.c_str());

    // 5. Prove & verify blinded prefix MLE (kv_blinded_verify_pref_eval YES!) for K & V.
    //    (Query on layer 0 K to keep per-turn query count within 1*q per block; after turn 3,
    //     all 4 turns have compacted into a single L2 block with budget r_2 = 6*q!)
    KvTranscript eval_tr("kv-p2-test-eval");
    eval_tr.absorb_u64("turn", p.turn_idx);
    const std::vector<E> tokW = make_eval_weights(eval_tr, "tokW", verifier_ckpt.P);
    const std::vector<E> gcW = make_eval_weights(eval_tr, "gcW", cfg.dkv());

    const u32 test_layer = p.turn_idx % cfg.num_layers;
    const bool test_is_v = (p.turn_idx % 2u) == 1u;

    // Save snapshot before final turn's pref_eval for tamper tests.
    if (p.turn_idx == (u32)turn_inputs.size() - 1u) {
      last_pub_before_eval = verifier_ckpt;
      last_turn_proof = tp;
      last_tokW = tokW;
      last_gcW = gcW;
      std::memcpy(last_h_kv_in, h_kv_in, 32);
    }

    KvBlindedPrefEvalProof pe_proof;
    if (!prover_bridge.prove_prefix_eval(test_layer, test_is_v, tokW, gcW, pe_proof, err)) {
      std::fprintf(stderr, "prove_prefix_eval failed on turn %u: %s\n", p.turn_idx, err.c_str());
      return false;
    }

    E verified_eval = E::zero();
    if (!kv_blinded_verify_pref_eval(verifier_ckpt.blocks, test_layer, test_is_v,
                                     tokW, gcW, pe_proof, verified_eval, err)) {
      std::fprintf(stderr, "kv_blinded_verify_pref_eval failed on turn %u: %s\n", p.turn_idx, err.c_str());
      return false;
    }
    kv_blinded_state_hash(verifier_ckpt, verifier_ckpt.H_kv);

    // Cross-check verified blinded eval against exact ground-truth MLE directly on SharedKVSlab!
    const E gt_eval = kv_ground_truth_pref_eval_slab(
        fused_slab, test_layer, test_is_v, verifier_ckpt.P, tokW, gcW);
    if (verified_eval != gt_eval) {
      std::fprintf(stderr, "verified blinded eval != ground truth SharedKVSlab MLE on turn %u\n", p.turn_idx);
      return false;
    }

    if (p.turn_idx == (u32)turn_inputs.size() - 1u) {
      last_pref_eval_proof = pe_proof;
    }
    return true;
  };

  for (u32 t = 0; t < (u32)turn_inputs.size(); t++) {
    PendingProve next_pending{};
    auto decode_cur = [&]() -> bool {
      const FusedDecodeResult res = fused_int_decode_turn(decoder, fused_slab, turn_inputs[t], gen_per_turn);
      check(res.ok, "fused_int_decode_turn succeeded");
      check(res.host_to_device_copy_bytes == 0, "host_to_device_copy_bytes == 0");
      check(fused_slab.host_to_device_copy_bytes == 0, "slab host_to_device_copy_bytes == 0");
      check(fused_slab.all_entries_in_12bit_range(), "all SharedKVSlab entries in [-2047, 2047]");
      check(res.model_output.size() == gen_per_turn, "generated expected token count");
      check(res.cap0_false_refusals == 0, "0 false refusals at strict cap = 0");

      total_cap0_checked += res.cap0_checked_tokens;
      total_cap0_false_refusals += res.cap0_false_refusals;

      for (u32 tok : res.external_input) all_tokens_history.push_back(tok);
      for (u32 tok : res.model_output) all_tokens_history.push_back(tok);
      for (const auto &lg : res.all_logits) fused_all_logits.push_back(lg);
      for (u32 ch : res.all_choices) fused_all_choices.push_back(ch);

      next_pending = PendingProve{t, res.start_pos, res.num_tokens_written};
      return true;
    };

    std::function<bool()> prove_prev;
    if (has_pending) {
      const PendingProve prev_copy = pending;
      prove_prev = [&, prev_copy]() -> bool { return finalize_and_verify_turn(prev_copy); };
    }

    check(scheduler.step_overlapped(t, decode_cur, prove_prev), "scheduler.step_overlapped");
    pending = next_pending;
    has_pending = true;
  }

  // Flush final turn's proof finalization.
  check(scheduler.flush_final_proof([&]() -> bool { return finalize_and_verify_turn(pending); }),
        "scheduler.flush_final_proof");

  // Verify scheduler overlap telemetry (4 turns -> 3 overlapped (decode_t, prove_{t-1}) pairs).
  check(scheduler.telemetry().decode_turns_submitted == 4u, "4 decode turns submitted");
  check(scheduler.telemetry().prove_turns_finalized == 4u, "4 prove turns finalized");
  check(scheduler.telemetry().overlapped_pairs == 3u, "3 overlapped decode/prove pairs");
  check(scheduler.telemetry().total_h2d_copy_bytes == 0u, "0 B total H2D copy");

  // After 4 turns (binary 100), LSM stack has exactly 1 block at level 2 with r_2 = 6*q.
  check(verifier_ckpt.total_turns == 4u, "4 turns committed");
  check(verifier_ckpt.blocks.size() == 1u, "4 turns compact to 1 level-2 LSM block");
  check(verifier_ckpt.blocks[0].level == 2u, "single active block is level 2");
  check(verifier_ckpt.blocks[0].mask_budget == kv_lsm_mask_budget(2u, q), "level-2 mask budget r_2 = 6*q");

  // --------------------------------------------------------------------------
  // TEST 2: Bit-for-Bit Parity vs. Standalone Full-Prefix Integer Inference
  // --------------------------------------------------------------------------
  SharedKVSlab standalone_slab;
  std::vector<std::vector<int64_t>> standalone_logits;
  std::vector<u32> standalone_choices;
  check(standalone_full_prefix_infer(decoder, all_tokens_history, standalone_slab,
                                     standalone_logits, standalone_choices),
        "standalone_full_prefix_infer succeeded");

  check(fused_slab.len == standalone_slab.len, "slab len bit-identical");
  check(fused_all_logits.size() == standalone_logits.size(), "logit count bit-identical");
  check(fused_all_choices.size() == standalone_choices.size(), "choice count bit-identical");

  u64 logit_diffs = 0;
  for (size_t i = 0; i < fused_all_logits.size(); i++) {
    check(fused_all_choices[i] == standalone_choices[i], "greedy first_argmax bit-identical");
    check(fused_all_logits[i].size() == standalone_logits[i].size(), "vocab logit size matches");
    for (size_t v = 0; v < fused_all_logits[i].size(); v++) {
      if (fused_all_logits[i][v] != standalone_logits[i][v]) logit_diffs++;
    }
    // Every choice must satisfy strict cap = 0 exact match (logitGap == 0).
    check(verify_cap0_exact_match(standalone_logits[i], fused_all_choices[i]),
          "standalone logits satisfy strict cap=0 exact match");
  }
  check(logit_diffs == 0u, "0 logit diffs between fused SharedKVSlab and standalone full-prefix");

  u64 kv_diffs = 0;
  for (u32 l = 0; l < cfg.num_layers; l++) {
    for (u32 p = 0; p < fused_slab.len; p++) {
      const int16_t *fk = fused_slab.k_row(l, p);
      const int16_t *sk = standalone_slab.k_row(l, p);
      const int16_t *fv = fused_slab.v_row(l, p);
      const int16_t *sv = standalone_slab.v_row(l, p);
      for (u32 c = 0; c < cfg.dkv(); c++) {
        if (fk[c] != sk[c]) kv_diffs++;
        if (fv[c] != sv[c]) kv_diffs++;
      }
    }
  }
  check(kv_diffs == 0u, "0 KV diffs between fused SharedKVSlab and standalone full-prefix");
  check(total_cap0_checked == 4u * gen_per_turn && total_cap0_false_refusals == 0u,
        "0% false refusals at cap = 0");

  // --------------------------------------------------------------------------
  // TEST 3: Adversarial 1-Bit Tamper in SharedKVSlab Caught NO by KVPRV002
  // --------------------------------------------------------------------------
  u32 tamper_caught = 0;
  const u32 final_layer = 3u % cfg.num_layers;
  const bool final_is_v = (3u % 2u) == 1u;

  // 3a: Flip 1 bit in SharedKVSlab and re-compute expected trace_eval_K for last turn's
  //     algebraic kv_out binding -> kv_verify_out_algebraic_binding MUST reject NO!
  {
    SharedKVSlab tampered_slab = fused_slab;
    tampered_slab.k_row_mut(0, pending.start_pos)[0] ^= 1; // 1-bit flip in SharedKVSlab!

    // Re-derive the Fiat-Shamir challenges for the last turn's kv_out binding.
    KvTranscript tr("kv-prove-out-bind-v2");
    tr.absorb_bytes("h_kv_in", last_h_kv_in, 32);
    tr.absorb_digest("new.root", last_turn_proof.out_binding.new_block.merkle_root);
    tr.absorb_digest("new.mask_c", last_turn_proof.out_binding.new_block.mask_row_commit);
    tr.absorb_u64("L", cfg.num_layers);
    tr.absorb_u64("dkv", cfg.dkv());
    tr.absorb_u64("nt", pending.num_tokens);
    const E gamma_L = tr.challenge_E("gamma_L");
    (void)tr.challenge_E("alpha_kv");
    std::vector<E> tokW_b(pending.num_tokens), gcW_b(cfg.dkv());
    for (u32 t = 0; t < pending.num_tokens; t++) tokW_b[t] = tr.challenge_E("tokW");
    for (u32 c = 0; c < cfg.dkv(); c++) gcW_b[c] = tr.challenge_E("gcW");

    const E tampered_eval_K = kv_eval_batched_shared_slab(
        tampered_slab, pending.start_pos, pending.num_tokens, false, gamma_L, tokW_b, gcW_b);
    KvBlindedBlockDesc desc_copy = last_turn_proof.out_binding.new_block;
    desc_copy.used_queries = 0;
    std::string err;
    const bool accepted = kv_verify_out_algebraic_binding(
        last_h_kv_in, desc_copy, last_turn_proof.out_binding, &tampered_eval_K, nullptr, err);
    check(!accepted, "tamper 3a: 1-bit flip in SharedKVSlab rejected NO by kv_verify_out_algebraic_binding");
    tamper_caught++;
  }

  // 3b: Flip 1 bit in SharedKVSlab, re-commit a forged KVPRV002 block, and submit its
  //     pref_eval proof against the honest public checkpoint -> MUST reject NO!
  {
    SharedKVSlab tampered_slab = fused_slab;
    tampered_slab.v_row_mut(final_layer, 0)[0] ^= 1; // 1-bit flip in SharedKVSlab!

    u8 forged_seed[32];
    prover_bridge.derive_turn_seed(99u, forged_seed);
    KvBlindedProverBlock forged_blk = kv_blinded_commit_block(
        tampered_slab, 0u, tampered_slab.len, 0u, q, forged_seed, 2u);
    std::vector<KvBlindedProverBlock> forged_stack;
    forged_stack.push_back(std::move(forged_blk));

    KvBlindedPrefEvalProof forged_pe;
    std::string err;
    check(kv_blinded_prove_pref_eval(forged_stack, final_layer, final_is_v,
                                     last_tokW, last_gcW, forged_pe, err),
          "forged prover builds proof over 1-bit tampered SharedKVSlab");

    auto pub_blocks = last_pub_before_eval.blocks;
    E dummy_eval = E::zero();
    const bool accepted = kv_blinded_verify_pref_eval(
        pub_blocks, final_layer, final_is_v, last_tokW, last_gcW, forged_pe, dummy_eval, err);
    check(!accepted, "tamper 3b: forged block from 1-bit tampered SharedKVSlab rejected NO");
    tamper_caught++;
  }

  // 3c: Flip 1 bit in an opened column symbol of last_pref_eval_proof -> MUST reject NO!
  {
    KvBlindedPrefEvalProof bad_pe = last_pref_eval_proof;
    bad_pe.block_proofs[0].opening.col_syms[0][1].v ^= 1ULL;
    auto pub_blocks = last_pub_before_eval.blocks;
    E dummy_eval = E::zero();
    std::string err;
    const bool accepted = kv_blinded_verify_pref_eval(
        pub_blocks, final_layer, final_is_v, last_tokW, last_gcW, bad_pe, dummy_eval, err);
    check(!accepted, "tamper 3c: 1-bit flip in opened column symbol rejected NO");
    tamper_caught++;
  }

  // 3d: Flip 1 bit in claimed_eval -> MUST reject NO!
  {
    KvBlindedPrefEvalProof bad_pe = last_pref_eval_proof;
    bad_pe.claimed_eval.c[0].v ^= 1ULL;
    auto pub_blocks = last_pub_before_eval.blocks;
    E dummy_eval = E::zero();
    std::string err;
    const bool accepted = kv_blinded_verify_pref_eval(
        pub_blocks, final_layer, final_is_v, last_tokW, last_gcW, bad_pe, dummy_eval, err);
    check(!accepted, "tamper 3d: 1-bit flip in claimed_eval rejected NO");
    tamper_caught++;
  }

  std::printf(
      "fused_int_decoder_test: OK (4 turns, %u tokens, 0 B H2D copy, 0 logit diffs, 0 KV diffs, "
      "0/%u cap=0 false refusals, 0 B clear KV in KVPRV002, 3 overlapped pairs, %u/4 tamper rejections)\n",
      (unsigned)fused_slab.len, (unsigned)total_cap0_checked, (unsigned)tamper_caught);
  return 0;
}

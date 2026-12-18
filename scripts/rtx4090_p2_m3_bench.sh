#!/usr/bin/env bash
# Copyright 2026 KV-Prove Contributors
# SPDX-License-Identifier: Apache-2.0
#
# Project 2 — Milestone P2-M3 Turnkey RTX 4090 (sm_89) Benchmark Runner
#
# Designed for a $0.40/hr NVIDIA RTX 4090 (24 GB, sm_89) pod:
#   Part 1: Runs `kv-prove/p2_bench/toolcall_accuracy_harness.py` against a real open
#           checkpoint (default: `Qwen/Qwen2.5-1.5B-Instruct`; override with
#           `MODEL_ID=meta-llama/Llama-3.2-1B-Instruct`) checking:
#             - Tool-call accuracy delta (BF16 - Exact-Int) < 1.5%
#             - Exact-Int strict `cap = 0` false refusal rate == 0.0%
#   Part 2: Runs `cp_prove -kv-blinded` (`KVPRV002`, 0 B clear KV) vs. `KVPRV001`
#           baseline on 1B-scale using prebuilt `sm_89` binaries from GitHub Actions
#           (`prebuilt-sm89` artifact, or local `BIN_DIR`), and reports:
#             - Exact measured `KVPRV002` prover overhead (ms & %) vs. `KVPRV001`
#             - Public checkpoint byte size & verified `0 B` clear KV check
#             - `cp_verify` YES status for both regimes
#
# Usage:
#   ./scripts/rtx4090_p2_m3_bench.sh
#   MODEL_ID=meta-llama/Llama-3.2-1B-Instruct BIN_DIR=/path/to/prebuilt-sm89/bin ./scripts/rtx4090_p2_m3_bench.sh
#   ISK_DIR=/path/to/isk_1b_t512 ./scripts/rtx4090_p2_m3_bench.sh

set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
WORK_DIR="${WORK_DIR:-/tmp/kv_prove_p2_m3_rtx4090}"
MODEL_ID="${MODEL_ID:-Qwen/Qwen2.5-1.5B-Instruct}"
MAX_NEW_TOKENS="${MAX_NEW_TOKENS:-128}"
DEVICE="${DEVICE:-cuda}"
BIN_DIR="${BIN_DIR:-}"
ISK_DIR="${ISK_DIR:-}"
GITHUB_REPO="${GITHUB_REPO:-kmrasmussen/kv-prove}"
SKIP_PART1="${SKIP_PART1:-0}"
SKIP_PART2="${SKIP_PART2:-0}"

mkdir -p "$WORK_DIR"

echo "=============================================================================="
echo " Project 2 (P2-M3) Turnkey RTX 4090 (sm_89) Benchmark Runner"
echo "=============================================================================="
echo "Repo root  : $REPO_ROOT"
echo "Work dir   : $WORK_DIR"
echo "Model ID   : $MODEL_ID"
if command -v nvidia-smi >/dev/null 2>&1; then
  echo "GPU        : $(nvidia-smi --query-gpu=name,memory.total,compute_cap --format=csv,noheader | head -n1)"
else
  echo "GPU        : nvidia-smi not found (CPU/dry environment)"
fi

# ==============================================================================
# PART 1: Exact-Integer vs. BF16 Tool-Call Accuracy & cap=0 False Refusal Gate
# ==============================================================================
PART1_JSON="$WORK_DIR/part1_toolcall_report.json"
PART1_STATUS="SKIPPED"
PART1_BF16_ACC="N/A"
PART1_INT_ACC="N/A"
PART1_DELTA="N/A"
PART1_CAP0_FR="N/A"

if [ "$SKIP_PART1" = "0" ]; then
  echo ""
  echo "[Part 1/2] Running Exact-Integer vs. BF16 Tool-Call Accuracy Gate..."
  echo "           Model: $MODEL_ID (device=$DEVICE, max_new_tokens=$MAX_NEW_TOKENS)"

  set +e
  python3 "$REPO_ROOT/kv-prove/p2_bench/toolcall_accuracy_harness.py" \
    --model "$MODEL_ID" \
    --device "$DEVICE" \
    --max-new-tokens "$MAX_NEW_TOKENS" \
    --output "$PART1_JSON"
  PART1_RC=$?
  set -e

  if [ -f "$PART1_JSON" ]; then
    read -r PART1_BF16_ACC PART1_INT_ACC PART1_DELTA PART1_CAP0_FR PART1_STATUS < <(
      python3 - "$PART1_JSON" <<'PY'
import json, sys
d = json.load(open(sys.argv[1]))
b = d["bf16_summary"]["overall_accuracy"] * 100.0
e = d["exact_int_summary"]["overall_accuracy"] * 100.0
delta = d["accuracy_delta_bf16_minus_int"] * 100.0
fr = d["exact_int_summary"]["cap0_false_refusal_rate"] * 100.0
verdict = "PASS" if d["gate_overall_pass"] else "FAIL"
print(f"{b:.2f}% {e:.2f}% {delta:+.2f}% {fr:.2f}% {verdict}")
PY
    )
  else
    PART1_STATUS="ERROR(rc=$PART1_RC)"
  fi

  echo "[Part 1/2] Gate verdict: $PART1_STATUS (BF16=$PART1_BF16_ACC, ExactInt=$PART1_INT_ACC, Delta=$PART1_DELTA, cap=0 FR=$PART1_CAP0_FR)"
fi

# ==============================================================================
# PART 2: cp_prove -kv-blinded (KVPRV002) vs. KVPRV001 Baseline on 1B-Scale
# ==============================================================================
PART2_STATUS="SKIPPED"
V1_MS="N/A"
V2_MS="N/A"
OVERHEAD_MS="N/A"
OVERHEAD_PCT="N/A"
V1_CKPT_BYTES="N/A"
V2_CKPT_BYTES="N/A"
V2_CLEAR_KV_BYTES="N/A"
V1_VERIFY="N/A"
V2_VERIFY="N/A"

locate_or_fetch_sm89_bins() {
  # 1. Explicit BIN_DIR override
  if [ -n "$BIN_DIR" ] && [ -x "$BIN_DIR/cp_prove" ] && [ -x "$BIN_DIR/cp_verify" ]; then
    echo "$BIN_DIR"
    return 0
  fi

  # 2. Check common prebuilt-sm89 locations
  for cand in \
    "$WORK_DIR/prebuilt-sm89/bin" \
    "$REPO_ROOT/prebuilt-sm89/bin" \
    "$REPO_ROOT/prover/build-sm89/hc" \
    "$REPO_ROOT/prover/build-sm89/hc/test_build" \
    "$REPO_ROOT/prover/build/hc" \
    "$REPO_ROOT/prover/build/hc/test_build"; do
    if [ -x "$cand/cp_prove" ]; then
      echo "$cand"
      return 0
    fi
  done

  # 3. Try downloading latest `prebuilt-sm89` artifact from GitHub Actions via `gh`
  if command -v gh >/dev/null 2>&1; then
    echo "           Attempting to download prebuilt-sm89 artifact from $GITHUB_REPO..." >&2
    mkdir -p "$WORK_DIR/prebuilt-sm89"
    local run_id
    run_id="$(gh run list -R "$GITHUB_REPO" -w "build-cuda-binaries.yml" -s success -L 1 --json databaseId --jq '.[0].databaseId' 2>/dev/null || true)"
    if [ -n "$run_id" ]; then
      if gh run download "$run_id" -R "$GITHUB_REPO" -n "prebuilt-sm89" -D "$WORK_DIR/prebuilt-sm89" >/dev/null 2>&1; then
        if [ -x "$WORK_DIR/prebuilt-sm89/bin/cp_prove" ]; then
          chmod +x "$WORK_DIR/prebuilt-sm89/bin/"*
          echo "$WORK_DIR/prebuilt-sm89/bin"
          return 0
        fi
      fi
    fi
  fi

  # 4. Fallback: compile sm_89 locally if nvcc >= 13.2.86 is available
  if command -v nvcc >/dev/null 2>&1 || [ -x /usr/local/cuda/bin/nvcc ]; then
    export PATH="$PATH:/usr/local/cuda/bin"
    echo "           Prebuilt sm_89 not found; building locally with ./prover/build_sm89.sh..." >&2
    local out_dir="$WORK_DIR/build-sm89"
    mkdir -p "$out_dir"
    (cd "$REPO_ROOT" && OUT="$out_dir" ./prover/build_sm89.sh tests) >&2
    if [ -x "$out_dir/hc/test_build/cp_prove" ]; then
      echo "$out_dir/hc/test_build"
      return 0
    fi
  fi

  return 1
}

if [ "$SKIP_PART2" = "0" ]; then
  echo ""
  echo "[Part 2/2] Running 1B-Scale KVPRV002 (-kv-blinded) vs. KVPRV001 Baseline..."

  if ! RESOLVED_BIN_DIR="$(locate_or_fetch_sm89_bins)"; then
    echo "ERROR: Could not locate or fetch prebuilt sm_89 binaries (cp_prove / cp_verify)." >&2
    echo "       Download the 'prebuilt-sm89' GitHub Actions artifact and pass BIN_DIR=/path/to/prebuilt-sm89/bin" >&2
    exit 1
  fi

  CP_PROVE="$RESOLVED_BIN_DIR/cp_prove"
  CP_VERIFY="$RESOLVED_BIN_DIR/cp_verify"
  if [ ! -x "$CP_VERIFY" ]; then
    if [ -x "$REPO_ROOT/bin/cp_verify" ]; then
      CP_VERIFY="$REPO_ROOT/bin/cp_verify"
    else
      echo "           Building host cp_verify..."
      (cd "$REPO_ROOT/verifier" && ./build.sh --field 2)
      CP_VERIFY="$REPO_ROOT/bin/cp_verify"
    fi
  fi
  echo "           cp_prove  : $CP_PROVE"
  echo "           cp_verify : $CP_VERIFY"

  # Locate or require 1B-scale ISK commitment directory
  if [ -z "$ISK_DIR" ]; then
    for cand in \
      "$REPO_ROOT/isk_llama1b_t512" \
      "/tmp/isk_llama1b_t512" \
      "$HOME/isk_llama1b_t512" \
      "$WORK_DIR/isk_1b_t512"; do
      if [ -d "$cand" ] && [ -f "$cand/isk.txt" ]; then
        ISK_DIR="$cand"
        break
      fi
    done
  fi
  if [ -z "$ISK_DIR" ] || [ ! -f "$ISK_DIR/isk.txt" ]; then
    echo "ERROR: 1B-scale ISK commitment directory not found." >&2
    echo "       Set ISK_DIR=/path/to/isk_llama1b_t512 (created with cp_commit)." >&2
    exit 1
  fi
  echo "           ISK dir   : $ISK_DIR"

  # Stage deterministic T=512 single-request spool input for apples-to-apples comparison
  make_req_spool() {
    local spool_dir="$1"
    rm -rf "$spool_dir"
    mkdir -m 0700 -p "$spool_dir/in" "$spool_dir/out"
    python3 - "$spool_dir/in" <<'PY'
import hashlib, os, struct, sys
in_dir = sys.argv[1]
T = 512
toks = [(i * 7 + 13) % 1000 for i in range(T)]
body = struct.pack(f"<{T+2}I", *toks, 0, T) + bytes([(k * 11 + 3) & 0xFF for k in range(32)])
rid = hashlib.sha256(body).hexdigest()[:32]
with open(os.path.join(in_dir, f"{rid}.req"), "wb") as f:
    f.write(body)
PY
  }

  # 2A. KVPRV001 Baseline (clear KV checkpoint)
  SPOOL_V1="$WORK_DIR/spool_kvprv001"
  LOG_V1="$WORK_DIR/log_kvprv001.txt"
  CKPT_V1="$WORK_DIR/kv_out_v1.bin"
  make_req_spool "$SPOOL_V1"
  rm -f "$CKPT_V1"

  T0_V1="$(python3 -c 'import time; print(time.perf_counter())')"
  "$CP_PROVE" \
    -isk "$ISK_DIR" \
    -spool "$SPOOL_V1" \
    -batch 1 \
    -in-step 1 \
    -most-batches 1 \
    -end-when-empty \
    -kv-out "$CKPT_V1" \
    >"$LOG_V1" 2>&1
  T1_V1="$(python3 -c 'import time; print(time.perf_counter())')"
  V1_MS="$(python3 -c "print(f'{($T1_V1 - $T0_V1)*1000.0:.1f}')")"

  PROOF_V1="$(find "$SPOOL_V1/out" -maxdepth 1 -name '*.proof' | head -n1)"
  V1_CKPT_BYTES="$(stat -c%s "$CKPT_V1" 2>/dev/null || echo 0)"
  if [ -n "$PROOF_V1" ] && "$CP_VERIFY" -isk "$ISK_DIR" "$PROOF_V1" 2>&1 | grep -q "YES"; then
    V1_VERIFY="YES"
  else
    V1_VERIFY="NO"
  fi

  # 2B. KVPRV002 Blinded ZK-RS Mode (-kv-blinded, 0 B clear KV!)
  SPOOL_V2="$WORK_DIR/spool_kvprv002"
  LOG_V2="$WORK_DIR/log_kvprv002.txt"
  CKPT_V2="$WORK_DIR/kv_out_v2.bin"
  KVP_V2="$WORK_DIR/kv_out_v2.kvproof"
  make_req_spool "$SPOOL_V2"
  rm -f "$CKPT_V2" "$KVP_V2"

  T0_V2="$(python3 -c 'import time; print(time.perf_counter())')"
  "$CP_PROVE" \
    -isk "$ISK_DIR" \
    -spool "$SPOOL_V2" \
    -batch 1 \
    -in-step 1 \
    -most-batches 1 \
    -end-when-empty \
    -kv-blinded \
    -kv-out "$CKPT_V2" \
    -kv-proof "$KVP_V2" \
    >"$LOG_V2" 2>&1
  T1_V2="$(python3 -c 'import time; print(time.perf_counter())')"
  V2_MS="$(python3 -c "print(f'{($T1_V2 - $T0_V2)*1000.0:.1f}')")"

  PROOF_V2="$(find "$SPOOL_V2/out" -maxdepth 1 -name '*.proof' | head -n1)"
  V2_CKPT_BYTES="$(stat -c%s "$CKPT_V2" 2>/dev/null || echo 0)"

  # Verify KVPRV002 header magic, exact 0 B clear KV invariant, and extract H_kv_out hex
  read -r V2_CLEAR_KV_BYTES V2_HASH_HEX < <(
    python3 - "$CKPT_V2" <<'PY'
import os, struct, sys
p = sys.argv[1]
data = open(p, "rb").read()
if len(data) < 64 or data[:8] != b"KVPRV002":
    print("INVALID_MAGIC none")
    sys.exit(0)
L, dkv, P, total_turns, q, nblocks = struct.unpack_from("<6I", data, 8)
h_hex = data[32:64].hex()
expected = 8 + 24 + 32 + nblocks * 148
clear_kv = len(data) - expected
print(f"{clear_kv} {h_hex}")
PY
  )

  if [ -n "$PROOF_V2" ] && [ "$V2_HASH_HEX" != "none" ] && \
     "$CP_VERIFY" -isk "$ISK_DIR" -kv-proof "$KVP_V2" -kv-out-hash "$V2_HASH_HEX" "$PROOF_V2" 2>&1 | grep -q "YES"; then
    V2_VERIFY="YES"
  else
    V2_VERIFY="NO"
  fi

  read -r OVERHEAD_MS OVERHEAD_PCT < <(
    python3 - "$V1_MS" "$V2_MS" <<'PY'
import sys
v1, v2 = float(sys.argv[1]), float(sys.argv[2])
diff = v2 - v1
pct = (diff / v1 * 100.0) if v1 > 0 else 0.0
print(f"{diff:+.1f} {pct:+.2f}%")
PY
  )

  if [ "$V1_VERIFY" = "YES" ] && [ "$V2_VERIFY" = "YES" ] && [ "$V2_CLEAR_KV_BYTES" = "0" ]; then
    PART2_STATUS="PASS"
  else
    PART2_STATUS="FAIL"
  fi
fi

# ==============================================================================
# Summary Report
# ==============================================================================
cat <<EOF

==============================================================================
 Project 2 (P2-M3) RTX 4090 Benchmark Summary
==============================================================================

### Part 1 — Tool-Call Accuracy & Strict \`cap = 0\` Gate (\`$MODEL_ID\`)

| Metric | Measured | Gate Target | Verdict |
|---|---:|---:|:---:|
| BF16 Reference Tool-Call Accuracy | ${PART1_BF16_ACC} | — | — |
| Exact-Integer Fused Accuracy | ${PART1_INT_ACC} | — | — |
| Accuracy Delta (BF16 − Exact-Int) | ${PART1_DELTA} | \`< +1.50%\` | **${PART1_STATUS}** |
| Exact-Int \`cap = 0\` False Refusals | ${PART1_CAP0_FR} | \`== 0.00%\` | **${PART1_STATUS}** |

### Part 2 — 1B-Scale \`KVPRV002\` (\`-kv-blinded\`) vs. \`KVPRV001\` Baseline

| Regime | Prover Time (ms) | Overhead vs. \`KVPRV001\` | Public Ckpt Size | Clear KV Bytes | \`cp_verify\` |
|---|---:|---:|---:|---:|:---:|
| \`KVPRV001\` (Baseline) | ${V1_MS} | — | ${V1_CKPT_BYTES} B | > 0 B | **${V1_VERIFY}** |
| \`KVPRV002\` (\`-kv-blinded\`) | ${V2_MS} | ${OVERHEAD_MS} ms (${OVERHEAD_PCT}) | ${V2_CKPT_BYTES} B | **${V2_CLEAR_KV_BYTES} B** | **${V2_VERIFY}** |

Part 1 Status: **${PART1_STATUS}** | Part 2 Status: **${PART2_STATUS}**
Artifacts saved in: \`$WORK_DIR/\`
EOF

if [ "$PART1_STATUS" = "FAIL" ] || [ "$PART2_STATUS" = "FAIL" ]; then
  exit 1
fi

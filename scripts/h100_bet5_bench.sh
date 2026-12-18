#!/usr/bin/env bash
# Copyright 2026 KV-Prove Contributors
# SPDX-License-Identifier: Apache-2.0
#
# Turnkey <5-Minute H100 (sm_90a) Benchmark for Bet 5:
#   Zero-Copy Direct HBM3 Weight Residency (`HbmZeroCopyPlan`) +
#   Shared-Memory Staged `k_fold_cells` (`IPrep h[512]` + `__ldg`) +
#   Stream-Only Sync under `-hbm-cache` / `-overlap`
#
# Zero protocol changes, 100% bit-for-bit identical proofs.
# Compiles cp_verify + cp_prove (sm_90a), compares:
#   1) Baseline (PCIe weight streaming)
#   2) Bet 1 (HBM3 D2D staging via Bet 1 fallback / -hbm-cache without zero-copy, or prior binary)
#   3) Bet 5 (Zero-Copy Direct HBM3 + Shared-Mem Fold + Async Pinned D2H)
# on 8B-scale T=512 (B=1 & B=8) and incremental c=512, P=512 (B=1 & B=8),
# verifying cp_verify YES + identical SHA-256 across all regimes.

set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
WORK_DIR="${WORK_DIR:-/tmp/kv_prove_bet5_h100_bench}"
ISK_DIR="${ISK_DIR:-}"
PROVER_OUT="${PROVER_OUT:-$REPO_ROOT/prover/build}"
BET1_BIN="${BET1_BIN:-}"
CP_VERIFY="$REPO_ROOT/bin/cp_verify"
CP_PROVE="$PROVER_OUT/hc/test_build/cp_prove"

echo "=== KV-Prove Bet 5: Zero-Copy HBM3 + Shared-Mem Fold H100 Benchmark ==="
echo "Repo root : $REPO_ROOT"
echo "Work dir  : $WORK_DIR"
mkdir -p "$WORK_DIR"

# 1. Verify H100 / CUDA environment
if ! command -v nvcc >/dev/null 2>&1 && [ -x /usr/local/cuda/bin/nvcc ]; then
  export PATH="$PATH:/usr/local/cuda/bin"
fi
if ! command -v nvcc >/dev/null 2>&1; then
  echo "ERROR: nvcc not found. Run this script on an NVIDIA H100 (sm_90a) host." >&2
  exit 1
fi
echo "GPU       : $(nvidia-smi --query-gpu=name,memory.total --format=csv,noheader | head -n1)"
echo "NVCC      : $(nvcc --version | tail -n1)"

# 2. Build cp_verify (host) and cp_prove (sm_90a test build with -measure + -test-coins)
if [ ! -x "$CP_VERIFY" ]; then
  echo "[1/4] Building cp_verify..."
  (cd "$REPO_ROOT/verifier" && bash ./build.sh --field 2)
else
  echo "[1/4] Using existing cp_verify: $CP_VERIFY"
fi

echo "[2/4] Building cp_prove (sm_90a, Bet 5)..."
(cd "$REPO_ROOT/prover" && OUT="$PROVER_OUT" bash ./build.sh tests)

if [ ! -x "$CP_PROVE" ]; then
  echo "ERROR: cp_prove binary not found at $CP_PROVE" >&2
  exit 1
fi

# 3. Locate 8B-scale commitment ISK directory (with seed test for bit-for-bit parity)
if [ -z "$ISK_DIR" ]; then
  for cand in \
    "$REPO_ROOT/isk_llama8b_t512" \
    "/tmp/isk_llama8b_t512" \
    "$HOME/isk_llama8b_t512"; do
    if [ -d "$cand" ] && [ -f "$cand/isk.txt" ]; then
      ISK_DIR="$cand"
      break
    fi
  done
fi
if [ -z "$ISK_DIR" ] || [ ! -d "$ISK_DIR" ]; then
  cat >&2 <<EOF
ERROR: Set ISK_DIR to an 8B-scale T=512 commitment directory (created with cp_commit -test-seed).
Example:
  ISK_DIR=/path/to/isk_llama8b_t512 $0
Optional: set BET1_BIN=/path/to/bet1/cp_prove to include side-by-side Bet 1 D2D numbers.
EOF
  exit 1
fi
echo "ISK dir   : $ISK_DIR"

# Deterministic 32-byte test coins so Baseline, Bet 1, and Bet 5 produce BIT-FOR-BIT identical proofs!
TEST_COINS="$WORK_DIR/test_coins.bin"
python3 - "$TEST_COINS" <<'PY'
import sys
with open(sys.argv[1], "wb") as f:
    for b in range(16):
        f.write(bytes([(b * 37 + i * 13 + 7) & 0xFF for i in range(32)]))
PY

make_spool_requests() {
  local spool_dir="$1"
  local B="$2"
  local T="${3:-512}"
  rm -rf "$spool_dir"
  mkdir -m 0700 -p "$spool_dir/in" "$spool_dir/out"
  python3 - "$spool_dir/in" "$B" "$T" <<'PY'
import hashlib, os, struct, sys
in_dir, B, T = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
for j in range(B):
    toks = [(j * 17 + i * 3 + 1) % 1000 for i in range(T)]
    body = struct.pack(f"<{T+2}I", *toks, 0, T) + bytes([(j + k) & 0xFF for k in range(32)])
    rid = hashlib.sha256(body).hexdigest()[:32]
    with open(os.path.join(in_dir, f"{rid}.req"), "wb") as f:
        f.write(body)
PY
}

# Prints: "<batch1_total_ms> <batch1_fold_ms> <batch1_waves_ms> <proof_sha256> <verify_status> <zero_copy_active>"
run_case() {
  local bin="$1"
  local label="$2"
  local B="$3"
  local extra_flags="$4"
  local spool_dir="$WORK_DIR/spool_${label}"
  local log_file="$WORK_DIR/log_${label}.txt"

  make_spool_requests "$spool_dir" $((B * 2)) 512

  # shellcheck disable=SC2086
  "$bin" \
    -isk "$ISK_DIR" \
    -spool "$spool_dir" \
    -batch "$B" \
    -in-step "$B" \
    -most-batches 2 \
    -end-when-empty \
    -measure \
    -test-coins "$TEST_COINS" \
    $extra_flags \
    >"$log_file" 2>&1

  local verify_ok="YES"
  local first_proof=""
  for pf in "$spool_dir"/out/*.proof; do
    if [ -z "$first_proof" ]; then first_proof="$pf"; fi
    local out_v
    out_v=$("$CP_VERIFY" -isk "$ISK_DIR" "$pf" 2>&1 || true)
    if ! grep -q "YES" <<<"$out_v"; then
      verify_ok="NO"
    fi
  done
  local pf_sha="none"
  if [ -n "$first_proof" ]; then
    pf_sha=$(sha256sum "$first_proof" | awk '{print $1}')
  fi
  local zc="NO"
  if grep -q "hbm-zero-copy: placed" "$log_file"; then
    zc="YES"
  fi

  python3 - "$log_file" "$B" "$pf_sha" "$verify_ok" "$zc" <<'PY'
import re, sys
log_path, B, pf_sha, verify_ok, zc = sys.argv[1], int(sys.argv[2]), sys.argv[3], sys.argv[4], sys.argv[5]
lines = [l for l in open(log_path) if l.startswith("measure: batch ")]
if not lines:
    print(f"ERR ERR ERR {pf_sha} {verify_ok} {zc}")
    sys.exit(0)
line = lines[-1]
def get(key):
    m = re.search(rf"\b{key}\s+([0-9.]+)", line)
    return float(m.group(1)) if m else 0.0
waves = get("waves")
fold = get("fold_begin") + get("fold_walk") + get("fold_next") + get("fold_finish") + get("claims")
total_ms = (waves + fold + get("head")) * 1000.0 / B
fold_ms = fold * 1000.0 / B
waves_ms = waves * 1000.0 / B
print(f"{total_ms:.1f} {fold_ms:.1f} {waves_ms:.1f} {pf_sha} {verify_ok} {zc}")
PY
}

echo "[3/4] Running Baseline vs. Bet 5 (Zero-Copy HBM3 + Shared-Mem Fold)..."
read -r base_t512_b1_ms base_t512_b1_fold base_t512_b1_waves base_t512_b1_sha base_t512_b1_ver _ \
  <<< "$(run_case "$CP_PROVE" "base_t512_b1" 1 "")"
read -r bet5_t512_b1_ms bet5_t512_b1_fold bet5_t512_b1_waves bet5_t512_b1_sha bet5_t512_b1_ver bet5_t512_b1_zc \
  <<< "$(run_case "$CP_PROVE" "bet5_t512_b1" 1 "-hbm-cache")"

read -r base_t512_b8_ms base_t512_b8_fold base_t512_b8_waves base_t512_b8_sha base_t512_b8_ver _ \
  <<< "$(run_case "$CP_PROVE" "base_t512_b8" 8 "")"
read -r bet5_t512_b8_ms bet5_t512_b8_fold bet5_t512_b8_waves bet5_t512_b8_sha bet5_t512_b8_ver bet5_t512_b8_zc \
  <<< "$(run_case "$CP_PROVE" "bet5_t512_b8" 8 "-hbm-cache")"

read -r base_inc_b1_ms base_inc_b1_fold base_inc_b1_waves base_inc_b1_sha base_inc_b1_ver _ \
  <<< "$(run_case "$CP_PROVE" "base_inc_b1" 1 "-pos-offset 512")"
read -r bet5_inc_b1_ms bet5_inc_b1_fold bet5_inc_b1_waves bet5_inc_b1_sha bet5_inc_b1_ver bet5_inc_b1_zc \
  <<< "$(run_case "$CP_PROVE" "bet5_inc_b1" 1 "-pos-offset 512 -hbm-cache")"

read -r base_inc_b8_ms base_inc_b8_fold base_inc_b8_waves base_inc_b8_sha base_inc_b8_ver _ \
  <<< "$(run_case "$CP_PROVE" "base_inc_b8" 8 "-pos-offset 512")"
read -r bet5_inc_b8_ms bet5_inc_b8_fold bet5_inc_b8_waves bet5_inc_b8_sha bet5_inc_b8_ver bet5_inc_b8_zc \
  <<< "$(run_case "$CP_PROVE" "bet5_inc_b8" 8 "-pos-offset 512 -hbm-cache")"

# Optional side-by-side Bet 1 binary comparison if BET1_BIN is supplied
bet1_t512_b1_ms="N/A"; bet1_t512_b8_ms="N/A"; bet1_inc_b1_ms="N/A"; bet1_inc_b8_ms="N/A"
if [ -n "$BET1_BIN" ] && [ -x "$BET1_BIN" ]; then
  echo "    Running optional Bet 1 binary ($BET1_BIN) for side-by-side comparison..."
  read -r bet1_t512_b1_ms _ _ _ _ _ <<< "$(run_case "$BET1_BIN" "bet1_t512_b1" 1 "-hbm-cache")"
  read -r bet1_t512_b8_ms _ _ _ _ _ <<< "$(run_case "$BET1_BIN" "bet1_t512_b8" 8 "-hbm-cache")"
  read -r bet1_inc_b1_ms  _ _ _ _ _ <<< "$(run_case "$BET1_BIN" "bet1_inc_b1"  1 "-pos-offset 512 -hbm-cache")"
  read -r bet1_inc_b8_ms  _ _ _ _ _ <<< "$(run_case "$BET1_BIN" "bet1_inc_b8"  8 "-pos-offset 512 -hbm-cache")"
fi

echo "[4/4] Checking SHA-256 bit-for-bit proof parity & printing results..."
parity_str() {
  if [ "$1" = "$2" ] && [ "$1" != "none" ]; then echo "BIT-IDENTICAL"; else echo "DIFF ($1 vs $2)"; fi
}

speedup() {
  python3 -c "b=float('$1'); n=float('$2'); print(f'{b/n:.2f}x' if n>0 else 'N/A')" 2>/dev/null || echo "N/A"
}

cat <<EOF

### Bet 5 H100 (sm_90a) Benchmark Summary (8B-Scale, Warm \`-spool\`, Zero-Copy HBM3 + Shared-Mem Fold)

| Regime | Baseline (ms/req) | Bet 1 (ms/req) | Bet 5 (ms/req) | Base→Bet 5 | Fold Base → Bet 5 (ms/req) | Zero-Copy | \`cp_verify\` | Proof Parity |
|---|---:|---:|---:|---:|---:|:---:|:---:|:---:|
| \`T=512, B=1\` | ${base_t512_b1_ms} | ${bet1_t512_b1_ms} | ${bet5_t512_b1_ms} | $(speedup "$base_t512_b1_ms" "$bet5_t512_b1_ms") | ${base_t512_b1_fold} → ${bet5_t512_b1_fold} | ${bet5_t512_b1_zc} | ${base_t512_b1_ver}/${bet5_t512_b1_ver} | $(parity_str "$base_t512_b1_sha" "$bet5_t512_b1_sha") |
| \`T=512, B=8\` | ${base_t512_b8_ms} | ${bet1_t512_b8_ms} | ${bet5_t512_b8_ms} | $(speedup "$base_t512_b8_ms" "$bet5_t512_b8_ms") | ${base_t512_b8_fold} → ${bet5_t512_b8_fold} | ${bet5_t512_b8_zc} | ${base_t512_b8_ver}/${bet5_t512_b8_ver} | $(parity_str "$base_t512_b8_sha" "$bet5_t512_b8_sha") |
| \`c=512, P=512, B=1\` | ${base_inc_b1_ms} | ${bet1_inc_b1_ms} | ${bet5_inc_b1_ms} | $(speedup "$base_inc_b1_ms" "$bet5_inc_b1_ms") | ${base_inc_b1_fold} → ${bet5_inc_b1_fold} | ${bet5_inc_b1_zc} | ${base_inc_b1_ver}/${bet5_inc_b1_ver} | $(parity_str "$base_inc_b1_sha" "$bet5_inc_b1_sha") |
| \`c=512, P=512, B=8\` | ${base_inc_b8_ms} | ${bet1_inc_b8_ms} | ${bet5_inc_b8_ms} | $(speedup "$base_inc_b8_ms" "$bet5_inc_b8_ms") | ${base_inc_b8_fold} → ${bet5_inc_b8_fold} | ${bet5_inc_b8_zc} | ${base_inc_b8_ver}/${bet5_inc_b8_ver} | $(parity_str "$base_inc_b8_sha" "$bet5_inc_b8_sha") |

Logs saved in \`$WORK_DIR/\`.
EOF

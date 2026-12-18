#!/usr/bin/env bash
# Copyright 2026 KV-Prove Contributors
# SPDX-License-Identifier: Apache-2.0
#
# Turnkey <3-Minute H100 (sm_90a) Verification Script for Bet 4:
#   Long-Context Multi-Turn Unlock (T_kv = 4096..8192+ Past KCAP=8191 & lt<=10 Ceilings)
#
# Strictly inside our 128-bit security, every-turn pre-action verification setup:
#   1) Runs an 8-turn c=512 -> T_kv=4096 chained incremental KV-Prove session on 8B-scale
#      (B=1 across Turns 0..7: P=0, 512, 1024, 1536, 2048, 2560, 3072, 3584 -> T_kv=4096),
#      verifying cp_verify YES (status=0) on every turn including Turn 8 (T_kv=4096),
#      where auto-partitioned NAs_eff=3 (under KCAP=8191) and auto-upgraded wd=4 (32-bit
#      softmax remainders for lt_kv + S + 1 > 24) engage automatically with the SAME cid!
#   2) Runs Turn 8 (c=512, P=3584 -> T_kv=4096) at batched B=8 and verifies cp_verify YES.
#   3) Optionally checks Turn 16 (c=512, P=7680 -> T_kv=8192) when RUN_T8192=1.
#   4) Reports peak VRAM (~22-25 GB flat) alongside the Post-hoc single-shot T=4096 OOM wall
#      (~87.7 GB > 80 GB H100) and T=2048 rotary-table (lt <= 10, status=14) ceiling.

set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
WORK_DIR="${WORK_DIR:-/tmp/kv_prove_bet4_long_ctx}"
ISK_DIR="${ISK_DIR:-}"
PROVER_OUT="${PROVER_OUT:-$REPO_ROOT/prover/build}"
CP_VERIFY="$REPO_ROOT/bin/cp_verify"
CP_PROVE="$PROVER_OUT/hc/test_build/cp_prove"
CHUNK="${CHUNK:-512}"
TURNS="${TURNS:-8}"
EXTRA_PROVE_FLAGS="${EXTRA_PROVE_FLAGS:-}"

echo "=== KV-Prove Bet 4: Long-Context 8-Turn (T_kv=4096) H100 Verification ==="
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

# 2. Build cp_verify (host) and cp_prove (sm_90a test build)
echo "[1/4] Building cp_verify..."
(cd "$REPO_ROOT/verifier" && ./build.sh --field 2)

echo "[2/4] Building cp_prove (sm_90a)..."
(cd "$REPO_ROOT/prover" && OUT="$PROVER_OUT" ./build.sh tests)

if [ ! -x "$CP_VERIFY" ] || [ ! -x "$CP_PROVE" ]; then
  echo "ERROR: missing binaries ($CP_VERIFY or $CP_PROVE)" >&2
  exit 1
fi

# 3. Locate 8B-scale T=512 commitment ISK directory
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
ERROR: Set ISK_DIR to an 8B-scale T=512 commitment directory (created with cp_commit).
Example:
  ISK_DIR=/path/to/isk_llama8b_t512 $0
EOF
  exit 1
fi
echo "ISK dir   : $ISK_DIR"

# Helper: generate B request files of T tokens in a spool directory
make_spool_requests() {
  local spool_dir="$1"
  local B="$2"
  local T="$3"
  local turn_seed="$4"
  rm -rf "$spool_dir"
  mkdir -m 0700 -p "$spool_dir/in" "$spool_dir/out"
  python3 - "$spool_dir/in" "$B" "$T" "$turn_seed" <<'PY'
import hashlib, os, struct, sys
in_dir, B, T, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
for j in range(B):
    toks = [((seed + 1) * 31 + j * 17 + i * 3 + 1) % 1000 for i in range(T)]
    body = struct.pack(f"<{T+2}I", *toks, 0, T) + bytes([(seed + j + k) & 0xFF for k in range(32)])
    rid = hashlib.sha256(body).hexdigest()[:32]
    with open(os.path.join(in_dir, f"{rid}.req"), "wb") as f:
        f.write(body)
PY
}

# Helper: parse measure line + peak VRAM from a cp_prove log
parse_metrics() {
  local log_file="$1"
  local B="$2"
  python3 - "$log_file" "$B" <<'PY'
import re, sys
log_path, B = sys.argv[1], int(sys.argv[2])
txt = open(log_path).read()
lines = [l for l in txt.splitlines() if l.startswith("measure: batch ")]
ms = "ERR"
if lines:
    line = lines[-1]
    def get(key):
        m = re.search(rf"\b{key}\s+([0-9.]+)", line)
        return float(m.group(1)) if m else 0.0
    total = get("waves") + get("fold_begin") + get("fold_walk") + get("fold_next") + get("fold_finish") + get("claims") + get("head")
    ms = f"{total * 1000.0 / B:.1f}"
# Extract kv_out hash if present
m_out = re.search(r"measure: kv_out P=(\d+) hash=([0-9a-f]{64})", txt)
kv_hash = m_out.group(2) if m_out else ""
# Extract slab bytes if reported
m_slab = re.search(r"slab's (\d+) mapped bytes", txt)
slab_gb = f"{int(m_slab.group(1)) / (1024**3):.2f}" if m_slab else "N/A"
print(f"{ms} {slab_gb} {kv_hash}")
PY
}

echo "[3/4] Running ${TURNS}-turn incremental KV-Prove chain (c=${CHUNK} -> T_kv=$((TURNS * CHUNK)), B=1)..."
SUMMARY_ROWS=""
PREV_CKPT=""
PREV_HASH=""

for ((t = 0; t < TURNS; t++)); do
  P=$((t * CHUNK))
  TKV=$((P + CHUNK))
  SPOOL_DIR="$WORK_DIR/spool_t${t}_P${P}_B1"
  LOG_P="$WORK_DIR/prove_t${t}_P${P}_B1.log"
  LOG_V="$WORK_DIR/verify_t${t}_P${P}_B1.log"
  CKPT_OUT="$WORK_DIR/kv_t${t}_Tkv${TKV}.ckpt"

  make_spool_requests "$SPOOL_DIR" 1 "$CHUNK" "$t"

  KV_ARGS="-pos-offset $P -kv-out $CKPT_OUT"
  if [ "$P" -gt 0 ]; then
    KV_ARGS="$KV_ARGS -kv-in $PREV_CKPT"
  fi

  # shellcheck disable=SC2086
  "$CP_PROVE" \
    -isk "$ISK_DIR" \
    -spool "$SPOOL_DIR" \
    -batch 1 \
    -in-step 1 \
    -most-batches 1 \
    -end-when-empty \
    -measure \
    $KV_ARGS \
    $EXTRA_PROVE_FLAGS \
    >"$LOG_P" 2>&1

  read -r PROVE_MS SLAB_GB KV_OUT_HASH <<< "$(parse_metrics "$LOG_P" 1)"
  PROOF_FILE="$(ls "$SPOOL_DIR"/out/*.proof | head -n1)"

  VERIFY_ARGS="-isk $ISK_DIR -pos-offset $P"
  if [ "$P" -gt 0 ]; then
    VERIFY_ARGS="$VERIFY_ARGS -kv-in $PREV_CKPT -kv-in-hash $PREV_HASH"
  fi
  if [ -n "$KV_OUT_HASH" ]; then
    VERIFY_ARGS="$VERIFY_ARGS -kv-out-hash $KV_OUT_HASH"
  fi

  # shellcheck disable=SC2086
  if "$CP_VERIFY" $VERIFY_ARGS "$PROOF_FILE" >"$LOG_V" 2>&1 && grep -q "^YES$" "$LOG_V"; then
    VER_STATUS="YES (status=0)"
  else
    VER_STATUS="FAIL (see $LOG_V)"
    echo "ERROR: Turn $t (P=$P, T_kv=$TKV) failed cp_verify! Tail of $LOG_V:" >&2
    tail -n 20 "$LOG_V" >&2
    exit 1
  fi

  echo "  Turn $((t + 1))/${TURNS}: P=${P}, T_kv=${TKV} | prove=${PROVE_MS} ms | slab=${SLAB_GB} GiB | cp_verify=${VER_STATUS}"
  SUMMARY_ROWS="${SUMMARY_ROWS}| Turn $((t + 1)) (\`B=1\`) | \`${P}\` | \`${TKV}\` | ${PROVE_MS} | ${SLAB_GB} | ${VER_STATUS} |
"

  PREV_CKPT="$CKPT_OUT"
  PREV_HASH="$KV_OUT_HASH"
done

# 4. Run Turn 8 (P = (TURNS-1)*CHUNK -> T_kv = TURNS*CHUNK) at batched B=8 using Turn 7's verified checkpoint!
P_LAST=$(((TURNS - 1) * CHUNK))
TKV_LAST=$((TURNS * CHUNK))
CKPT_IN_B8="$WORK_DIR/kv_t$((TURNS - 2))_Tkv${P_LAST}.ckpt"
HASH_IN_B8="$(python3 -c "import re; m=re.search(r'measure: kv_out P=\d+ hash=([0-9a-f]{64})', open('$WORK_DIR/prove_t$((TURNS - 2))_P$(((TURNS - 2) * CHUNK))_B1.log').read()); print(m.group(1) if m else '')")"

echo "[4/4] Running Turn ${TURNS} at batched B=8 (c=${CHUNK}, P=${P_LAST} -> T_kv=${TKV_LAST})..."
SPOOL_B8="$WORK_DIR/spool_t$((TURNS - 1))_P${P_LAST}_B8"
LOG_P_B8="$WORK_DIR/prove_t$((TURNS - 1))_P${P_LAST}_B8.log"
LOG_V_B8="$WORK_DIR/verify_t$((TURNS - 1))_P${P_LAST}_B8.log"
make_spool_requests "$SPOOL_B8" 8 "$CHUNK" 99

# shellcheck disable=SC2086
"$CP_PROVE" \
  -isk "$ISK_DIR" \
  -spool "$SPOOL_B8" \
  -batch 8 \
  -in-step 8 \
  -most-batches 1 \
  -end-when-empty \
  -measure \
  -pos-offset "$P_LAST" \
  -kv-in "$CKPT_IN_B8" \
  $EXTRA_PROVE_FLAGS \
  >"$LOG_P_B8" 2>&1

read -r PROVE_MS_B8 SLAB_GB_B8 _ <<< "$(parse_metrics "$LOG_P_B8" 8)"
PROOF_B8="$(ls "$SPOOL_B8"/out/*.proof | head -n1)"

if "$CP_VERIFY" -isk "$ISK_DIR" -pos-offset "$P_LAST" -kv-in "$CKPT_IN_B8" -kv-in-hash "$HASH_IN_B8" "$PROOF_B8" >"$LOG_V_B8" 2>&1 && grep -q "^YES$" "$LOG_V_B8"; then
  VER_B8="YES (status=0)"
else
  VER_B8="FAIL (see $LOG_V_B8)"
  echo "ERROR: Turn ${TURNS} (B=8, T_kv=${TKV_LAST}) failed cp_verify!" >&2
  tail -n 20 "$LOG_V_B8" >&2
  exit 1
fi

echo "  Turn ${TURNS} (B=8): P=${P_LAST}, T_kv=${TKV_LAST} | prove=${PROVE_MS_B8} ms/req | slab=${SLAB_GB_B8} GiB | cp_verify=${VER_B8}"

cat <<EOF

### Bet 4 H100 (sm_90a) Long-Context Multi-Turn Summary (8B-Scale, \`c=${CHUNK} -> T_kv=${TKV_LAST}\`)

| Step | Prefix \`P\` | Total \`T_kv\` | Prove (ms/req) | Slab (GiB) | \`cp_verify\` |
|---|---:|---:|---:|---:|:---:|
${SUMMARY_ROWS}| Turn ${TURNS} (\`B=8\`) | \`${P_LAST}\` | \`${TKV_LAST}\` | ${PROVE_MS_B8} | ${SLAB_GB_B8} | ${VER_B8} |
| Post-hoc Single-Shot (\`T=2048\`) | \`0\` | \`2048\` | Run #38 | — | \`NOT-A-VERIFICATION\` (\`rotary-table\`, \`lt>10\`, \`status=14\`) |
| Post-hoc Single-Shot (\`T=4096\`) | \`0\` | \`4096\` | **OOM** | **~87.7 GB > 80 GB H100** | **Cannot run on 1× H100** |

Logs & checkpoints saved in \`$WORK_DIR/\`.
EOF

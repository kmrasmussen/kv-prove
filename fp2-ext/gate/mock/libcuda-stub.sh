#!/usr/bin/env bash
# Pod-readiness gate: a stand-in libcuda.so.1 (the NVIDIA driver's library) on a runner without a GPU, so that the CI
# GPU binaries load and `ldd` resolves them, as on a pod. Every function the binaries import from it returns 999
# (CUDA_ERROR_UNKNOWN), so any real CUDA work fails loudly. The gate never asks the real binaries for CUDA work: it runs
# them only for their usage text and --version.
#   libcuda-stub.sh OUT_DIR BINARY...      writes OUT_DIR/libcuda.so.1 (needs gcc and nm)
set -euo pipefail
out=$1; shift
mkdir -p "$out"
syms=$(for b in "$@"; do nm -D --undefined-only "$b"; done | awk '{print $NF}' | sed 's/@.*//' | grep -E '^cu[A-Z]' | grep -vx cuInit | sort -u || true)
{
  echo '/* GATE MOCK libcuda.so.1: no GPU. */'
  for s in $syms; do echo "int $s(void) { return 999; }"; done
  echo 'int cuInit(unsigned f) __attribute__((weak)); int cuInit(unsigned f) { (void)f; return 100; } /* CUDA_ERROR_NO_DEVICE */'
} > "$out/libcuda-stub.c"
gcc -shared -fPIC -Wl,-soname,libcuda.so.1 -o "$out/libcuda.so.1" "$out/libcuda-stub.c"
echo "libcuda stub: $(echo "$syms" | grep -c . || true) imported cu* symbols stubbed -> $out/libcuda.so.1"

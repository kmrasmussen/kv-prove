#!/usr/bin/env python3
import json, os, re, shutil, struct, subprocess, sys, threading, time
from concurrent.futures import ThreadPoolExecutor

BIN_DIR = "/workspace/run40/bin"
CP_COMMIT = f"{BIN_DIR}/cp_commit"
CP_PROVE = f"{BIN_DIR}/cp_prove"
CP_VERIFY = f"{BIN_DIR}/cp_verify"
SPOOL_PY = f"{BIN_DIR}/spool.py"
SHM_DIR = "/dev/shm/run40"
LOGS_DIR = "/workspace/run40/logs"
RES_FILE = f"{LOGS_DIR}/run40_results.json"

os.makedirs(LOGS_DIR, exist_ok=True)
os.makedirs(f"{SHM_DIR}/home", mode=0o700, exist_ok=True)
os.makedirs(f"{SHM_DIR}/tmp", mode=0o700, exist_ok=True)
os.makedirs(f"{SHM_DIR}/ckpts", mode=0o700, exist_ok=True)
os.makedirs(f"{SHM_DIR}/spools", mode=0o700, exist_ok=True)

BASE_ENV = os.environ.copy()
BASE_ENV["LD_LIBRARY_PATH"] = "/usr/local/cuda/lib64"
BASE_ENV["HOME"] = f"{SHM_DIR}/home"
BASE_ENV["TMPDIR"] = f"{SHM_DIR}/tmp"

# Isolate verifier threads on NUMA node 0 (GPU is on NUMA node 1) if available
NUMA0_CPUS = None
try:
    out = subprocess.check_output(["lscpu"], text=True)
    m = re.search(r"NUMA node0 CPU\(s\):\s*(\S+)", out)
    if m:
        NUMA0_CPUS = m.group(1)
except Exception:
    pass


def load_results():
    if os.path.exists(RES_FILE):
        with open(RES_FILE) as f:
            return json.load(f)
    return {}


def save_results(res):
    tmp = RES_FILE + ".tmp"
    with open(tmp, "w") as f:
        json.dump(res, f, indent=2)
    os.replace(tmp, RES_FILE)


def get_cid(cfg_name):
    cid_file = f"{LOGS_DIR}/cid_{cfg_name}.txt"
    if os.path.exists(cid_file):
        txt = open(cid_file).read().strip()
        m = re.search(r"([0-9a-f]{64})", txt)
        if m:
            return m.group(1)
    r = subprocess.run(
        [CP_VERIFY, "-plan", "id", f"{SHM_DIR}/cfg_{cfg_name}", f"{SHM_DIR}/ivk_{cfg_name}/key.bin"],
        capture_output=True, text=True, env=BASE_ENV
    )
    m = re.search(r"commitment ID:\s*([0-9a-f]{64})", r.stdout)
    if not m:
        raise RuntimeError(f"Failed to get commitment ID for {cfg_name}: {r.stdout}\n{r.stderr}")
    cid = m.group(1)
    with open(cid_file, "w") as f:
        f.write(f"CID={cid}\n")
    return cid


def read_ckpt_hash(ckpt_path):
    with open(ckpt_path, "rb") as f:
        hdr = f.read(56)
    if len(hdr) < 56:
        raise RuntimeError(f"Checkpoint too short: {ckpt_path}")
    L, dkv, P, _ = struct.unpack("<4I", hdr[8:24])
    return P, hdr[24:56].hex()


def make_req_file(path, T, V, seed):
    toks = [(seed * 17 + i * 3 + 1) % V for i in range(T)]
    body = struct.pack(f"<{T+2}I", *toks, T - 1, T)
    with open(path, "wb") as f:
        f.write(body)


def prepare_spool(spool_dir, T, V, n_reqs, seed_base, same_payload=False):
    if os.path.exists(spool_dir):
        shutil.rmtree(spool_dir)
    os.makedirs(spool_dir, mode=0o700)
    req_dir = spool_dir + "_rawreqs"
    if os.path.exists(req_dir):
        shutil.rmtree(req_dir)
    os.makedirs(req_dir, exist_ok=True)
    req_ids = []
    for j in range(n_reqs):
        rf = f"{req_dir}/req_{j}.bin"
        seed = seed_base if same_payload else (seed_base + j)
        make_req_file(rf, T, V, seed)
        r = subprocess.run(
            ["python3", SPOOL_PY, "lay", spool_dir, rf],
            capture_output=True, text=True, check=True
        )
        # spool.py lay prints the 64-hex request id or path
    # Recover clean request mapping from spool/in/*.req
    os.makedirs(f"{spool_dir}/in", mode=0o700, exist_ok=True)
    os.makedirs(f"{spool_dir}/out", mode=0o700, exist_ok=True)
    # Save copies of clean requests (without 32-byte spool nonce) BEFORE cp_prove deletes them from in/
    clean_dir = spool_dir + "_clean"
    if os.path.exists(clean_dir):
        shutil.rmtree(clean_dir)
    os.makedirs(clean_dir, exist_ok=True)
    for fn in sorted(os.listdir(f"{spool_dir}/in")):
        if fn.endswith(".req"):
            rid = fn[:-4]
            raw = open(f"{spool_dir}/in/{fn}", "rb").read()
            open(f"{clean_dir}/{rid}.req", "wb").write(raw[:-32])
            req_ids.append(rid)
    shutil.rmtree(req_dir, ignore_errors=True)
    return clean_dir, req_ids


class VramMonitor:
    def __init__(self):
        self.peak_mib = 0.0
        self.samples = 0
        self._stop = threading.Event()
        self._proc = None
        self._thread = None

    def start(self):
        self._proc = subprocess.Popen(
            ["nvidia-smi", "--query-gpu=memory.used", "--format=csv,noheader,nounits", "-lms", "50"],
            stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True, bufsize=1
        )
        self._thread = threading.Thread(target=self._loop, daemon=True)
        self._thread.start()

    def _loop(self):
        for line in self._proc.stdout:
            if self._stop.is_set():
                break
            s = line.strip()
            if s:
                try:
                    val = float(s)
                    if val > self.peak_mib:
                        self.peak_mib = val
                    self.samples += 1
                except ValueError:
                    pass

    def stop(self):
        self._stop.set()
        if self._proc:
            try:
                self._proc.terminate()
                self._proc.wait(timeout=2)
            except Exception:
                try:
                    self._proc.kill()
                except Exception:
                    pass
        if self._thread:
            self._thread.join(timeout=2)
        return self.peak_mib


def run_spool_prove(label, cfg_name, B, n_batches, spool_dir, pos_offset=0, kv_in=None, kv_out=None, extra_flags=None):
    log_path = f"{LOGS_DIR}/prove_{label}.log"
    cmd = [
        CP_PROVE,
        "-isk", f"{SHM_DIR}/isk_{cfg_name}",
        "-spool", spool_dir,
        "-batch", str(B),
        "-in-step", "1",
        "-most-batches", str(n_batches),
        "-end-when-empty",
    ]
    if pos_offset > 0:
        cmd += ["-pos-offset", str(pos_offset)]
    if kv_in:
        cmd += ["-kv-in", kv_in]
    if kv_out:
        cmd += ["-kv-out", kv_out]
    if extra_flags:
        cmd += extra_flags

    out_dir = f"{spool_dir}/out"
    batch_times = []
    seen_proofs = set()
    batch_rids = []
    stop_watch = threading.Event()

    def watch_out():
        cur_batch = []
        while not stop_watch.is_set():
            try:
                if os.path.isdir(out_dir):
                    for fn in os.listdir(out_dir):
                        if fn.endswith(".proof") and fn not in seen_proofs:
                            seen_proofs.add(fn)
                            cur_batch.append(fn[:-6])
                            if len(cur_batch) == B:
                                batch_times.append(time.monotonic())
                                batch_rids.append(sorted(cur_batch))
                                cur_batch = []
            except Exception:
                pass
            time.sleep(0.005)
        # Final sweep
        try:
            if os.path.isdir(out_dir):
                for fn in os.listdir(out_dir):
                    if fn.endswith(".proof") and fn not in seen_proofs:
                        seen_proofs.add(fn)
                        cur_batch.append(fn[:-6])
                        if len(cur_batch) == B:
                            batch_times.append(time.monotonic())
                            batch_rids.append(sorted(cur_batch))
                            cur_batch = []
        except Exception:
            pass

    vmon = VramMonitor()
    vmon.start()
    wt = threading.Thread(target=watch_out, daemon=True)
    wt.start()

    t0 = time.monotonic()
    with open(log_path, "w") as lf:
        lf.write(f"# CMD: {' '.join(cmd)}\n")
        lf.flush()
        proc = subprocess.run(cmd, stdout=lf, stderr=subprocess.STDOUT, env=BASE_ENV)
    t1 = time.monotonic()

    stop_watch.set()
    wt.join(timeout=2)
    peak_mib = vmon.stop()

    log_txt = open(log_path).read()
    ok = (proc.returncode == 0 and "p258 end 0" in log_txt)
    if not ok:
        print(f"[ERR] {label}: rc={proc.returncode} wall={t1-t0:.2f}s peak_vram={peak_mib/1024:.2f} GiB", flush=True)
        print("\n".join(log_txt.splitlines()[-15:]), flush=True)
        return {
            "label": label,
            "ok": False,
            "returncode": proc.returncode,
            "wall_s": round(t1 - t0, 3),
            "peak_vram_mib": round(peak_mib, 1),
            "peak_vram_gib": round(peak_mib / 1024.0, 2),
            "peak_vram_gb": round(peak_mib * 1048576.0 / 1e9, 2),
            "tail": log_txt.splitlines()[-10:],
        }

    # Compute batch timings
    b0_from_start = round(batch_times[0] - t0, 4) if len(batch_times) >= 1 else None
    b1_steady_s = round(batch_times[1] - batch_times[0], 4) if len(batch_times) >= 2 else None
    steady_s_per_req = round(b1_steady_s / B, 4) if b1_steady_s is not None else None

    all_proofs = sorted([f for f in os.listdir(out_dir) if f.endswith(".proof")])
    proof_bytes = os.path.getsize(f"{out_dir}/{all_proofs[-1]}") if all_proofs else 0
    failed = [f for f in os.listdir(out_dir) if f.endswith(".failed")]

    return {
        "label": label,
        "ok": True,
        "B": B,
        "pos_offset": pos_offset,
        "n_batches": len(batch_times),
        "n_proofs": len(all_proofs),
        "n_failed": len(failed),
        "wall_s": round(t1 - t0, 3),
        "b0_from_start_s": b0_from_start,
        "steady_batch_s": b1_steady_s,
        "steady_s_per_req": steady_s_per_req,
        "steady_ms_per_req": round(steady_s_per_req * 1000.0, 2) if steady_s_per_req is not None else None,
        "peak_vram_mib": round(peak_mib, 1),
        "peak_vram_gib": round(peak_mib / 1024.0, 2),
        "peak_vram_gb": round(peak_mib * 1048576.0 / 1e9, 2),
        "proof_bytes": proof_bytes,
        "proof_mib": round(proof_bytes / (1024.0 * 1024.0), 3),
        "batch_rids": batch_rids,
    }


def verify_one_proof(label, cfg_name, cid, clean_dir, out_dir, rid, pos_offset=0, kv_in=None, kv_out_hash=None, threads=16, pin_numa0=True):
    cmd = []
    if pin_numa0 and NUMA0_CPUS:
        cmd += ["taskset", "-c", NUMA0_CPUS]
    cmd += [
        CP_VERIFY,
        f"{SHM_DIR}/cfg_{cfg_name}",
        f"{SHM_DIR}/ivk_{cfg_name}",
        f"{clean_dir}/{rid}.req",
        f"{out_dir}/{rid}.y",
        f"{out_dir}/{rid}.proof",
        "-id", cid,
        "-j", str(threads),
    ]
    if pos_offset > 0:
        cmd += ["-pos-offset", str(pos_offset)]
    if kv_in:
        cmd += ["-kv-in", kv_in]
    if kv_out_hash:
        cmd += ["-kv-out-hash", kv_out_hash]

    t0 = time.monotonic()
    r = subprocess.run(cmd, capture_output=True, text=True, env=BASE_ENV)
    wall_s = time.monotonic() - t0
    lines = r.stdout.strip().splitlines()
    verdict = lines[-1] if lines else f"ERR(rc={r.returncode})"
    ok = (r.returncode == 0 and verdict == "YES")

    def parse_stage(stage):
        m = re.search(rf"---- stage {stage} ---- \d+ thread\(s\), ([0-9.]+) s", r.stdout)
        return float(m.group(1)) if m else None

    v_log = f"{LOGS_DIR}/verify_{label}.log"
    with open(v_log, "w") as f:
        f.write(f"# CMD: {' '.join(cmd)}\n")
        f.write(f"# wall_s={wall_s:.3f} rc={r.returncode}\n")
        f.write(r.stdout)
        if r.stderr:
            f.write("\n--- STDERR ---\n")
            f.write(r.stderr)

    return {
        "rid": rid,
        "ok": ok,
        "verdict": verdict,
        "verify_wall_s": round(wall_s, 3),
        "verify_key_s": parse_stage("key"),
        "verify_leaf_s": parse_stage("leaf"),
        "verify_request_s": parse_stage("request"),
    }


def run_phase_b():
    print("=== PHASE B: 16-Turn Chained Incremental KV-Prove (c=512, B=1, 512..8192) ===", flush=True)
    res = load_results()
    res.setdefault("phase_b", {})
    cid = get_cid("8b_T512")
    print(f"CID(8b_T512) = {cid}", flush=True)

    bg_pool = ThreadPoolExecutor(max_workers=2)
    verify_futures = {}

    for turn in range(1, 17):
        P = (turn - 1) * 512
        cum_ctx = turn * 512
        label = f"phaseB_t{turn:02d}_P{P}_ctx{cum_ctx}"
        ckpt_in = f"{SHM_DIR}/ckpts/ckpt_t{turn-1:02d}.bin" if turn > 1 else None
        ckpt_out = f"{SHM_DIR}/ckpts/ckpt_t{turn:02d}.bin"
        spool_dir = f"{SHM_DIR}/spools/{label}"

        clean_dir, req_ids = prepare_spool(spool_dir, T=512, V=2048, n_reqs=2, seed_base=1000 + turn, same_payload=True)
        info = run_spool_prove(
            label, "8b_T512", B=1, n_batches=2, spool_dir=spool_dir,
            pos_offset=P, kv_in=ckpt_in, kv_out=ckpt_out
        )
        info["turn"] = turn
        info["cum_ctx"] = cum_ctx

        if not info["ok"]:
            res["phase_b"][label] = info
            save_results(res)
            print(f"[STOP] Phase B failed at Turn {turn} (P={P}, ctx={cum_ctx})!", flush=True)
            break

        P_out, h_kv_out = read_ckpt_hash(ckpt_out)
        info["ckpt_P"] = P_out
        info["ckpt_hash"] = h_kv_out
        info["ckpt_mib"] = round(os.path.getsize(ckpt_out) / (1024.0 * 1024.0), 2)

        # Verify batch-1 proof (the last released proof matching ckpt_out)
        target_rid = info["batch_rids"][-1][0]
        if turn == 1:
            # Verify Turn 1 synchronously to confirm YES + kv_out_hash immediately
            ver = verify_one_proof(
                label, "8b_T512", cid, clean_dir, f"{spool_dir}/out", target_rid,
                pos_offset=P, kv_in=ckpt_in, kv_out_hash=h_kv_out, threads=16, pin_numa0=True
            )
            info["verify"] = ver
            res["phase_b"][label] = info
            save_results(res)
            print(
                f"[B-T{turn:02d}] ctx={cum_ctx:4d} P={P:4d} | steady={info['steady_s_per_req']:.3f}s/req | "
                f"vram={info['peak_vram_gib']:.2f}GiB ({info['peak_vram_gb']:.2f}GB) | "
                f"proof={info['proof_mib']:.2f}MiB | ckpt={info['ckpt_mib']:.0f}MiB | "
                f"verify={ver['verdict']} ({ver['verify_wall_s']:.2f}s)",
                flush=True
            )
            if not ver["ok"]:
                print("[STOP] Turn 1 verification failed!", flush=True)
                break
        else:
            # Launch cp_verify asynchronously on NUMA node 0 while Turn+1 proves on GPU (NUMA node 1)
            res["phase_b"][label] = info
            save_results(res)
            print(
                f"[B-T{turn:02d}] ctx={cum_ctx:4d} P={P:4d} | steady={info['steady_s_per_req']:.3f}s/req | "
                f"vram={info['peak_vram_gib']:.2f}GiB ({info['peak_vram_gb']:.2f}GB) | "
                f"proof={info['proof_mib']:.2f}MiB | ckpt={info['ckpt_mib']:.0f}MiB | verifying async...",
                flush=True
            )
            fut = bg_pool.submit(
                verify_one_proof,
                label, "8b_T512", cid, clean_dir, f"{spool_dir}/out", target_rid,
                P, ckpt_in, h_kv_out, 16, True
            )
            verify_futures[label] = (fut, spool_dir, clean_dir)

        # Clean up spool dir for turn 1 immediately after sync verify
        if turn == 1:
            shutil.rmtree(spool_dir, ignore_errors=True)
            shutil.rmtree(clean_dir, ignore_errors=True)

    # Collect all async verifications
    for label, (fut, spool_dir, clean_dir) in verify_futures.items():
        ver = fut.result()
        res["phase_b"][label]["verify"] = ver
        save_results(res)
        print(f"  [VER] {label}: {ver['verdict']} (wall={ver['verify_wall_s']:.2f}s, req={ver['verify_request_s']}s)", flush=True)
        shutil.rmtree(spool_dir, ignore_errors=True)
        shutil.rmtree(clean_dir, ignore_errors=True)

    bg_pool.shutdown(wait=True)
    print("=== PHASE B COMPLETE ===", flush=True)


def run_phase_c():
    print("=== PHASE C: Batched B=8 Incremental (c=512, Turns 1..8 + Turn 16) ===", flush=True)
    res = load_results()
    res.setdefault("phase_c", {})
    cid = get_cid("8b_T512")

    turns = [1, 2, 3, 4, 5, 6, 7, 8, 16]
    bg_pool = ThreadPoolExecutor(max_workers=2)
    verify_futures = {}

    for turn in turns:
        P = (turn - 1) * 512
        cum_ctx = turn * 512
        label = f"phaseC_B8_t{turn:02d}_P{P}_ctx{cum_ctx}"
        ckpt_in = f"{SHM_DIR}/ckpts/ckpt_t{turn-1:02d}.bin" if turn > 1 else None
        if ckpt_in and not os.path.exists(ckpt_in):
            print(f"[SKIP] {label}: missing {ckpt_in}", flush=True)
            continue
        spool_dir = f"{SHM_DIR}/spools/{label}"
        clean_dir, req_ids = prepare_spool(spool_dir, T=512, V=2048, n_reqs=16, seed_base=5000 + turn * 20, same_payload=False)

        info = run_spool_prove(
            label, "8b_T512", B=8, n_batches=2, spool_dir=spool_dir,
            pos_offset=P, kv_in=ckpt_in, kv_out=None
        )
        info["turn"] = turn
        info["cum_ctx"] = cum_ctx
        res["phase_c"][label] = info
        save_results(res)

        if not info["ok"]:
            print(f"[ERR] Phase C failed at {label}!", flush=True)
            continue

        print(
            f"[C-T{turn:02d}] B=8 ctx={cum_ctx:4d} P={P:4d} | steady={info['steady_s_per_req']:.3f}s/req "
            f"(batch={info['steady_batch_s']:.2f}s) | vram={info['peak_vram_gib']:.2f}GiB ({info['peak_vram_gb']:.2f}GB) | "
            f"proof={info['proof_mib']:.2f}MiB",
            flush=True
        )

        # Verify 2 proofs from batch 1 asynchronously on NUMA node 0 (all 8 have identical format; verify first & last of batch 1)
        b1_rids = info["batch_rids"][-1]
        check_rids = [b1_rids[0], b1_rids[-1]] if len(b1_rids) >= 2 else b1_rids

        def verify_pair(lbl, cdir, odir, rids, p_off, kin):
            outs = []
            for idx, rid in enumerate(rids):
                outs.append(verify_one_proof(f"{lbl}_p{idx}", "8b_T512", cid, cdir, odir, rid, pos_offset=p_off, kv_in=kin, threads=16, pin_numa0=True))
            return {
                "checked": len(outs),
                "all_yes": all(x["ok"] for x in outs),
                "verify_wall_s": outs[0]["verify_wall_s"],
                "verify_request_s": outs[0]["verify_request_s"],
                "details": outs,
            }

        fut = bg_pool.submit(verify_pair, label, clean_dir, f"{spool_dir}/out", check_rids, P, ckpt_in)
        verify_futures[label] = (fut, spool_dir, clean_dir)

    for label, (fut, spool_dir, clean_dir) in verify_futures.items():
        ver = fut.result()
        res["phase_c"][label]["verify"] = ver
        save_results(res)
        print(f"  [VER] {label}: {ver['checked']}/{ver['checked']} {'YES' if ver['all_yes'] else 'FAIL'} (wall={ver['verify_wall_s']:.2f}s, req={ver['verify_request_s']}s)", flush=True)
        shutil.rmtree(spool_dir, ignore_errors=True)
        shutil.rmtree(clean_dir, ignore_errors=True)

    bg_pool.shutdown(wait=True)
    print("=== PHASE C COMPLETE ===", flush=True)


def run_phase_d_t1024():
    print("=== PHASE D1: Direct Static Single-Shot T=1024 (B=1 & B=8) ===", flush=True)
    res = load_results()
    res.setdefault("phase_d", {})
    cid = get_cid("8b_T1024")
    print(f"CID(8b_T1024) = {cid}", flush=True)

    for B in (1, 8):
        label = f"phaseD_static_T1024_B{B}"
        spool_dir = f"{SHM_DIR}/spools/{label}"
        clean_dir, req_ids = prepare_spool(spool_dir, T=1024, V=2048, n_reqs=2 * B, seed_base=9000 + B * 50, same_payload=False)
        info = run_spool_prove(label, "8b_T1024", B=B, n_batches=2, spool_dir=spool_dir)
        info["T"] = 1024
        if info["ok"]:
            b1_rids = info["batch_rids"][-1]
            check_rids = [b1_rids[0], b1_rids[-1]] if len(b1_rids) >= 2 else b1_rids
            outs = []
            for idx, rid in enumerate(check_rids):
                outs.append(verify_one_proof(f"{label}_p{idx}", "8b_T1024", cid, clean_dir, f"{spool_dir}/out", rid, threads=16, pin_numa0=True))
            info["verify"] = {
                "checked": len(outs),
                "all_yes": all(x["ok"] for x in outs),
                "verify_wall_s": outs[0]["verify_wall_s"],
                "verify_request_s": outs[0]["verify_request_s"],
                "details": outs,
            }
            print(
                f"[D-T1024] B={B} | steady={info['steady_s_per_req']:.3f}s/req (batch={info['steady_batch_s']:.2f}s) | "
                f"vram={info['peak_vram_gib']:.2f}GiB ({info['peak_vram_gb']:.2f}GB) | "
                f"proof={info['proof_mib']:.2f}MiB | verify={'YES' if info['verify']['all_yes'] else 'FAIL'} ({outs[0]['verify_wall_s']:.2f}s)",
                flush=True
            )
        res["phase_d"][label] = info
        save_results(res)
        shutil.rmtree(spool_dir, ignore_errors=True)
        shutil.rmtree(clean_dir, ignore_errors=True)

    print("=== PHASE D1 COMPLETE ===", flush=True)


if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else "phase_b"
    if mode == "phase_b":
        run_phase_b()
    elif mode == "phase_c":
        run_phase_c()
    elif mode == "phase_d_t1024":
        run_phase_d_t1024()
    else:
        raise SystemExit(f"Unknown mode: {mode}")

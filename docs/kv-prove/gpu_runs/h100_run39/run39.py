#!/usr/bin/env python3
import hashlib, json, os, re, shutil, struct, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

CP_PROVE = "/workspace/kv-prove/prover/build/hc/test_build/cp_prove"
CP_VERIFY = "/workspace/bin/cp_verify"
SPOOL_PY = "/workspace/kv-prove/driver/spool.py"
RUN_DIR = "/workspace/run39"
TEST_COINS = f"{RUN_DIR}/test_coins.bin"

with open(TEST_COINS, "wb") as f:
    for b in range(32):
        f.write(bytes([(b * 37 + i * 13 + 7) & 0xFF for i in range(32)]))

def read_cid(cfg_name):
    txt = open(f"{RUN_DIR}/cid_{cfg_name}.txt").read().strip()
    return txt.split("=")[-1].strip()

def make_req_file(path, T, seed):
    toks = [(seed * 17 + i * 3 + 1) % 16384 for i in range(T)]
    body = struct.pack(f"<{T+2}I", *toks, T - 1, T)
    with open(path, "wb") as f:
        f.write(body)

def prepare_spool_template(tpl_dir, T, n_reqs):
    if os.path.exists(tpl_dir):
        shutil.rmtree(tpl_dir)
    os.makedirs(tpl_dir, mode=0o700, exist_ok=True)
    req_dir = tpl_dir + "_reqs"
    if os.path.exists(req_dir):
        shutil.rmtree(req_dir)
    os.makedirs(req_dir, exist_ok=True)
    for j in range(n_reqs):
        rf = f"{req_dir}/req_{j}.bin"
        make_req_file(rf, T, j + 1)
        subprocess.run(["python3", SPOOL_PY, "lay", tpl_dir, rf], check=True, stdout=subprocess.DEVNULL)
    return tpl_dir

def clone_spool(tpl_dir, dst_dir):
    if os.path.exists(dst_dir):
        shutil.rmtree(dst_dir)
    os.makedirs(dst_dir, mode=0o700)
    if os.path.exists(f"{tpl_dir}/mark.txt"):
        shutil.copy2(f"{tpl_dir}/mark.txt", f"{dst_dir}/mark.txt")
    os.makedirs(f"{dst_dir}/in", mode=0o700)
    os.makedirs(f"{dst_dir}/out", mode=0o700)
    for fn in sorted(os.listdir(f"{tpl_dir}/in")):
        if fn.endswith(".req"):
            shutil.copy2(f"{tpl_dir}/in/{fn}", f"{dst_dir}/in/{fn}")

def parse_prove_log(log_path, B):
    txt = open(log_path).read()
    batches = []
    for line in txt.splitlines():
        if line.startswith("measure: batch "):
            def g(k):
                m = re.search(rf"\b{k}\s+([0-9.]+)", line)
                return float(m.group(1)) if m else 0.0
            waves = g("waves")
            fb, fw, fn, ff, cl, hd = g("fold_begin"), g("fold_walk"), g("fold_next"), g("fold_finish"), g("claims"), g("head")
            fold = fb + fw + fn + ff + cl
            total_s = waves + fold + hd
            batches.append({
                "total_s": round(total_s, 4),
                "ms_per_req": round(total_s * 1000.0 / B, 2),
                "waves_s": round(waves, 4),
                "waves_ms_req": round(waves * 1000.0 / B, 2),
                "fold_s": round(fold, 4),
                "fold_walk_s": round(fw, 4),
                "fold_next_s": round(fn, 4),
                "fold_finish_s": round(ff, 4),
                "claims_s": round(cl, 4),
                "head_s": round(hd, 4),
                "loader_rebuild_s": round(g("loader_rebuild"), 4),
                "loader_read_s": round(g("loader_read"), 4),
                "proof_bytes": int(g("bytes")),
            })
    passes = [l for l in txt.splitlines() if l.startswith("measure: pass ")]
    last_pass = {}
    if passes:
        lp = passes[-1]
        for k in ["forward", "tables", "sums", "rows", "closing", "attention", "head", "frame", "end"]:
            m = re.search(rf"\b{k}\s+([0-9.]+)/([0-9.]+)", lp)
            if m:
                last_pass[k + "_gpu_s"] = float(m.group(1))
                last_pass[k + "_host_s"] = float(m.group(2))
    vrams = [float(m.group(1)) for m in re.finditer(r"([0-9.]+) of [0-9.]+ GB of GPU memory are in use", txt)]
    vrams += [float(m.group(1)) for m in re.finditer(r"GPU memory at the end, GB:\s*([0-9.]+)", txt)]
    peak_vram = max(vrams) if vrams else 0.0
    hbm_lines = [l for l in txt.splitlines() if "hbm" in l.lower() or "cache" in l.lower() or "async" in l.lower()]
    return {
        "batches": batches,
        "steady": batches[-1] if batches else None,
        "warmup": batches[0] if batches else None,
        "last_pass": last_pass,
        "peak_vram_gb": peak_vram,
        "hbm_notes": hbm_lines[:8],
    }

def verify_spool_proofs(label, cfg_name, tpl_dir, spool_dir, kv_in=None):
    cid = read_cid(cfg_name)
    cfg_dir = f"{RUN_DIR}/cfg_{cfg_name}"
    ivk_dir = f"{RUN_DIR}/ivk_{cfg_name}"
    out_dir = f"{spool_dir}/out"
    proofs = sorted([f for f in os.listdir(out_dir) if f.endswith(".proof")])
    if not proofs:
        return {"count": 0, "all_yes": False, "hashes": {}}

    tmp_req_dir = f"{spool_dir}/clean_reqs"
    os.makedirs(tmp_req_dir, exist_ok=True)
    hashes = {}
    tasks = []
    for pf in proofs:
        rid = pf[:-6]
        pf_path = f"{out_dir}/{pf}"
        y_path = f"{out_dir}/{rid}.y"
        hashes[rid] = hashlib.sha256(open(pf_path, "rb").read()).hexdigest()
        raw_req = open(f"{tpl_dir}/in/{rid}.req", "rb").read()
        clean_req = f"{tmp_req_dir}/{rid}.req"
        open(clean_req, "wb").write(raw_req[:-32])
        cmd = [CP_VERIFY, cfg_dir, ivk_dir, clean_req, y_path, pf_path, "-id", cid, "-j", "16"]
        if kv_in:
            cmd += ["-pos-offset", "512", "-kv-in", kv_in]
        tasks.append((rid, cmd))

    def run_one(item):
        rid, cmd = item
        r = subprocess.run(cmd, capture_output=True, text=True)
        ok = (r.returncode == 0 and r.stdout.strip().endswith("YES"))
        tail = r.stdout.strip().splitlines()[-3:] if r.stdout.strip() else [r.stderr.strip()]
        return rid, ok, tail

    results = []
    with ThreadPoolExecutor(max_workers=12) as ex:
        for res in ex.map(run_one, tasks):
            results.append(res)

    all_yes = all(ok for _, ok, _ in results)
    with open(f"{RUN_DIR}/verify_{label}.log", "w") as vf:
        for rid, ok, tail in results:
            status_str = "YES" if ok else "FAIL"
            vf.write(f"{rid}: {status_str} | {tail}\n")
    return {"count": len(proofs), "all_yes": all_yes, "hashes": hashes}

def run_spool_case(label, cfg_name, B, tpl_dir, extra_flags=None, kv_in=None):
    spool_dir = f"{RUN_DIR}/spool_{label}"
    clone_spool(tpl_dir, spool_dir)
    log_path = f"{RUN_DIR}/prove_{label}.log"
    cmd = [
        CP_PROVE,
        "-isk", f"{RUN_DIR}/isk_{cfg_name}",
        "-spool", spool_dir,
        "-batch", str(B),
        "-in-step", "1",
        "-most-batches", "2",
        "-end-when-empty",
        "-measure",
        "-test-coins", TEST_COINS,
    ]
    if kv_in:
        cmd += ["-pos-offset", "512", "-kv-in", kv_in]
    if extra_flags:
        cmd += extra_flags
    cmd_str = " ".join(cmd)
    print(f"[RUN] {label}: {cmd_str}", flush=True)
    t0 = time.time()
    with open(log_path, "w") as lf:
        r = subprocess.run(cmd, stdout=lf, stderr=subprocess.STDOUT)
    dt = time.time() - t0
    if r.returncode != 0:
        print(f"[ERR] {label} exited {r.returncode} after {dt:.1f}s! Tail:", flush=True)
        print("\n".join(open(log_path).read().splitlines()[-20:]), flush=True)
        return {"label": label, "error": r.returncode}
    parsed = parse_prove_log(log_path, B)
    ver = verify_spool_proofs(label, cfg_name, tpl_dir, spool_dir, kv_in=kv_in)
    parsed["label"] = label
    parsed["wall_s"] = round(dt, 2)
    parsed["verify"] = {"count": ver["count"], "all_yes": ver["all_yes"]}
    parsed["proof_hashes"] = ver["hashes"]
    st = parsed["steady"]
    ver_str = "YES" if ver["all_yes"] else "FAIL"
    fh = parsed["last_pass"].get("frame_host_s", 0.0)
    fg = parsed["last_pass"].get("frame_gpu_s", 0.0)
    print(
        f"[OK]  {label}: steady={st['ms_per_req']:.1f} ms/req "
        f"(total={st['total_s']:.3f}s, waves={st['waves_s']:.3f}s, fold={st['fold_s']:.3f}s, "
        f"fw={st['fold_walk_s']:.3f}s, fn={st['fold_next_s']:.3f}s, ff={st['fold_finish_s']:.3f}s, "
        f"frame={fg:.3f}/{fh:.3f}s, vram={parsed['peak_vram_gb']:.2f} GB) "
        f"verify={ver['count']}/{ver['count']} {ver_str}",
        flush=True,
    )
    if parsed["hbm_notes"]:
        print("      hbm:", " | ".join(parsed["hbm_notes"][:3]), flush=True)
    return parsed

def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else "all"
    results = {}
    res_file = f"{RUN_DIR}/run39_results.json"
    if os.path.exists(res_file):
        results = json.load(open(res_file))

    def save():
        with open(res_file, "w") as f:
            json.dump(results, f, indent=2)

    if mode in ("all", "t512"):
        tpl_b1 = prepare_spool_template(f"{RUN_DIR}/tpl_t512_b1", 512, 2)
        tpl_b8 = prepare_spool_template(f"{RUN_DIR}/tpl_t512_b8", 512, 16)
        results["t512_b1_base"] = run_spool_case("t512_b1_base", "8b_T512", 1, tpl_b1, [])
        save()
        results["t512_b1_bet1"] = run_spool_case("t512_b1_bet1", "8b_T512", 1, tpl_b1, ["-hbm-cache"])
        save()
        results["t512_b8_base"] = run_spool_case("t512_b8_base", "8b_T512", 8, tpl_b8, [])
        save()
        results["t512_b8_bet1"] = run_spool_case("t512_b8_bet1", "8b_T512", 8, tpl_b8, ["-hbm-cache"])
        save()

    if mode == "reverify_t512":
        for label, tpl in [
            ("t512_b1_base", f"{RUN_DIR}/tpl_t512_b1"),
            ("t512_b1_bet1", f"{RUN_DIR}/tpl_t512_b1"),
            ("t512_b8_base", f"{RUN_DIR}/tpl_t512_b8"),
            ("t512_b8_bet1", f"{RUN_DIR}/tpl_t512_b8"),
        ]:
            ver = verify_spool_proofs(label, "8b_T512", tpl, f"{RUN_DIR}/spool_{label}")
            results[label]["verify"] = {"count": ver["count"], "all_yes": ver["all_yes"]}
            print(f"[VER] {label}: {ver['count']}/{ver['count']} {'YES' if ver['all_yes'] else 'FAIL'}", flush=True)
            save()

    if mode in ("all", "inc"):
        kv_in_dir = f"{RUN_DIR}/kv_t0_in"
        kv_out_dir = f"{RUN_DIR}/kv_t0_out"
        kv_ckpt = f"{RUN_DIR}/kv_p512.bin"
        if not os.path.exists(kv_ckpt):
            shutil.rmtree(kv_in_dir, ignore_errors=True)
            shutil.rmtree(kv_out_dir, ignore_errors=True)
            os.makedirs(kv_in_dir, mode=0o700)
            make_req_file(f"{kv_in_dir}/req.req", 512, 99)
            cmd_t0 = [
                CP_PROVE, "-isk", f"{RUN_DIR}/isk_8b_T512",
                "-in", kv_in_dir, "-out", kv_out_dir,
                "-kv-out", kv_ckpt, "-measure", "-test-coins", TEST_COINS,
            ]
            print("[RUN] kv_t0_ckpt:", " ".join(cmd_t0), flush=True)
            with open(f"{RUN_DIR}/prove_kv_t0_ckpt.log", "w") as lf:
                subprocess.run(cmd_t0, stdout=lf, stderr=subprocess.STDOUT, check=True)
        assert os.path.exists(kv_ckpt), "kv_p512.bin not created!"

        tpl_inc_b1 = prepare_spool_template(f"{RUN_DIR}/tpl_inc_b1", 512, 2)
        tpl_inc_b8 = prepare_spool_template(f"{RUN_DIR}/tpl_inc_b8", 512, 16)
        results["inc_b1_base"] = run_spool_case("inc_b1_base", "8b_T512", 1, tpl_inc_b1, [], kv_in=kv_ckpt)
        save()
        results["inc_b1_bet1"] = run_spool_case("inc_b1_bet1", "8b_T512", 1, tpl_inc_b1, ["-hbm-cache"], kv_in=kv_ckpt)
        save()
        results["inc_b8_base"] = run_spool_case("inc_b8_base", "8b_T512", 8, tpl_inc_b8, [], kv_in=kv_ckpt)
        save()
        results["inc_b8_bet1"] = run_spool_case("inc_b8_bet1", "8b_T512", 8, tpl_inc_b8, ["-hbm-cache"], kv_in=kv_ckpt)
        save()

    if mode in ("all", "t1024"):
        tpl_1024_b1 = prepare_spool_template(f"{RUN_DIR}/tpl_t1024_b1", 1024, 2)
        tpl_1024_b8 = prepare_spool_template(f"{RUN_DIR}/tpl_t1024_b8", 1024, 16)
        results["t1024_b1_base"] = run_spool_case("t1024_b1_base", "8b_T1024", 1, tpl_1024_b1, [])
        save()
        results["t1024_b1_bet1"] = run_spool_case("t1024_b1_bet1", "8b_T1024", 1, tpl_1024_b1, ["-hbm-cache"])
        save()
        results["t1024_b8_base"] = run_spool_case("t1024_b8_base", "8b_T1024", 8, tpl_1024_b8, [])
        save()
        results["t1024_b8_bet1"] = run_spool_case("t1024_b8_bet1", "8b_T1024", 8, tpl_1024_b8, ["-hbm-cache"])
        save()

    if mode in ("all", "t128"):
        tpl_128_b1 = prepare_spool_template(f"{RUN_DIR}/tpl_t128_b1", 128, 2)
        results["t128_b1_base"] = run_spool_case("t128_b1_base", "8b_T128", 1, tpl_128_b1, [])
        save()
        results["t128_b1_bet1"] = run_spool_case("t128_b1_bet1", "8b_T128", 1, tpl_128_b1, ["-hbm-cache"])
        save()

    print("=== DONE ===", flush=True)

if __name__ == "__main__":
    main()

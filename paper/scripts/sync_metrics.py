#!/usr/bin/env python3
"""Zero-manual-copying raw-log-to-LaTeX provenance pipeline for KV-Prove.

Reads archived raw GPU measurement logs and lab notebooks directly (read-only),
extracts every empirical metric with exact `<source_file>:<line_number>`
provenance, computes all derived sums/ratios/deltas in Python, and emits:
  1. paper/generated_metrics.json  (machine-readable provenance ledger)
  2. paper/generated_metrics.tex   (LaTeX \\newcommand macros, letters-only names)

Usage:
  python3 paper/scripts/sync_metrics.py          # generate JSON + TeX
  python3 paper/scripts/sync_metrics.py --check  # generate, verify & print audit table
"""

from __future__ import annotations

import argparse
import csv
import json
import math
import re
import subprocess
import sys
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

SCRIPT_PATH = Path(__file__).resolve()
PAPER_DIR = SCRIPT_PATH.parent.parent
REPO_ROOT = PAPER_DIR.parent
RAW_LOGS_DIR = PAPER_DIR / "data" / "raw_logs"

H100_RUN37_DIR = RAW_LOGS_DIR / "h100_run37"
H100_RUN38_DIR = RAW_LOGS_DIR / "h100_run38"
H100_RUN39_DIR = RAW_LOGS_DIR / "h100_run39"
H100_RUN40_DIR = RAW_LOGS_DIR / "h100_run40"

DOCS_CANDIDATES = [
    RAW_LOGS_DIR / "docs_kv_prove",
    REPO_ROOT / "docs" / "kv-prove",
]


def rel_path(path: Path) -> str:
    """Return a clean repo-relative POSIX path string for provenance records."""
    try:
        return path.resolve().relative_to(REPO_ROOT).as_posix()
    except ValueError:
        return path.as_posix()


def resolve_docs_root() -> Path:
    for cand in DOCS_CANDIDATES:
        if (cand / "RTX4090_LAB_NOTEBOOK.md").exists():
            return cand
    raise FileNotFoundError(
        f"Could not locate kv-prove docs directory in any of: {DOCS_CANDIDATES}"
    )


@dataclass
class MetricRecord:
    key: str
    value: float
    unit: str
    source: Optional[str] = None
    derived_from: List[str] = field(default_factory=list)
    formula: Optional[str] = None
    tex_macro: Optional[str] = None
    tex_fmt: str = "{:.2f}"

    def formatted(self) -> str:
        return self.tex_fmt.format(self.value)

    def to_dict(self) -> Dict[str, Any]:
        d: Dict[str, Any] = {
            "value": self.value,
            "formatted": self.formatted(),
            "unit": self.unit,
        }
        if self.source is not None:
            d["source"] = self.source
        if self.derived_from:
            d["derived_from"] = self.derived_from
        if self.formula is not None:
            d["formula"] = self.formula
        if self.tex_macro is not None:
            d["tex_macro"] = self.tex_macro
        return d


# ---------------------------------------------------------------------------
# Low-level raw log & markdown parsers (each returns (value, "path:line"))
# ---------------------------------------------------------------------------

def parse_prove_log_batch(log_path: Path, batch_idx: Optional[int] = None) -> Dict[str, Tuple[float, str]]:
    """Parse the last (or specified) `measure: batch` line and `# GPU memory at the end` line."""
    lines = log_path.read_text(encoding="utf-8").splitlines()
    batch_matches: List[Tuple[int, re.Match[str]]] = []
    vram_match: Optional[Tuple[int, float]] = None
    pass_matches: List[Tuple[int, re.Match[str]]] = []

    batch_re = re.compile(
        r"^measure: batch (\d+) members (\d+).*?"
        r"start (\d+\.\d+).*?waves (\d+\.\d+).*?"
        r"fold_walk (\d+\.\d+) fold_finish (\d+\.\d+).*?"
        r"staged (\d+\.\d+).*?bytes (\d+).*?fold_next (\d+\.\d+)"
    )
    vram_re = re.compile(r"^# GPU memory at the end, GB:\s*(\d+\.\d+)\s+of\s+")
    pass_re = re.compile(
        r"^measure: pass (\d+) stages .*?"
        r"forward (\d+\.\d+)/\d+\.\d+ .*?"
        r"closing (\d+\.\d+)/\d+\.\d+ "
        r"attention (\d+\.\d+)/\d+\.\d+"
    )

    for idx, line in enumerate(lines, start=1):
        bm = batch_re.search(line)
        if bm:
            batch_matches.append((idx, bm))
        vm = vram_re.search(line)
        if vm:
            vram_match = (idx, float(vm.group(1)))
        pm = pass_re.search(line)
        if pm:
            pass_matches.append((idx, pm))

    if not batch_matches:
        raise ValueError(f"No `measure: batch` line found in {log_path}")
    if vram_match is None:
        raise ValueError(f"No `# GPU memory at the end, GB:` line found in {log_path}")

    if batch_idx is None:
        bln, bm = batch_matches[-1]
    else:
        chosen = [pair for pair in batch_matches if int(pair[1].group(1)) == batch_idx]
        if not chosen:
            raise ValueError(f"Batch {batch_idx} not found in {log_path}")
        bln, bm = chosen[-1]

    members = int(bm.group(2))
    start_s = float(bm.group(3))
    waves_s = float(bm.group(4))
    fold_walk_s = float(bm.group(5))
    fold_finish_s = float(bm.group(6))
    staged_s = float(bm.group(7))
    proof_bytes = int(bm.group(8))
    fold_next_s = float(bm.group(9))

    batch_total_s = round(staged_s - start_s, 6)
    per_req_s = batch_total_s / members
    log_label = rel_path(log_path)
    src_batch = f"{log_label}:{bln}"
    src_vram = f"{log_label}:{vram_match[0]}"

    out: Dict[str, Tuple[float, str]] = {
        "batch_total_s": (batch_total_s, src_batch),
        "per_req_s": (per_req_s, src_batch),
        "waves_s": (waves_s, src_batch),
        "fold_ms": ((fold_walk_s + fold_finish_s + fold_next_s) * 1000.0, src_batch),
        "proof_bytes": (float(proof_bytes), src_batch),
        "vram_gb": (vram_match[1], src_vram),
    }
    if pass_matches:
        pln, pm = pass_matches[-1]
        src_pass = f"{log_label}:{pln}"
        out["fwd_s"] = (float(pm.group(2)), src_pass)
        out["closing_ms"] = (float(pm.group(3)) * 1000.0, src_pass)
        out["attn_ms"] = (float(pm.group(4)) * 1000.0, src_pass)
    return out


def parse_csv_row(csv_path: Path, predicate) -> Tuple[Dict[str, str], str]:
    with csv_path.open("r", encoding="utf-8", newline="") as f:
        reader = csv.DictReader(f)
        for line_no, row in enumerate(reader, start=2):
            if predicate(row):
                return row, f"{rel_path(csv_path)}:{line_no}"
    raise ValueError(f"Matching row not found in {csv_path}")


def parse_tsv_row(tsv_path: Path, key_col: str, key_val: str) -> Tuple[Dict[str, str], str]:
    with tsv_path.open("r", encoding="utf-8", newline="") as f:
        reader = csv.DictReader(f, delimiter="\t")
        for line_no, row in enumerate(reader, start=2):
            if row.get(key_col) == key_val:
                return row, f"{rel_path(tsv_path)}:{line_no}"
    raise ValueError(f"Row {key_col}={key_val!r} not found in {tsv_path}")


def parse_regex_in_lines(lines: List[str], src_label: str, pattern: str, group: int = 1) -> Tuple[float, str]:
    rx = re.compile(pattern)
    for line_no, line in enumerate(lines, start=1):
        m = rx.search(line)
        if m:
            raw = m.group(group).replace(",", "").replace("_", "")
            return float(raw), f"{src_label}:{line_no}"
    raise ValueError(f"Pattern {pattern!r} not found in {src_label}")


def parse_regex_in_file(path: Path, pattern: str, group: int = 1) -> Tuple[float, str]:
    return parse_regex_in_lines(
        path.read_text(encoding="utf-8").splitlines(), rel_path(path), pattern, group=group
    )


def find_json_field_line(lines: List[str], src_label: str, block_key: str, field_key: str) -> str:
    """Locate the exact line number of `field_key` inside the JSON object keyed by `block_key`."""
    block_pat = f'"{block_key}":'
    field_pat = f'"{field_key}":'
    in_block = False
    for line_no, line in enumerate(lines, start=1):
        if not in_block:
            if block_pat in line:
                in_block = True
        else:
            if field_pat in line:
                return f"{src_label}:{line_no}"
    return f"{src_label}:1"


# ---------------------------------------------------------------------------
# Metric extraction & derivation
# ---------------------------------------------------------------------------

def collect_all_metrics() -> Dict[str, MetricRecord]:
    docs_root = resolve_docs_root()
    rtx_nb = docs_root / "RTX4090_LAB_NOTEBOOK.md"
    h100_nb = docs_root / "H100_SXM5_LAB_NOTEBOOK.md"
    run35_md = docs_root / "gpu_runs" / "2026-12-18_rtx4090_tensorcore_t512_run35.md"
    run36_md = docs_root / "gpu_runs" / "2026-12-18_rtx4090_part2_rect_attn_soundness_run36.md"
    run37_md = docs_root / "gpu_runs" / "2026-12-18_h100_sxm5_headline_run37.md"
    run38_md = docs_root / "gpu_runs" / "2026-12-18_h100_sxm5_incremental_run38.md"

    metrics: Dict[str, MetricRecord] = {}

    def add_raw(
        key: str,
        val: float,
        src: str,
        unit: str,
        tex_macro: Optional[str] = None,
        tex_fmt: str = "{:.2f}",
    ) -> float:
        metrics[key] = MetricRecord(
            key=key,
            value=val,
            unit=unit,
            source=src,
            tex_macro=tex_macro,
            tex_fmt=tex_fmt,
        )
        return val

    def add_derived(
        key: str,
        val: float,
        derived_from: List[str],
        formula: str,
        unit: str,
        tex_macro: Optional[str] = None,
        tex_fmt: str = "{:.2f}",
    ) -> float:
        metrics[key] = MetricRecord(
            key=key,
            value=val,
            unit=unit,
            derived_from=derived_from,
            formula=formula,
            tex_macro=tex_macro,
            tex_fmt=tex_fmt,
        )
        return val

    # =========================================================================
    # 1. H100 SXM5 8B-scale (Runs #37 & #38 raw logs + results.csv + run38.md)
    # =========================================================================
    r37_logs = H100_RUN37_DIR / "logs"
    r38_logs = H100_RUN38_DIR / "logs"
    r37_csv = H100_RUN37_DIR / "results.csv"

    p_8b_t512_b1 = parse_prove_log_batch(r37_logs / "prove_8b_T512_spool_B1.log")
    p_8b_t512_b8 = parse_prove_log_batch(r37_logs / "prove_8b_T512_spool_B8.log")
    p_8b_t1024_b1 = parse_prove_log_batch(r37_logs / "prove_8b_T1024_spool_B1.log")
    p_8b_t1024_b8 = parse_prove_log_batch(r37_logs / "prove_8b_T1024_spool_B8.log")

    p_8b_inc_b1 = parse_prove_log_batch(r38_logs / "prove_8b_P512_spool_B1.log")
    p_8b_inc_b8 = parse_prove_log_batch(r38_logs / "prove_8b_P512_spool_B8.log")
    p_8b_t2048_b1 = parse_prove_log_batch(r38_logs / "prove_8b_T2048_B1.log")

    row_t1024_b1, src_row_t1024_b1 = parse_csv_row(
        r37_csv, lambda r: r["mode"] == "spool_B1" and r["T"] == "1024"
    )
    row_t1024_b8, src_row_t1024_b8 = parse_csv_row(
        r37_csv, lambda r: r["mode"] == "spool_B8" and r["T"] == "1024"
    )

    h8_t512_b1_s = add_raw("h100_8b_t512_b1_prove_s", *p_8b_t512_b1["per_req_s"], "s", "mHOneEightBTFiveTwelveBOne", "{:.3f}")
    h8_t512_b1_vram = add_raw("h100_8b_t512_b1_vram_gb", *p_8b_t512_b1["vram_gb"], "GB", "mHOneEightBTFiveTwelveVramBOne", "{:.1f}")
    h8_t512_b8_s = add_raw("h100_8b_t512_b8_prove_s", *p_8b_t512_b8["per_req_s"], "s/req", "mHOneEightBTFiveTwelveBEight", "{:.3f}")
    add_raw("h100_8b_t512_b8_fwd_s", *p_8b_t512_b8["fwd_s"], "s")

    h8_t1024_b1_s = add_raw("h100_8b_t1024_b1_prove_s", *p_8b_t1024_b1["per_req_s"], "s", "mHOneEightBFullBOne", "{:.3f}")
    h8_t1024_b1_vram = add_raw("h100_8b_t1024_b1_vram_gb", *p_8b_t1024_b1["vram_gb"], "GB", "mHOneEightBFullVramBOne", "{:.2f}")
    add_derived("h100_8b_t1024_b1_vram_gb_1dp", h8_t1024_b1_vram, ["h100_8b_t1024_b1_vram_gb"], "round(v, 1)", "GB", "mHOneEightBFullVramBOneShort", "{:.1f}")
    h8_t1024_b1_bytes = add_raw("h100_8b_t1024_b1_proof_bytes", *p_8b_t1024_b1["proof_bytes"], "B")
    add_derived("h100_8b_t1024_b1_proof_mib", h8_t1024_b1_bytes / 1048576.0, ["h100_8b_t1024_b1_proof_bytes"], "bytes / 1048576", "MiB", "mHOneEightBFullProofBOne", "{:.2f}")
    h8_t1024_b1_ver = add_raw("h100_8b_t1024_b1_verify_s", float(row_t1024_b1["verify_s"]), src_row_t1024_b1, "s", "mHOneEightBFullVerifyBOne", "{:.2f}")

    h8_t1024_b8_s = add_raw("h100_8b_t1024_b8_prove_s", *p_8b_t1024_b8["per_req_s"], "s/req", "mHOneEightBFullBEight", "{:.3f}")
    h8_t1024_b8_vram = add_raw("h100_8b_t1024_b8_vram_gb", *p_8b_t1024_b8["vram_gb"], "GB", "mHOneEightBFullVramBEight", "{:.2f}")
    h8_t1024_b8_bytes = add_raw("h100_8b_t1024_b8_proof_bytes", *p_8b_t1024_b8["proof_bytes"], "B")
    add_derived("h100_8b_t1024_b8_proof_mib", h8_t1024_b8_bytes / 1048576.0, ["h100_8b_t1024_b8_proof_bytes"], "bytes / 1048576", "MiB", "mHOneEightBFullProofBEight", "{:.2f}")
    h8_t1024_b8_ver = add_raw("h100_8b_t1024_b8_verify_s", float(row_t1024_b8["verify_s"]), src_row_t1024_b8, "s", "mHOneEightBFullVerifyBEight", "{:.2f}")

    h8_inc_b1_s = add_raw("h100_8b_inc_p512_b1_prove_s", *p_8b_inc_b1["per_req_s"], "s", "mHOneEightBIncBOne", "{:.3f}")
    add_derived("h100_8b_inc_p512_b1_prove_s_2dp", h8_inc_b1_s, ["h100_8b_inc_p512_b1_prove_s"], "round(v, 2)", "s", "mHOneEightBIncBOneShort", "{:.2f}")
    h8_inc_b1_vram = add_raw("h100_8b_inc_p512_b1_vram_gb", *p_8b_inc_b1["vram_gb"], "GB", "mHOneEightBIncVramBOne", "{:.2f}")
    h8_inc_b1_bytes = add_raw("h100_8b_inc_p512_b1_proof_bytes", *p_8b_inc_b1["proof_bytes"], "B")
    add_derived("h100_8b_inc_p512_b1_proof_mib", h8_inc_b1_bytes / 1048576.0, ["h100_8b_inc_p512_b1_proof_bytes"], "bytes / 1048576", "MiB", "mHOneEightBIncProofBOne", "{:.2f}")
    h8_inc_b1_ver_val, h8_inc_b1_ver_src = parse_regex_in_file(
        run38_md, r"\*\*KV-Prove `B=1`\*\*.*?\|\s*`(\d+\.\d+)\s*s`\s*\(`12\.42"
    )
    h8_inc_b1_ver = add_raw("h100_8b_inc_p512_b1_verify_s", h8_inc_b1_ver_val, h8_inc_b1_ver_src, "s", "mHOneEightBIncVerifyBOne", "{:.2f}")

    h8_inc_b8_s = add_raw("h100_8b_inc_p512_b8_prove_s", *p_8b_inc_b8["per_req_s"], "s/req", "mHOneEightBIncBEight", "{:.3f}")
    add_derived("h100_8b_inc_p512_b8_prove_s_2dp", h8_inc_b8_s, ["h100_8b_inc_p512_b8_prove_s"], "round(v, 2)", "s/req", "mHOneEightBIncBEightShort", "{:.2f}")
    h8_inc_b8_vram = add_raw("h100_8b_inc_p512_b8_vram_gb", *p_8b_inc_b8["vram_gb"], "GB", "mHOneEightBIncVramBEight", "{:.2f}")
    add_derived("h100_8b_inc_p512_b8_vram_gb_1dp", h8_inc_b8_vram, ["h100_8b_inc_p512_b8_vram_gb"], "round(v, 1)", "GB", "mHOneEightBIncVramBEightShort", "{:.1f}")
    h8_inc_b8_bytes = add_raw("h100_8b_inc_p512_b8_proof_bytes", *p_8b_inc_b8["proof_bytes"], "B")
    add_derived("h100_8b_inc_p512_b8_proof_mib", h8_inc_b8_bytes / 1048576.0, ["h100_8b_inc_p512_b8_proof_bytes"], "bytes / 1048576", "MiB", "mHOneEightBIncProofBEight", "{:.2f}")
    h8_inc_b8_ver_val, h8_inc_b8_ver_src = parse_regex_in_file(
        run38_md, r"\*\*KV-Prove `B=8`\*\*.*?\|\s*`(\d+\.\d+)\s*s`\s*\(`12\.49"
    )
    h8_inc_b8_ver = add_raw("h100_8b_inc_p512_b8_verify_s", h8_inc_b8_ver_val, h8_inc_b8_ver_src, "s", "mHOneEightBIncVerifyBEight", "{:.2f}")
    add_derived("h100_8b_inc_p512_b8_verify_s_1dp", h8_inc_b8_ver, ["h100_8b_inc_p512_b8_verify_s"], "round(v, 1)", "s", "mHOneEightBIncVerifyBEightShort", "{:.1f}")
    add_raw("h100_8b_inc_p512_b8_fwd_s", *p_8b_inc_b8["fwd_s"], "s", "mHOneEightBIncFwdBEight", "{:.2f}")

    # T=2048 ceiling probe
    h8_t2048_s = add_raw("h100_8b_t2048_b1_prove_s", *p_8b_t2048_b1["per_req_s"], "s", "mHOneEightBTTwoKProve", "{:.3f}")
    h8_t2048_vram = add_raw("h100_8b_t2048_b1_vram_gb", *p_8b_t2048_b1["vram_gb"], "GB", "mHOneEightBTTwoKVram", "{:.2f}")
    add_derived("h100_8b_t2048_b1_vram_gb_1dp", h8_t2048_vram, ["h100_8b_t2048_b1_vram_gb"], "round(v, 1)", "GB", "mHOneEightBTTwoKVramShort", "{:.1f}")
    h8_t2048_bytes = add_raw("h100_8b_t2048_b1_proof_bytes", *p_8b_t2048_b1["proof_bytes"], "B")
    add_derived("h100_8b_t2048_b1_proof_mib", h8_t2048_bytes / 1048576.0, ["h100_8b_t2048_b1_proof_bytes"], "bytes / 1048576", "MiB", "mHOneEightBTTwoKProof", "{:.2f}")
    h8_t2048_ver_val, h8_t2048_ver_src = parse_regex_in_file(
        run38_md, r"\*\*Unmodified `T=2048, B=1`\*\*.*?\|\s*`(\d+\.\d+)\s*s`"
    )
    add_raw("h100_8b_t2048_b1_verify_s", h8_t2048_ver_val, h8_t2048_ver_src, "s", "mHOneEightBTTwoKVerify", "{:.2f}")

    # Derived H100 8B three-regime cumulative & ratios
    h8_inc_cum_b8 = add_derived(
        "h100_8b_inc_cum_b8_s",
        h8_t512_b8_s + h8_inc_b8_s,
        ["h100_8b_t512_b8_prove_s", "h100_8b_inc_p512_b8_prove_s"],
        "t512_b8 + inc_p512_b8",
        "s/req",
        "mHOneEightBIncCumBEight",
        "{:.3f}",
    )
    h8_inc_cum_b1 = add_derived(
        "h100_8b_inc_cum_b1_s",
        h8_t512_b1_s + h8_inc_b1_s,
        ["h100_8b_t512_b1_prove_s", "h100_8b_inc_p512_b1_prove_s"],
        "t512_b1 + inc_p512_b1",
        "s",
        "mHOneEightBIncCumBOne",
        "{:.3f}",
    )
    h8_naive_cum_b8 = add_derived(
        "h100_8b_naive_cum_b8_s",
        h8_t512_b8_s + h8_t1024_b8_s,
        ["h100_8b_t512_b8_prove_s", "h100_8b_t1024_b8_prove_s"],
        "t512_b8 + t1024_b8",
        "s/req",
        "mHOneEightBNaiveCumBEight",
        "{:.3f}",
    )
    h8_naive_cum_b1 = add_derived(
        "h100_8b_naive_cum_b1_s",
        h8_t512_b1_s + h8_t1024_b1_s,
        ["h100_8b_t512_b1_prove_s", "h100_8b_t1024_b1_prove_s"],
        "t512_b1 + t1024_b1",
        "s",
        "mHOneEightBNaiveCumBOne",
        "{:.3f}",
    )
    add_derived(
        "h100_8b_tax_b8",
        h8_inc_cum_b8 / h8_t1024_b8_s,
        ["h100_8b_inc_cum_b8_s", "h100_8b_t1024_b8_prove_s"],
        "inc_cum_b8 / t1024_b8",
        "x",
        "mHOneEightBTaxBEight",
        "{:.2f}",
    )
    add_derived(
        "h100_8b_tax_delta_b8_s",
        h8_inc_cum_b8 - h8_t1024_b8_s,
        ["h100_8b_inc_cum_b8_s", "h100_8b_t1024_b8_prove_s"],
        "inc_cum_b8 - t1024_b8",
        "s/req",
        "mHOneEightBTaxDeltaBEight",
        "{:.2f}",
    )
    add_derived(
        "h100_8b_tax_b1",
        h8_inc_cum_b1 / h8_t1024_b1_s,
        ["h100_8b_inc_cum_b1_s", "h100_8b_t1024_b1_prove_s"],
        "inc_cum_b1 / t1024_b1",
        "x",
        "mHOneEightBTaxBOne",
        "{:.2f}",
    )
    add_derived(
        "h100_8b_tax_delta_b1_s",
        h8_inc_cum_b1 - h8_t1024_b1_s,
        ["h100_8b_inc_cum_b1_s", "h100_8b_t1024_b1_prove_s"],
        "inc_cum_b1 - t1024_b1",
        "s",
        "mHOneEightBTaxDeltaBOne",
        "{:.2f}",
    )
    add_derived(
        "h100_8b_naive_ratio_b8",
        h8_naive_cum_b8 / h8_t1024_b8_s,
        ["h100_8b_naive_cum_b8_s", "h100_8b_t1024_b8_prove_s"],
        "naive_cum_b8 / t1024_b8",
        "x",
        "mHOneEightBNaiveRatioBEight",
        "{:.2f}",
    )
    add_derived(
        "h100_8b_naive_ratio_b1",
        h8_naive_cum_b1 / h8_t1024_b1_s,
        ["h100_8b_naive_cum_b1_s", "h100_8b_t1024_b1_prove_s"],
        "naive_cum_b1 / t1024_b1",
        "x",
        "mHOneEightBNaiveRatioBOne",
        "{:.2f}",
    )
    add_derived(
        "h100_8b_turn2_speedup_b8",
        h8_t1024_b8_s / h8_inc_b8_s,
        ["h100_8b_t1024_b8_prove_s", "h100_8b_inc_p512_b8_prove_s"],
        "t1024_b8 / inc_p512_b8",
        "x",
        "mHOneEightBTurnTwoSpeedupBEight",
        "{:.2f}",
    )
    add_derived(
        "h100_8b_inc_vs_naive_cum_speedup_b8",
        h8_naive_cum_b8 / h8_inc_cum_b8,
        ["h100_8b_naive_cum_b8_s", "h100_8b_inc_cum_b8_s"],
        "naive_cum_b8 / inc_cum_b8",
        "x",
        "mHOneEightBIncVsNaiveCumBEight",
        "{:.2f}",
    )
    add_derived(
        "h100_8b_batch_cut_pct",
        (1.0 - h8_inc_b8_s / h8_inc_b1_s) * 100.0,
        ["h100_8b_inc_p512_b8_prove_s", "h100_8b_inc_p512_b1_prove_s"],
        "(1 - inc_b8 / inc_b1) * 100",
        "%",
        "mHOneEightBBatchCutPct",
        "{:.1f}",
    )
    add_derived(
        "h100_8b_batch_vram_delta_gb",
        h8_inc_b8_vram - h8_inc_b1_vram,
        ["h100_8b_inc_p512_b8_vram_gb", "h100_8b_inc_p512_b1_vram_gb"],
        "inc_vram_b8 - inc_vram_b1",
        "GB",
        "mHOneEightBBatchVramDelta",
        "{:.2f}",
    )
    add_derived(
        "h100_8b_vram_save_pct_b8",
        (1.0 - h8_inc_b8_vram / h8_t1024_b8_vram) * 100.0,
        ["h100_8b_inc_p512_b8_vram_gb", "h100_8b_t1024_b8_vram_gb"],
        "(1 - inc_vram_b8 / full_vram_b8) * 100",
        "%",
        "mHOneEightBVramSavePctBEight",
        "{:.1f}",
    )
    add_derived(
        "h100_8b_vram_save_gb_b8",
        h8_t1024_b8_vram - h8_inc_b8_vram,
        ["h100_8b_t1024_b8_vram_gb", "h100_8b_inc_p512_b8_vram_gb"],
        "full_vram_b8 - inc_vram_b8",
        "GB",
        "mHOneEightBVramSaveGbBEight",
        "{:.2f}",
    )
    add_derived(
        "h100_8b_vram_save_pct_b1",
        (1.0 - h8_inc_b1_vram / h8_t1024_b1_vram) * 100.0,
        ["h100_8b_inc_p512_b1_vram_gb", "h100_8b_t1024_b1_vram_gb"],
        "(1 - inc_vram_b1 / full_vram_b1) * 100",
        "%",
        "mHOneEightBVramSavePctBOne",
        "{:.1f}",
    )
    add_derived(
        "h100_8b_vram_save_gb_b1",
        h8_t1024_b1_vram - h8_inc_b1_vram,
        ["h100_8b_t1024_b1_vram_gb", "h100_8b_inc_p512_b1_vram_gb"],
        "full_vram_b1 - inc_vram_b1",
        "GB",
        "mHOneEightBVramSaveGbBOne",
        "{:.2f}",
    )
    add_derived(
        "h100_8b_verify_speedup_b8",
        h8_t1024_b8_ver / h8_inc_b8_ver,
        ["h100_8b_t1024_b8_verify_s", "h100_8b_inc_p512_b8_verify_s"],
        "full_verify_b8 / inc_verify_b8",
        "x",
        "mHOneEightBVerifySpeedupBEight",
        "{:.2f}",
    )
    add_derived(
        "h100_8b_t2048_vram_vs_inc_ratio",
        h8_t2048_vram / h8_inc_b8_vram,
        ["h100_8b_t2048_b1_vram_gb", "h100_8b_inc_p512_b8_vram_gb"],
        "t2048_vram / inc_vram_b8",
        "x",
        "mHOneEightBTTwoKVramRatio",
        "{:.2f}",
    )

    # =========================================================================
    # 2. H100 SXM5 1B-scale Cross-GPU (Run #38 raw logs + run38.md)
    # =========================================================================
    p_1b_t256_b1 = parse_prove_log_batch(r38_logs / "prove_1b_T256_spool_B1.log")
    p_1b_t256_b8 = parse_prove_log_batch(r38_logs / "prove_1b_T256_spool_B8.log")
    p_1b_t512_b1 = parse_prove_log_batch(r38_logs / "prove_1b_T512_spool_B1.log")
    p_1b_t512_b8 = parse_prove_log_batch(r38_logs / "prove_1b_T512_spool_B8.log")

    add_raw("h100_1b_t256_b1_prove_s", *p_1b_t256_b1["per_req_s"], "s", "mHOneOneBTTwoFiveSixBOne", "{:.3f}")
    add_raw("h100_1b_t256_b1_vram_gb", *p_1b_t256_b1["vram_gb"], "GB", "mHOneOneBTTwoFiveSixVramBOne", "{:.2f}")
    h1_t256_b8_s = add_raw("h100_1b_t256_b8_prove_s", *p_1b_t256_b8["per_req_s"], "s/req", "mHOneOneBTTwoFiveSixBEight", "{:.3f}")
    add_derived("h100_1b_t256_b8_prove_s_2dp", h1_t256_b8_s, ["h100_1b_t256_b8_prove_s"], "round(v, 2)", "s/req", "mHOneOneBTTwoFiveSixBEightShort", "{:.2f}")
    add_raw("h100_1b_t256_b8_vram_gb", *p_1b_t256_b8["vram_gb"], "GB", "mHOneOneBTTwoFiveSixVramBEight", "{:.2f}")
    h1_t256_b8_ver_val, h1_t256_b8_ver_src = parse_regex_in_file(
        run38_md, r"\*\*`T=256, B=8`\*\*.*?\|\s*\*\*`(\d+\.\d+)\s*s`\*\*"
    )
    add_raw("h100_1b_t256_b8_verify_s", h1_t256_b8_ver_val, h1_t256_b8_ver_src, "s", "mHOneOneBTTwoFiveSixVerifyBEight", "{:.2f}")

    add_raw("h100_1b_t512_b1_prove_s", *p_1b_t512_b1["per_req_s"], "s", "mHOneOneBTFiveTwelveBOne", "{:.3f}")
    h1_t512_b8_s = add_raw("h100_1b_t512_b8_prove_s", *p_1b_t512_b8["per_req_s"], "s/req", "mHOneOneBTFiveTwelveBEight", "{:.3f}")
    add_raw("h100_1b_t512_b8_vram_gb", *p_1b_t512_b8["vram_gb"], "GB", "mHOneOneBTFiveTwelveVramBEight", "{:.2f}")
    h1_t512_b8_ver_val, h1_t512_b8_ver_src = parse_regex_in_file(
        run38_md, r"\*\*`T=512, B=8`\*\*.*?\|\s*\*\*`(\d+\.\d+)\s*s`\*\*"
    )
    add_raw("h100_1b_t512_b8_verify_s", h1_t512_b8_ver_val, h1_t512_b8_ver_src, "s", "mHOneOneBTFiveTwelveVerifyBEight", "{:.2f}")

    h1_t512_cls_val, h1_t512_cls_src = parse_regex_in_file(
        run38_md, r"\*\*`T=512, B=1`\*\*.*?`49 / (\d+) / (\d+)`", group=1
    )
    h1_t512_attn_val, h1_t512_attn_src = parse_regex_in_file(
        run38_md, r"\*\*`T=512, B=1`\*\*.*?`49 / (\d+) / (\d+)`", group=2
    )
    h1_t512_cls = add_raw("h100_1b_t512_b1_closing_ms", h1_t512_cls_val, h1_t512_cls_src, "ms", "mHOneOneBTFiveTwelveClosingMs", "{:.0f}")
    h1_t512_attn = add_raw("h100_1b_t512_b1_attn_ms", h1_t512_attn_val, h1_t512_attn_src, "ms", "mHOneOneBTFiveTwelveAttnMs", "{:.0f}")

    # =========================================================================
    # 3. RTX 4090 1B-scale & Scale Sweep (RTX4090_LAB_NOTEBOOK.md + Run #35 + Run #36)
    # =========================================================================
    rtx_t64_s_val, rtx_t64_s_src = parse_regex_in_file(rtx_nb, r"\*\*`Llama-1B`\*\*.*?\|\s*\*\*64\*\*.*?\(`(\d+\.\d+)\s*s`\s*warm")
    rtx_t64_vram_val, rtx_t64_vram_src = parse_regex_in_file(rtx_nb, r"\*\*`Llama-1B`\*\*.*?\|\s*\*\*64\*\*.*?warm.*?\|\s*`(\d+\.\d+)\s*GB`")
    rtx_t128_s_val, rtx_t128_s_src = parse_regex_in_file(rtx_nb, r"\*\*`Llama-1B`\*\*.*?\|\s*\*\*128\*\*.*?\(`(\d+\.\d+)\s*s`\s*warm")
    rtx_t256_s_val, rtx_t256_s_src = parse_regex_in_file(rtx_nb, r"\*\*`Llama-1B`\*\*.*?\|\s*\*\*256\*\*.*?\(`(\d+\.\d+)\s*s`\s*warm")
    rtx_t512_s_val, rtx_t512_s_src = parse_regex_in_file(rtx_nb, r"\*\*`Llama-1B`\*\*.*?\|\s*\*\*512\*\*.*?\(`(\d+\.\d+)\s*s`\s*warm")
    rtx_t512_vram_val, rtx_t512_vram_src = parse_regex_in_file(rtx_nb, r"\*\*`Llama-1B`\*\*.*?\|\s*\*\*512\*\*.*?warm.*?\|\s*`(\d+\.\d+)\s*GB`")
    rtx_t512_ver_val, rtx_t512_ver_src = parse_regex_in_file(rtx_nb, r"\*\*`Llama-1B`\*\*.*?\|\s*\*\*512\*\*.*?\|\s*`17\.09\s*GB`\s*\|\s*`(\d+\.\d+)\s*s`")
    rtx_t512_proof_val, rtx_t512_proof_src = parse_regex_in_file(rtx_nb, r"\*\*`Llama-1B`\*\*.*?\|\s*\*\*512\*\*.*?`(\d+\.\d+)\s*MiB`")

    add_raw("rtx_1b_t64_warm_s", rtx_t64_s_val, rtx_t64_s_src, "s", "mRTXOneBTSixFour", "{:.3f}")
    add_raw("rtx_1b_t64_vram_gb", rtx_t64_vram_val, rtx_t64_vram_src, "GB", "mRTXOneBTSixFourVram", "{:.2f}")
    add_raw("rtx_1b_t128_warm_s", rtx_t128_s_val, rtx_t128_s_src, "s", "mRTXOneBTOneTwoEight", "{:.3f}")
    add_raw("rtx_1b_t256_warm_s", rtx_t256_s_val, rtx_t256_s_src, "s", "mRTXOneBTTwoFiveSix", "{:.3f}")
    rtx_t512_s = add_raw("rtx_1b_t512_warm_s", rtx_t512_s_val, rtx_t512_s_src, "s", "mRTXOneBFullSec", "{:.3f}")
    rtx_t512_vram = add_raw("rtx_1b_t512_vram_gb", rtx_t512_vram_val, rtx_t512_vram_src, "GB", "mRTXOneBFullVram", "{:.2f}")
    rtx_t512_ver = add_raw("rtx_1b_t512_verify_s", rtx_t512_ver_val, rtx_t512_ver_src, "s", "mRTXOneBFullVerify", "{:.3f}")
    rtx_t512_proof = add_raw("rtx_1b_t512_proof_mib", rtx_t512_proof_val, rtx_t512_proof_src, "MiB", "mRTXOneBFullProof", "{:.2f}")

    # Scale sweep models on RTX 4090
    for key, pat_s, pat_v, m_s, m_v in [
        ("rtx_small_t64", r"`Small`.*?\|\s*64\s*\|.*?\*\*`(\d+\.\d+)\s*s`\*\*", r"`Small`.*?\|\s*64\s*\|.*?\|\s*`(\d+\.\d+)\s*GB`", "mRTXSmallTSixFour", "mRTXSmallTSixFourVram"),
        ("rtx_small_t512", r"`Small`.*?\|\s*512\s*\|.*?\*\*`(\d+\.\d+)\s*s`\*\*", r"`Small`.*?\|\s*512\s*\|.*?\|\s*`(\d+\.\d+)\s*GB`", "mRTXSmallTFiveTwelve", "mRTXSmallTFiveTwelveVram"),
        ("rtx_125m_t64", r"`125M`.*?\|\s*64\s*\|.*?\*\*`(\d+\.\d+)\s*s`\*\*", r"`125M`.*?\|\s*64\s*\|.*?\|\s*`(\d+\.\d+)\s*GB`", "mRTXOneTwoFiveM", "mRTXOneTwoFiveMVram"),
        ("rtx_500m_t64", r"`500M`.*?\|\s*64\s*\|.*?\*\*`(\d+\.\d+)\s*s`\*\*", r"`500M`.*?\|\s*64\s*\|.*?\|\s*`(\d+\.\d+)\s*GB`", "mRTXFiveHundredM", "mRTXFiveHundredMVram"),
        ("rtx_18b_t64", r"\*\*`1\.8B`\*\*.*?\|\s*64\s*\|.*?\*\*`(\d+\.\d+)\s*s`\*\*", r"\*\*`1\.8B`\*\*.*?\|\s*64\s*\|.*?\|\s*`(\d+\.\d+)\s*GB`", "mRTXOnePointEightB", "mRTXOnePointEightBVram"),
    ]:
        vs, ss = parse_regex_in_file(rtx_nb, pat_s)
        vv, sv = parse_regex_in_file(rtx_nb, pat_v)
        add_raw(f"{key}_s", vs, ss, "s", m_s, "{:.3f}")
        add_raw(f"{key}_vram_gb", vv, sv, "GB", m_v, "{:.2f}")

    # Run #35B incremental 1B-scale & stage breakdown
    rtx_inc_ms_val, rtx_inc_ms_src = parse_regex_in_file(run35_md, r"warm_pure_avg = ([\d,]+\.\d+) ms")
    rtx_inc_s = add_raw("rtx_1b_inc_per_turn_s", rtx_inc_ms_val / 1000.0, rtx_inc_ms_src, "s", "mRTXOneBIncSec", "{:.3f}")
    add_derived("rtx_1b_inc_per_turn_s_2dp", rtx_inc_s, ["rtx_1b_inc_per_turn_s"], "round(v, 2)", "s", "mRTXOneBIncSecShort", "{:.2f}")

    rtx_inc_vram_val, rtx_inc_vram_src = parse_regex_in_file(rtx_nb, r"\*\*`(\d+\.\d+)\s*GiB`\s*vs\.\s*`17\.09\s*GiB`\*\*")
    rtx_inc_vram = add_raw("rtx_1b_inc_vram_gb", rtx_inc_vram_val, rtx_inc_vram_src, "GB", "mRTXOneBIncVram", "{:.2f}")

    rtx_inc_proof_bytes_val, rtx_inc_proof_bytes_src = parse_regex_in_file(
        run35_md, r"\*\*Proof Size \(Turn 8\)\*\*.*?\*\*`([\d,]+)\s*B`"
    )
    add_raw("rtx_1b_inc_proof_bytes", rtx_inc_proof_bytes_val, rtx_inc_proof_bytes_src, "B")
    rtx_inc_proof = add_derived(
        "rtx_1b_inc_proof_mib",
        rtx_inc_proof_bytes_val / 1048576.0,
        ["rtx_1b_inc_proof_bytes"],
        "bytes / 1048576",
        "MiB",
        "mRTXOneBIncProof",
        "{:.2f}",
    )

    rtx_inc_ver_val, rtx_inc_ver_src = parse_regex_in_file(
        run35_md, r"\*\*Verifier Wall Time \(`cp_verify`\)\*\*.*?\*\*`(\d+\.\d+)\s*s`\*\*"
    )
    rtx_inc_ver = add_raw("rtx_1b_inc_verify_s", rtx_inc_ver_val, rtx_inc_ver_src, "s", "mRTXOneBIncVerify", "{:.3f}")

    rtx_naive_cum_val, rtx_naive_cum_src = parse_regex_in_file(
        run35_md, r"\*\*8-Turn Cumulative Warm `-spool` Prove.*?`~(\d+\.\d+)\s*s`"
    )
    rtx_naive_cum = add_raw("rtx_1b_naive_cum_s", rtx_naive_cum_val, rtx_naive_cum_src, "s", "mRTXOneBNaiveCum", "{:.2f}")

    # Run #35A stage breakdown at T=512 (closing & attention)
    rtx_t512_cls_val, rtx_t512_cls_src = parse_regex_in_file(run35_md, r"\|\s*\*\*512\*\*.*?\*\*([\d,]+)\*\*\s*\|\s*\*\*(\d+)\*\*", group=1)
    rtx_t512_attn_val, rtx_t512_attn_src = parse_regex_in_file(run35_md, r"\|\s*\*\*512\*\*.*?\*\*([\d,]+)\*\*\s*\|\s*\*\*(\d+)\*\*", group=2)
    rtx_t512_cls = add_raw("rtx_1b_t512_closing_ms", rtx_t512_cls_val, rtx_t512_cls_src, "ms", "mRTXOneBTFiveTwelveClosingMs", "{:,.0f}")
    rtx_t512_attn = add_raw("rtx_1b_t512_attn_ms", rtx_t512_attn_val, rtx_t512_attn_src, "ms", "mRTXOneBTFiveTwelveAttnMs", "{:.0f}")

    # Derived RTX 4090 1B metrics
    rtx_inc_cum = add_derived(
        "rtx_1b_inc_cum_s",
        8.0 * rtx_inc_s,
        ["rtx_1b_inc_per_turn_s"],
        "8 * inc_per_turn_s",
        "s",
        "mRTXOneBIncCum",
        "{:.2f}",
    )
    add_derived(
        "rtx_1b_tax",
        rtx_inc_cum / rtx_t512_s,
        ["rtx_1b_inc_cum_s", "rtx_1b_t512_warm_s"],
        "inc_cum_s / full_t512_s",
        "x",
        "mRTXOneBTax",
        "{:.2f}",
    )
    add_derived(
        "rtx_1b_tax_delta_s",
        rtx_inc_cum - rtx_t512_s,
        ["rtx_1b_inc_cum_s", "rtx_1b_t512_warm_s"],
        "inc_cum_s - full_t512_s",
        "s",
        "mRTXOneBTaxDelta",
        "{:.2f}",
    )
    add_derived(
        "rtx_1b_naive_ratio",
        rtx_naive_cum / rtx_t512_s,
        ["rtx_1b_naive_cum_s", "rtx_1b_t512_warm_s"],
        "naive_cum_s / full_t512_s",
        "x",
        "mRTXOneBNaiveRatio",
        "{:.2f}",
    )
    add_derived(
        "rtx_1b_per_turn_speedup",
        rtx_t512_s / rtx_inc_s,
        ["rtx_1b_t512_warm_s", "rtx_1b_inc_per_turn_s"],
        "full_t512_s / inc_per_turn_s",
        "x",
        "mRTXOneBPerTurnSpeedup",
        "{:.2f}",
    )
    add_derived(
        "rtx_1b_cum_vs_naive_speedup",
        rtx_naive_cum / rtx_inc_cum,
        ["rtx_1b_naive_cum_s", "rtx_1b_inc_cum_s"],
        "naive_cum_s / inc_cum_s",
        "x",
        "mRTXOneBCumVsNaiveSpeedup",
        "{:.2f}",
    )
    add_derived(
        "rtx_1b_vram_reduction_ratio",
        rtx_t512_vram / rtx_inc_vram,
        ["rtx_1b_t512_vram_gb", "rtx_1b_inc_vram_gb"],
        "full_vram / inc_vram",
        "x",
        "mRTXOneBVramRatio",
        "{:.2f}",
    )
    add_derived(
        "rtx_1b_vram_save_gb",
        rtx_t512_vram - rtx_inc_vram,
        ["rtx_1b_t512_vram_gb", "rtx_1b_inc_vram_gb"],
        "full_vram - inc_vram",
        "GB",
        "mRTXOneBVramSaveGb",
        "{:.2f}",
    )
    add_derived(
        "rtx_1b_proof_reduction_ratio",
        rtx_t512_proof / rtx_inc_proof,
        ["rtx_1b_t512_proof_mib", "rtx_1b_inc_proof_mib"],
        "full_proof_mib / inc_proof_mib",
        "x",
        "mRTXOneBProofRatio",
        "{:.2f}",
    )
    add_derived(
        "rtx_1b_verify_speedup",
        rtx_t512_ver / rtx_inc_ver,
        ["rtx_1b_t512_verify_s", "rtx_1b_inc_verify_s"],
        "full_verify_s / inc_verify_s",
        "x",
        "mRTXOneBVerifySpeedup",
        "{:.2f}",
    )

    # Cross-GPU H100 vs RTX 4090 derived speedups at 1B T=512
    add_derived(
        "h100_vs_rtx_1b_t512_speedup",
        rtx_t512_s / h1_t512_b8_s,
        ["rtx_1b_t512_warm_s", "h100_1b_t512_b8_prove_s"],
        "rtx_t512_warm_s / h100_1b_t512_b8_prove_s",
        "x",
        "mHOneVsRTXOneBTFiveTwelveSpeedup",
        "{:.2f}",
    )
    add_derived(
        "h100_vs_rtx_1b_t512_closing_speedup",
        rtx_t512_cls / h1_t512_cls,
        ["rtx_1b_t512_closing_ms", "h100_1b_t512_b1_closing_ms"],
        "rtx_closing_ms / h100_closing_ms",
        "x",
        "mHOneVsRTXOneBClosingSpeedup",
        "{:.1f}",
    )
    add_derived(
        "h100_vs_rtx_1b_t512_attn_speedup",
        rtx_t512_attn / h1_t512_attn,
        ["rtx_1b_t512_attn_ms", "h100_1b_t512_b1_attn_ms"],
        "rtx_attn_ms / h100_attn_ms",
        "x",
        "mHOneVsRTXOneBAttnSpeedup",
        "{:.2f}",
    )

    # Run #36 rectangular attention 1B-scale (P=0 -> 192)
    r36_t1_fwd, r36_t1_fwd_src = parse_regex_in_file(run36_md, r"`1b_turn0_P0`.*?\|\s*`(\d+)`\s*\|\s*`(\d+)`\s*\|\s*`(\d+)`", group=1)
    r36_t1_attn, r36_t1_attn_src = parse_regex_in_file(run36_md, r"`1b_turn0_P0`.*?\|\s*`(\d+)`\s*\|\s*`(\d+)`\s*\|\s*`(\d+)`", group=2)
    r36_t4_attn, r36_t4_attn_src = parse_regex_in_file(run36_md, r"`1b_turn3_P192`.*?\|\s*`(\d+)`\s*\|\s*`(\d+)`\s*\|\s*`(\d+)`", group=2)
    r36_t1_vram, r36_t1_vram_src = parse_regex_in_file(run36_md, r"`1b_turn0_P0`.*?`1\.968`\s*\|\s*`(\d+\.\d+)`")
    r36_t4_vram, r36_t4_vram_src = parse_regex_in_file(run36_md, r"`1b_turn3_P192`.*?`2\.132`\s*\|\s*`(\d+\.\d+)`")
    r36_t1_ver, r36_t1_ver_src = parse_regex_in_file(run36_md, r"`1b_turn0_P0`.*?`7\.28 MiB`\)\s*\|\s*`(\d+\.\d+)\s*s`")

    add_raw("rtx_rect_1b_t1_fwd_s", r36_t1_fwd / 1000.0, r36_t1_fwd_src, "s")
    add_raw("rtx_rect_1b_t1_attn_ms", r36_t1_attn, r36_t1_attn_src, "ms", "mRTXRectOneBAttnStart", "{:.0f}")
    add_raw("rtx_rect_1b_t4_attn_ms", r36_t4_attn, r36_t4_attn_src, "ms", "mRTXRectOneBAttnEnd", "{:.0f}")
    add_derived("rtx_rect_1b_attn_delta_ms", r36_t4_attn - r36_t1_attn, ["rtx_rect_1b_t4_attn_ms", "rtx_rect_1b_t1_attn_ms"], "t4_attn - t1_attn", "ms", "mRTXRectOneBAttnDelta", "{:.0f}")
    add_raw("rtx_rect_1b_t1_vram_gb", r36_t1_vram, r36_t1_vram_src, "GB", "mRTXRectOneBVramStart", "{:.2f}")
    add_raw("rtx_rect_1b_t4_vram_gb", r36_t4_vram, r36_t4_vram_src, "GB", "mRTXRectOneBVramEnd", "{:.2f}")
    add_derived("rtx_rect_1b_vram_delta_mb", (r36_t4_vram - r36_t1_vram) * 1000.0, ["rtx_rect_1b_t4_vram_gb", "rtx_rect_1b_t1_vram_gb"], "(t4_vram - t1_vram) * 1000", "MB", "mRTXRectOneBVramDeltaMb", "{:.0f}")
    add_raw("rtx_rect_1b_t1_verify_s", r36_t1_ver, r36_t1_ver_src, "s")

    # =========================================================================
    # 4. Pre-action Gating Budget T_gate (derived sums & shares)
    # =========================================================================
    # Parse FlashProve 400B Maverick (1xH100, B=24) directly from docs/figures.tsv,
    # and CPU verify / localhost HTTP+PQ-PKI timings from archived paper/data/cpu_benchmarks.tsv
    # (zero circular provenance back to evaluation.tex).
    figures_tsv = REPO_ROOT / "docs" / "figures.tsv"
    cpu_bench_tsv = PAPER_DIR / "data" / "cpu_benchmarks.tsv"

    row_400b_b24, src_400b_b24 = parse_tsv_row(figures_tsv, "id", "sec-per-request-24")
    t_prove_400b = add_raw(
        "flashprove_400b_b24_prove_s",
        float(row_400b_b24["value"]),
        src_400b_b24,
        "s",
        "mProveFourHundredB",
        "{:.2f}",
    )

    row_wire, src_wire = parse_tsv_row(cpu_bench_tsv, "metric_key", "t_wire_pki_s")
    t_wire = add_raw("t_wire_pki_s", float(row_wire["value"]), src_wire, "s", "mTWirePki", "{:.2f}")

    row_ver_1b, src_ver_1b = parse_tsv_row(cpu_bench_tsv, "metric_key", "client_verify_1b_16t_s")
    t_ver_1b_16t = add_raw(
        "client_verify_1b_16t_s", float(row_ver_1b["value"]), src_ver_1b, "s", "mVerifyOneBSixteenT", "{:.2f}"
    )

    row_ver_400b_16t, src_ver_400b_16t = parse_tsv_row(cpu_bench_tsv, "metric_key", "client_verify_400b_16t_s")
    t_ver_400b_16t = add_raw(
        "client_verify_400b_16t_s",
        float(row_ver_400b_16t["value"]),
        src_ver_400b_16t,
        "s",
        "mVerifyFourHundredBSixteenT",
        "{:.2f}",
    )

    tgate_1b = add_derived(
        "tgate_1b_rtx_s",
        rtx_inc_s + t_ver_1b_16t + t_wire,
        ["rtx_1b_inc_per_turn_s", "client_verify_1b_16t_s", "t_wire_pki_s"],
        "rtx_1b_inc + verify_1b_16t + t_wire",
        "s",
        "mTGateOneB",
        "{:.1f}",
    )
    add_derived(
        "tgate_1b_verify_pct",
        100.0 * t_ver_1b_16t / tgate_1b,
        ["client_verify_1b_16t_s", "tgate_1b_rtx_s"],
        "100 * verify_1b_16t / tgate_1b",
        "%",
        "mTGateOneBVerifyPct",
        "{:.0f}",
    )

    tgate_8b_b8 = add_derived(
        "tgate_8b_h100_b8_s",
        h8_inc_b8_s + h8_inc_b8_ver + t_wire,
        ["h100_8b_inc_p512_b8_prove_s", "h100_8b_inc_p512_b8_verify_s", "t_wire_pki_s"],
        "h100_8b_inc_b8 + verify_8b_b8 + t_wire",
        "s",
        "mTGateEightBBEight",
        "{:.1f}",
    )
    add_derived(
        "tgate_8b_h100_b8_s_2dp",
        tgate_8b_b8,
        ["tgate_8b_h100_b8_s"],
        "round(v, 2)",
        "s",
        "mTGateEightBBEightExact",
        "{:.2f}",
    )
    add_derived(
        "tgate_8b_b8_verify_pct",
        100.0 * h8_inc_b8_ver / tgate_8b_b8,
        ["h100_8b_inc_p512_b8_verify_s", "tgate_8b_h100_b8_s"],
        "100 * verify_8b_b8 / tgate_8b_b8",
        "%",
        "mTGateEightBBEightVerifyPct",
        "{:.0f}",
    )
    add_derived(
        "tgate_8b_b8_prove_pct",
        100.0 * h8_inc_b8_s / tgate_8b_b8,
        ["h100_8b_inc_p512_b8_prove_s", "tgate_8b_h100_b8_s"],
        "100 * prove_8b_b8 / tgate_8b_b8",
        "%",
        "mTGateEightBBEightProvePct",
        "{:.0f}",
    )

    tgate_8b_b1 = add_derived(
        "tgate_8b_h100_b1_s",
        h8_inc_b1_s + h8_inc_b1_ver + t_wire,
        ["h100_8b_inc_p512_b1_prove_s", "h100_8b_inc_p512_b1_verify_s", "t_wire_pki_s"],
        "h100_8b_inc_b1 + verify_8b_b1 + t_wire",
        "s",
        "mTGateEightBBOne",
        "{:.1f}",
    )
    add_derived(
        "tgate_8b_b1_verify_pct",
        100.0 * h8_inc_b1_ver / tgate_8b_b1,
        ["h100_8b_inc_p512_b1_verify_s", "tgate_8b_h100_b1_s"],
        "100 * verify_8b_b1 / tgate_8b_b1",
        "%",
        "mTGateEightBBOneVerifyPct",
        "{:.0f}",
    )

    tgate_400b = add_derived(
        "tgate_400b_s",
        t_prove_400b + t_ver_400b_16t + t_wire,
        ["flashprove_400b_b24_prove_s", "client_verify_400b_16t_s", "t_wire_pki_s"],
        "prove_400b + verify_400b_16t + t_wire",
        "s",
        "mTGateFourHundredB",
        "{:.1f}",
    )
    add_derived(
        "tgate_400b_verify_pct",
        100.0 * t_ver_400b_16t / tgate_400b,
        ["client_verify_400b_16t_s", "tgate_400b_s"],
        "100 * verify_400b_16t / tgate_400b",
        "%",
        "mTGateFourHundredBVerifyPct",
        "{:.0f}",
    )

    # =========================================================================
    # 5. Bet 2 SIMD CPU Verifier Acceleration (400B 16-thread ARM64 Neoverse-N1)
    # =========================================================================
    row_ver_400b_up, src_ver_400b_up = parse_tsv_row(cpu_bench_tsv, "metric_key", "client_verify_400b_upstream_1t_s")
    t_ver_400b_up = add_raw(
        "client_verify_400b_upstream_1t_s",
        float(row_ver_400b_up["value"]),
        src_ver_400b_up,
        "s",
    )

    main_costmodel = REPO_ROOT / "kv-prove" / "KVProve" / "CostModel.lean"
    bet2_lines: Optional[List[str]] = None
    bet2_src_label: str = "kv-prove/KVProve/CostModel.lean"
    if main_costmodel.exists():
        text = main_costmodel.read_text(encoding="utf-8")
        if "def bet2BaselineVerify16T_ms" in text:
            bet2_lines = text.splitlines()
            bet2_src_label = rel_path(main_costmodel)
    if bet2_lines is None:
        res = subprocess.run(
            ["git", "-C", str(REPO_ROOT), "show", "origin/main:kv-prove/KVProve/CostModel.lean"],
            check=True,
            capture_output=True,
            text=True,
        )
        bet2_lines = res.stdout.splitlines()
        bet2_src_label = "origin/main:kv-prove/KVProve/CostModel.lean"

    if bet2_lines is not None:
        b2_base_ms, b2_base_src = parse_regex_in_lines(
            bet2_lines, bet2_src_label, r"def bet2BaselineVerify16T_ms : Nat := (\d[\d_]*)"
        )
        b2_opt_ms, b2_opt_src = parse_regex_in_lines(
            bet2_lines, bet2_src_label, r"def bet2OptVerify16T_ms : Nat := (\d[\d_]*)"
        )
        b2_hashes, b2_hashes_src = parse_regex_in_lines(
            bet2_lines, bet2_src_label, r"def bet2ExactHashCalls : Nat := (\d[\d_]*)"
        )
        t_ver_400b_b2_base = add_raw(
            "bet2_verify_400b_16t_base_s", b2_base_ms / 1000.0, b2_base_src, "s", tex_fmt="{:.2f}"
        )
        t_ver_400b_b2_opt = add_raw(
            "bet2_verify_400b_16t_opt_s", b2_opt_ms / 1000.0, b2_opt_src, "s", tex_fmt="{:.3f}"
        )
        add_derived(
            "bet2_verify_400b_16t_opt_s_2dp",
            math.floor(b2_opt_ms / 10.0 + 0.5) / 100.0,
            ["bet2_verify_400b_16t_opt_s"],
            "round_half_up(bet2_opt_16t, 2)",
            "s",
            "mVerifyFourHundredBSimd",
            "{:.2f}",
        )
        add_raw(
            "bet2_exact_hash_calls",
            b2_hashes,
            b2_hashes_src,
            "hashes",
            "mBetTwoExactHashes",
            "{:,.0f}",
        )
        add_derived(
            "bet2_verify_400b_simd_speedup",
            t_ver_400b_b2_base / t_ver_400b_b2_opt,
            ["bet2_verify_400b_16t_base_s", "bet2_verify_400b_16t_opt_s"],
            "bet2_base_16t / bet2_opt_16t",
            "x",
            tex_fmt="{:.2f}",
        )
        add_derived(
            "bet2_verify_400b_vs_upstream_speedup",
            t_ver_400b_up / t_ver_400b_b2_opt,
            ["client_verify_400b_upstream_1t_s", "bet2_verify_400b_16t_opt_s"],
            "upstream_1t / bet2_opt_16t",
            "x",
            "mVerifyFourHundredBSimdSpeedup",
            "{:.2f}",
        )
        tgate_400b_b2 = add_derived(
            "tgate_400b_bet2_s",
            t_prove_400b + t_ver_400b_b2_opt + t_wire,
            ["flashprove_400b_b24_prove_s", "bet2_verify_400b_16t_opt_s", "t_wire_pki_s"],
            "prove_400b + bet2_opt_16t + t_wire",
            "s",
            "mTGateFourHundredBSimd",
            "{:.1f}",
        )
        add_derived(
            "tgate_400b_bet2_verify_pct",
            100.0 * t_ver_400b_b2_opt / tgate_400b_b2,
            ["bet2_verify_400b_16t_opt_s", "tgate_400b_bet2_s"],
            "100 * bet2_opt_16t / tgate_400b_bet2",
            "%",
            "mTGateFourHundredBSimdVerifyPct",
            "{:.0f}",
        )

    # =========================================================================
    # 6. Bet 11 Deep-Cut C++ CPU Verifier Optimization (400B 16-thread ARM64)
    # =========================================================================
    row_ver_400b_b11, src_ver_400b_b11 = parse_tsv_row(
        cpu_bench_tsv, "metric_key", "client_verify_400b_bet11_16t_s"
    )
    t_ver_400b_b11 = add_raw(
        "client_verify_400b_bet11_16t_s",
        float(row_ver_400b_b11["value"]),
        src_ver_400b_b11,
        "s",
        "mVerifyFourHundredBDeep",
        "{:.2f}",
    )
    add_derived(
        "bet11_verify_400b_vs_upstream_speedup",
        t_ver_400b_up / t_ver_400b_b11,
        ["client_verify_400b_upstream_1t_s", "client_verify_400b_bet11_16t_s"],
        "upstream_1t / bet11_16t",
        "x",
        "mVerifyFourHundredBDeepSpeedup",
        "{:.2f}",
    )
    if "bet2_verify_400b_16t_opt_s" in metrics:
        add_derived(
            "bet11_verify_400b_vs_bet2_speedup",
            metrics["bet2_verify_400b_16t_opt_s"].value / t_ver_400b_b11,
            ["bet2_verify_400b_16t_opt_s", "client_verify_400b_bet11_16t_s"],
            "bet2_opt_16t / bet11_16t",
            "x",
            "mVerifyFourHundredBDeepVsSimd",
            "{:.2f}",
        )
    tgate_400b_b11 = add_derived(
        "tgate_400b_bet11_s",
        t_prove_400b + t_ver_400b_b11 + t_wire,
        ["flashprove_400b_b24_prove_s", "client_verify_400b_bet11_16t_s", "t_wire_pki_s"],
        "prove_400b + bet11_16t + t_wire",
        "s",
        "mTGateFourHundredBDeep",
        "{:.1f}",
    )
    add_derived(
        "tgate_400b_bet11_verify_pct",
        100.0 * t_ver_400b_b11 / tgate_400b_b11,
        ["client_verify_400b_bet11_16t_s", "tgate_400b_bet11_s"],
        "100 * bet11_16t / tgate_400b_bet11",
        "%",
        "mTGateFourHundredBDeepVerifyPct",
        "{:.0f}",
    )

    # =========================================================================
    # 7. H100 SXM5 Run #40 — 8-Turn Chained Long-Context Serving (512 -> 4,096)
    # =========================================================================
    r40_json = H100_RUN40_DIR / "run40_results.json"
    if r40_json.exists():
        r40_text = r40_json.read_text(encoding="utf-8")
        r40_lines = r40_text.splitlines()
        r40_label = rel_path(r40_json)
        r40 = json.loads(r40_text)

        word_nums = {
            1: "One", 2: "Two", 3: "Three", 4: "Four",
            5: "Five", 6: "Six", 7: "Seven", 8: "Eight",
        }

        b8_turns = [
            (1, "phaseC_B8_t01_P0_ctx512"),
            (2, "phaseC_B8_t02_P512_ctx1024"),
            (3, "phaseC_B8_t03_P1024_ctx1536"),
            (4, "phaseC_B8_t04_P1536_ctx2048"),
            (5, "phaseC_B8_t05_P2048_ctx2560"),
            (6, "phaseC_B8_t06_P2560_ctx3072"),
            (7, "phaseC_B8_t07_P3072_ctx3584"),
            (8, "phaseC_B8_t08_P3584_ctx4096"),
        ]
        b1_turns = [
            (1, "phaseB_t01_P0_ctx512"),
            (2, "phaseB_t02_P512_ctx1024"),
            (3, "phaseB_t03_P1024_ctx1536"),
            (4, "phaseB_t04_P1536_ctx2048"),
            (5, "phaseB_t05_P2048_ctx2560"),
            (6, "phaseB_t06_P2560_ctx3072"),
            (7, "phaseB_t07_P3072_ctx3584"),
            (8, "phaseB_t08_P3584_ctx4096"),
        ]

        cum_b8 = 0.0
        cum_b8_keys: List[str] = []
        for t_idx, blk in b8_turns:
            rec = r40["phase_c"][blk]
            w = word_nums[t_idx]
            s_val = float(rec["steady_s_per_req"])
            v_val = float(rec["peak_vram_gb"])
            p_val = float(rec["proof_mib"])
            ver_val = float(rec["verify"]["verify_wall_s"])
            src_s = find_json_field_line(r40_lines, r40_label, blk, "steady_s_per_req")
            src_v = find_json_field_line(r40_lines, r40_label, blk, "peak_vram_gb")
            src_p = find_json_field_line(r40_lines, r40_label, blk, "proof_mib")
            src_ver = find_json_field_line(r40_lines, r40_label, blk, "verify_wall_s")

            k_s = f"run40_b8_t{t_idx}_s"
            add_raw(k_s, s_val, src_s, "s/req", f"mRunFortyBEightT{w}", "{:.2f}")
            add_raw(f"run40_b8_t{t_idx}_vram_gb", v_val, src_v, "GB", f"mRunFortyBEightVramT{w}", "{:.1f}")
            add_raw(f"run40_b8_t{t_idx}_proof_mib", p_val, src_p, "MiB", f"mRunFortyBEightProofT{w}", "{:.2f}")
            add_raw(f"run40_b8_t{t_idx}_verify_s", ver_val, src_ver, "s", f"mRunFortyBEightVerifyT{w}", "{:.2f}")

            cum_b8 += s_val
            cum_b8_keys.append(k_s)
            add_derived(
                f"run40_b8_cum{t_idx}_s",
                cum_b8,
                list(cum_b8_keys),
                f"sum(run40_b8_t1..t{t_idx})",
                "s/req",
                f"mRunFortyBEightCum{w}",
                "{:.2f}",
            )

        cum_b1 = 0.0
        cum_b1_keys: List[str] = []
        for t_idx, blk in b1_turns:
            rec = r40["phase_b"][blk]
            w = word_nums[t_idx]
            s_val = float(rec["steady_s_per_req"])
            v_val = float(rec["peak_vram_gb"])
            p_val = float(rec["proof_mib"])
            ver_val = float(rec["verify"]["verify_wall_s"])
            src_s = find_json_field_line(r40_lines, r40_label, blk, "steady_s_per_req")
            src_v = find_json_field_line(r40_lines, r40_label, blk, "peak_vram_gb")
            src_p = find_json_field_line(r40_lines, r40_label, blk, "proof_mib")
            src_ver = find_json_field_line(r40_lines, r40_label, blk, "verify_wall_s")

            k_s = f"run40_b1_t{t_idx}_s"
            add_raw(k_s, s_val, src_s, "s", f"mRunFortyBOneT{w}", "{:.2f}")
            add_raw(f"run40_b1_t{t_idx}_vram_gb", v_val, src_v, "GB", f"mRunFortyBOneVramT{w}", "{:.1f}")
            add_raw(f"run40_b1_t{t_idx}_proof_mib", p_val, src_p, "MiB")
            add_raw(f"run40_b1_t{t_idx}_verify_s", ver_val, src_ver, "s")

            cum_b1 += s_val
            cum_b1_keys.append(k_s)
            add_derived(
                f"run40_b1_cum{t_idx}_s",
                cum_b1,
                list(cum_b1_keys),
                f"sum(run40_b1_t1..t{t_idx})",
                "s",
                f"mRunFortyBOneCum{w}",
                "{:.2f}",
            )

        # Phase D: Static Single-Shot T=1024 on exact same serving build
        d_b1 = r40["phase_d"]["phaseD_static_T1024_B1"]
        d_b8 = r40["phase_d"]["phaseD_static_T1024_B8"]
        r40_stat_b1_s = add_raw(
            "run40_static_t1024_b1_s",
            float(d_b1["steady_s_per_req"]),
            find_json_field_line(r40_lines, r40_label, "phaseD_static_T1024_B1", "steady_s_per_req"),
            "s",
            "mRunFortyStaticTTenBOne",
            "{:.2f}",
        )
        add_raw(
            "run40_static_t1024_b1_vram_gb",
            float(d_b1["peak_vram_gb"]),
            find_json_field_line(r40_lines, r40_label, "phaseD_static_T1024_B1", "peak_vram_gb"),
            "GB",
            "mRunFortyStaticTTenVramBOne",
            "{:.1f}",
        )
        r40_stat_b8_s = add_raw(
            "run40_static_t1024_b8_s",
            float(d_b8["steady_s_per_req"]),
            find_json_field_line(r40_lines, r40_label, "phaseD_static_T1024_B8", "steady_s_per_req"),
            "s/req",
            "mRunFortyStaticTTenBEight",
            "{:.2f}",
        )
        r40_stat_b8_vram = add_raw(
            "run40_static_t1024_b8_vram_gb",
            float(d_b8["peak_vram_gb"]),
            find_json_field_line(r40_lines, r40_label, "phaseD_static_T1024_B8", "peak_vram_gb"),
            "GB",
            "mRunFortyStaticTTenVramBEight",
            "{:.1f}",
        )
        add_raw(
            "run40_static_t1024_b8_verify_s",
            float(d_b8["verify"]["verify_wall_s"]),
            find_json_field_line(r40_lines, r40_label, "phaseD_static_T1024_B8", "verify_wall_s"),
            "s",
            "mRunFortyStaticTTenVerifyBEight",
            "{:.2f}",
        )

        # Derived Run #40 2-turn tax, VRAM saving, and naive baseline on identical serving build
        r40_cum2_b8 = metrics["run40_b8_cum2_s"].value
        r40_t1_b8 = metrics["run40_b8_t1_s"].value
        r40_t2_b8 = metrics["run40_b8_t2_s"].value
        r40_t2_vram_b8 = metrics["run40_b8_t2_vram_gb"].value

        add_derived(
            "run40_b8_tax2",
            r40_cum2_b8 / r40_stat_b8_s,
            ["run40_b8_cum2_s", "run40_static_t1024_b8_s"],
            "run40_b8_cum2_s / run40_static_t1024_b8_s",
            "x",
            "mRunFortyBEightTaxTwo",
            "{:.2f}",
        )
        add_derived(
            "run40_b8_vram_save2_pct",
            (1.0 - r40_t2_vram_b8 / r40_stat_b8_vram) * 100.0,
            ["run40_b8_t2_vram_gb", "run40_static_t1024_b8_vram_gb"],
            "(1 - run40_b8_t2_vram_gb / run40_static_t1024_b8_vram_gb) * 100",
            "%",
            "mRunFortyBEightVramSaveTwoPct",
            "{:.1f}",
        )
        r40_naive_cum2_b8 = add_derived(
            "run40_b8_naive_cum2_s",
            r40_t1_b8 + r40_stat_b8_s,
            ["run40_b8_t1_s", "run40_static_t1024_b8_s"],
            "run40_b8_t1_s + run40_static_t1024_b8_s",
            "s/req",
            "mRunFortyBEightNaiveCumTwo",
            "{:.2f}",
        )
        add_derived(
            "run40_b8_naive_tax2",
            r40_naive_cum2_b8 / r40_stat_b8_s,
            ["run40_b8_naive_cum2_s", "run40_static_t1024_b8_s"],
            "run40_b8_naive_cum2_s / run40_static_t1024_b8_s",
            "x",
            "mRunFortyBEightNaiveTaxTwo",
            "{:.2f}",
        )

        # Live Bets 6-10 serving gain vs Run #39 baseline (c=512, P=512, B=8)
        r39_json = H100_RUN39_DIR / "run39_results.json"
        if r39_json.exists():
            r39_text = r39_json.read_text(encoding="utf-8")
            r39_lines = r39_text.splitlines()
            r39 = json.loads(r39_text)
            r39_inc_b8_ms = float(r39["inc_b8_base"]["steady"]["ms_per_req"])
            r39_inc_b8_s = add_raw(
                "run39_inc_b8_base_s",
                r39_inc_b8_ms / 1000.0,
                find_json_field_line(r39_lines, rel_path(r39_json), "inc_b8_base", "ms_per_req"),
                "s/req",
            )
            add_derived(
                "run40_b8_bets_gain_pct",
                (1.0 - r40_t2_b8 / r39_inc_b8_s) * 100.0,
                ["run40_b8_t2_s", "run39_inc_b8_base_s"],
                "(1 - run40_b8_t2_s / run39_inc_b8_base_s) * 100",
                "%",
                "mRunFortyBetsGainPct",
                "{:.1f}",
            )

    # Optional Run #39 hook (if future logs appear in paper/data/raw_logs/h100_run39/logs/)
    r39_logs = H100_RUN39_DIR / "logs"
    if r39_logs.exists():
        for lp in sorted(r39_logs.glob("prove_*.log")):
            try:
                parsed = parse_prove_log_batch(lp)
                stem = re.sub(r"[^a-zA-Z0-9_]", "_", lp.stem)
                add_raw(f"h100_run39_{stem}_prove_s", *parsed["per_req_s"], "s/req")
                add_raw(f"h100_run39_{stem}_vram_gb", *parsed["vram_gb"], "GB")
            except ValueError:
                pass

    return metrics


def validate_macro_name(name: str) -> None:
    if not re.fullmatch(r"[A-Za-z]+", name):
        raise ValueError(
            f"Invalid LaTeX macro name {name!r}: must contain ONLY ASCII letters a-zA-Z"
        )


def emit_json(metrics: Dict[str, MetricRecord], out_path: Path) -> None:
    run40_series: Dict[str, Any] = {}
    if "run40_b8_t1_s" in metrics:
        turns = list(range(1, 9))
        run40_series = {
            "turns": turns,
            "cum_ctx": [t * 512 for t in turns],
            "b8_turn_s": [round(metrics[f"run40_b8_t{t}_s"].value, 4) for t in turns],
            "b8_cum_s": [round(metrics[f"run40_b8_cum{t}_s"].value, 4) for t in turns],
            "b8_vram_gb": [round(metrics[f"run40_b8_t{t}_vram_gb"].value, 2) for t in turns],
            "b8_proof_mib": [round(metrics[f"run40_b8_t{t}_proof_mib"].value, 3) for t in turns],
            "b8_verify_s": [round(metrics[f"run40_b8_t{t}_verify_s"].value, 3) for t in turns],
            "b1_turn_s": [round(metrics[f"run40_b1_t{t}_s"].value, 4) for t in turns],
            "b1_cum_s": [round(metrics[f"run40_b1_cum{t}_s"].value, 4) for t in turns],
            "b1_vram_gb": [round(metrics[f"run40_b1_t{t}_vram_gb"].value, 2) for t in turns],
            "b1_proof_mib": [round(metrics[f"run40_b1_t{t}_proof_mib"].value, 3) for t in turns],
            "b1_verify_s": [round(metrics[f"run40_b1_t{t}_verify_s"].value, 3) for t in turns],
        }
    payload: Dict[str, Any] = {
        "schema_version": 1,
        "generator": "paper/scripts/sync_metrics.py",
        "metric_count": len(metrics),
        "metrics": {k: v.to_dict() for k, v in metrics.items()},
    }
    if run40_series:
        payload["run40_series"] = run40_series
    out_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")


def emit_tex(metrics: Dict[str, MetricRecord], out_path: Path) -> None:
    lines = [
        "% AUTO-GENERATED by paper/scripts/sync_metrics.py — DO NOT EDIT BY HAND.",
        "% Every value is parsed directly from archived raw GPU logs / lab notebooks",
        "% or computed deterministically in Python (see paper/generated_metrics.json).",
        "",
    ]
    seen_macros = set()
    for rec in metrics.values():
        if not rec.tex_macro:
            continue
        validate_macro_name(rec.tex_macro)
        if rec.tex_macro in seen_macros:
            raise ValueError(f"Duplicate LaTeX macro name: {rec.tex_macro}")
        seen_macros.add(rec.tex_macro)
        formatted = rec.formatted()
        if "," in formatted:
            # Wrap thousands separator in braces for LaTeX math mode spacing
            formatted = formatted.replace(",", "{,}")
        prov = rec.source if rec.source else f"derived({rec.formula})"
        lines.append(f"\\newcommand{{\\{rec.tex_macro}}}{{{formatted}}}% {rec.key} [{rec.unit}] <- {prov}")
    lines.append("")
    out_path.write_text("\n".join(lines), encoding="utf-8")


def print_audit_table(metrics: Dict[str, MetricRecord]) -> None:
    print(f"{'KEY':<38} {'VALUE':>10} {'UNIT':<6} {'MACRO':<32} PROVENANCE")
    print("-" * 130)
    for rec in metrics.values():
        macro = f"\\{rec.tex_macro}" if rec.tex_macro else "-"
        prov = rec.source if rec.source else f"DERIVED: {rec.formula} ({', '.join(rec.derived_from)})"
        print(f"{rec.key:<38} {rec.formatted():>10} {rec.unit:<6} {macro:<32} {prov}")
    print("-" * 130)
    raw_n = sum(1 for m in metrics.values() if m.source is not None)
    der_n = sum(1 for m in metrics.values() if m.derived_from)
    tex_n = sum(1 for m in metrics.values() if m.tex_macro is not None)
    print(f"AUDIT PASS: {len(metrics)} metrics ({raw_n} raw, {der_n} derived, {tex_n} LaTeX macros)")


def main() -> int:
    parser = argparse.ArgumentParser(description="Sync raw GPU logs & notebooks to paper metrics.")
    parser.add_argument("--check", action="store_true", help="Verify all metrics and print provenance audit table.")
    args = parser.parse_args()

    metrics = collect_all_metrics()

    # Sanity checks: no NaN/Inf, every raw metric has a real file:line, every derived metric references valid keys
    for k, rec in metrics.items():
        if not math.isfinite(rec.value):
            raise ValueError(f"Non-finite value for {k}: {rec.value}")
        if rec.source is None and not rec.derived_from:
            raise ValueError(f"Metric {k} has neither raw source nor derived_from!")
        for dep in rec.derived_from:
            if dep not in metrics:
                raise ValueError(f"Metric {k} depends on unknown metric {dep!r}")
        if rec.tex_macro:
            validate_macro_name(rec.tex_macro)

    json_path = PAPER_DIR / "generated_metrics.json"
    tex_path = PAPER_DIR / "generated_metrics.tex"
    emit_json(metrics, json_path)
    emit_tex(metrics, tex_path)

    if args.check:
        print_audit_table(metrics)
    else:
        print(f"Wrote {json_path} and {tex_path} ({len(metrics)} metrics).")
    return 0


if __name__ == "__main__":
    sys.exit(main())

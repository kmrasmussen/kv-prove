#!/usr/bin/env python3
"""Generate 4 ultra-clean, minimalist main-result figures (S0-S3) for KV-Prove.

Design philosophy (Anthropic-Research style):
- Generous whitespace, crisp sans-serif typography (DejaVu Sans / Helvetica)
- Strict 2-3 color palette:
    - Deep blue  (#2563eb): KV-Prove (Ours)
    - Soft red   (#dc2626): Static / Naive / OOM
    - Muted slate (#64748b): Baselines & subtle reference guides
- Top and right spines removed, ultra-light horizontal grid (alpha=0.25)
- Zero callout boxes, zero arrow spaghetti, zero hatching, zero clutter
- All measured numbers loaded directly from paper/generated_metrics.json

Outputs (300 DPI PNG + TrueType vector PDF) in paper/figures/:
  - fig_s0_concept.{pdf,png}
  - fig_s1_vram_scaling.{pdf,png}
  - fig_s2_h100_main_bars.{pdf,png}
  - fig_s3_multiturn_speedup.{pdf,png}
"""

from __future__ import annotations

import json
from pathlib import Path

import matplotlib as mpl
import matplotlib.patches as mpatches
import matplotlib.pyplot as plt
import numpy as np

# ------------------------------------------------------------------------------
# Minimalist Publication Style
# ------------------------------------------------------------------------------
mpl.rcParams.update({
    "font.family": "sans-serif",
    "font.sans-serif": ["Helvetica", "DejaVu Sans", "Arial"],
    "font.size": 10.0,
    "axes.titlesize": 12.0,
    "axes.titleweight": "bold",
    "axes.labelsize": 10.5,
    "axes.labelweight": "normal",
    "axes.edgecolor": "#cbd5e1",
    "axes.linewidth": 0.9,
    "xtick.labelsize": 9.5,
    "ytick.labelsize": 9.5,
    "xtick.color": "#334155",
    "ytick.color": "#334155",
    "text.color": "#0f172a",
    "axes.labelcolor": "#1e293b",
    "axes.titlecolor": "#0f172a",
    "legend.fontsize": 9.5,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "figure.facecolor": "white",
    "axes.facecolor": "white",
    "savefig.facecolor": "white",
})

# Strict 3-color palette
C_BLUE = "#2563eb"       # KV-Prove (Ours)
C_RED = "#dc2626"        # Static / Naive / OOM
C_SLATE = "#64748b"      # Baseline / reference lines
C_INK = "#0f172a"        # Primary text
C_MUTED = "#475569"      # Secondary text
C_GRID = "#94a3b8"       # Ultra-light grid (used with alpha=0.25)

FIG_DIR = Path(__file__).resolve().parent
METRICS_PATH = FIG_DIR.parent / "generated_metrics.json"


def load_metrics() -> dict:
    with open(METRICS_PATH, "r", encoding="utf-8") as f:
        data = json.load(f)
    return data["metrics"]


def mval(metrics: dict, key: str) -> float:
    return float(metrics[key]["value"])


def style_axes(ax: plt.Axes) -> None:
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
    ax.spines["left"].set_color("#cbd5e1")
    ax.spines["bottom"].set_color("#cbd5e1")
    ax.tick_params(axis="both", which="major", length=3.5, width=0.8, color="#cbd5e1")
    ax.grid(True, axis="y", linestyle="-", linewidth=0.7, color=C_GRID, alpha=0.25, zorder=0)


def save_both(fig: plt.Figure, stem: str) -> None:
    for ext in ("pdf", "png"):
        out = FIG_DIR / f"{stem}.{ext}"
        fig.savefig(out, dpi=300, bbox_inches="tight", pad_inches=0.18)
    plt.close(fig)
    print(f"Saved {stem}.{{pdf,png}}")


# ==============================================================================
# S0: Dead-Simple Protocol Overview (Single Clean Horizontal Row)
# ==============================================================================
def make_s0_concept() -> None:
    fig, ax = plt.subplots(figsize=(10.2, 2.35), dpi=300)
    ax.set_xlim(0.0, 10.6)
    ax.set_ylim(0.0, 2.45)
    ax.axis("off")

    # Subtle clean title
    ax.text(
        5.3, 2.18,
        "KV-Prove: Incremental Verifiable Multi-Turn Inference",
        ha="center", va="center", fontsize=12.0, fontweight="bold", color=C_INK,
    )

    boxes = [
        # (x_left, width, title, subtitle, fc, ec, title_col, sub_col, lw)
        (0.15, 2.05, "Turn 1", "c tokens", "#f8fafc", "#94a3b8", C_INK, C_MUTED, 1.3),
        (2.72, 2.25, "Committed (K,V)", "Prefix", "#eff6ff", C_BLUE, C_BLUE, C_INK, 1.6),
        (5.49, 2.22, "Pre-Action Gate", "Verify → Run Tool", "#2563eb", "#1d4ed8", "white", "#dbeafe", 1.6),
        (8.23, 2.22, "Turn 2", "c new tokens + Prefix", "#eff6ff", C_BLUE, C_BLUE, C_INK, 1.6),
    ]

    y_bot = 0.42
    box_h = 1.24
    y_mid = y_bot + box_h / 2.0

    for x0, w, title, sub, fc, ec, tcol, scol, lw in boxes:
        rect = mpatches.FancyBboxPatch(
            (x0, y_bot), w, box_h,
            boxstyle="round,pad=0.04,rounding_size=0.16",
            facecolor=fc, edgecolor=ec, linewidth=lw, zorder=3,
        )
        ax.add_patch(rect)
        xc = x0 + w / 2.0
        ax.text(
            xc, y_mid + 0.19, title,
            ha="center", va="center", fontsize=10.5, fontweight="bold", color=tcol, zorder=4,
        )
        ax.text(
            xc, y_mid - 0.22, sub,
            ha="center", va="center", fontsize=9.0, fontweight="normal", color=scol, zorder=4,
        )

    # Thin clean connecting arrows between boxes
    for i in range(len(boxes) - 1):
        x_start = boxes[i][0] + boxes[i][1] + 0.08
        x_end = boxes[i + 1][0] - 0.08
        ax.annotate(
            "",
            xy=(x_end, y_mid),
            xytext=(x_start, y_mid),
            arrowprops=dict(
                arrowstyle="-|>,head_length=0.55,head_width=0.32",
                color=C_SLATE, lw=1.4, shrinkA=0, shrinkB=0,
            ),
            zorder=4,
        )

    save_both(fig, "fig_s0_concept")


# ==============================================================================
# S1: Peak GPU Memory vs. Context Length (512 -> 100k tokens, 1x H100 80 GB, 8B)
# ==============================================================================
def make_s1_vram_scaling(metrics: dict) -> None:
    # Measured 1x H100 80 GB 8B-scale anchors from generated_metrics.json
    v512 = mval(metrics, "h100_8b_t512_b1_vram_gb")       # 21.119 GB
    v1024 = mval(metrics, "h100_8b_t1024_b1_vram_gb")     # 29.831 GB
    v2048 = mval(metrics, "h100_8b_t2048_b1_vram_gb")     # 48.655 GB
    v_kv_1k = mval(metrics, "h100_8b_inc_p512_b8_vram_gb")  # 22.820 GB
    h100_limit_gb = 80.0

    # Exact 3-anchor power-law fit used in paper
    v_static = 2.0 * v512 - v1024
    dv_1024 = v1024 - v_static
    dv_2048 = v2048 - v_static
    p_exp = np.log2(dv_2048 / dv_1024)

    def v_full_model(t_arr: np.ndarray | float) -> np.ndarray | float:
        return v_static + dv_1024 * (np.asarray(t_arr, dtype=float) / 1024.0) ** p_exp

    # KV-Prove (c=512): active witness (22.82 GB at T=1024) + 12-bit KV prefix (98,304 B/tok)
    kv_bytes_per_tok = 32 * 8 * 128 * 2 * 1.5

    def v_kv_model(t_arr: np.ndarray | float) -> np.ndarray | float:
        t_np = np.asarray(t_arr, dtype=float)
        extra_prefix = np.maximum(0.0, t_np - 512.0)
        return v_kv_1k + (extra_prefix * kv_bytes_per_tok) / 1e9

    T_grid = np.geomspace(512.0, 100000.0, 300)
    V_full = v_full_model(T_grid)

    T_kv_grid = np.geomspace(1024.0, 100000.0, 260)
    V_kv = v_kv_model(T_kv_grid)

    T_meas = np.array([512.0, 1024.0, 2048.0])
    V_meas = np.array([v512, v1024, v2048])

    v_full_100k = float(v_full_model(100000.0))
    v_kv_100k = float(v_kv_model(100000.0))

    fig, ax = plt.subplots(figsize=(6.8, 4.0), dpi=300)
    style_axes(ax)

    # Dashed 80 GB H100 memory ceiling
    ax.axhline(h100_limit_gb, color=C_SLATE, lw=1.3, ls="--", alpha=0.85, zorder=2)
    ax.text(
        100000.0, h100_limit_gb * 1.13,
        "80 GB (H100 limit)",
        ha="right", va="bottom", fontsize=9.0, fontweight="normal", color=C_SLATE, zorder=4,
    )

    # Line 1: Static Proving (Single-Shot / Naive)
    ax.plot(
        T_grid, V_full, color=C_RED, lw=2.3, zorder=4,
        label="Static Proving (Single-Shot / Naive)",
    )
    ax.scatter(
        T_meas, V_meas, s=48, color=C_RED, edgecolor="white", linewidth=1.1, zorder=6,
    )

    # Line 2: KV-Prove (Ours, c=512) from 1k (first incremental turn) -> 100k
    ax.plot(
        T_kv_grid, V_kv, color=C_BLUE, lw=2.7, zorder=5,
        label="KV-Prove (Ours, c = 512)",
    )
    ax.scatter(
        [1024.0], [v_kv_1k], s=48, color=C_BLUE, edgecolor="white", linewidth=1.1, zorder=6,
    )

    # Clean direct endpoint labels (zero boxes, zero arrows)
    ax.text(
        100000.0 * 1.09, v_full_100k,
        f"~{v_full_100k / 1000.0:.1f} TB",
        ha="left", va="center", fontsize=9.5, fontweight="bold", color=C_RED,
    )
    ax.text(
        100000.0 * 1.09, v_kv_100k,
        f"{v_kv_100k:.1f} GB",
        ha="left", va="center", fontsize=9.5, fontweight="bold", color=C_BLUE,
    )

    # Subtle direct value labels for the 3 measured H100 points + KV-Prove anchor
    ax.text(512.0, v512 * 1.17, f"{v512:.1f}", ha="center", va="bottom",
            fontsize=8.4, color=C_RED, fontweight="normal")
    ax.text(1024.0 * 0.90, v1024 * 1.15, f"{v1024:.1f}", ha="right", va="bottom",
            fontsize=8.4, color=C_RED, fontweight="normal")
    ax.text(2048.0 * 0.88, v2048 * 1.12, f"{v2048:.1f}", ha="right", va="bottom",
            fontsize=8.4, color=C_RED, fontweight="normal")
    ax.text(1024.0, v_kv_1k * 0.82, f"{v_kv_1k:.1f} GB", ha="center", va="top",
            fontsize=8.5, color=C_BLUE, fontweight="bold")

    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_xlim(430.0, 210000.0)
    ax.set_ylim(14.0, 3600.0)

    ax.set_xticks([512, 1024, 2048, 4096, 8192, 16384, 32768, 100000])
    ax.set_xticklabels(["512", "1k", "2k", "4k", "8k", "16k", "32k", "100k"])
    ax.xaxis.set_minor_locator(mpl.ticker.NullLocator())

    ax.set_yticks([20, 40, 80, 200, 500, 1000, 2000])
    ax.set_yticklabels(["20 GB", "40 GB", "80 GB", "200 GB", "500 GB", "1 TB", "2 TB"])
    ax.yaxis.set_minor_locator(mpl.ticker.NullLocator())

    ax.set_xlabel("Context Length (tokens)")
    ax.set_ylabel("Peak GPU Memory")
    ax.set_title("Peak GPU Memory vs. Context Length (8B, 1× H100 80 GB)", pad=12)

    ax.legend(loc="upper left", frameon=False, handlelength=2.0)

    save_both(fig, "fig_s1_vram_scaling")


# ==============================================================================
# S2: H100 8B (B=8, T=1024) Main Tradeoff — Two Simple Side-by-Side Bar Charts
# ==============================================================================
def make_s2_h100_main_bars(metrics: dict) -> None:
    t_posthoc = mval(metrics, "h100_8b_t1024_b8_prove_s")       # 4.080 s/req
    t_kv = mval(metrics, "h100_8b_inc_cum_b8_s")                # 6.251 s/req
    t_naive = mval(metrics, "h100_8b_naive_cum_b8_s")           # 7.260 s/req
    tax_b8 = mval(metrics, "h100_8b_tax_b8")                    # 1.53x

    v_full = mval(metrics, "h100_8b_t1024_b8_vram_gb")          # 31.139 GB
    v_kv = mval(metrics, "h100_8b_inc_p512_b8_vram_gb")         # 22.820 GB
    vram_save_pct = mval(metrics, "h100_8b_vram_save_pct_b8")   # 26.7% -> -27%

    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(8.4, 3.65), dpi=300,
        gridspec_kw={"width_ratios": [1.35, 1.0], "wspace": 0.34},
    )

    # --- Left: Cumulative Proving Time (2 turns, s/req) ---
    style_axes(ax1)
    x1 = np.arange(3)
    vals1 = [t_posthoc, t_kv, t_naive]
    cols1 = [C_SLATE, C_BLUE, C_RED]
    labels1 = ["Post-hoc\nSingle-Shot", "KV-Prove\n(Ours)", "Naive\nRe-Proving"]

    bars1 = ax1.bar(x1, vals1, width=0.52, color=cols1, edgecolor="none", zorder=3)

    ax1.text(
        bars1[0].get_x() + bars1[0].get_width() / 2, vals1[0] + 0.22,
        f"{vals1[0]:.2f} s", ha="center", va="bottom",
        fontsize=10.0, fontweight="bold", color=C_SLATE,
    )
    ax1.text(
        bars1[1].get_x() + bars1[1].get_width() / 2, vals1[1] + 0.22,
        f"{vals1[1]:.2f} s\n({tax_b8:.2f}×)", ha="center", va="bottom",
        fontsize=10.0, fontweight="bold", color=C_BLUE, linespacing=1.18,
    )
    ax1.text(
        bars1[2].get_x() + bars1[2].get_width() / 2, vals1[2] + 0.22,
        f"{vals1[2]:.2f} s", ha="center", va="bottom",
        fontsize=10.0, fontweight="bold", color=C_RED,
    )

    ax1.set_xticks(x1)
    ax1.set_xticklabels(labels1)
    ax1.set_ylabel("Cumulative Proving Time (s / req)")
    ax1.set_title("Cumulative Proving Time (2 turns)", fontsize=11.0, pad=10)
    ax1.set_ylim(0, 9.2)
    ax1.set_yticks([0, 2, 4, 6, 8])

    # --- Right: Peak GPU Memory (GB) ---
    style_axes(ax2)
    x2 = np.arange(2)
    vals2 = [v_full, v_kv]
    cols2 = [C_RED, C_BLUE]
    labels2 = ["Single-Shot /\nNaive", "KV-Prove\n(Ours)"]

    bars2 = ax2.bar(x2, vals2, width=0.46, color=cols2, edgecolor="none", zorder=3)

    ax2.text(
        bars2[0].get_x() + bars2[0].get_width() / 2, vals2[0] + 0.9,
        f"{vals2[0]:.1f} GB", ha="center", va="bottom",
        fontsize=10.0, fontweight="bold", color=C_RED,
    )
    ax2.text(
        bars2[1].get_x() + bars2[1].get_width() / 2, vals2[1] + 0.9,
        f"{vals2[1]:.1f} GB\n(−{vram_save_pct:.0f}%)", ha="center", va="bottom",
        fontsize=10.0, fontweight="bold", color=C_BLUE, linespacing=1.18,
    )

    ax2.set_xticks(x2)
    ax2.set_xticklabels(labels2)
    ax2.set_ylabel("Peak GPU Memory (GB)")
    ax2.set_title("Peak GPU Memory", fontsize=11.0, pad=10)
    ax2.set_ylim(0, 39.5)
    ax2.set_yticks([0, 10, 20, 30])
    ax2.set_xlim(-0.55, 1.55)

    fig.suptitle(
        "H100 8B Main Tradeoff (B = 8, T = 1024)",
        fontsize=12.8, fontweight="bold", color=C_INK, y=1.06,
    )

    save_both(fig, "fig_s2_h100_main_bars")


# ==============================================================================
# S3: Per-Turn Proving Time Over a Multi-Turn Session (N = 1..32, c=512, 8B B=8)
# ==============================================================================
def make_s3_multiturn_speedup(metrics: dict) -> None:
    meas_n2_kv = mval(metrics, "h100_8b_inc_p512_b8_prove_s")  # 3.071 s/req

    # Calibrated Run #39 CostModel (1x H100 80 GB, Llama-3.1 8B, B=8)
    L, d, f, w_mb, B = 32, 4096, 14336, 5000, 8
    flops_m = (L * (4 * d * d + 3 * d * f)) // (1024 * 1024)
    beta_quad = (L * d * 8.0) / (4e6 * 512.0)
    alpha_attn_lin = ((L * d * 512.0 * 8.0) / 1e6 - beta_quad * 512.0 * 513.0 / 2.0) / 512.0
    alpha_close = (L * d * 6.0) / 1e6
    alpha_fwd = flops_m / 24000.0
    alpha_lin = alpha_close + alpha_fwd + alpha_attn_lin

    shared_ms = 105.0 + (13.0 + (L * d) // 1024) + (75.0 + (w_mb * 140.0) / 1000.0 + 1250.0)
    frame_ms = 28.0 + L * 23.0 + 800.0
    kv_inc_ms = 40.0 + L * 8.0
    F = shared_ms / B + 2.0 + frame_ms + 40.0 + 40.0 + 10.0

    def single_shot_s(T: float) -> float:
        return (F + alpha_lin * T + beta_quad * (T * (T + 1.0) / 2.0)) / 1000.0

    def kv_turn_s(c: int, t: int) -> float:
        P = t * c
        pairs = c * P + c * (c + 1.0) / 2.0
        return (F + (kv_inc_ms if t > 0 else 0.0) + alpha_lin * c + beta_quad * pairs) / 1000.0

    c = 512
    N = np.arange(1, 33)
    naive_s = np.array([single_shot_s(float(n * c)) for n in N])
    kv_s = np.array([kv_turn_s(c, int(n - 1)) for n in N])

    n_oom = 8
    idx_oom = n_oom - 1  # 0-based index for N=8

    fig, ax = plt.subplots(figsize=(6.9, 4.15), dpi=300)
    style_axes(ax)

    # Subtle vertical dashed line at N = 8 (Single-Shot OOMs 80 GB)
    ax.axvline(n_oom, color=C_SLATE, lw=1.25, ls="--", alpha=0.8, zorder=2)
    ax.text(
        n_oom + 0.65, 104.0,
        "Single-Shot OOMs 80 GB (N = 8)",
        ha="left", va="top", fontsize=9.0, fontweight="normal", color=C_SLATE, zorder=4,
    )

    # Naive Re-Proving: solid up to N=8, dashed beyond 80 GB OOM ceiling
    ax.plot(
        N[: idx_oom + 1], naive_s[: idx_oom + 1],
        color=C_RED, lw=2.4, ls="-", zorder=4, label="Naive Re-Proving",
    )
    ax.plot(
        N[idx_oom:], naive_s[idx_oom:],
        color=C_RED, lw=2.2, ls="--", alpha=0.85, zorder=4,
    )

    # KV-Prove (Ours)
    ax.plot(
        N, kv_s, color=C_BLUE, lw=2.8, ls="-", zorder=5, label="KV-Prove (Ours)",
    )

    # Crisp star marker at measured H100 N=2 (3.07 s/req)
    ax.scatter(
        [2], [meas_n2_kv], s=145, marker="*", color=C_BLUE,
        edgecolor="white", linewidth=0.9, zorder=7,
        label=f"Measured N=2 ({meas_n2_kv:.2f} s/req)",
    )

    # Clean direct endpoint labels at N = 32
    ax.text(
        32.5, naive_s[-1],
        f"{naive_s[-1]:.0f} s/req",
        ha="left", va="center", fontsize=9.5, fontweight="bold", color=C_RED,
    )
    ax.text(
        32.5, kv_s[-1],
        f"{kv_s[-1]:.1f} s/req",
        ha="left", va="center", fontsize=9.5, fontweight="bold", color=C_BLUE,
    )

    ax.set_xlim(0.6, 37.5)
    ax.set_ylim(0.0, 114.0)
    ax.set_xticks([1, 4, 8, 12, 16, 20, 24, 28, 32])
    ax.set_yticks([0, 20, 40, 60, 80, 100])

    ax.set_xlabel("Session Turn N  (c = 512 tokens / turn)")
    ax.set_ylabel("Per-Turn Proving Time (s / req)")
    ax.set_title("Per-Turn Proving Time Over a Multi-Turn Session (8B, B = 8)", pad=32)

    ax.legend(
        loc="upper center", bbox_to_anchor=(0.48, 1.11),
        ncol=3, frameon=False, handlelength=1.6, columnspacing=1.2, fontsize=8.8,
    )

    save_both(fig, "fig_s3_multiturn_speedup")


def main() -> None:
    metrics = load_metrics()
    make_s0_concept()
    make_s1_vram_scaling(metrics)
    make_s2_h100_main_bars(metrics)
    make_s3_multiturn_speedup(metrics)


if __name__ == "__main__":
    main()

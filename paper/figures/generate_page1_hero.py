#!/usr/bin/env python3
"""Generate crisp 2-panel Page-1 hero figure (VRAM 512->100k + Multi-Turn N=1..32)
sized specifically for ICLR 5.5-inch single-column textwidth so every label is
large, legible on phones, and uncluttered."""

from __future__ import annotations
import json
from pathlib import Path
import matplotlib as mpl
import matplotlib.pyplot as plt
import numpy as np

mpl.rcParams.update({
    "font.family": "sans-serif",
    "font.sans-serif": ["Helvetica", "DejaVu Sans", "Arial"],
    "font.size": 9.0,
    "axes.titlesize": 10.0,
    "axes.titleweight": "bold",
    "axes.labelsize": 9.0,
    "axes.edgecolor": "#cbd5e1",
    "axes.linewidth": 0.85,
    "xtick.labelsize": 8.0,
    "ytick.labelsize": 8.0,
    "xtick.color": "#334155",
    "ytick.color": "#334155",
    "text.color": "#0f172a",
    "axes.labelcolor": "#1e293b",
    "axes.titlecolor": "#0f172a",
    "legend.fontsize": 8.0,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "figure.facecolor": "white",
    "axes.facecolor": "white",
    "savefig.facecolor": "white",
})

C_BLUE = "#2563eb"
C_RED = "#dc2626"
C_SLATE = "#64748b"
C_GRID = "#94a3b8"

FIG_DIR = Path(__file__).resolve().parent
METRICS_PATH = FIG_DIR.parent / "generated_metrics.json"


def style_axes(ax: plt.Axes) -> None:
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
    ax.spines["left"].set_color("#cbd5e1")
    ax.spines["bottom"].set_color("#cbd5e1")
    ax.tick_params(axis="both", which="major", length=3.0, width=0.8, color="#cbd5e1")
    ax.grid(True, axis="y", linestyle="-", linewidth=0.65, color=C_GRID, alpha=0.25, zorder=0)


def main() -> None:
    with open(METRICS_PATH, "r", encoding="utf-8") as f:
        m = json.load(f)["metrics"]
    mval = lambda k: float(m[k]["value"])

    v512 = mval("h100_8b_t512_b1_vram_gb")
    v1024 = mval("h100_8b_t1024_b1_vram_gb")
    v2048 = mval("h100_8b_t2048_b1_vram_gb")
    v_kv_1k = mval("h100_8b_inc_p512_b8_vram_gb")
    meas_n2_kv = mval("h100_8b_inc_p512_b8_prove_s")

    # Panel (a) VRAM model
    v_static = 2.0 * v512 - v1024
    dv_1024 = v1024 - v_static
    dv_2048 = v2048 - v_static
    p_exp = np.log2(dv_2048 / dv_1024)
    v_full_model = lambda t: v_static + dv_1024 * (np.asarray(t, dtype=float) / 1024.0) ** p_exp
    kv_bytes_per_tok = 32 * 8 * 128 * 2 * 1.5
    v_kv_model = lambda t: v_kv_1k + (np.maximum(0.0, np.asarray(t, dtype=float) - 512.0) * kv_bytes_per_tok) / 1e9

    T_grid = np.geomspace(512.0, 100000.0, 260)
    T_kv_grid = np.geomspace(1024.0, 100000.0, 220)
    V_full = v_full_model(T_grid)
    V_kv = v_kv_model(T_kv_grid)
    v_full_100k = float(v_full_model(100000.0))
    v_kv_100k = float(v_kv_model(100000.0))

    # Panel (b) Run #39 calibrated cost model (1x H100 80 GB, 8B, B=8, c=512)
    L, d, f_dim, w_mb, B = 32, 4096, 14336, 5000, 8
    flops_m = (L * (4 * d * d + 3 * d * f_dim)) // (1024 * 1024)
    beta_quad = (L * d * 8.0) / (4e6 * 512.0)
    alpha_attn_lin = ((L * d * 512.0 * 8.0) / 1e6 - beta_quad * 512.0 * 513.0 / 2.0) / 512.0
    alpha_close = (L * d * 6.0) / 1e6
    alpha_fwd = flops_m / 24000.0
    alpha_lin = alpha_close + alpha_fwd + alpha_attn_lin
    shared_ms = 105.0 + (13.0 + (L * d) // 1024) + (75.0 + (w_mb * 140.0) / 1000.0 + 1250.0)
    frame_ms = 28.0 + L * 23.0 + 800.0
    kv_inc_ms = 40.0 + L * 8.0
    F = shared_ms / B + 2.0 + frame_ms + 40.0 + 40.0 + 10.0

    single_shot_s = lambda T: (F + alpha_lin * T + beta_quad * (T * (T + 1.0) / 2.0)) / 1000.0
    kv_turn_s = lambda c, t: (F + (kv_inc_ms if t > 0 else 0.0) + alpha_lin * c + beta_quad * (c * (t * c) + c * (c + 1.0) / 2.0)) / 1000.0

    c = 512
    N = np.arange(1, 33)
    naive_s = np.array([single_shot_s(float(n * c)) for n in N])
    kv_s = np.array([kv_turn_s(c, int(n - 1)) for n in N])
    n_oom = 8
    idx_oom = n_oom - 1

    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(7.6, 2.95), dpi=300,
        gridspec_kw={"wspace": 0.30},
    )

    # --- Panel (a): Peak GPU Memory ---
    style_axes(ax1)
    ax1.axhline(80.0, color=C_SLATE, lw=1.15, ls="--", alpha=0.85, zorder=2)
    ax1.text(100000.0, 93.0, "80 GB H100 limit", ha="right", va="bottom", fontsize=7.6, color=C_SLATE)

    ax1.plot(T_grid, V_full, color=C_RED, lw=2.1, zorder=4, label="Static / Naive")
    ax1.scatter([512, 1024, 2048], [v512, v1024, v2048], s=32, color=C_RED, edgecolor="white", lw=0.9, zorder=6)

    ax1.plot(T_kv_grid, V_kv, color=C_BLUE, lw=2.3, zorder=5, label="KV-Prove (c=512)")
    ax1.scatter([1024], [v_kv_1k], s=32, color=C_BLUE, edgecolor="white", lw=0.9, zorder=6)

    ax1.text(112000.0, v_full_100k, f"~{v_full_100k/1000:.1f} TB", ha="left", va="center", fontsize=8.0, fontweight="bold", color=C_RED)
    ax1.text(112000.0, v_kv_100k, f"{v_kv_100k:.1f} GB", ha="left", va="center", fontsize=8.0, fontweight="bold", color=C_BLUE)
    ax1.text(1024.0, v_kv_1k * 0.78, f"{v_kv_1k:.1f} GB", ha="center", va="top", fontsize=7.6, fontweight="bold", color=C_BLUE)

    ax1.set_xscale("log")
    ax1.set_yscale("log")
    ax1.set_xlim(420.0, 320000.0)
    ax1.set_ylim(13.0, 3800.0)
    ax1.set_xticks([512, 2048, 8192, 32768, 100000])
    ax1.set_xticklabels(["512", "2k", "8k", "32k", "100k"])
    ax1.xaxis.set_minor_locator(mpl.ticker.NullLocator())
    ax1.set_yticks([20, 80, 500, 2000])
    ax1.set_yticklabels(["20 GB", "80 GB", "500 GB", "2 TB"])
    ax1.yaxis.set_minor_locator(mpl.ticker.NullLocator())
    ax1.set_xlabel("Context Length (tokens)")
    ax1.set_ylabel("Peak GPU Memory")
    ax1.set_title("(a) Peak Memory (8B, 1× H100)", pad=8)
    ax1.legend(loc="upper left", frameon=False, handlelength=1.5, borderaxespad=0.3)

    # --- Panel (b): Multi-Turn Proving Time ---
    style_axes(ax2)
    ax2.axvline(n_oom, color=C_SLATE, lw=1.1, ls="--", alpha=0.8, zorder=2)
    ax2.text(n_oom + 0.7, 111.0, "OOMs 80 GB (N=8)", ha="left", va="top", fontsize=7.4, color=C_SLATE)

    ax2.plot(N[:idx_oom + 1], naive_s[:idx_oom + 1], color=C_RED, lw=2.1, ls="-", zorder=4, label="Naive Re-Proving")
    ax2.plot(N[idx_oom:], naive_s[idx_oom:], color=C_RED, lw=1.9, ls="--", alpha=0.85, zorder=4)
    ax2.plot(N, kv_s, color=C_BLUE, lw=2.4, ls="-", zorder=5, label="KV-Prove (Ours)")
    ax2.scatter([2], [meas_n2_kv], s=95, marker="*", color=C_BLUE, edgecolor="white", lw=0.7, zorder=7, label=f"Meas. N=2 ({meas_n2_kv:.2f}s)")

    ax2.text(32.7, naive_s[-1], f"{naive_s[-1]:.0f}s", ha="left", va="center", fontsize=8.0, fontweight="bold", color=C_RED)
    ax2.text(32.7, kv_s[-1], f"{kv_s[-1]:.1f}s", ha="left", va="center", fontsize=8.0, fontweight="bold", color=C_BLUE)

    ax2.set_xlim(0.5, 38.5)
    ax2.set_ylim(0.0, 116.0)
    ax2.set_xticks([1, 8, 16, 24, 32])
    ax2.set_yticks([0, 25, 50, 75, 100])
    ax2.set_xlabel("Session Turn N  (c = 512 / turn)")
    ax2.set_ylabel("Per-Turn Proving Time (s/req)")
    ax2.set_title("(b) Multi-Turn Scaling (8B, B = 8)", pad=8)
    ax2.legend(
        loc="upper left", bbox_to_anchor=(0.02, 0.87),
        frameon=True, facecolor="white", framealpha=0.94, edgecolor="none",
        handlelength=1.35, fontsize=7.3, borderaxespad=0.15, borderpad=0.25,
    )

    for ext in ("pdf", "png"):
        fig.savefig(FIG_DIR / f"fig_p1_hero.{ext}", dpi=300, bbox_inches="tight", pad_inches=0.10)
    plt.close(fig)
    print("Saved fig_p1_hero.{pdf,png}")


if __name__ == "__main__":
    main()

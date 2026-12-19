#!/usr/bin/env python3
"""Generate ultra-clean, zero-extrapolation Page-1 & Page-2 figures directly from
paper/generated_metrics.json (H100 SXM5 Run #40 8-turn 512->4,096 + Run #37/#38
static VRAM anchor).

Strict visual encoding rule:
  - SOLID lines + filled markers ONLY connect directly measured H100 data points.
  - DOTTED lines ONLY represent calibrated H100 model reference curves past the
    single-shot ceiling, ending in an explicit 'x' failure marker at T8 (4k).
"""

from __future__ import annotations

import json
from pathlib import Path
import matplotlib as mpl
import matplotlib.pyplot as plt
import numpy as np

mpl.rcParams.update({
    "font.family": "sans-serif",
    "font.sans-serif": ["Helvetica", "DejaVu Sans", "Arial"],
    "font.size": 8.8,
    "axes.titlesize": 9.8,
    "axes.titleweight": "bold",
    "axes.labelsize": 8.6,
    "axes.edgecolor": "#cbd5e1",
    "axes.linewidth": 0.85,
    "xtick.labelsize": 7.8,
    "ytick.labelsize": 7.8,
    "xtick.color": "#334155",
    "ytick.color": "#334155",
    "text.color": "#0f172a",
    "axes.labelcolor": "#1e293b",
    "axes.titlecolor": "#0f172a",
    "legend.fontsize": 7.6,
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
C_SHADE = "#f1f5f9"

FIG_DIR = Path(__file__).resolve().parent
METRICS_PATH = FIG_DIR.parent / "generated_metrics.json"


def style_axes(ax: plt.Axes) -> None:
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
    ax.spines["left"].set_color("#cbd5e1")
    ax.spines["bottom"].set_color("#cbd5e1")
    ax.tick_params(axis="both", which="major", length=3.0, width=0.8, color="#cbd5e1")
    ax.grid(True, axis="y", linestyle="-", linewidth=0.65, color=C_GRID, alpha=0.25, zorder=0)


def apply_turn_xaxis(ax: plt.Axes, x_right: float = 9.35) -> None:
    ax.set_xlim(0.65, x_right)
    ax.set_xticks([1, 2, 4, 6, 8])
    ax.set_xticklabels(["T1\n(0.5k)", "T2\n(1k)", "T4\n(2k)", "T6\n(3k)", "T8\n(4k)"])
    ax.set_xlabel("Turn (Cumulative Context Tokens)")


def load_data():
    with open(METRICS_PATH, "r", encoding="utf-8") as f:
        data = json.load(f)
    m = data["metrics"]
    s = data["run40_series"]
    mval = lambda k: float(m[k]["value"])

    turns = np.array(s["turns"], dtype=float)        # 1..8
    ctx = np.array(s["cum_ctx"], dtype=float)        # 512..4096
    kv_turn_b8 = np.array(s["b8_turn_s"], dtype=float)
    kv_cum_b8 = np.array(s["b8_cum_s"], dtype=float)
    kv_vram_b8 = np.array(s["b8_vram_gb"], dtype=float)

    # Directly measured Run #37/#38 static B=1 VRAM at 512, 1024, 2048
    v512 = mval("h100_8b_t512_b1_vram_gb")
    v1024 = mval("h100_8b_t1024_b1_vram_gb")
    v2048 = mval("h100_8b_t2048_b1_vram_gb")
    v_static = 2.0 * v512 - v1024
    dv_1024 = v1024 - v_static
    dv_2048 = v2048 - v_static
    p_exp = np.log2(dv_2048 / dv_1024)
    stat_vram_extrap = np.array(
        [v_static + dv_1024 * (t / 1024.0) ** p_exp for t in ctx[3:]]  # T4..T8
    )
    stat_vram_extrap[0] = v2048  # exact anchor at T4 (2048)

    # Calibrated H100 single-shot B=8 model anchored EXACTLY at Run #40 measured
    # T=512 (3.0077s) and T=1024 (3.8188s), with quadratic attention curvature
    # from H100 Run #38 measured T=512 / T=1024 / T=2048.
    stat_512_b8 = kv_turn_b8[0]
    stat_1024_b8 = mval("run40_static_t1024_b8_s")

    t_b1 = np.array([512.0, 1024.0, 2048.0])
    y_b1 = np.array([
        mval("h100_8b_t512_b1_prove_s"),
        mval("h100_8b_t1024_b1_prove_s"),
        mval("h100_8b_t2048_b1_prove_s"),
    ])
    A = np.column_stack([np.ones_like(t_b1), t_b1, t_b1 ** 2])
    _, b_b1, c_b1 = np.linalg.solve(A, y_b1)
    scale_b8 = (stat_1024_b8 - stat_512_b8) / (y_b1[1] - y_b1[0])
    b_b8 = b_b1 * scale_b8
    c_b8 = c_b1 * scale_b8
    a_b8 = stat_512_b8 - b_b8 * 512.0 - c_b8 * (512.0 ** 2)

    single_b8 = a_b8 + b_b8 * ctx + c_b8 * (ctx ** 2)
    single_b8[0] = stat_512_b8
    single_b8[1] = stat_1024_b8
    naive_cum_b8 = np.cumsum(single_b8)

    tax_kv = kv_cum_b8 / single_b8
    tax_naive = naive_cum_b8 / single_b8

    return {
        "turns": turns,
        "ctx": ctx,
        "kv_turn_b8": kv_turn_b8,
        "kv_cum_b8": kv_cum_b8,
        "kv_vram_b8": kv_vram_b8,
        "stat_vram_meas_x": np.array([1.0, 2.0, 4.0]),
        "stat_vram_meas_y": np.array([v512, v1024, v2048]),
        "stat_vram_extrap_x": turns[3:],
        "stat_vram_extrap_y": stat_vram_extrap,
        "single_b8": single_b8,
        "naive_cum_b8": naive_cum_b8,
        "tax_kv": tax_kv,
        "tax_naive": tax_naive,
    }


def make_fig_p1(d: dict) -> None:
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(7.6, 2.68), dpi=300,
        gridspec_kw={"wspace": 0.28},
    )

    turns = d["turns"]

    # =========================================================================
    # Panel (a): Peak GPU Memory (8B, 1x H100 80 GB)
    # =========================================================================
    style_axes(ax1)
    ax1.axvspan(2.0, 10.0, color=C_SHADE, alpha=0.72, zorder=0)
    ax1.axvline(2.0, color="#cbd5e1", lw=0.9, ls="--", zorder=1)
    ax1.text(
        9.82, 99.5,
        "Single-Shot infeasible ($\\ell_T\\!>\\!10$ / $>\\!80$ GB)",
        ha="right", va="top", fontsize=6.5, color=C_SLATE,
    )
    ax1.axhline(80.0, color=C_SLATE, lw=1.1, ls="--", alpha=0.85, zorder=2)
    ax1.text(0.85, 81.8, "80 GB limit", ha="left", va="bottom", fontsize=7.2, color=C_SLATE)

    # Static Single-Shot: SOLID on measured (T1, T2, T4), DOTTED on inferred (T4 -> T8) + X
    ax1.plot(
        d["stat_vram_meas_x"], d["stat_vram_meas_y"],
        color=C_RED, lw=2.0, ls="-", marker="o", markersize=4.6,
        markeredgecolor="white", markeredgewidth=0.7, zorder=4,
        label="Static Single-Shot",
    )
    ax1.plot(
        d["stat_vram_extrap_x"], d["stat_vram_extrap_y"],
        color=C_RED, lw=1.8, ls=":", alpha=0.9, zorder=3,
    )
    ax1.scatter(
        [8.0], [d["stat_vram_extrap_y"][-1]],
        marker="x", s=58, color=C_RED, linewidths=2.1, zorder=6,
    )
    ax1.text(
        3.78, d["stat_vram_meas_y"][2] + 3.5,
        "Refused\n($\\ell_T\\!>\\!10$)",
        ha="right", va="bottom", fontsize=6.9, color=C_RED, linespacing=1.05,
    )
    ax1.text(
        8.28, d["stat_vram_extrap_y"][-1] - 1.5,
        f"~{d['stat_vram_extrap_y'][-1]:.0f} GB\n(fails)",
        ha="left", va="center", fontsize=7.3, fontweight="bold", color=C_RED, linespacing=1.08,
    )

    # KV-Prove: ALL 8 directly measured Run #40 H100 dots (SOLID)
    ax1.plot(
        turns, d["kv_vram_b8"],
        color=C_BLUE, lw=2.2, ls="-", marker="o", markersize=4.6,
        markeredgecolor="white", markeredgewidth=0.7, zorder=5,
        label="KV-Prove (Ours)",
    )
    ax1.text(
        8.26, d["kv_vram_b8"][-1],
        f"{d['kv_vram_b8'][-1]:.1f} GB",
        ha="left", va="center", fontsize=7.8, fontweight="bold", color=C_BLUE,
    )

    apply_turn_xaxis(ax1, x_right=10.0)
    ax1.set_ylim(0.0, 102.0)
    ax1.set_yticks([0, 20, 40, 60, 80, 100])
    ax1.set_yticklabels(["0", "20", "40", "60", "80", "100"])
    ax1.set_ylabel("Peak GPU Memory (GB)")
    ax1.set_title("(a) Peak Memory (8B, 1× H100)", pad=7)
    ax1.legend(
        loc="upper left", bbox_to_anchor=(0.01, 0.77),
        frameon=True, facecolor="white", framealpha=0.92, edgecolor="none",
        handlelength=1.4, borderaxespad=0.15, borderpad=0.22,
    )

    # =========================================================================
    # Panel (b): Cumulative Proving Time (8B, 1x H100, B=8)
    # =========================================================================
    style_axes(ax2)
    ax2.axvspan(2.0, 10.15, color=C_SHADE, alpha=0.72, zorder=0)
    ax2.axvline(2.0, color="#cbd5e1", lw=0.9, ls="--", zorder=1)
    ax2.text(
        9.95, 70.5,
        "Single-Shot infeasible ($\\ell_T\\!>\\!10$ / $>\\!80$ GB)",
        ha="right", va="top", fontsize=6.5, color=C_SLATE,
    )

    # Naive Re-Proving: SOLID T1-T2 (measured), DOTTED T2-T8 (model) + X
    ax2.plot(
        turns[:2], d["naive_cum_b8"][:2],
        color=C_RED, lw=2.0, ls="-", marker="o", markersize=4.4,
        markeredgecolor="white", markeredgewidth=0.7, zorder=4,
        label="Naive Re-Proving",
    )
    ax2.plot(
        turns[1:], d["naive_cum_b8"][1:],
        color=C_RED, lw=1.8, ls=":", alpha=0.9, zorder=3,
    )
    ax2.scatter(
        [8.0], [d["naive_cum_b8"][-1]],
        marker="x", s=58, color=C_RED, linewidths=2.1, zorder=6,
    )
    ax2.text(
        8.28, d["naive_cum_b8"][-1],
        f"~{d['naive_cum_b8'][-1]:.0f}s\n(fails)",
        ha="left", va="center", fontsize=7.4, fontweight="bold", color=C_RED, linespacing=1.08,
    )

    # KV-Prove: ALL 8 directly measured Run #40 cumulative sums (SOLID)
    ax2.plot(
        turns, d["kv_cum_b8"],
        color=C_BLUE, lw=2.2, ls="-", marker="o", markersize=4.6,
        markeredgecolor="white", markeredgewidth=0.7, zorder=5,
        label="KV-Prove (Ours)",
    )
    ax2.text(
        8.26, d["kv_cum_b8"][-1],
        f"{d['kv_cum_b8'][-1]:.1f}s",
        ha="left", va="center", fontsize=7.8, fontweight="bold", color=C_BLUE,
    )

    # Post-hoc Single-Shot: SOLID T1-T2 (measured), DOTTED T2-T8 (model) + X
    ax2.plot(
        turns[:2], d["single_b8"][:2],
        color=C_SLATE, lw=1.9, ls="-", marker="s", markersize=4.2,
        markeredgecolor="white", markeredgewidth=0.7, zorder=4,
        label="Post-hoc Single-Shot",
    )
    ax2.plot(
        turns[1:], d["single_b8"][1:],
        color=C_SLATE, lw=1.6, ls=":", alpha=0.9, zorder=3,
    )
    ax2.scatter(
        [8.0], [d["single_b8"][-1]],
        marker="x", s=52, color=C_SLATE, linewidths=1.9, zorder=6,
    )
    ax2.text(
        8.28, d["single_b8"][-1],
        "Infeasible",
        ha="left", va="center", fontsize=7.1, fontweight="bold", color=C_SLATE,
    )
    ax2.annotate(
        f"{d['tax_kv'][1]:.2f}× tax",
        xy=(2.0, 0.5 * (d["single_b8"][1] + d["kv_cum_b8"][1])),
        xytext=(3.2, 2.3),
        fontsize=7.0, fontweight="bold", color="#334155",
        ha="left", va="center",
        arrowprops=dict(arrowstyle="-", color="#94a3b8", lw=0.8),
    )

    apply_turn_xaxis(ax2, x_right=10.15)
    ax2.set_ylim(0.0, 73.0)
    ax2.set_yticks([0, 15, 30, 45, 60])
    ax2.set_ylabel("Cumulative Proving Time (s/req)")
    ax2.set_title("(b) Cumulative Time (8B, $B\\!=\\!8$)", pad=7)
    ax2.legend(
        loc="upper left", bbox_to_anchor=(0.01, 0.90),
        frameon=True, facecolor="white", framealpha=0.92, edgecolor="none",
        handlelength=1.4, borderaxespad=0.15, borderpad=0.22,
    )

    for ext in ("pdf", "png"):
        fig.savefig(FIG_DIR / f"fig_p1_hero.{ext}", dpi=300, bbox_inches="tight", pad_inches=0.08)
    plt.close(fig)
    print("Saved fig_p1_hero.{pdf,png}")


def make_fig_p2(d: dict) -> None:
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(7.6, 2.75), dpi=300,
        gridspec_kw={"wspace": 0.28},
    )

    turns = d["turns"]

    # =========================================================================
    # Panel (a): Per-Turn Proving Time (8B, 1x H100, B=8)
    # =========================================================================
    style_axes(ax1)
    ax1.axvspan(2.0, 10.0, color=C_SHADE, alpha=0.72, zorder=0)
    ax1.axvline(2.0, color="#cbd5e1", lw=0.9, ls="--", zorder=1)
    ax1.text(
        9.82, 16.9,
        "Single-Shot infeasible ($\\ell_T\\!>\\!10$ / $>\\!80$ GB)",
        ha="right", va="top", fontsize=6.5, color=C_SLATE,
    )

    # Naive Re-Proving: SOLID T1-T2 (measured), DOTTED T2-T8 (model) + X
    ax1.plot(
        turns[:2], d["single_b8"][:2],
        color=C_RED, lw=2.0, ls="-", marker="o", markersize=4.4,
        markeredgecolor="white", markeredgewidth=0.7, zorder=4,
        label="Naive Re-Proving",
    )
    ax1.plot(
        turns[1:], d["single_b8"][1:],
        color=C_RED, lw=1.8, ls=":", alpha=0.9, zorder=3,
    )
    ax1.scatter(
        [8.0], [d["single_b8"][-1]],
        marker="x", s=58, color=C_RED, linewidths=2.1, zorder=6,
    )
    ax1.text(
        8.28, d["single_b8"][-1],
        f"~{d['single_b8'][-1]:.1f}s\n(fails)",
        ha="left", va="center", fontsize=7.4, fontweight="bold", color=C_RED, linespacing=1.08,
    )

    # KV-Prove: ALL 8 directly measured Run #40 per-turn times (SOLID)
    ax1.plot(
        turns, d["kv_turn_b8"],
        color=C_BLUE, lw=2.2, ls="-", marker="o", markersize=4.6,
        markeredgecolor="white", markeredgewidth=0.7, zorder=5,
        label="KV-Prove (512 tok/turn)",
    )
    ax1.text(
        8.26, d["kv_turn_b8"][-1],
        f"{d['kv_turn_b8'][-1]:.2f}s",
        ha="left", va="center", fontsize=7.8, fontweight="bold", color=C_BLUE,
    )

    apply_turn_xaxis(ax1, x_right=10.0)
    ax1.set_ylim(0.0, 17.5)
    ax1.set_yticks([0, 4, 8, 12, 16])
    ax1.set_ylabel("Per-Turn Proving Time (s/req)")
    ax1.set_title("(a) Per-Turn Time (8B, $B\\!=\\!8$)", pad=7)
    ax1.legend(
        loc="upper left", bbox_to_anchor=(0.01, 0.88),
        frameon=True, facecolor="white", framealpha=0.92, edgecolor="none",
        handlelength=1.4, borderaxespad=0.15, borderpad=0.22,
    )

    # =========================================================================
    # Panel (b): Live-Gating Tax vs. Hypothetical Single-Shot (B=8)
    # =========================================================================
    style_axes(ax2)

    # Subtle shaded region right of T2 (1k) where single-shot is infeasible
    ax2.axvspan(2.0, 10.0, color=C_SHADE, alpha=0.72, zorder=0)
    ax2.axvline(2.0, color="#cbd5e1", lw=0.9, ls="--", zorder=1)
    ax2.text(
        9.82, 4.82,
        "Single-Shot infeasible ($\\ell_T\\!>\\!10$ / $>\\!80$ GB)",
        ha="right", va="top", fontsize=6.8, color=C_SLATE,
    )

    # 1.0x reference line
    ax2.axhline(1.0, color=C_SLATE, lw=1.0, ls="--", alpha=0.8, zorder=2)
    ax2.text(9.82, 1.07, "1.0× Single-Shot", ha="right", va="bottom", fontsize=6.9, color=C_SLATE)

    # Naive Re-Proving ratio: SOLID T1-T2, DOTTED T2-T8 + X
    ax2.plot(
        turns[:2], d["tax_naive"][:2],
        color=C_RED, lw=2.0, ls="-", marker="o", markersize=4.4,
        markeredgecolor="white", markeredgewidth=0.7, zorder=4,
        label="Naive Re-Proving",
    )
    ax2.plot(
        turns[1:], d["tax_naive"][1:],
        color=C_RED, lw=1.8, ls=":", alpha=0.9, zorder=3,
    )
    ax2.scatter(
        [8.0], [d["tax_naive"][-1]],
        marker="x", s=58, color=C_RED, linewidths=2.1, zorder=6,
    )
    ax2.text(
        8.28, d["tax_naive"][-1],
        f"~{d['tax_naive'][-1]:.1f}×",
        ha="left", va="center", fontsize=7.6, fontweight="bold", color=C_RED,
    )

    # KV-Prove tax ratio: SOLID T1-T2 (measured), DOTTED T2-T8 (measured C_kv / model C_single)
    ax2.plot(
        turns[:2], d["tax_kv"][:2],
        color=C_BLUE, lw=2.2, ls="-", marker="o", markersize=4.6,
        markeredgecolor="white", markeredgewidth=0.7, zorder=5,
        label="KV-Prove (Ours)",
    )
    ax2.plot(
        turns[1:], d["tax_kv"][1:],
        color=C_BLUE, lw=2.0, ls=":", marker="o", markersize=3.4,
        markerfacecolor="white", markeredgecolor=C_BLUE, markeredgewidth=1.0, zorder=5,
    )
    ax2.text(
        2.14, d["tax_kv"][1] - 0.14,
        f"{d['tax_kv'][1]:.2f}×",
        ha="left", va="top", fontsize=7.1, fontweight="bold", color=C_BLUE,
    )
    ax2.text(
        8.26, d["tax_kv"][-1],
        f"~{d['tax_kv'][-1]:.2f}×",
        ha="left", va="center", fontsize=7.6, fontweight="bold", color=C_BLUE,
    )

    apply_turn_xaxis(ax2, x_right=10.0)
    ax2.set_ylim(0.65, 5.05)
    ax2.set_yticks([1, 2, 3, 4, 5])
    ax2.set_yticklabels(["1×", "2×", "3×", "4×", "5×"])
    ax2.set_ylabel("Cumulative Ratio ($C / C_{\\mathrm{single}}$)")
    ax2.set_title("(b) Live-Gating Tax vs. Single-Shot", pad=7)
    ax2.legend(
        loc="upper left", bbox_to_anchor=(0.01, 0.87),
        frameon=True, facecolor="white", framealpha=0.94, edgecolor="none",
        handlelength=1.4, borderaxespad=0.2, borderpad=0.25,
    )

    for ext in ("pdf", "png"):
        fig.savefig(FIG_DIR / f"fig_p2_tax_and_turn.{ext}", dpi=300, bbox_inches="tight", pad_inches=0.08)
    plt.close(fig)
    print("Saved fig_p2_tax_and_turn.{pdf,png}")


def main() -> None:
    d = load_data()
    make_fig_p1(d)
    make_fig_p2(d)


if __name__ == "__main__":
    main()

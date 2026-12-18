#!/usr/bin/env python3
"""Generate publication-grade vector PDF figures + high-DPI PNG previews for the KV-Prove ICLR paper.

Generates 7 figure candidates (for the interactive gallery at paper/figures/index.html):
  1A: fig1a_scaling_lines      (also copied to fig_llama1b_scaling.pdf)
  1B: fig1b_scaling_bars       (grouped bar alternative for Llama-1B scaling)
  2A: fig2a_stage_vertical     (stacked vertical bar stage breakdown)
  2B: fig2b_stage_horizontal   (also copied to fig_stage_breakdown.pdf)
  3 : fig3_lsm_reblinding      (unbounded-horizon LSM re-blinding vs. static masking)
  4 : fig4_h100_llama8b_preview (pre-registered H100 Llama-8B batch Pareto + T=2048 OOM wall)
  5 : fig5_protocol_overview   (vector schematic of the multi-turn KV-Prove loop)
"""

from pathlib import Path
import shutil
import numpy as np
import matplotlib as mpl
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, FancyArrowPatch

OUT_DIR = Path(__file__).resolve().parent

# Publication-grade styling matching ICLR `times` / serif aesthetic
mpl.rcParams.update({
    "font.family": "serif",
    "font.serif": ["Nimbus Roman", "Times New Roman", "Times", "DejaVu Serif"],
    "mathtext.fontset": "stix",
    "font.size": 8.5,
    "axes.titlesize": 9.0,
    "axes.titleweight": "bold",
    "axes.labelsize": 8.5,
    "xtick.labelsize": 8.0,
    "ytick.labelsize": 8.0,
    "legend.fontsize": 7.5,
    "axes.linewidth": 0.7,
    "grid.linewidth": 0.45,
    "grid.alpha": 0.35,
    "lines.linewidth": 1.8,
    "lines.markersize": 5.0,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "savefig.bbox": "tight",
    "savefig.pad_inches": 0.05,
})

# Colorblind-safe Okabe-Ito / muted academic palette
C_NAIVE = "#C0392B"     # Deep crimson
C_KV = "#1B6CA8"        # Deep cerulean blue
C_OFFLINE = "#2C7A7B"   # Muted slate-teal (Offline one-shot lower bound)
C_CEIL = "#4D5656"      # Slate gray
C_GREEN = "#1E8449"     # Forest green
C_AMBER = "#D68910"     # Warm amber
C_PURPLE = "#6C3483"    # Muted plum

# Stage breakdown palette
C_CLOSING = "#C0392B"
C_ATTN = "#E67E22"
C_FOLD = "#1F618D"
C_POW = "#5499C7"
C_FWD = "#2E8B57"
C_OTHER = "#BDC3C7"


def save_both(fig, stem: str, also_copy_pdf: str | None = None):
    pdf_path = OUT_DIR / f"{stem}.pdf"
    png_path = OUT_DIR / f"{stem}.png"
    fig.savefig(pdf_path, format="pdf")
    fig.savefig(png_path, format="png", dpi=260)
    if also_copy_pdf:
        shutil.copyfile(pdf_path, OUT_DIR / also_copy_pdf)
    plt.close(fig)
    print(f"Wrote {pdf_path.name} + {png_path.name}")


# ==============================================================================
# 1A: Llama-1B Scaling (3-Curve Cumulative Time + Peak VRAM w/ 24 GB Ceiling)
# ==============================================================================
def make_fig1a_scaling_lines():
    N_all = np.arange(1, 9)  # Turns N = 1..8 (T = 64..512, c = 64)
    N_meas = np.array([1, 2, 4, 8])
    meas_idx = [0, 1, 3, 7]

    # Per-turn / one-shot full-context times (measured at N=1,2,4,8; linear interp between)
    t_oneshot_all = np.array([1.709, 1.933, 2.265, 2.597, 3.167, 3.737, 4.308, 4.878])
    t_naive_cum = np.cumsum(t_oneshot_all)          # -> 24.594s (~24.60s) at N=8
    t_kv_cum = N_all * 1.669                        # -> 13.352s (13.35s) at N=8
    t_oneshot_meas = np.array([1.709, 1.933, 2.597, 4.878])

    v_full_meas = np.array([6.94, 9.19, 11.74, 17.09])
    v_kv_meas = np.array([6.92, 6.93, 6.95, 6.98])

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(5.55, 2.60), dpi=300, gridspec_kw={"wspace": 0.30})

    # --- Panel A: Cumulative Proving Time vs. Turns N = 1..8 (3 curves) ---
    ax1.fill_between(N_all, t_kv_cum, t_naive_cum, color="#FADBD8", alpha=0.38, zorder=1)
    ax1.fill_between(N_all, t_oneshot_all, t_kv_cum, color="#E8F6F3", alpha=0.45, zorder=1)

    ax1.plot(N_all, t_naive_cum, "-o", color=C_NAIVE, markevery=meas_idx,
             label="Naive re-proving (2nd baseline)", zorder=4,
             markeredgecolor="white", markeredgewidth=0.6)
    ax1.plot(N_all, t_kv_cum, "-s", color=C_KV, markevery=meas_idx,
             label=r"KV-Prove (ours, live gating)", zorder=5,
             markeredgecolor="white", markeredgewidth=0.6)
    ax1.plot(N_meas, t_oneshot_meas, "--^", color=C_OFFLINE,
             label="Post-hoc single-shot (0/8 gated)", zorder=4,
             markeredgecolor="white", markeredgewidth=0.6, linewidth=1.6)

    # Endpoint value labels at N=8
    ax1.annotate("24.60s", (8, t_naive_cum[-1]), xytext=(-6, 6), textcoords="offset points",
                 ha="right", va="bottom", fontsize=7.2, color=C_NAIVE, fontweight="bold")
    ax1.annotate("13.35s", (8, t_kv_cum[-1]), xytext=(-5, 5), textcoords="offset points",
                 ha="right", va="bottom", fontsize=7.2, color=C_KV, fontweight="bold")
    ax1.annotate("4.88s", (8, t_oneshot_meas[-1]), xytext=(-4, -10), textcoords="offset points",
                 ha="right", va="top", fontsize=7.2, color=C_OFFLINE, fontweight="bold")

    # Bracket 1: KV-Prove vs. Naive (1.84x faster)
    ax1.annotate("", xy=(8.0, t_kv_cum[-1] + 0.55), xytext=(8.0, t_naive_cum[-1] - 0.55),
                 arrowprops=dict(arrowstyle="<->", color=C_NAIVE, lw=0.95, shrinkA=0, shrinkB=0), zorder=6)
    ax1.annotate(r"$\mathbf{1.84\times}$ faster" + "\nvs. Naive",
                 xy=(7.92, 19.3), xytext=(3.3, 21.8),
                 ha="center", va="center", fontsize=6.8, color="#78281F",
                 bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="#E6B0AA", lw=0.6, alpha=0.96),
                 arrowprops=dict(arrowstyle="->", color=C_NAIVE, lw=0.8, connectionstyle="arc3,rad=-0.12"),
                 zorder=7)

    # Bracket 2: Transparent online pre-action gating tax vs. Post-hoc single-shot
    ax1.annotate("", xy=(8.0, t_oneshot_meas[-1] + 0.55), xytext=(8.0, t_kv_cum[-1] - 0.55),
                 arrowprops=dict(arrowstyle="<->", color=C_OFFLINE, lw=0.90, ls="--", shrinkA=0, shrinkB=0), zorder=6)
    ax1.text(7.78, 8.2, "Live gating tax\n(2.74× / +8.47s)", ha="right", va="center",
             fontsize=6.1, color="#1D5B5C",
             bbox=dict(boxstyle="round,pad=0.18", fc="white", ec="#A2D9CE", lw=0.55, alpha=0.95), zorder=7)

    # Subtle inline label below Post-hoc single-shot lower bound
    ax1.text(4.85, 0.90, "Post-hoc single-shot (no live gate)", ha="center", va="center",
             fontsize=5.9, color=C_OFFLINE, style="italic", fontweight="bold")

    ax1.set_title("(a) Cumulative Proving Time (Warm)", pad=5)
    ax1.set_xlabel(r"Turns $N$ ($T{=}64N$ tokens)")
    ax1.set_ylabel("Cumulative Time (s)")
    ax1.set_xticks(N_all)
    ax1.set_xticklabels(["1", "2", "3", "4", "5", "6", "7", "8"])
    ax1.set_xlim(0.65, 8.55)
    ax1.set_ylim(0, 28.5)
    ax1.grid(True, axis="y", linestyle="--")
    ax1.spines["top"].set_visible(False); ax1.spines["right"].set_visible(False)

    # --- Panel B: Peak GPU VRAM vs. Turns N = 1..8 ---
    ax2.fill_between(N_meas, v_kv_meas, v_full_meas, color="#FADBD8", alpha=0.40, zorder=1)
    ax2.axhline(24.0, color=C_CEIL, linestyle="--", linewidth=1.0, zorder=2)
    ax2.text(0.85, 24.45, "RTX 4090 VRAM ceiling (24 GB)", fontsize=6.6, color=C_CEIL, style="italic", va="bottom")

    # Both Naive & Offline One-Shot share identical full-context peak VRAM
    ax2.plot(N_meas, v_full_meas, "-o", color=C_NAIVE, zorder=3,
             markeredgecolor="white", markeredgewidth=0.6)
    ax2.plot(N_meas, v_full_meas, "--", color=C_OFFLINE, lw=1.35, zorder=4)
    ax2.plot(N_meas, v_kv_meas, "-s", color=C_KV, zorder=5,
             markeredgecolor="white", markeredgewidth=0.6)

    for x, y, (dx, dy) in zip(N_meas, v_full_meas, [(2, 7), (1, 7), (-4, 6), (-14, 6)]):
        ax2.annotate(f"{y:.2f}", (x, y), xytext=(dx, dy), textcoords="offset points",
                     ha="center", va="bottom", fontsize=7.0, color=C_NAIVE, fontweight="bold")
    ax2.annotate("6.98 GB (flat)", (4.3, 6.95), xytext=(0, -13), textcoords="offset points",
                 ha="center", va="top", fontsize=7.0, color=C_KV, fontweight="bold")
    ax2.text(3.05, 16.0, "Post-hoc single-shot &\nNaive re-proving (identical)", ha="center", va="center",
             fontsize=6.1, color="#566573", style="italic")

    ax2.annotate("", xy=(8.0, 7.40), xytext=(8.0, 16.60),
                 arrowprops=dict(arrowstyle="<->", color="#2C3E50", lw=1.0, shrinkA=0, shrinkB=0), zorder=6)
    ax2.text(7.72, 11.75, r"$\mathbf{2.45\times}$ lower" + "\n" + r"($-$10.11 GB)", ha="right", va="center",
             fontsize=6.9, color="#2C3E50",
             bbox=dict(boxstyle="round,pad=0.20", fc="white", ec="#D5D8DC", lw=0.6, alpha=0.95), zorder=7)

    ax2.set_title("(b) Peak GPU VRAM Usage", pad=5)
    ax2.set_xlabel(r"Turns $N$ ($T{=}64N$ tokens)")
    ax2.set_ylabel("Peak VRAM (GB)")
    ax2.set_xticks(N_all)
    ax2.set_xticklabels(["1", "2", "3", "4", "5", "6", "7", "8"])
    ax2.set_xlim(0.65, 8.55)
    ax2.set_ylim(0, 27.2)
    ax2.grid(True, axis="y", linestyle="--")
    ax2.spines["top"].set_visible(False); ax2.spines["right"].set_visible(False)

    handles, labels = ax1.get_legend_handles_labels()
    fig.legend(handles, labels, loc="upper center", ncol=3, frameon=False,
               bbox_to_anchor=(0.5, 1.08), columnspacing=1.0, handlelength=1.9, fontsize=7.1)

    save_both(fig, "fig1a_scaling_lines", also_copy_pdf="fig_llama1b_scaling.pdf")


# ==============================================================================
# 1B: Llama-1B Scaling (Grouped Bars + Ratio Badges)
# ==============================================================================
def make_fig1b_scaling_bars():
    T_lbls = ["64", "128", "256", "512"]
    x = np.arange(len(T_lbls))
    w = 0.36
    t_naive = np.array([1.709, 1.933, 2.597, 4.878])
    t_kv = np.array([1.669, 1.669, 1.669, 1.669])
    v_naive = np.array([6.94, 9.19, 11.74, 17.09])
    v_kv = np.array([6.92, 6.93, 6.95, 6.98])

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(5.5, 2.45), dpi=300, gridspec_kw={"wspace": 0.30})

    # Panel A
    ax1.bar(x - w/2, t_naive, w, color=C_NAIVE, edgecolor="white", lw=0.5, label="Unmodified FlashProve (re-prove)", zorder=3)
    ax1.bar(x + w/2, t_kv, w, color=C_KV, edgecolor="white", lw=0.5, label=r"Incremental KV-Prove ($c{=}64$)", zorder=3)
    for i in range(len(x)):
        ax1.text(x[i] - w/2, t_naive[i] + 0.08, f"{t_naive[i]:.2f}", ha="center", va="bottom", fontsize=6.5, color=C_NAIVE, fontweight="bold")
        ax1.text(x[i] + w/2, t_kv[i] + 0.08, f"{t_kv[i]:.2f}", ha="center", va="bottom", fontsize=6.5, color=C_KV, fontweight="bold")
        if i >= 2:
            ratio = t_naive[i] / t_kv[i]
            ax1.text(x[i], max(t_naive[i], t_kv[i]) + 0.55, f"{ratio:.2f}$\\times$", ha="center", va="bottom",
                     fontsize=7.0, color="#1C2833", fontweight="bold",
                     bbox=dict(boxstyle="round,pad=0.15", fc="#FDEDEC", ec=C_NAIVE, lw=0.5))

    ax1.set_title("(a) Warm Per-Turn Proving Time", pad=5)
    ax1.set_xlabel(r"Context Length $T$ (tokens)")
    ax1.set_ylabel("Prove Time (s / turn)")
    ax1.set_xticks(x); ax1.set_xticklabels(T_lbls); ax1.set_ylim(0, 6.1)
    ax1.grid(True, axis="y", linestyle="--", zorder=0)
    ax1.spines["top"].set_visible(False); ax1.spines["right"].set_visible(False)

    # Panel B
    ax2.axhline(24.0, color=C_CEIL, linestyle="--", linewidth=1.0, zorder=2)
    ax2.text(-0.42, 24.45, "RTX 4090 ceiling (24 GB)", fontsize=6.6, color=C_CEIL, style="italic")
    ax2.bar(x - w/2, v_naive, w, color=C_NAIVE, edgecolor="white", lw=0.5, zorder=3)
    ax2.bar(x + w/2, v_kv, w, color=C_KV, edgecolor="white", lw=0.5, zorder=3)
    for i in range(len(x)):
        ax2.text(x[i] - w/2, v_naive[i] + 0.35, f"{v_naive[i]:.1f}", ha="center", va="bottom", fontsize=6.5, color=C_NAIVE, fontweight="bold")
        ax2.text(x[i] + w/2, v_kv[i] + 0.35, f"{v_kv[i]:.1f}", ha="center", va="bottom", fontsize=6.5, color=C_KV, fontweight="bold")
        if i >= 2:
            ratio = v_naive[i] / v_kv[i]
            ax2.text(x[i], v_naive[i] + 2.35, f"{ratio:.2f}$\\times$", ha="center", va="bottom",
                     fontsize=7.0, color="#1C2833", fontweight="bold",
                     bbox=dict(boxstyle="round,pad=0.15", fc="#EBF5FB", ec=C_KV, lw=0.5))

    ax2.set_title("(b) Peak GPU VRAM Usage", pad=5)
    ax2.set_xlabel(r"Context Length $T$ (tokens)")
    ax2.set_ylabel("Peak VRAM (GB)")
    ax2.set_xticks(x); ax2.set_xticklabels(T_lbls); ax2.set_ylim(0, 27.2)
    ax2.grid(True, axis="y", linestyle="--", zorder=0)
    ax2.spines["top"].set_visible(False); ax2.spines["right"].set_visible(False)

    handles, labels = ax1.get_legend_handles_labels()
    fig.legend(handles, labels, loc="upper center", ncol=2, frameon=False,
               bbox_to_anchor=(0.5, 1.08), columnspacing=1.6, handlelength=1.8)

    save_both(fig, "fig1b_scaling_bars")


# ==============================================================================
# 2A: Stage Breakdown (Stacked Vertical Bars)
# ==============================================================================
def make_fig2a_stage_vertical():
    labels = [r"$T{=}64$", r"$T{=}128$", r"$T{=}256$", r"$T{=}512$"]
    x = np.arange(len(labels))
    closing = np.array([317.0, 489.0, 923.0, 2548.0]) / 1000.0
    attention = np.array([168.0, 223.0, 332.0, 733.0]) / 1000.0
    fold_open = np.array([454.6, 447.5, 447.3, 455.9]) / 1000.0
    pow28 = np.array([165.4, 130.5, 262.7, 163.1]) / 1000.0
    forward = np.array([40.0, 44.0, 49.0, 70.0]) / 1000.0
    totals = np.array([1679.0, 1915.0, 2660.0, 4843.0]) / 1000.0
    other = totals - (closing + attention + fold_open + pow28 + forward)

    stages = [
        ("Layer closing (RS/WHIR)", closing, C_CLOSING),
        ("Attention proving", attention, C_ATTN),
        ("Weight fold / opening", fold_open, C_FOLD),
        ("PoW (28-bit, 8$\\times$)", pow28, C_POW),
        ("Forward (INT8 TC)", forward, C_FWD),
        ("Frame / tables / other", other, C_OTHER),
    ]

    fig, ax = plt.subplots(figsize=(5.5, 2.55), dpi=300)
    bottom = np.zeros(len(labels))
    for name, vals, color in stages:
        ax.bar(x, vals, width=0.52, bottom=bottom, color=color, edgecolor="white", lw=0.5, label=name, zorder=3)
        bottom += vals

    for i in range(len(labels)):
        ax.text(x[i], totals[i] + 0.09, f"{totals[i]:.2f} s", ha="center", va="bottom",
                fontsize=7.6, fontweight="bold", color="#1C2833")
    ax.text(3, closing[3] / 2, "2548 ms\n(52.6%)", ha="center", va="center", color="white", fontsize=7.0, fontweight="bold", zorder=4)
    ax.text(3, closing[3] + attention[3] / 2, "733 ms", ha="center", va="center", color="white", fontsize=6.6, fontweight="bold", zorder=4)
    ax.text(2, closing[2] / 2, "923 ms", ha="center", va="center", color="white", fontsize=6.8, fontweight="bold", zorder=4)

    ax.annotate(
        r"Closing + Attention grow to $\mathbf{67.7\%}$" + "\n" + r"while fold (~450 ms) & PoW stay flat",
        xy=(2.74, 2.0), xytext=(0.95, 4.15), ha="center", va="center", fontsize=7.0, color="#78281F",
        bbox=dict(boxstyle="round,pad=0.25", fc="#FDEDEC", ec=C_CLOSING, lw=0.65),
        arrowprops=dict(arrowstyle="->", color=C_CLOSING, lw=0.95, connectionstyle="arc3,rad=-0.15"),
        zorder=6
    )

    ax.set_xticks(x); ax.set_xticklabels(labels, fontweight="bold")
    ax.set_ylabel("Warm Persistent Proving Time (s)")
    ax.set_ylim(0, 5.55)
    ax.grid(True, axis="y", linestyle="--", zorder=0)
    ax.spines["top"].set_visible(False); ax.spines["right"].set_visible(False)
    ax.legend(loc="upper center", bbox_to_anchor=(0.5, 1.22), ncol=3, frameon=False,
              columnspacing=1.1, handletextpad=0.45, handlelength=1.2)

    save_both(fig, "fig2a_stage_vertical")


# ==============================================================================
# 2B: Stage Breakdown (Horizontal Bars — Fixed Shared Chain vs Growing Per-Token)
# ==============================================================================
def make_fig2b_stage_horizontal():
    labels = [r"$T = 64$", r"$T = 128$", r"$T = 256$", r"$T = 512$"]
    y = np.arange(len(labels))
    closing = np.array([317.0, 489.0, 923.0, 2548.0]) / 1000.0
    attention = np.array([168.0, 223.0, 332.0, 733.0]) / 1000.0
    fold_open = np.array([454.6, 447.5, 447.3, 455.9]) / 1000.0
    pow28 = np.array([165.4, 130.5, 262.7, 163.1]) / 1000.0
    forward = np.array([40.0, 44.0, 49.0, 70.0]) / 1000.0
    totals = np.array([1679.0, 1915.0, 2660.0, 4843.0]) / 1000.0
    other = totals - (closing + attention + fold_open + pow28 + forward)

    stages = [
        ("Layer closing (RS/WHIR)", closing, C_CLOSING),
        ("Attention proving", attention, C_ATTN),
        ("Weight fold / opening", fold_open, C_FOLD),
        ("PoW (28-bit, 8$\\times$)", pow28, C_POW),
        ("Forward (INT8 TC)", forward, C_FWD),
        ("Frame / tables / other", other, C_OTHER),
    ]

    fig, ax = plt.subplots(figsize=(5.5, 2.25), dpi=300)
    bar_h = 0.56
    left = np.zeros(len(labels))
    for name, vals, color in stages:
        ax.barh(y, vals, height=bar_h, left=left, color=color, edgecolor="white", lw=0.5, label=name, zorder=3)
        left += vals

    for i in range(len(labels)):
        c_pct = 100.0 * closing[i] / totals[i]
        if closing[i] >= 1.50:
            ax.text(closing[i] / 2.0, y[i], f"{closing[i]*1000:.0f} ms ({c_pct:.0f}%)",
                    ha="center", va="center", color="white", fontsize=7.1, fontweight="bold", zorder=4)
        elif closing[i] >= 0.85:
            ax.text(closing[i] / 2.0, y[i], f"{closing[i]*1000:.0f} ms",
                    ha="center", va="center", color="white", fontsize=6.8, fontweight="bold", zorder=4)
        elif closing[i] >= 0.45:
            ax.text(closing[i] / 2.0, y[i], f"{closing[i]*1000:.0f}",
                    ha="center", va="center", color="white", fontsize=6.5, fontweight="bold", zorder=4)
        if attention[i] >= 0.60:
            ax.text(closing[i] + attention[i] / 2.0, y[i], f"{attention[i]*1000:.0f} ms",
                    ha="center", va="center", color="white", fontsize=6.7, fontweight="bold", zorder=4)
        if i == 0:
            ax.text(closing[i] + attention[i] + fold_open[i] / 2.0, y[i], "455",
                    ha="center", va="center", color="white", fontsize=6.3, fontweight="bold", zorder=4)
        ax.text(totals[i] + 0.08, y[i], f"{totals[i]:.2f} s",
                ha="left", va="center", color="#1C2833", fontsize=7.6, fontweight="bold", zorder=4)

    ax.annotate(
        r"Closing + Attention: $\mathbf{67.7\%}$ at $T{=}512$" + "\n"
        + r"($\Theta(T) \to \Theta(c)$ under KV-Prove; fold/PoW stay flat)",
        xy=(2.75, 3 - bar_h / 2 - 0.04), xytext=(3.95, 0.72),
        ha="center", va="center", fontsize=6.9, color="#78281F",
        bbox=dict(boxstyle="round,pad=0.28", fc="#FDEDEC", ec="#C0392B", lw=0.65),
        arrowprops=dict(arrowstyle="->", color="#C0392B", lw=0.95, connectionstyle="arc3,rad=0.18"),
        zorder=6
    )

    ax.set_yticks(y); ax.set_yticklabels(labels, fontweight="bold"); ax.invert_yaxis()
    ax.set_xlabel("Warm Persistent Proving Time (s)")
    ax.set_xlim(0, 5.55)
    ax.grid(True, axis="x", linestyle="--", zorder=0)
    ax.spines["top"].set_visible(False); ax.spines["right"].set_visible(False)
    ax.legend(loc="upper center", bbox_to_anchor=(0.48, 1.24), ncol=3, frameon=False,
              columnspacing=1.1, handletextpad=0.45, handlelength=1.2)

    save_both(fig, "fig2b_stage_horizontal", also_copy_pdf="fig_stage_breakdown.pdf")


# ==============================================================================
# 3: Unbounded-Horizon LSM Re-Blinding vs. Static Masking (N = 1..512)
# ==============================================================================
def make_fig3_lsm_reblinding():
    N = np.array([1, 2, 4, 10, 32, 65, 128, 256, 512])
    # Exact analytical curve matching Appendix A (c=128, q=128, D/q=512):
    # Static KV masking overhead = (N / 512) * 100% (1.8% at N=10, 99.8% at N=512)
    static_pct = np.clip((np.maximum(N - 1, 1) / 512.0) * 100.0, 0.195, 99.8)
    lsm_pct = np.full_like(N, 0.195, dtype=float)

    fig, ax = plt.subplots(figsize=(5.5, 2.35), dpi=300)
    ax.fill_between(N, lsm_pct, static_pct, color="#FADBD8", alpha=0.42, zorder=1)
    ax.plot(N, static_pct, "-o", color=C_NAIVE, label=r"Static KV masking ($\Theta(N)$ blowup)",
            markeredgecolor="white", markeredgewidth=0.6, zorder=3)
    ax.plot(N, lsm_pct, "-s", color=C_KV, label=r"KV-Prove LSM re-blinding ($O(1)$ unbounded)",
            markeredgecolor="white", markeredgewidth=0.6, zorder=4)

    # Highlight verified Appendix points
    for n_pt, lbl, (dx, dy) in [(10, "1.8%", (-4, 8)), (65, "12.5%", (-8, 8)), (256, "49.8%", (-10, 8)), (512, "99.8%", (-18, 6))]:
        val = (n_pt - 1) / 512.0 * 100.0
        ax.annotate(lbl, (n_pt, val), xytext=(dx, dy), textcoords="offset points",
                    ha="center", va="bottom", fontsize=7.1, color=C_NAIVE, fontweight="bold")

    ax.annotate("Flat 0.2% (655K symbols)\nacross unbounded N", (64, 0.195), xytext=(0, 14),
                textcoords="offset points", ha="center", va="bottom", fontsize=7.0, color=C_KV, fontweight="bold",
                bbox=dict(boxstyle="round,pad=0.22", fc="#EBF5FB", ec=C_KV, lw=0.55))

    ax.annotate("", xy=(512, 0.28), xytext=(512, 82.0),
                arrowprops=dict(arrowstyle="<->", color="#2C3E50", lw=1.0, shrinkA=0, shrinkB=0), zorder=5)
    ax.text(440, 4.5, r"$\mathbf{511\times}$" + "\nless mask\n(33.5M vs.\n655K)", ha="right", va="center",
            fontsize=7.0, color="#2C3E50",
            bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="#D5D8DC", lw=0.6, alpha=0.95), zorder=6)

    ax.set_xscale("log", base=2)
    ax.set_yscale("log")
    ax.set_xticks([1, 2, 4, 8, 16, 32, 64, 128, 256, 512])
    ax.get_xaxis().set_major_formatter(mpl.ticker.ScalarFormatter())
    ax.set_yticks([0.1, 0.2, 1, 10, 100])
    ax.set_yticklabels(["0.1%", "0.2%", "1%", "10%", "100%"])
    ax.set_xlim(0.85, 650)
    ax.set_ylim(0.09, 220)
    ax.set_xlabel(r"Session Horizon $N$ (turns, $c{=}128$, $q{=}128$)")
    ax.set_ylabel("Mask-to-Data Overhead (%)")
    ax.set_title("Unbounded-Horizon Zero-Knowledge: LSM Re-Blinding vs. Static Masking", pad=6)
    ax.grid(True, which="major", linestyle="--", zorder=0)
    ax.spines["top"].set_visible(False); ax.spines["right"].set_visible(False)
    ax.legend(loc="upper left", frameon=True, facecolor="white", edgecolor="#D5D8DC", framealpha=0.95)

    save_both(fig, "fig3_lsm_reblinding")


# ==============================================================================
# 4: Pre-Registered 1x H100 80 GB Llama-8B Batch Pareto + T=2048 OOM Wall
# ==============================================================================
def make_fig4_h100_llama8b_preview():
    B = np.array([1, 2, 4, 8, 16])
    # Exact pre-registered Table 1A-2 numbers (Llama-8B, N=8, c=128, T=128->1024)
    inc_s = np.array([1.636, 1.331, 1.178, 1.102, 1.063])
    naive_s = np.array([3.082, 2.776, 2.623, 2.547, 2.509])

    T = np.array([64, 128, 256, 512, 1024, 2048])
    v_naive = np.array([8.91, 11.44, 16.51, 26.65, 46.92, 87.47])
    v_kv = np.array([9.13, 11.63, 11.75, 11.88, 12.10, 12.40])

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(5.5, 2.45), dpi=300, gridspec_kw={"wspace": 0.32})

    # Panel A: Batch Amortization Pareto
    ax1.fill_between(B, inc_s, naive_s, color="#FADBD8", alpha=0.40, zorder=1)
    ax1.plot(B, naive_s, "-o", color=C_NAIVE, label="Unmodified FlashProve (Naive)", markeredgecolor="white", lw=1.8, zorder=3)
    ax1.plot(B, inc_s, "-s", color=C_KV, label=r"Incremental KV-Prove ($c{=}128$)", markeredgecolor="white", lw=1.8, zorder=4)

    for b, y, dy in [(1, 3.082, 6), (8, 2.547, 6), (16, 2.509, 6)]:
        ax1.annotate(f"{y:.2f}s", (b, y), xytext=(0, dy), textcoords="offset points",
                     ha="center", va="bottom", fontsize=7.0, color=C_NAIVE, fontweight="bold")
    for b, y, dy in [(1, 1.636, -13), (8, 1.102, -13), (16, 1.063, -13)]:
        ax1.annotate(f"{y:.2f}s", (b, y), xytext=(0, dy), textcoords="offset points",
                     ha="center", va="top", fontsize=7.0, color=C_KV, fontweight="bold")

    ax1.annotate("", xy=(8, 1.20), xytext=(8, 2.46),
                 arrowprops=dict(arrowstyle="<->", color="#2C3E50", lw=0.95, shrinkA=0, shrinkB=0), zorder=5)
    ax1.text(7.2, 1.83, r"$\mathbf{2.31\times}$" + "\n@ B=8", ha="right", va="center", fontsize=7.1, color="#2C3E50",
             bbox=dict(boxstyle="round,pad=0.2", fc="white", ec="#D5D8DC", lw=0.55))

    ax1.set_xscale("log", base=2)
    ax1.set_xticks(B); ax1.set_xticklabels([str(b) for b in B])
    ax1.set_title("(a) Batch Amortization", pad=5)
    ax1.set_xlabel(r"Batch Size $B$ (concurrent sessions)")
    ax1.set_ylabel("Amortized Time (s / turn)")
    ax1.set_ylim(0.4, 3.7)
    ax1.grid(True, axis="y", linestyle="--", zorder=0)
    ax1.spines["top"].set_visible(False); ax1.spines["right"].set_visible(False)

    # Panel B: H100 80 GB OOM Wall
    ax2.axhspan(80.0, 98.0, color="#F2D7D5", alpha=0.55, zorder=0)
    ax2.axhline(80.0, color=C_NAIVE, linestyle="--", lw=1.1, zorder=2)
    ax2.text(68, 82.5, "H100 80 GB OOM Wall", fontsize=6.6, color=C_NAIVE, fontweight="bold", style="italic")

    ax2.plot(T[:-1], v_naive[:-1], "-o", color=C_NAIVE, markeredgecolor="white", lw=1.8, zorder=3)
    ax2.plot(T[-2:], v_naive[-2:], "--", color=C_NAIVE, lw=1.4, zorder=3)
    ax2.scatter([2048], [87.47], marker="X", s=55, color=C_NAIVE, edgecolor="white", lw=0.6, zorder=5)
    ax2.annotate("OOM\n(87.5 GB)", (2048, 87.47), xytext=(-14, -22), textcoords="offset points",
                 ha="right", va="top", fontsize=6.8, color=C_NAIVE, fontweight="bold")

    ax2.plot(T, v_kv, "-s", color=C_KV, markeredgecolor="white", lw=1.8, zorder=4)
    ax2.annotate("12.4 GB (flat)", (1024, 12.1), xytext=(-6, 8), textcoords="offset points",
                 ha="center", va="bottom", fontsize=7.0, color=C_KV, fontweight="bold")
    ax2.annotate("46.9 GB\n(3.95$\\times$)", (1024, 46.92), xytext=(-14, 6), textcoords="offset points",
                 ha="right", va="bottom", fontsize=6.8, color=C_NAIVE, fontweight="bold")

    ax2.set_xscale("log", base=2)
    ax2.set_xticks(T); ax2.set_xticklabels(["64", "128", "256", "512", "1k", "2k"])
    ax2.set_title("(b) H100 VRAM & OOM Wall", pad=5)
    ax2.set_xlabel(r"Context Length $T$ (tokens)")
    ax2.set_ylabel("Peak GPU VRAM (GB)")
    ax2.set_ylim(0, 96)
    ax2.grid(True, axis="y", linestyle="--", zorder=0)
    ax2.spines["top"].set_visible(False); ax2.spines["right"].set_visible(False)

    handles, labels = ax1.get_legend_handles_labels()
    fig.legend(handles, labels, loc="upper center", ncol=2, frameon=False,
               bbox_to_anchor=(0.5, 1.08), columnspacing=1.6, handlelength=2.0)

    save_both(fig, "fig4_h100_llama8b_preview")


# ==============================================================================
# 5: Protocol Overview Vector Schematic
# ==============================================================================
def make_fig5_protocol_overview():
    fig, ax = plt.subplots(figsize=(6.4, 2.75), dpi=300)
    ax.set_xlim(0, 11.4)
    ax.set_ylim(0, 4.9)
    ax.axis("off")

    def box(x, y, w, h, title, body, fc, ec, title_color="#1C2833"):
        p = FancyBboxPatch((x, y), w, h, boxstyle="round,pad=0.05,rounding_size=0.14",
                           facecolor=fc, edgecolor=ec, linewidth=1.1, zorder=3)
        ax.add_patch(p)
        ax.text(x + w / 2, y + h - 0.16, title, ha="center", va="top",
                fontsize=6.4, fontweight="bold", color=title_color, zorder=4)
        ax.text(x + w / 2, y + (h - 0.34) / 2, body, ha="center", va="center",
                fontsize=5.3, color="#2C3E50", linespacing=1.32, zorder=4)

    def arrow(x1, y1, x2, y2, label="", color="#2C3E50", rad=0.0, lpos=(0, 0)):
        a = FancyArrowPatch((x1, y1), (x2, y2),
                            connectionstyle=f"arc3,rad={rad}",
                            arrowstyle="-|>,head_length=4.5,head_width=2.6",
                            color=color, lw=1.15, zorder=5)
        ax.add_patch(a)
        if label:
            mx, my = (x1 + x2) / 2 + lpos[0], (y1 + y2) / 2 + lpos[1]
            ax.text(mx, my, label, ha="center", va="center", fontsize=5.6,
                    color=color, fontweight="bold",
                    bbox=dict(boxstyle="round,pad=0.12", fc="white", ec="none", alpha=0.92), zorder=6)

    # Top banner: Static Model Commitment
    box(2.75, 3.85, 5.60, 0.88,
        r"Static Model Commitment $C_M$",
        r"Published once ($\mathtt{cp\_commit}$); shared across all turns & sessions",
        "#F4F6F7", "#566573", "#2C3E50")

    # Left: Prior Turn LSM KV Roots
    box(0.15, 1.45, 2.35, 1.75,
        r"Turn $t{-}1$ KV State",
        r"Re-blinded LSM roots" + "\n" + r"$C_{\mathrm{KV}}^{(t-1)}$ ($O(\log t)$)" + "\n" + r"Flat $O(1)$ mask ratio",
        "#EBF5FB", C_KV, "#154360")

    # Center: Incremental GPU Prover
    box(3.15, 1.25, 4.80, 2.05,
        r"Turn $t$ Incremental GPU Prover ($\mathtt{cp\_prove}$)",
        r"$\bullet$ $\Theta(c)$ new-token trace (INT8 Tensor Core forward)" + "\n"
        + r"$\bullet$ Rectangular $c \times (P{+}c)$ attention WHIR sumcheck" + "\n"
        + r"$\bullet$ Cross-layer batched sumcheck & KV openings" + "\n"
        + r"$\bullet$ Append + re-blind LSM $\to C_{\mathrm{KV}}^{(t)}$",
        "#FEF9E7", C_AMBER, "#7E5109")

    # Right: Pre-Action Verifier
    box(8.60, 1.60, 2.65, 1.55,
        r"Pre-Action Verifier",
        r"$\mathtt{cp\_verify}$ checks $\pi_t$," + "\n" + r"$C_M$, $C_{\mathrm{KV}}^{(t-1)}$, $C_{\mathrm{KV}}^{(t)}$",
        "#EAFAF1", C_GREEN, "#145A32")

    # Bottom Right: Tool Gate Output
    box(8.60, 0.15, 2.65, 0.98,
        "Tool Gate Output",
        r"YES $\Rightarrow$ execute tool" + "\n" + r"NO $\Rightarrow$ block (0 calls)",
        "#FDEDEC", C_NAIVE, "#78281F")

    # Arrows
    arrow(5.55, 3.83, 5.55, 3.33, "weight opening", "#566573", lpos=(0.82, 0.02))
    arrow(2.53, 2.32, 3.12, 2.32, r"$H_{\mathrm{kv,in}}$", C_KV, lpos=(0.0, 0.25))
    arrow(7.98, 2.32, 8.57, 2.32, r"$\pi_t$", C_AMBER, lpos=(0.0, 0.25))
    arrow(9.92, 1.58, 9.92, 1.16, "gate", C_GREEN, lpos=(0.38, 0.0))

    # Feedback loop
    arrow(5.55, 1.22, 1.35, 1.42, r"Next turn ($t{+}1$): $C_{\mathrm{KV}}^{(t)}$ + signed tool receipt",
          C_KV, rad=-0.20, lpos=(0.35, -0.52))

    save_both(fig, "fig5_protocol_overview")


if __name__ == "__main__":
    make_fig1a_scaling_lines()
    make_fig1b_scaling_bars()
    make_fig2a_stage_vertical()
    make_fig2b_stage_horizontal()
    make_fig3_lsm_reblinding()
    make_fig4_h100_llama8b_preview()
    make_fig5_protocol_overview()

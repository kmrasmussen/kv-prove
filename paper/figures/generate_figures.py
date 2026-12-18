#!/usr/bin/env python3
"""Generate publication-grade vector PDF figures for the KV-Prove ICLR paper.

Exact data source: RTX 4090 (sm_89) Runs #35-#36 on Llama-1B (L=16, d=2048, d_ff=8192)
with cuBLAS INT8 Tensor Cores enabled across all sequence lengths T in {64, 128, 256, 512}.
"""

from pathlib import Path
import numpy as np
import matplotlib as mpl
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch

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
    "pdf.fonttype": 42,   # TrueType embedding (crisp searchable text)
    "ps.fonttype": 42,
    "savefig.bbox": "tight",
    "savefig.pad_inches": 0.04,
})

# Colorblind-safe Okabe-Ito / muted academic palette
C_NAIVE = "#C0392B"     # Deep crimson / vermilion
C_KV = "#1B6CA8"        # Deep cerulean blue
C_CEIL = "#4D5656"      # Slate gray for hardware ceiling
C_SHADE = "#D6EAF8"     # Soft blue tint for savings shading

# Stage breakdown palette (warm = T-scaling bottlenecks, cool/neutral = flat/other)
C_CLOSING = "#C0392B"   # Deep crimson (dominant T-scaling)
C_ATTN = "#E67E22"      # Warm amber (secondary T-scaling)
C_FOLD = "#1F618D"      # Steel blue (flat weight opening)
C_POW = "#5499C7"       # Sky blue (flat 28-bit PoW)
C_FWD = "#2E8B57"       # Sea green (tiny flat TC forward)
C_OTHER = "#BDC3C7"     # Cool light gray (frame+end+tables+misc)


def make_fig_llama1b_scaling():
    """2-panel side-by-side figure (5.5 in wide): Per-turn proving time & Peak VRAM."""
    T = np.array([64, 128, 256, 512])
    # Exact Run #35A warm persistent (-spool) averages (s)
    t_naive = np.array([1.709, 1.933, 2.597, 4.878])
    # Exact Run #35B warm persistent (-spool) pure ZK incremental (c=64)
    t_kv = np.array([1.669, 1.669, 1.669, 1.669])

    # Exact Run #35A & #35B peak GPU VRAM (GB, matching Table 2)
    v_naive = np.array([6.94, 9.19, 11.74, 17.09])
    v_kv = np.array([6.92, 6.93, 6.95, 6.98])

    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(5.5, 2.45), dpi=300,
        gridspec_kw={"wspace": 0.30}
    )

    # ---- Panel A: Per-Turn Proving Time ----
    ax1.fill_between(T, t_kv, t_naive, color="#FADBD8", alpha=0.45, zorder=1)
    ax1.plot(
        T, t_naive, "-o", color=C_NAIVE, label="Unmodified FlashProve (re-prove)",
        zorder=3, markeredgecolor="white", markeredgewidth=0.6
    )
    ax1.plot(
        T, t_kv, "-s", color=C_KV, label=r"Incremental KV-Prove ($c{=}64$)",
        zorder=4, markeredgecolor="white", markeredgewidth=0.6
    )

    # Direct value labels on Naive curve
    offsets_a = [(7, 6), (2, 7), (-6, 7), (-18, 6)]
    for x, y, (dx, dy) in zip(T, t_naive, offsets_a):
        ax1.annotate(
            f"{y:.2f}s", (x, y), xytext=(dx, dy), textcoords="offset points",
            ha="center", va="bottom", fontsize=7.2, color=C_NAIVE, fontweight="bold"
        )

    # Label on flat KV-Prove curve
    ax1.annotate(
        "1.67s (flat)", (256, 1.669), xytext=(0, -13), textcoords="offset points",
        ha="center", va="top", fontsize=7.2, color=C_KV, fontweight="bold"
    )

    # 2.92x speedup double-headed arrow at T=512
    ax1.annotate(
        "", xy=(512, 1.78), xytext=(512, 4.74),
        arrowprops=dict(arrowstyle="<->", color="#2C3E50", lw=1.0, shrinkA=0, shrinkB=0),
        zorder=5
    )
    ax1.text(
        496, 3.15, r"$\mathbf{2.92\times}$" + "\nfaster",
        ha="right", va="center", fontsize=7.5, color="#2C3E50",
        bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="#D5D8DC", lw=0.6, alpha=0.95),
        zorder=6
    )

    # Subtle cumulative 8-turn callout box in clean upper-left whitespace
    ax1.text(
        0.04, 0.94,
        "8-turn cumulative:\n13.35s vs. 24.60s (1.84$\\times$)",
        transform=ax1.transAxes, fontsize=6.6, va="top", ha="left",
        color="#34495E",
        bbox=dict(boxstyle="round,pad=0.25", fc="#F8F9F9", ec="#CCD1D1", lw=0.55)
    )

    ax1.set_title("(a) Per-Turn Proving Time (Warm)", pad=5)
    ax1.set_xlabel(r"Context Length $T$ (tokens)")
    ax1.set_ylabel("Prove Time (s / turn)")
    ax1.set_xticks(T)
    ax1.set_xlim(35, 550)
    ax1.set_ylim(0, 5.85)
    ax1.grid(True, axis="y", linestyle="--")
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)

    # ---- Panel B: Peak GPU VRAM ----
    ax2.fill_between(T, v_kv, v_naive, color="#FADBD8", alpha=0.45, zorder=1)
    ax2.axhline(24.0, color=C_CEIL, linestyle="--", linewidth=1.0, zorder=2)
    ax2.text(
        50, 24.45, "RTX 4090 VRAM ceiling (24 GB)",
        fontsize=6.8, color=C_CEIL, style="italic", va="bottom", ha="left"
    )

    ax2.plot(
        T, v_naive, "-o", color=C_NAIVE, label="Unmodified FlashProve (re-prove)",
        zorder=3, markeredgecolor="white", markeredgewidth=0.6
    )
    ax2.plot(
        T, v_kv, "-s", color=C_KV, label=r"Incremental KV-Prove ($c{=}64$)",
        zorder=4, markeredgecolor="white", markeredgewidth=0.6
    )

    offsets_b = [(8, 6), (2, 7), (-6, 6), (-20, 6)]
    for x, y, (dx, dy) in zip(T, v_naive, offsets_b):
        ax2.annotate(
            f"{y:.2f}", (x, y), xytext=(dx, dy), textcoords="offset points",
            ha="center", va="bottom", fontsize=7.2, color=C_NAIVE, fontweight="bold"
        )

    ax2.annotate(
        "6.98 GB (flat)", (256, 6.95), xytext=(0, -13), textcoords="offset points",
        ha="center", va="top", fontsize=7.2, color=C_KV, fontweight="bold"
    )

    # 2.45x VRAM savings arrow at T=512
    ax2.annotate(
        "", xy=(512, 7.35), xytext=(512, 16.65),
        arrowprops=dict(arrowstyle="<->", color="#2C3E50", lw=1.0, shrinkA=0, shrinkB=0),
        zorder=5
    )
    ax2.text(
        494, 11.4, r"$\mathbf{2.45\times}$ lower" + "\n" + r"($-$10.11 GB)",
        ha="right", va="center", fontsize=7.2, color="#2C3E50",
        bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="#D5D8DC", lw=0.6, alpha=0.95),
        zorder=6
    )

    ax2.set_title("(b) Peak GPU VRAM Usage", pad=5)
    ax2.set_xlabel(r"Context Length $T$ (tokens)")
    ax2.set_ylabel("Peak VRAM (GB)")
    ax2.set_xticks(T)
    ax2.set_xlim(35, 550)
    ax2.set_ylim(0, 27.0)
    ax2.grid(True, axis="y", linestyle="--")
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)

    # Shared legend centered above both panels
    handles, labels = ax1.get_legend_handles_labels()
    fig.legend(
        handles, labels, loc="upper center", ncol=2, frameon=False,
        bbox_to_anchor=(0.5, 1.08), columnspacing=1.6, handlelength=2.2
    )

    pdf_path = OUT_DIR / "fig_llama1b_scaling.pdf"
    fig.savefig(pdf_path, format="pdf")
    fig.savefig("/tmp/fig_llama1b_scaling.png", format="png", dpi=220)
    plt.close(fig)
    print(f"Wrote {pdf_path}")


def make_fig_stage_breakdown():
    """Horizontal stacked bar chart (5.5 in wide) of Run #35 warm persistent stage breakdown."""
    labels = [r"$T = 64$", r"$T = 128$", r"$T = 256$", r"$T = 512$"]
    y = np.arange(len(labels))

    # Exact Run #35A warm persistent (-spool b2) timings in ms (converted to seconds)
    # Note: fold_fin encloses pow(28b), so fold/opening = fold_wn + (fold_fin - pow28) + claims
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
        ax.barh(
            y, vals, height=bar_h, left=left, color=color,
            edgecolor="white", linewidth=0.5, label=name, zorder=3
        )
        left += vals

    # Inline annotations inside closing & attention segments where wide enough
    for i in range(len(labels)):
        c_pct = 100.0 * closing[i] / totals[i]
        if closing[i] >= 1.50:
            ax.text(
                closing[i] / 2.0, y[i], f"{closing[i]*1000:.0f} ms ({c_pct:.0f}%)",
                ha="center", va="center", color="white", fontsize=7.1, fontweight="bold", zorder=4
            )
        elif closing[i] >= 0.85:
            ax.text(
                closing[i] / 2.0, y[i], f"{closing[i]*1000:.0f} ms",
                ha="center", va="center", color="white", fontsize=6.8, fontweight="bold", zorder=4
            )
        elif closing[i] >= 0.45:
            ax.text(
                closing[i] / 2.0, y[i], f"{closing[i]*1000:.0f}",
                ha="center", va="center", color="white", fontsize=6.5, fontweight="bold", zorder=4
            )
        # Attention label at T=512
        if attention[i] >= 0.60:
            ax.text(
                closing[i] + attention[i] / 2.0, y[i],
                f"{attention[i]*1000:.0f} ms",
                ha="center", va="center", color="white", fontsize=6.7, fontweight="bold", zorder=4
            )
        # Fold/opening label at T=64 (short to fit comfortably)
        if i == 0:
            ax.text(
                closing[i] + attention[i] + fold_open[i] / 2.0, y[i],
                "455", ha="center", va="center", color="white", fontsize=6.3, fontweight="bold", zorder=4
            )
        # Total time at right end of each bar
        ax.text(
            totals[i] + 0.08, y[i], f"{totals[i]:.2f} s",
            ha="left", va="center", color="#1C2833", fontsize=7.6, fontweight="bold", zorder=4
        )

    # Callout in open upper-right whitespace highlighting closing + attention at T=512
    ax.annotate(
        r"Closing + Attention: $\mathbf{67.7\%}$ at $T{=}512$" + "\n"
        + r"($\Theta(T) \to \Theta(c)$ under KV-Prove; fold/PoW stay flat)",
        xy=(2.75, 3 - bar_h / 2 - 0.04), xytext=(3.95, 0.72),
        ha="center", va="center", fontsize=6.9, color="#78281F",
        bbox=dict(boxstyle="round,pad=0.28", fc="#FDEDEC", ec="#C0392B", lw=0.65),
        arrowprops=dict(arrowstyle="->", color="#C0392B", lw=0.95, connectionstyle="arc3,rad=0.18"),
        zorder=6
    )

    ax.set_yticks(y)
    ax.set_yticklabels(labels, fontweight="bold")
    ax.invert_yaxis()  # T=64 at top, T=512 at bottom
    ax.set_xlabel("Warm Persistent Proving Time (s)")
    ax.set_xlim(0, 5.55)
    ax.grid(True, axis="x", linestyle="--", zorder=0)
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)

    ax.legend(
        loc="upper center", bbox_to_anchor=(0.48, 1.24),
        ncol=3, frameon=False, columnspacing=1.1, handletextpad=0.45, handlelength=1.2
    )

    pdf_path = OUT_DIR / "fig_stage_breakdown.pdf"
    fig.savefig(pdf_path, format="pdf")
    fig.savefig("/tmp/fig_stage_breakdown.png", format="png", dpi=220)
    plt.close(fig)
    print(f"Wrote {pdf_path}")


if __name__ == "__main__":
    make_fig_llama1b_scaling()
    make_fig_stage_breakdown()

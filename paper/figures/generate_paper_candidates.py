#!/usr/bin/env python3
"""Generate 3 new publication-grade paper-focused figure candidates (Figs 6, 7, 8)
for the KV-Prove Tailscale Figure Gallery (paper/figures/index.html).

Outputs (vector PDF + high-DPI PNG):
  - fig6_agent_api_loop.pdf / .png
  - fig7_safety_tax_breakdown.pdf / .png
  - fig8_h100_llama8b_real.pdf / .png
"""

import json
from pathlib import Path
import numpy as np
import matplotlib as mpl
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, FancyArrowPatch, Circle

OUT_DIR = Path(__file__).resolve().parent
METRICS_JSON = OUT_DIR.parent / "generated_metrics.json"


def load_metrics() -> dict:
    if not METRICS_JSON.exists():
        raise FileNotFoundError(
            f"Missing {METRICS_JSON}; run `python3 paper/scripts/sync_metrics.py` first."
        )
    data = json.loads(METRICS_JSON.read_text(encoding="utf-8"))
    return data["metrics"]


def mval(metrics: dict, key: str) -> float:
    return float(metrics[key]["value"])

# Top-venue (ICLR / CCS / USENIX) serif/Times typography + crisp vector defaults
mpl.rcParams.update({
    "font.family": "serif",
    "font.serif": ["Nimbus Roman", "Times New Roman", "Times", "DejaVu Serif"],
    "mathtext.fontset": "stix",
    "font.size": 8.5,
    "axes.titlesize": 9.2,
    "axes.titleweight": "bold",
    "axes.labelsize": 8.5,
    "xtick.labelsize": 8.0,
    "ytick.labelsize": 8.0,
    "legend.fontsize": 7.8,
    "axes.linewidth": 0.75,
    "grid.linewidth": 0.45,
    "grid.alpha": 0.35,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "savefig.bbox": "tight",
    "savefig.pad_inches": 0.06,
})

# Colorblind-safe Okabe-Ito palette
OI_BLUE = "#0072B2"       # Primary KV-Prove / Trusted
OI_SKY = "#56B4E9"        # Secondary accent
OI_VERMILION = "#D55E00"  # Full-context / Untrusted / Block
OI_GREEN = "#009E73"      # Unverified GPU forward / YES safe
OI_ORANGE = "#E69F00"     # GPU proving
OI_PURPLE = "#CC79A7"     # HTTP / PQ-PKI wire gating
C_INK = "#1E293B"         # Crisp dark slate ink
C_MUTED = "#52606D"       # Muted slate for secondary text
C_GRID = "#CBD5E1"


def save_both(fig, stem: str):
    pdf_path = OUT_DIR / f"{stem}.pdf"
    png_path = OUT_DIR / f"{stem}.png"
    fig.savefig(pdf_path, format="pdf")
    fig.savefig(png_path, format="png", dpi=280)
    plt.close(fig)
    print(f"Wrote {pdf_path.name} + {png_path.name}")


# ==============================================================================
# Fig 6: Clean System & Trust Diagram ("Local Agent <-> Remote API Pre-Action Gating")
# ==============================================================================
def make_fig6_agent_api_loop():
    fig, ax = plt.subplots(figsize=(7.6, 3.65), dpi=300)
    ax.set_xlim(0.0, 15.2)
    ax.set_ylim(0.0, 7.2)
    ax.axis("off")

    def rbox(x, y, w, h, fc, ec, lw=1.15, r=0.15, ls="-", zorder=2):
        p = FancyBboxPatch(
            (x, y), w, h,
            boxstyle=f"round,pad=0.04,rounding_size={r}",
            facecolor=fc, edgecolor=ec, linewidth=lw, linestyle=ls, zorder=zorder,
        )
        ax.add_patch(p)
        return p

    def step_badge(cx, cy, label, color, radius=0.23):
        c = Circle((cx, cy), radius, facecolor=color, edgecolor="white", linewidth=0.9, zorder=8)
        ax.add_patch(c)
        ax.text(cx, cy - 0.01, label, ha="center", va="center",
                fontsize=6.2, fontweight="bold", color="white", zorder=9)

    def arrow(x1, y1, x2, y2, color=C_INK, lw=1.35, rad=0.0, zorder=6):
        a = FancyArrowPatch(
            (x1, y1), (x2, y2),
            connectionstyle=f"arc3,rad={rad}",
            arrowstyle="-|>,head_length=5.0,head_width=3.0",
            color=color, lw=lw, zorder=zorder,
        )
        ax.add_patch(a)

    # Subtle background zone panels
    rbox(0.14, 0.16, 8.70, 6.46, fc="#F8FBFE", ec="#D6E6F2", lw=0.85, r=0.18, zorder=0)
    rbox(9.26, 0.16, 5.80, 6.46, fc="#FEF9F5", ec="#F2D7C7", lw=0.85, r=0.18, zorder=0)

    # Vertical dashed trust boundary
    ax.plot([9.05, 9.05], [0.16, 6.66], color="#94A3B8", lw=1.05, ls="--", zorder=1)

    # Zone headers
    ax.text(4.49, 6.90, "TRUSTED LOCAL CLIENT", ha="center", va="center",
            fontsize=7.6, fontweight="bold", color=OI_BLUE)
    ax.text(12.16, 6.90, "UNTRUSTED REMOTE SERVER", ha="center", va="center",
            fontsize=7.6, fontweight="bold", color=OI_VERMILION)

    # ------------------------------------------------------------------
    # Left top: Local Agent box
    # ------------------------------------------------------------------
    rbox(0.42, 3.55, 4.95, 2.75, fc="#EBF5FB", ec=OI_BLUE, lw=1.35, r=0.16, zorder=2)
    ax.text(2.895, 6.08, "Local Agent", ha="center", va="top",
            fontsize=8.8, fontweight="bold", color="#004C78", zorder=4)
    ax.text(2.895, 5.66, "OpenAI SDK  /  Local Tools", ha="center", va="top",
            fontsize=6.8, color=C_MUTED, style="italic", zorder=4)

    # Inner pinned trust anchor box
    rbox(0.66, 3.76, 4.47, 1.56, fc="white", ec="#9BC5E0", lw=0.85, r=0.10, zorder=3)
    ax.text(2.895, 5.14, "Pinned Trust Anchor & KV State", ha="center", va="top",
            fontsize=6.6, fontweight="bold", color=C_INK, zorder=4)
    ax.text(
        2.895, 4.35,
        r"$\bullet$ Pinned Root CA + $\mathtt{weight\_merkle\_root}$" + "\n"
        + r"$\bullet$ Compact KV root $C_{\mathrm{KV}}^{(t-1)}$ ($O(\log t)$)",
        ha="center", va="center", fontsize=6.05, color=C_INK, linespacing=1.45, zorder=4,
    )

    # ------------------------------------------------------------------
    # Right: Untrusted Remote Inference API box
    # ------------------------------------------------------------------
    rbox(9.52, 1.38, 5.28, 4.92, fc="#FDF2EA", ec=OI_VERMILION, lw=1.35, r=0.16, zorder=2)
    ax.text(12.16, 6.08, "Untrusted Remote Inference API", ha="center", va="top",
            fontsize=7.5, fontweight="bold", color="#8F3B00", zorder=4)
    ax.text(12.16, 5.66, "Cloud GPU Serving Endpoint", ha="center", va="top",
            fontsize=6.7, color=C_MUTED, style="italic", zorder=4)

    # Sub-box 1: Transformer forward
    rbox(9.78, 4.18, 4.76, 1.14, fc="white", ec="#E8B99B", lw=0.9, r=0.10, zorder=3)
    ax.text(12.16, 5.13, "Transformer Inference", ha="center", va="top",
            fontsize=7.0, fontweight="bold", color=C_INK, zorder=4)
    ax.text(12.16, 4.56, r"Forward over $c$ new tokens + cached $(K,V)$",
            ha="center", va="center", fontsize=6.15, color=C_MUTED, zorder=4)

    # Sub-box 2: KV-Prove prover
    rbox(9.78, 1.64, 4.76, 2.16, fc="#FFF9EC", ec=OI_ORANGE, lw=1.05, r=0.10, zorder=3)
    ax.text(12.16, 3.60, r"$\mathbf{KV\text{-}Prove}$ Incremental Prover", ha="center", va="top",
            fontsize=7.1, fontweight="bold", color="#8A5A00", zorder=4)
    ax.text(
        12.16, 2.54,
        r"$\bullet$ $\mathcal{O}(c)$ new-token trace commitment" + "\n"
        + r"$\bullet$ Rectangular $c \times (P{+}c)$ attention" + "\n"
        + r"   over cached $(K,V)$ $\to$ proof $\pi_t$, $C_{\mathrm{KV}}^{(t)}$",
        ha="center", va="center", fontsize=6.1, color=C_INK, linespacing=1.45, zorder=4,
    )

    # Small internal arrow from Transformer to KV-Prove
    arrow(12.16, 4.14, 12.16, 3.84, color="#8A5A00", lw=1.15, zorder=5)

    # ------------------------------------------------------------------
    # Arrow (1): Left -> Right (Request)
    # ------------------------------------------------------------------
    y_req = 5.38
    arrow(5.42, y_req, 9.48, y_req, color=OI_BLUE, lw=1.5)
    step_badge(5.78, y_req + 0.38, "1", OI_BLUE)
    ax.text(7.52, y_req + 0.36, r"$\mathtt{POST\ /v1/chat/completions}$",
            ha="center", va="center", fontsize=6.1, fontweight="bold", color=OI_BLUE,
            bbox=dict(boxstyle="round,pad=0.14", fc="white", ec="none", alpha=0.92), zorder=7)
    ax.text(7.45, y_req - 0.28, "prompt + session context",
            ha="center", va="center", fontsize=6.0, color=C_MUTED, style="italic", zorder=7)

    # ------------------------------------------------------------------
    # Arrow (2): Right -> Left (Response + tool_call + proof_url)
    # ------------------------------------------------------------------
    y_resp = 3.98
    arrow(9.48, y_resp, 5.42, y_resp, color=OI_VERMILION, lw=1.5)
    step_badge(9.12, y_resp + 0.38, "2", OI_VERMILION)
    ax.text(7.32, y_resp + 0.36, r"Response + $\mathtt{<tool\_call>}$",
            ha="center", va="center", fontsize=6.2, fontweight="bold", color=OI_VERMILION,
            bbox=dict(boxstyle="round,pad=0.14", fc="white", ec="none", alpha=0.92), zorder=7)
    ax.text(7.45, y_resp - 0.30, r"+ $\mathtt{proof\_url}$  ($\pi_t$, $C_{\mathrm{KV}}^{(t)}$)",
            ha="center", va="center", fontsize=6.1, color=C_INK, zorder=7)

    # ------------------------------------------------------------------
    # Step (3): Local cp_verify Pre-Action Gate (bottom-left)
    # ------------------------------------------------------------------
    arrow(2.35, 3.52, 2.35, 2.52, color=C_INK, lw=1.45)
    step_badge(1.90, 3.02, "3", C_INK)
    ax.text(2.58, 3.02, r"fetch $\pi_t$ & gate", ha="left", va="center",
            fontsize=6.3, color=C_INK, fontweight="bold", zorder=7)

    rbox(0.42, 0.44, 3.86, 2.02, fc="white", ec=C_INK, lw=1.35, r=0.14, zorder=3)
    ax.text(2.35, 2.26, r"Local $\mathtt{cp\_verify}$", ha="center", va="top",
            fontsize=7.6, fontweight="bold", color=C_INK, zorder=4)
    ax.text(2.35, 1.84, "Pre-Action Gate", ha="center", va="top",
            fontsize=7.1, fontweight="bold", color=OI_BLUE, zorder=4)
    ax.text(2.35, 1.04,
            r"Verify $\pi_t$ against Root CA," + "\n"
            + r"$C_M$, $C_{\mathrm{KV}}^{(t-1)}$, and $C_{\mathrm{KV}}^{(t)}$",
            ha="center", va="center", fontsize=6.05, color=C_MUTED, linespacing=1.40, zorder=4)

    # ------------------------------------------------------------------
    # Steps (4a) YES and (4b) NO inside Trusted Local Zone
    # ------------------------------------------------------------------
    # 4a: YES (green)
    rbox(4.92, 1.58, 3.72, 1.04, fc="#E8F7F2", ec=OI_GREEN, lw=1.3, r=0.12, zorder=3)
    step_badge(5.24, 2.10, "4a", OI_GREEN, radius=0.22)
    ax.text(5.58, 2.30, "YES: Execute Tool", ha="left", va="center",
            fontsize=6.45, fontweight="bold", color="#00664B", zorder=4)
    ax.text(5.58, 1.86, r"Advance $C_{\mathrm{KV}}^{(t-1)} \leftarrow C_{\mathrm{KV}}^{(t)}$",
            ha="left", va="center", fontsize=6.05, color=C_INK, zorder=4)

    # 4b: NO (red/vermilion)
    rbox(4.92, 0.40, 3.72, 0.98, fc="#FCEEE8", ec=OI_VERMILION, lw=1.3, r=0.12, zorder=3)
    step_badge(5.24, 0.89, "4b", OI_VERMILION, radius=0.22)
    ax.text(5.58, 1.08, "NO: Block Tool & Halt", ha="left", va="center",
            fontsize=6.45, fontweight="bold", color="#9E4100", zorder=4)
    ax.text(5.58, 0.66, "Zero local side effects", ha="left", va="center",
            fontsize=6.05, color=C_INK, zorder=4)

    # Arrows from Gate to 4a and 4b
    arrow(4.32, 1.76, 4.88, 2.08, color=OI_GREEN, lw=1.35)
    arrow(4.32, 1.12, 4.88, 0.88, color=OI_VERMILION, lw=1.35)

    # Subtle bottom note under Remote API
    ax.text(12.16, 0.74,
            "KV-Prove gates every turn live (unlike\npost-hoc single-shot); forgery fails step 3.",
            ha="center", va="center", fontsize=6.1, color=C_MUTED, style="italic",
            linespacing=1.38, zorder=4)

    save_both(fig, "fig6_agent_api_loop")


# ==============================================================================
# Fig 7: Total Pre-Action "Safety Tax" vs. Unverified API Inference
# ==============================================================================
def make_fig7_safety_tax_breakdown(metrics: dict):
    labels = [
        "RTX 4090\n1B-scale (c=64)",
        "1× H100 SXM5\n8B-scale (c=512, B=1)",
        "1× H100 SXM5\n8B-scale (c=512, B=8)",
    ]

    # Exact measured additive components loaded from paper/generated_metrics.json
    t_fwd = np.array([
        round(mval(metrics, "rtx_rect_1b_t1_fwd_s"), 2),
        round(mval(metrics, "h100_8b_t512_b8_fwd_s"), 2),
        round(mval(metrics, "h100_8b_t512_b8_fwd_s"), 2),
    ])
    t_prove = np.array([
        round(mval(metrics, "rtx_1b_inc_per_turn_s"), 2),
        round(mval(metrics, "h100_8b_inc_p512_b1_prove_s"), 2),
        round(mval(metrics, "h100_8b_inc_p512_b8_prove_s"), 2),
    ])
    t_verify = np.array([
        round(mval(metrics, "rtx_rect_1b_t1_verify_s"), 2),
        round(mval(metrics, "h100_8b_inc_p512_b1_verify_s"), 2),
        round(mval(metrics, "h100_8b_inc_p512_b8_verify_s"), 2),
    ])
    t_wire_val = mval(metrics, "t_wire_pki_s")
    t_wire = np.array([t_wire_val, t_wire_val, t_wire_val])
    totals = t_fwd + t_prove + t_verify + t_wire

    y = np.arange(len(labels))[::-1]  # top-to-bottom
    bar_h = 0.50

    fig, ax = plt.subplots(figsize=(6.75, 3.05), dpi=300)

    # Stacked horizontal bars
    ax.barh(y, t_fwd, height=bar_h, color=OI_GREEN, edgecolor="white", linewidth=0.5,
            label="GPU Forward (Unverified baseline)", zorder=3)
    ax.barh(y, t_prove, left=t_fwd, height=bar_h, color=OI_ORANGE, edgecolor="white", linewidth=0.6,
            label=r"+ GPU Proving ($T_{\mathrm{prove}}$)", zorder=3)
    ax.barh(y, t_verify, left=t_fwd + t_prove, height=bar_h, color=OI_BLUE, edgecolor="white", linewidth=0.6,
            label=r"+ Client CPU Verify ($T_{\mathrm{verify}}$)", zorder=3)

    # Render T_wire (0.01 s) with a crisp visible hairline cap at the right edge
    left_wire = t_fwd + t_prove + t_verify
    ax.barh(y, np.maximum(t_wire, 0.06), left=left_wire, height=bar_h,
            color=OI_PURPLE, edgecolor=OI_PURPLE, linewidth=0.4,
            label=r"+ HTTP / PQ-PKI Gating ($T_{\mathrm{wire}} = 0.01\,\mathrm{s}$, $<0.2\%$)", zorder=4)

    # In-bar segment value labels + two-line right-hand total (zero overlap)
    for yi, fw, pr, ve, tot in zip(y, t_fwd, t_prove, t_verify, totals):
        ax.text(fw + pr / 2, yi, f"{pr:.2f} s", ha="center", va="center",
                fontsize=7.4, fontweight="bold", color="#1E293B", zorder=5)
        ax.text(fw + pr + ve / 2, yi, f"{ve:.2f} s", ha="center", va="center",
                fontsize=7.4, fontweight="bold", color="white", zorder=5)

        crypto_pct = 100.0 * (pr + ve) / tot
        ax.text(tot + 0.30, yi + 0.03, f"{tot:.2f} s", ha="left", va="bottom",
                fontsize=8.3, fontweight="bold", color=C_INK, zorder=5)
        ax.text(tot + 0.30, yi - 0.04, f"({crypto_pct:.1f}% crypto)", ha="left", va="top",
                fontsize=6.7, color=C_MUTED, zorder=5)

    # Clean callout for unverified GPU forward baseline (left sliver)
    ax.annotate(
        "Unverified baseline:\n~0.04 s (1B) / ~0.19 s (8B)",
        xy=(0.08, y[0] + bar_h / 2),
        xytext=(1.15, y[0] + 0.56),
        ha="left", va="center", fontsize=6.7, color="#00664B", fontweight="bold",
        bbox=dict(boxstyle="round,pad=0.22", fc="#E8F7F2", ec=OI_GREEN, lw=0.7),
        arrowprops=dict(arrowstyle="->", color=OI_GREEN, lw=0.95, connectionstyle="arc3,rad=0.18"),
        zorder=6,
    )

    # Clean callout for HTTP / PQ-PKI gating sliver (right edge of top bar)
    ax.annotate(
        r"HTTP / PQ-PKI gating: $\mathbf{0.01\,\mathrm{s}}$ ($<0.2\%$)",
        xy=(totals[0] + 0.03, y[0] + bar_h / 2 + 0.03),
        xytext=(9.10, y[0] + 0.60),
        ha="left", va="center", fontsize=6.8, color="#7A3059", fontweight="bold",
        bbox=dict(boxstyle="round,pad=0.22", fc="#FBF0F6", ec=OI_PURPLE, lw=0.75),
        arrowprops=dict(arrowstyle="->", color=OI_PURPLE, lw=1.0, connectionstyle="arc3,rad=-0.10"),
        zorder=6,
    )

    # Transparent takeaway note in open right whitespace next to top bar
    ax.text(
        13.20, y[0] - 0.04,
        "Takeaway: Proving + CPU verify\naccount for >98.6% of total cost;\nAPI/PKI gating is negligible.",
        ha="left", va="center", fontsize=6.8, color=C_INK, style="italic",
        linespacing=1.38,
        bbox=dict(boxstyle="round,pad=0.28", fc="#F8FAFC", ec="#CBD5E1", lw=0.75),
        zorder=5,
    )

    ax.set_yticks(y)
    ax.set_yticklabels(labels, fontsize=7.8, fontweight="bold", color=C_INK)
    ax.set_xlabel("Total Pre-Action Latency per Turn (seconds)", fontweight="bold")
    ax.set_title("KV-Prove Pre-Action Safety Tax vs. Unverified API Inference", pad=26)
    ax.set_xlim(0, 20.4)
    ax.set_ylim(-0.58, 2.98)
    ax.grid(True, axis="x", linestyle="--", color=C_GRID, zorder=0)
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)

    ax.legend(
        loc="upper center", bbox_to_anchor=(0.48, 1.15),
        ncol=2, frameon=False, columnspacing=1.4, handlelength=1.4,
        fontsize=7.3,
    )

    save_both(fig, "fig7_safety_tax_breakdown")


# ==============================================================================
# Fig 8: Real 1x H100 80 GB SXM5 8B-Scale Three-Regime Comparison (Runs #37-#38)
# ==============================================================================
def make_fig8_h100_llama8b_real(metrics: dict):
    batches = ["B = 1\n(Single Request)", "B = 8\n(Batched, 8 Reqs)"]
    x = np.arange(len(batches))
    w3 = 0.25
    w2 = 0.34

    # 100% REAL measured H100 SXM5 numbers loaded from paper/generated_metrics.json
    lat_posthoc = np.array([
        mval(metrics, "h100_8b_t1024_b1_prove_s"),
        mval(metrics, "h100_8b_t1024_b8_prove_s"),
    ])
    lat_kv_t1 = np.array([
        mval(metrics, "h100_8b_t512_b1_prove_s"),
        mval(metrics, "h100_8b_t512_b8_prove_s"),
    ])
    lat_kv_t2 = np.array([
        mval(metrics, "h100_8b_inc_p512_b1_prove_s"),
        mval(metrics, "h100_8b_inc_p512_b8_prove_s"),
    ])
    lat_kv_cum = np.array([
        mval(metrics, "h100_8b_inc_cum_b1_s"),
        mval(metrics, "h100_8b_inc_cum_b8_s"),
    ])
    lat_naive_cum = np.array([
        mval(metrics, "h100_8b_naive_cum_b1_s"),
        mval(metrics, "h100_8b_naive_cum_b8_s"),
    ])

    # Peak HBM3 VRAM (GB)
    vram_posthoc = np.array([
        mval(metrics, "h100_8b_t1024_b1_vram_gb"),
        mval(metrics, "h100_8b_t1024_b8_vram_gb"),
    ])
    vram_kv = np.array([
        mval(metrics, "h100_8b_inc_p512_b1_vram_gb"),
        mval(metrics, "h100_8b_inc_p512_b8_vram_gb"),
    ])

    tax_b1 = mval(metrics, "h100_8b_tax_b1")
    tax_delta_b1 = mval(metrics, "h100_8b_tax_delta_b1_s")
    tax_b8 = mval(metrics, "h100_8b_tax_b8")
    tax_delta_b8 = mval(metrics, "h100_8b_tax_delta_b8_s")
    vram_save_pct_b1 = mval(metrics, "h100_8b_vram_save_pct_b1")
    vram_save_gb_b1 = mval(metrics, "h100_8b_vram_save_gb_b1")
    vram_save_pct_b8 = mval(metrics, "h100_8b_vram_save_pct_b8")
    vram_save_gb_b8 = mval(metrics, "h100_8b_vram_save_gb_b8")

    C_POSTHOC = "#2C7A7B"   # Muted teal for Post-hoc single-shot
    C_NAIVE_3 = "#D55E00"   # Vermilion for Naive re-proving (secondary online baseline)

    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(7.05, 3.10), dpi=300,
        gridspec_kw={"wspace": 0.28},
    )

    # ------------------------------------------------------------------
    # Panel A: Cumulative 2-Turn Proving Time (2 x c=512 -> T=1024)
    # ------------------------------------------------------------------
    b_post = ax1.bar(x - w3, lat_posthoc, width=w3, color=C_POSTHOC, edgecolor="white",
                     linewidth=0.7, label=r"Post-hoc single-shot ($T{=}1024$, 0/2 gated)", zorder=3)
    b_kv = ax1.bar(x, lat_kv_cum, width=w3, color=OI_BLUE, edgecolor="white",
                   linewidth=0.7, label=r"KV-Prove (ours, $2{\times}512$, 2/2 gated)", zorder=3)
    b_naive = ax1.bar(x + w3, lat_naive_cum, width=w3, color=C_NAIVE_3, edgecolor="white",
                      linewidth=0.7, alpha=0.82, label=r"Naive re-proving (2nd baseline, 2/2 gated)", zorder=3)

    # Subtle internal divider showing Turn 1 + Turn 2 split inside KV-Prove bars
    for xi, t1 in zip(x, lat_kv_t1):
        ax1.plot([xi - w3 / 2 + 0.02, xi + w3 / 2 - 0.02], [t1, t1],
                 color="white", lw=0.95, ls="--", zorder=4)

    for rect, val in zip(b_post, lat_posthoc):
        ax1.text(rect.get_x() + rect.get_width() / 2, val + 0.18, f"{val:.2f}s",
                 ha="center", va="bottom", fontsize=6.7, fontweight="bold", color="#1D5B5C")
    for rect, val in zip(b_kv, lat_kv_cum):
        ax1.text(rect.get_x() + rect.get_width() / 2, val + 0.18, f"{val:.2f}s",
                 ha="center", va="bottom", fontsize=6.7, fontweight="bold", color="#004C78")
    for rect, val in zip(b_naive, lat_naive_cum):
        ax1.text(rect.get_x() + rect.get_width() / 2, val + 0.18, f"{val:.2f}s",
                 ha="center", va="bottom", fontsize=6.7, fontweight="bold", color="#9E4100")

    # Honest live-gating tax callouts vs. Post-hoc single-shot
    ax1.annotate(
        rf"$\mathbf{{{tax_b1:.2f}\times}}$ tax" + f"\n(+{tax_delta_b1:.2f} s)",
        xy=(x[0] - w3 * 0.45, lat_posthoc[0] + 1.45),
        xytext=(x[0] - w3 * 1.05, 11.95),
        ha="center", va="center", fontsize=6.3, color="#004C78", fontweight="bold",
        bbox=dict(boxstyle="round,pad=0.18", fc="#EBF5FB", ec=OI_BLUE, lw=0.65),
        arrowprops=dict(arrowstyle="->", color=OI_BLUE, lw=0.9),
        zorder=6,
    )
    ax1.annotate(
        rf"$\mathbf{{{tax_b8:.2f}\times}}$ tax" + f"\n(+{tax_delta_b8:.2f} s/req)",
        xy=(x[1], lat_kv_cum[1] + 1.05),
        xytext=(x[1] - 0.06, 10.65),
        ha="center", va="center", fontsize=6.4, color="#004C78", fontweight="bold",
        bbox=dict(boxstyle="round,pad=0.20", fc="#EBF5FB", ec=OI_BLUE, lw=0.7),
        arrowprops=dict(arrowstyle="->", color=OI_BLUE, lw=0.95),
        zorder=6,
    )

    ax1.set_title(r"(a) Cumulative 2-Turn Prove ($2{\times}512 \to T{=}1024$)", pad=6)
    ax1.set_ylabel("Cumulative Time (s / request)", fontweight="bold")
    ax1.set_xticks(x)
    ax1.set_xticklabels(batches, fontsize=7.8)
    ax1.set_ylim(0, 13.9)
    ax1.grid(True, axis="y", linestyle="--", color=C_GRID, zorder=0)
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)

    # ------------------------------------------------------------------
    # Panel B: Peak HBM3 VRAM (T_kv = 1024)
    # ------------------------------------------------------------------
    b2_f = ax2.bar(x - w2 / 2, vram_posthoc, width=w2, color=C_POSTHOC, edgecolor="white",
                   linewidth=0.7, zorder=3)
    b2_k = ax2.bar(x + w2 / 2, vram_kv, width=w2, color=OI_BLUE, edgecolor="white",
                   linewidth=0.7, zorder=3)

    for rect, val in zip(b2_f, vram_posthoc):
        ax2.text(rect.get_x() + rect.get_width() / 2, val + 0.65, f"{val:.2f} GB",
                 ha="center", va="bottom", fontsize=7.1, fontweight="bold", color="#1D5B5C")
    for rect, val in zip(b2_k, vram_kv):
        ax2.text(rect.get_x() + rect.get_width() / 2, val + 0.65, f"{val:.2f} GB",
                 ha="center", va="bottom", fontsize=7.1, fontweight="bold", color="#004C78")

    # Clean savings badges well above both bar labels (zero overlap)
    ax2.annotate(
        rf"$\mathbf{{-{vram_save_pct_b1:.1f}\%}}$" + f"\n(−{vram_save_gb_b1:.2f} GB)",
        xy=(x[0] + w2 / 2, vram_kv[0] + 3.6),
        xytext=(x[0] + w2 / 2 + 0.06, 36.8),
        ha="center", va="center", fontsize=6.6, color="#00664B", fontweight="bold",
        bbox=dict(boxstyle="round,pad=0.20", fc="#E8F7F2", ec=OI_GREEN, lw=0.65),
        arrowprops=dict(arrowstyle="->", color=OI_GREEN, lw=1.0),
        zorder=6,
    )

    ax2.annotate(
        rf"$\mathbf{{-{vram_save_pct_b8:.1f}\%}}$" + f"\n(−{vram_save_gb_b8:.2f} GB)",
        xy=(x[1] + w2 / 2, vram_kv[1] + 3.6),
        xytext=(x[1] + w2 / 2 + 0.06, 38.0),
        ha="center", va="center", fontsize=6.6, color="#00664B", fontweight="bold",
        bbox=dict(boxstyle="round,pad=0.20", fc="#E8F7F2", ec=OI_GREEN, lw=0.65),
        arrowprops=dict(arrowstyle="->", color=OI_GREEN, lw=1.0),
        zorder=6,
    )

    ax2.set_title(r"(b) Peak HBM3 VRAM ($T_{\mathrm{kv}}{=}1024$)", pad=6)
    ax2.set_ylabel("Peak GPU VRAM (GB)", fontweight="bold")
    ax2.set_xticks(x)
    ax2.set_xticklabels(batches, fontsize=7.8)
    ax2.set_ylim(0, 43.5)
    ax2.grid(True, axis="y", linestyle="--", color=C_GRID, zorder=0)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)

    # Shared legend + crisp measured-data suptitle
    handles, labels = ax1.get_legend_handles_labels()
    fig.legend(
        handles, labels, loc="upper center", ncol=3, frameon=False,
        bbox_to_anchor=(0.50, 1.07), columnspacing=1.0, handlelength=1.4,
        fontsize=7.0,
    )
    fig.text(
        0.50, 1.13,
        "Measured 1× H100 80 GB SXM5 — 8B-Scale Three-Regime Comparison (Runs #37–#38)",
        ha="center", va="center", fontsize=8.6, fontweight="bold", color=C_INK,
    )

    save_both(fig, "fig8_h100_llama8b_real")


if __name__ == "__main__":
    _metrics = load_metrics()
    make_fig6_agent_api_loop()
    make_fig7_safety_tax_breakdown(_metrics)
    make_fig8_h100_llama8b_real(_metrics)

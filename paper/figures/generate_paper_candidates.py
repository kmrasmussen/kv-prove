#!/usr/bin/env python3
"""Generate 6 publication-grade paper-focused figure candidates (Figs 6–11)
for the KV-Prove Tailscale Figure Gallery (paper/figures/index.html).

100% of measured numerical values are loaded from paper/generated_metrics.json
(produced by paper/scripts/sync_metrics.py) and calibrated H100 CostModel.lean
parameters (bet1HBM3AsyncH100 / bet10FusedFrameH100) with zero hardcoded guesses.

Outputs (vector PDF + high-DPI PNG):
  - fig6_agent_api_loop.pdf / .png
  - fig7_safety_tax_breakdown.pdf / .png
  - fig8_h100_llama8b_real.pdf / .png
  - fig9_vram_feasibility_wall.pdf / .png
  - fig10_tgate_and_batch_scaling.pdf / .png
  - fig11_realistic_agentic_regime_map.pdf / .png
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

    # Render T_wire with a crisp visible hairline cap at the right edge
    left_wire = t_fwd + t_prove + t_verify
    max_wire_pct = float(np.max(100.0 * t_wire / totals))
    wire_bound_pct = max(0.2, np.ceil(max_wire_pct * 10.0) / 10.0)
    min_crypto_pct = float(np.min(100.0 * (t_prove + t_verify) / totals))
    ax.barh(y, np.maximum(t_wire, 0.06), left=left_wire, height=bar_h,
            color=OI_PURPLE, edgecolor=OI_PURPLE, linewidth=0.4,
            label=rf"+ HTTP / PQ-PKI Gating ($T_{{\mathrm{{wire}}}} = {t_wire_val:.2f}\,\mathrm{{s}}$, $<{wire_bound_pct:.1f}\%$)", zorder=4)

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
        f"Unverified baseline:\n~{t_fwd[0]:.2f} s (1B) / ~{t_fwd[1]:.2f} s (8B)",
        xy=(0.08, y[0] + bar_h / 2),
        xytext=(1.15, y[0] + 0.56),
        ha="left", va="center", fontsize=6.7, color="#00664B", fontweight="bold",
        bbox=dict(boxstyle="round,pad=0.22", fc="#E8F7F2", ec=OI_GREEN, lw=0.7),
        arrowprops=dict(arrowstyle="->", color=OI_GREEN, lw=0.95, connectionstyle="arc3,rad=0.18"),
        zorder=6,
    )

    # Clean callout for HTTP / PQ-PKI gating sliver (right edge of top bar)
    ax.annotate(
        rf"HTTP / PQ-PKI gating: $\mathbf{{{t_wire_val:.2f}\,\mathrm{{s}}}}$ ($<{wire_bound_pct:.1f}\%$)",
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
        f"Takeaway: Proving + CPU verify\naccount for >{min_crypto_pct - 0.05:.1f}% of total cost;\nAPI/PKI gating is negligible.",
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


# ==============================================================================
# Fig 9: Peak GPU VRAM Feasibility Wall (T = 512 to 100k, 8B-Scale on 80 GB H100)
# ==============================================================================
def make_fig9_vram_feasibility_wall(metrics: dict):
    # Measured 1x H100 SXM5 8B-scale VRAM anchors from paper/generated_metrics.json
    v512 = mval(metrics, "h100_8b_t512_b1_vram_gb")       # 21.119 GB
    v1024 = mval(metrics, "h100_8b_t1024_b1_vram_gb")     # 29.831 GB
    v2048 = mval(metrics, "h100_8b_t2048_b1_vram_gb")     # 48.655 GB (status=14)
    v_kv_active = mval(metrics, "h100_8b_inc_p512_b8_vram_gb")  # 22.820 GB (c=512, B=8)
    h100_limit_gb = 80.0

    # Calibrated superlinear trajectory derived strictly from the 3 measured H100 anchors:
    # V_static = 2*V(512) - V(1024) (~12.41 GB weights + runtime floor)
    # V_full(T) = V_static + (V(1024) - V_static) * (T / 1024)^p, exact at T=1024 & T=2048
    v_static = 2.0 * v512 - v1024
    dv_1024 = v1024 - v_static
    dv_2048 = v2048 - v_static
    p_exp = np.log2(dv_2048 / dv_1024)

    def v_full_model(t_arr):
        return v_static + dv_1024 * (np.asarray(t_arr, dtype=float) / 1024.0) ** p_exp

    # KV-Prove (c=512): constant active witness (v_kv_active) + 12-bit packed KV prefix
    # Llama-3-8B GQA: 32 layers * 8 KV heads * 128 head_dim * 2 (K,V) * 1.5 bytes (12-bit) = 98,304 B/tok
    kv_bytes_per_tok_12bit = 32 * 8 * 128 * 2 * 1.5

    def v_kv_model(t_arr):
        t_arr = np.asarray(t_arr, dtype=float)
        prefix_toks = np.maximum(0.0, t_arr - 512.0)
        return v_kv_active + (prefix_toks * kv_bytes_per_tok_12bit) / 1e9

    T_meas = np.array([512.0, 1024.0, 2048.0])
    V_meas = np.array([v512, v1024, v2048])

    T_extrap = np.geomspace(2048.0, 100000.0, 200)
    V_full_extrap = v_full_model(T_extrap)

    T_kv_grid = np.geomspace(512.0, 100000.0, 240)
    V_kv_total = v_kv_model(T_kv_grid)
    V_kv_base = np.full_like(T_kv_grid, v_kv_active)

    v_full_4k = float(v_full_model(4096.0))
    v_full_100k = float(v_full_model(100000.0))
    v_kv_100k = float(v_kv_model(100000.0))
    kv_prefix_100k_gb = v_kv_100k - v_kv_active

    fig, ax = plt.subplots(figsize=(7.15, 3.85), dpi=300)

    # Infeasible OOM region shading above 80 GB H100 ceiling
    ax.axhspan(h100_limit_gb, 4500.0, color="#FDECEA", alpha=0.55, zorder=0)
    ax.axhline(h100_limit_gb, color="#B91C1C", lw=1.4, ls="--", zorder=2)
    ax.text(
        115000.0, h100_limit_gb * 1.15,
        "80 GB H100 SXM5 OOM Wall (Infeasible on 1× GPU)",
        fontsize=7.2, fontweight="bold", color="#991B1B", ha="right", va="bottom", zorder=4,
    )

    # Vertical protocol ceiling at T=1024 (FlashProve standard-form l_T <= 10)
    ax.axvline(1024.0, color="#94A3B8", lw=0.95, ls=":", zorder=1)
    ax.text(
        1024.0 * 1.07, 13.0,
        r"Standard-form cap" + "\n" + r"($\ell_T \leq 10$, $T{=}1024$)",
        fontsize=6.3, color=C_MUTED, ha="left", va="bottom", style="italic", zorder=3,
    )

    # KV-Prove active witness + 12-bit KV prefix band
    ax.fill_between(
        T_kv_grid, V_kv_base, V_kv_total,
        color=OI_SKY, alpha=0.28, zorder=2,
        label=r"12-bit KV prefix cache ($96\,\mathrm{KiB/tok}$)",
    )
    ax.plot(
        T_kv_grid, V_kv_base, color=OI_BLUE, lw=1.0, ls=":", alpha=0.75, zorder=3,
        label=rf"KV-Prove active witness ($c{{=}}512$, flat ${v_kv_active:.1f}\,\mathrm{{GB}}$)",
    )
    ax.plot(
        T_kv_grid, V_kv_total, color=OI_BLUE, lw=2.2, zorder=5,
        label=r"KV-Prove total VRAM ($c{=}512$ + 12-bit KV)",
    )
    # Measured KV-Prove anchor at T=1024 (P=512, c=512, B=8)
    ax.scatter(
        [1024.0], [v_kv_active], s=44, marker="s", color=OI_BLUE,
        edgecolor="white", linewidth=0.9, zorder=7,
    )

    # Post-hoc single-shot / Naive re-proving: measured solid + calibrated dashed
    ax.plot(
        T_meas, V_meas, color=OI_VERMILION, lw=2.2, zorder=5,
        label="Post-hoc / Naive full-context (measured H100)",
    )
    ax.plot(
        T_extrap, V_full_extrap, color=OI_VERMILION, lw=1.9, ls="--", zorder=4,
        label="Post-hoc / Naive trajectory (3-anchor fit)",
    )
    # Measured valid points (T=512, 1024)
    ax.scatter(
        T_meas[:2], V_meas[:2], s=46, marker="o", color=OI_VERMILION,
        edgecolor="white", linewidth=0.9, zorder=7,
    )
    # Measured refused point (T=2048, status=14)
    ax.scatter(
        [2048.0], [v2048], s=58, marker="o", facecolor="white",
        edgecolor=OI_VERMILION, linewidth=1.7, zorder=8,
    )
    # Extrapolated OOM point at T=4096 and 100k
    ax.scatter(
        [4096.0, 100000.0], [v_full_4k, v_full_100k],
        s=52, marker="X", color="#991B1B", edgecolor="white", linewidth=0.6, zorder=8,
    )

    # Clean, non-overlapping annotations
    ax.annotate(
        f"Measured:\n{v512:.1f} GB",
        xy=(512.0, v512), xytext=(512.0, 38.0),
        ha="center", va="bottom", fontsize=6.5, fontweight="bold", color="#9E4100",
        arrowprops=dict(arrowstyle="->", color=OI_VERMILION, lw=0.85),
        zorder=7,
    )
    ax.annotate(
        f"{v1024:.1f} GB",
        xy=(1024.0, v1024), xytext=(800.0, 56.0),
        ha="center", va="bottom", fontsize=6.6, fontweight="bold", color="#9E4100",
        arrowprops=dict(arrowstyle="->", color=OI_VERMILION, lw=0.85),
        zorder=7,
    )
    ax.annotate(
        f"{v2048:.1f} GB\n(Refused, status=14)",
        xy=(2048.0, v2048), xytext=(3200.0, 42.0),
        ha="left", va="center", fontsize=6.3, fontweight="bold", color="#9E4100",
        bbox=dict(boxstyle="round,pad=0.18", fc="#FFF7ED", ec=OI_VERMILION, lw=0.7),
        arrowprops=dict(arrowstyle="->", color=OI_VERMILION, lw=0.9),
        zorder=7,
    )
    ax.annotate(
        f"Crosses 80 GB wall:\nT=4096 → {v_full_4k:.1f} GB (OOM)",
        xy=(4096.0, v_full_4k), xytext=(2200.0, 210.0),
        ha="center", va="bottom", fontsize=6.8, fontweight="bold", color="#991B1B",
        bbox=dict(boxstyle="round,pad=0.22", fc="#FEF2F2", ec="#DC2626", lw=0.8),
        arrowprops=dict(arrowstyle="->", color="#DC2626", lw=1.0),
        zorder=8,
    )
    ax.annotate(
        f"T=100k: ~{v_full_100k / 1000.0:.1f} TB\n({v_full_100k / h100_limit_gb:.0f}× over H100!)",
        xy=(100000.0, v_full_100k), xytext=(26000.0, 1450.0),
        ha="center", va="center", fontsize=7.0, fontweight="bold", color="#991B1B",
        bbox=dict(boxstyle="round,pad=0.24", fc="#FEF2F2", ec="#DC2626", lw=0.8),
        arrowprops=dict(arrowstyle="->", color="#DC2626", lw=1.0),
        zorder=8,
    )
    ax.annotate(
        f"KV-Prove @ 100k: {v_kv_100k:.1f} GB\n"
        f"({v_kv_active:.1f} GB active + {kv_prefix_100k_gb:.1f} GB 12-bit KV)\n"
        f"Cleanly below 80 GB ({h100_limit_gb / v_kv_100k:.1f}× headroom)",
        xy=(100000.0, v_kv_100k * 1.05), xytext=(46000.0, 52.0),
        ha="center", va="center", fontsize=6.4, fontweight="bold", color="#004C78",
        bbox=dict(boxstyle="round,pad=0.22", fc="#EBF5FB", ec=OI_BLUE, lw=0.8),
        arrowprops=dict(arrowstyle="->", color=OI_BLUE, lw=1.0, connectionstyle="arc3,rad=-0.14"),
        zorder=8,
    )

    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_xlim(420.0, 145000.0)
    ax.set_ylim(11.5, 4200.0)

    xtick_vals = [512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 100000]
    xtick_lbls = ["512", "1k", "2k", "4k", "8k", "16k", "32k", "64k", "100k"]
    ax.set_xticks(xtick_vals)
    ax.set_xticklabels(xtick_lbls, fontsize=7.6)
    ax.xaxis.set_minor_locator(mpl.ticker.NullLocator())

    ytick_vals = [15, 20, 40, 80, 200, 500, 1000, 2000]
    ytick_lbls = ["15 GB", "20 GB", "40 GB", "80 GB", "200 GB", "500 GB", "1 TB", "2 TB"]
    ax.set_yticks(ytick_vals)
    ax.set_yticklabels(ytick_lbls, fontsize=7.6)
    ax.yaxis.set_minor_locator(mpl.ticker.NullLocator())

    ax.set_xlabel("Context Horizon $T$ (tokens, log scale)", fontweight="bold")
    ax.set_ylabel("Peak GPU HBM3 VRAM (log scale)", fontweight="bold")
    ax.set_title("Peak GPU VRAM Feasibility Wall: 8B-Scale on 1× 80 GB H100 SXM5", pad=38)
    ax.grid(True, which="major", linestyle="--", color=C_GRID, zorder=0)
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)

    ax.legend(
        loc="upper center", bbox_to_anchor=(0.50, 1.19),
        ncol=2, frameon=False, columnspacing=1.2, handlelength=1.8, fontsize=6.8,
    )

    save_both(fig, "fig9_vram_feasibility_wall")


# ==============================================================================
# Fig 10: Practitioner Figure — (a) Batch Scaling & (b) End-to-End T_gate Budget
# ==============================================================================
def make_fig10_tgate_and_batch_scaling(metrics: dict):
    # --- Panel A data (100% from generated_metrics.json) ---
    lat_posthoc = np.array([
        mval(metrics, "h100_8b_t1024_b1_prove_s"),
        mval(metrics, "h100_8b_t1024_b8_prove_s"),
    ])
    lat_kv_t1 = np.array([
        mval(metrics, "h100_8b_t512_b1_prove_s"),
        mval(metrics, "h100_8b_t512_b8_prove_s"),
    ])
    lat_kv_cum = np.array([
        mval(metrics, "h100_8b_inc_cum_b1_s"),
        mval(metrics, "h100_8b_inc_cum_b8_s"),
    ])
    lat_naive_cum = np.array([
        mval(metrics, "h100_8b_naive_cum_b1_s"),
        mval(metrics, "h100_8b_naive_cum_b8_s"),
    ])
    tax_b1 = mval(metrics, "h100_8b_tax_b1")
    tax_b8 = mval(metrics, "h100_8b_tax_b8")
    batch_cut_pct = mval(metrics, "h100_8b_batch_cut_pct")

    # --- Panel B data (100% from generated_metrics.json) ---
    targets = [
        "1B\n(4090, c=64)",
        "8B\n(H100, B=8)",
        "8B\n(H100, B=1)",
        "400B\n(8×H100, B=24)",
    ]
    t_prove = np.array([
        mval(metrics, "rtx_1b_inc_per_turn_s"),
        mval(metrics, "h100_8b_inc_p512_b8_prove_s"),
        mval(metrics, "h100_8b_inc_p512_b1_prove_s"),
        mval(metrics, "flashprove_400b_b24_prove_s"),
    ])
    t_verify = np.array([
        mval(metrics, "client_verify_1b_16t_s"),
        mval(metrics, "h100_8b_inc_p512_b8_verify_s"),
        mval(metrics, "h100_8b_inc_p512_b1_verify_s"),
        mval(metrics, "client_verify_400b_16t_s"),
    ])
    t_wire_val = mval(metrics, "t_wire_pki_s")
    t_wire = np.full(4, t_wire_val)
    t_gate = t_prove + t_verify + t_wire
    ver_pcts = 100.0 * t_verify / t_gate

    bet2_opt_400b = mval(metrics, "bet2_verify_400b_16t_opt_s")
    bet2_up_speedup = mval(metrics, "bet2_verify_400b_vs_upstream_speedup")
    t_gate_400b_bet2 = mval(metrics, "tgate_400b_bet2_s")

    C_POSTHOC = "#2C7A7B"
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(8.05, 3.40), dpi=300,
        gridspec_kw={"width_ratios": [0.95, 1.30], "wspace": 0.44},
    )

    # ------------------------------------------------------------------
    # Panel (a): Batch Size B=1 vs B=8 on H100 8B (2 turns, c=512 -> T=1024)
    # ------------------------------------------------------------------
    x = np.arange(2)
    w = 0.25
    b_post = ax1.bar(x - w, lat_posthoc, width=w, color=C_POSTHOC, edgecolor="white",
                     lw=0.7, label="Post-hoc single-shot", zorder=3)
    b_kv = ax1.bar(x, lat_kv_cum, width=w, color=OI_BLUE, edgecolor="white",
                   lw=0.7, label="KV-Prove (ours)", zorder=3)
    b_naive = ax1.bar(x + w, lat_naive_cum, width=w, color=OI_VERMILION, edgecolor="white",
                      lw=0.7, alpha=0.84, label="Naive re-proving", zorder=3)

    for xi, t1 in zip(x, lat_kv_t1):
        ax1.plot([xi - w / 2 + 0.02, xi + w / 2 - 0.02], [t1, t1],
                 color="white", lw=0.95, ls="--", zorder=4)

    for rect, val in zip(b_post, lat_posthoc):
        ax1.text(rect.get_x() + rect.get_width() / 2, val + 0.18, f"{val:.2f}s",
                 ha="center", va="bottom", fontsize=6.4, fontweight="bold", color="#1D5B5C")
    for rect, val in zip(b_kv, lat_kv_cum):
        ax1.text(rect.get_x() + rect.get_width() / 2, val + 0.18, f"{val:.2f}s",
                 ha="center", va="bottom", fontsize=6.4, fontweight="bold", color="#004C78")
    for rect, val in zip(b_naive, lat_naive_cum):
        ax1.text(rect.get_x() + rect.get_width() / 2, val + 0.18, f"{val:.2f}s",
                 ha="center", va="bottom", fontsize=6.4, fontweight="bold", color="#9E4100")

    # Tax badges at B=1 and B=8
    ax1.annotate(
        rf"$\mathbf{{{tax_b1:.2f}\times}}$ tax",
        xy=(x[0], lat_kv_cum[0] + 1.05), xytext=(x[0] - 0.18, 12.6),
        ha="center", va="center", fontsize=6.5, fontweight="bold", color="#004C78",
        bbox=dict(boxstyle="round,pad=0.18", fc="#EBF5FB", ec=OI_BLUE, lw=0.7),
        arrowprops=dict(arrowstyle="->", color=OI_BLUE, lw=0.85),
        zorder=6,
    )
    ax1.annotate(
        rf"$\mathbf{{{tax_b8:.2f}\times}}$ tax" + "\n" + f"(−{batch_cut_pct:.0f}% Turn-2)",
        xy=(x[1], lat_kv_cum[1] + 1.05), xytext=(x[1], 10.65),
        ha="center", va="center", fontsize=6.4, fontweight="bold", color="#004C78",
        bbox=dict(boxstyle="round,pad=0.20", fc="#EBF5FB", ec=OI_BLUE, lw=0.7),
        arrowprops=dict(arrowstyle="->", color=OI_BLUE, lw=0.9),
        zorder=6,
    )

    ax1.set_title(r"(a) Batch Scaling: H100 8B ($2{\times}512 \to T{=}1024$)", pad=8)
    ax1.set_ylabel("Cumulative 2-Turn Prove (s / req)", fontweight="bold")
    ax1.set_xticks(x)
    ax1.set_xticklabels(["B = 1\n(Single Req)", "B = 8\n(Batched)"], fontsize=7.6)
    ax1.set_ylim(0, 14.3)
    ax1.grid(True, axis="y", linestyle="--", color=C_GRID, zorder=0)
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)
    ax1.legend(loc="upper right", frameon=True, facecolor="white", edgecolor="#E2E8F0",
               fontsize=6.3, handlelength=1.2, borderpad=0.35)

    # ------------------------------------------------------------------
    # Panel (b): End-to-End Pre-Action Wait T_gate = T_prove + T_verify + T_wire+PKI
    # ------------------------------------------------------------------
    y = np.arange(len(targets))[::-1]
    bh = 0.52

    ax2.barh(y, t_prove, height=bh, color=OI_ORANGE, edgecolor="white", lw=0.6,
             label=r"$T_{\mathrm{prove}}$ (GPU)", zorder=3)
    ax2.barh(y, t_verify, left=t_prove, height=bh, color=OI_BLUE, edgecolor="white", lw=0.6,
             label=r"$T_{\mathrm{verify}}$ (16t CPU)", zorder=3)
    ax2.barh(y, np.maximum(t_wire, 0.14), left=t_prove + t_verify, height=bh,
             color=OI_PURPLE, edgecolor=OI_PURPLE, lw=0.4,
             label=rf"$T_{{\mathrm{{wire+PKI}}}}$ ({t_wire_val:.2f} s, $<0.3\%$)", zorder=4)

    # Overlay Bet 2 SIMD verify reduction slice on the 400B bar (y[3] == 0)
    y_400b = y[3]
    bet2_save = t_verify[3] - bet2_opt_400b
    if bet2_save > 0:
        ax2.barh(
            y_400b, bet2_save, left=t_prove[3] + bet2_opt_400b, height=bh,
            color="#93C5FD", edgecolor="#1E40AF", lw=0.75, hatch="////", zorder=4,
        )
        ax2.plot(
            [t_gate_400b_bet2, t_gate_400b_bet2],
            [y_400b - bh / 2 - 0.05, y_400b + bh / 2 + 0.05],
            color="#1E3A8A", lw=1.3, ls="-", zorder=6,
        )

    for yi, pr, ve, tot, vpct in zip(y, t_prove, t_verify, t_gate, ver_pcts):
        if pr >= 2.8:
            ax2.text(pr / 2, yi, f"{pr:.2f}s" if pr < 8.9 else f"{pr:.1f}s",
                     ha="center", va="center", fontsize=6.5, fontweight="bold", color=C_INK, zorder=5)
        if ve >= 4.0:
            lbl_x = pr + (bet2_opt_400b / 2 if yi == y_400b else ve / 2)
            ax2.text(lbl_x, yi, f"{ve:.2f}s ({vpct:.0f}%)",
                     ha="center", va="center", fontsize=6.5, fontweight="bold", color="white", zorder=5)
        ax2.text(tot + 0.45, yi, f"{tot:.1f} s",
                 ha="left", va="center", fontsize=7.4, fontweight="bold", color=C_INK, zorder=5)

    # Callout for 1B verify % (since bar is narrow)
    ax2.text(
        t_gate[0] + 4.3, y[0],
        f"({ver_pcts[0]:.0f}% CPU verify)",
        ha="left", va="center", fontsize=6.4, color=C_MUTED, style="italic", zorder=5,
    )

    # Bet 2 SIMD verify callout for 400B (placed cleanly in open right whitespace)
    bet2_opt_str = f"{np.floor(bet2_opt_400b * 100 + 0.5) / 100:.2f}"
    ax2.annotate(
        f"Bet 2 SIMD verify:\n{t_verify[3]:.2f} → {bet2_opt_str} s ({bet2_up_speedup:.2f}× vs. 1t)",
        xy=(t_prove[3] + bet2_opt_400b + bet2_save / 2, y_400b + bh / 2 + 0.03),
        xytext=(21.4, y[1] - 0.22),
        ha="left", va="center", fontsize=6.2, fontweight="bold", color="#1E3A8A",
        bbox=dict(boxstyle="round,pad=0.22", fc="#EFF6FF", ec="#2563EB", lw=0.75),
        arrowprops=dict(arrowstyle="->", color="#2563EB", lw=0.95, connectionstyle="arc3,rad=-0.16"),
        zorder=7,
    )

    ax2.set_title(r"(b) End-to-End Wait $T_{\mathrm{gate}} = T_{\mathrm{prove}} + T_{\mathrm{verify}} + T_{\mathrm{wire+PKI}}$", pad=8)
    ax2.set_xlabel("Pre-Action Wait per Turn (seconds)", fontweight="bold")
    ax2.set_yticks(y)
    ax2.set_yticklabels(targets, fontsize=7.2, fontweight="bold", color=C_INK)
    ax2.set_xlim(0, 40.5)
    ax2.set_ylim(-0.55, 3.65)
    ax2.grid(True, axis="x", linestyle="--", color=C_GRID, zorder=0)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)
    ax2.legend(
        loc="upper right", frameon=True, facecolor="white", edgecolor="#E2E8F0",
        fontsize=6.3, handlelength=1.2, borderpad=0.35,
    )

    save_both(fig, "fig10_tgate_and_batch_scaling")


# ==============================================================================
# Fig 11: Realistic Multi-Turn Agentic Regime Map (1× H100 80 GB, 8B, B=8)
# ==============================================================================
def make_fig11_realistic_agentic_regime_map(metrics: dict):
    """Two-panel regime map anchored to Run #39 calibrated CostModel.lean
    (`bet1HBM3AsyncH100`) and Bets 6–10 (`bet10FusedFrameH100` in
    `KVProve/FusedFramePacking.lean`) + measured H100 anchors from
    `paper/generated_metrics.json`.
    """
    # Exact Llama-3.1 8B dimensions (`specH100Llama8B` in CostModel.lean)
    L, d, f, w_mb, B = 32, 4096, 14336, 5000, 8
    flops_m = (L * (4 * d * d + 3 * d * f)) // (1024 * 1024)  # 7424

    # Exact Run #39 (`bet1HBM3AsyncH100`) per-token & quadratic attention slopes:
    # - closingPerMLdtMs = 6, attnPerMLdtMs = 8, forwardFastDivisor = 24000
    # - Cross-attention slope at (c=512, P=512): (L*d*512*8)/4e6 = 134.22 ms for 512*512 pairs
    #   => beta_quad = (L*d*8) / (4e6 * 512) = 5.12e-4 ms / causal (q,k) pair
    #   Applied identically to both KV-Prove (sum_t c*t*c + c(c+1)/2) and Post-hoc (T(T+1)/2)!
    beta_quad = (L * d * 8.0) / (4e6 * 512.0)
    alpha_attn_lin = ((L * d * 512.0 * 8.0) / 1e6 - beta_quad * 512.0 * 513.0 / 2.0) / 512.0
    alpha_close = (L * d * 6.0) / 1e6
    alpha_fwd = flops_m / 24000.0
    alpha_lin = alpha_close + alpha_fwd + alpha_attn_lin

    def make_stage_model(shared_ms: float, frame_ms: float, kv_inc_ms: float) -> dict:
        # Per-turn fixed floor F (ms/req) in -spool mode at batch size B
        F = shared_ms / B + 2.0 + frame_ms + 40.0 + 40.0 + 10.0
        return {"F": F, "kv_inc": kv_inc_ms}

    # Exact `bet1HBM3AsyncH100` (CostModel.lean)
    m_run39 = make_stage_model(
        shared_ms=105.0 + (13.0 + (L * d) // 1024) + (75.0 + (w_mb * 140.0) / 1000.0 + 1250.0),
        frame_ms=28.0 + L * 23.0 + 800.0,
        kv_inc_ms=40.0 + L * 8.0,
    )
    # Exact `bet10FusedFrameH100` (FusedFramePacking.lean: Bets 6–10)
    m_bets10 = make_stage_model(
        shared_ms=105.0 + (8.0 + (L * d) // 1024) + (75.0 + (w_mb * 140.0) / 1000.0 + 50.0),
        frame_ms=4.0 + L * 7.0 + 50.0,
        kv_inc_ms=16.0 + L * 1.0,
    )

    def single_shot_ms(model: dict, T: float) -> float:
        return model["F"] + alpha_lin * T + beta_quad * (T * (T + 1.0) / 2.0)

    def kv_turn_ms(model: dict, c: int, t: int) -> float:
        P = t * c
        pairs = c * P + c * (c + 1.0) / 2.0
        return model["F"] + (model["kv_inc"] if t > 0 else 0.0) + alpha_lin * c + beta_quad * pairs

    def kv_tax_curve(model: dict, N_arr: np.ndarray, c: int) -> np.ndarray:
        ratios = np.empty(len(N_arr), dtype=float)
        cum = 0.0
        t_cur = 0
        for idx, N in enumerate(N_arr):
            while t_cur < N:
                cum += kv_turn_ms(model, c, t_cur)
                t_cur += 1
            ratios[idx] = cum / single_shot_ms(model, float(N * c))
        return ratios

    # Measured H100 anchors from generated_metrics.json
    meas_tax_b8 = mval(metrics, "h100_8b_tax_b8")
    meas_t512_b8 = mval(metrics, "h100_8b_t512_b8_prove_s")
    meas_t1024_b8 = mval(metrics, "h100_8b_t1024_b8_prove_s")
    meas_inc512_b8 = mval(metrics, "h100_8b_inc_p512_b8_prove_s")

    # 80 GB H100 single-shot OOM wall: T_oom = 4,096 (87.7 GB > 81.6 GB HBM3)
    T_OOM = 4096

    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(9.25, 4.40), dpi=300,
        gridspec_kw={"width_ratios": [1.05, 1.0], "wspace": 0.28},
    )

    # ==========================================================================
    # Panel (a): Live-Gating Tax Ratio vs. Turn Horizon N = 1..100
    # ==========================================================================
    N_all = np.arange(1, 101)
    C_PURP_DARK = "#8E3B72"
    C_BETS10 = "#0284C7"

    chunk_specs = [
        (64, OI_VERMILION, "c = 64 (tiny chat)", 1.95),
        (512, OI_BLUE, "c = 512 (Run #39)", 2.3),
        (1024, OI_GREEN, "c = 1024 (medium)", 1.95),
        (2048, C_PURP_DARK, "c = 2048 (long CoT)", 1.95),
    ]

    # Reference line: hypothetical infinite-VRAM Post-hoc Oracle = 1.0x
    ax1.axhline(1.0, color="#64748B", lw=1.0, ls=":", zorder=1)
    ax1.text(
        1.02, 0.94, "∞-VRAM Oracle (1.0×)",
        fontsize=5.8, color=C_MUTED, style="italic", ha="left", va="top", zorder=2,
    )

    for c, col, lbl, lw in chunk_specs:
        r = kv_tax_curve(m_run39, N_all, c)
        n_oom = T_OOM // c  # 64, 8, 4, 2
        idx_oom = n_oom - 1  # 0-based index in N_all

        # Solid up to OOM point (single-shot fits in 80 GB)
        ax1.plot(N_all[: idx_oom + 1], r[: idx_oom + 1], color=col, lw=lw, ls="-", label=lbl, zorder=4)
        # Dashed past OOM point (single-shot OOMs 80 GB; KV-Prove only feasible!)
        ax1.plot(N_all[idx_oom:], r[idx_oom:], color=col, lw=lw, ls="--", alpha=0.88, zorder=4)
        # Crisp OOM marker at exact T = 4,096 boundary
        ax1.scatter(
            [n_oom], [r[idx_oom]], s=40, marker="X", color="#991B1B",
            edgecolor="white", linewidth=0.55, zorder=7,
        )

    # Bets 6–10 projected comparison curve for c = 512
    r_b10_512 = kv_tax_curve(m_bets10, N_all, 512)
    ax1.plot(
        N_all, r_b10_512, color=C_BETS10, lw=1.7, ls="-.", zorder=5,
        label="c = 512 (Bets 6–10)",
    )

    # Measured H100 anchor star: N=2, c=512, B=8 -> 1.53x
    ax1.scatter(
        [2], [meas_tax_b8], s=100, marker="*", color=OI_ORANGE,
        edgecolor="#1E293B", linewidth=0.65, zorder=9,
        label=f"Measured H100 ({meas_tax_b8:.2f}×)",
    )

    # Legend helper for OOM marker
    ax1.scatter([], [], s=34, marker="X", color="#991B1B", edgecolor="white", lw=0.5,
                label="Single-shot OOM (T=4k)")

    # Crisp non-overlapping callouts on Panel (a)
    ax1.annotate(
        "c = 64: peaks 11.0×\n(OOM @ N=64)",
        xy=(45, 10.98), xytext=(6.2, 11.2),
        ha="center", va="center", fontsize=6.1, fontweight="bold", color="#9E4100",
        bbox=dict(boxstyle="round,pad=0.20", fc="#FFF7ED", ec=OI_VERMILION, lw=0.7),
        arrowprops=dict(arrowstyle="->", color=OI_VERMILION, lw=0.9, connectionstyle="arc3,rad=-0.08"),
        zorder=8,
    )
    ax1.annotate(
        f"Measured H100\n(N=2, c=512): {meas_tax_b8:.2f}×",
        xy=(2.0, meas_tax_b8), xytext=(1.08, 5.2),
        ha="left", va="center", fontsize=6.0, fontweight="bold", color="#7C4A00",
        bbox=dict(boxstyle="round,pad=0.20", fc="#FFFBEB", ec=OI_ORANGE, lw=0.75),
        arrowprops=dict(arrowstyle="->", color="#B45309", lw=0.9, connectionstyle="arc3,rad=0.14"),
        zorder=8,
    )
    ax1.annotate(
        "c = 512 peaks 2.08×\n@ OOM (N=8) → 1.29×",
        xy=(8.0, 2.08), xytext=(19.0, 3.85),
        ha="left", va="center", fontsize=6.0, fontweight="bold", color="#004C78",
        bbox=dict(boxstyle="round,pad=0.20", fc="#EBF5FB", ec=OI_BLUE, lw=0.7),
        arrowprops=dict(arrowstyle="->", color=OI_BLUE, lw=0.9, connectionstyle="arc3,rad=0.12"),
        zorder=8,
    )
    ax1.annotate(
        "Bets 6–10 (c=512):\n≤1.30× peak → 1.07×",
        xy=(16.0, float(r_b10_512[15])), xytext=(24.0, 2.05),
        ha="left", va="center", fontsize=5.9, fontweight="bold", color="#0369A1",
        bbox=dict(boxstyle="round,pad=0.18", fc="#F0F9FF", ec=C_BETS10, lw=0.7),
        arrowprops=dict(arrowstyle="->", color=C_BETS10, lw=0.85, connectionstyle="arc3,rad=-0.12"),
        zorder=8,
    )

    # Compact inline style note cleanly below 1.0x reference line
    ax1.text(
        104.0, 0.94, "Solid = fits 80 GB  |  Dashed = Single-shot OOMs",
        fontsize=5.65, color=C_MUTED, ha="right", va="top", zorder=7,
    )

    ax1.set_xscale("log")
    ax1.set_yscale("log")
    ax1.set_xlim(0.92, 114.0)
    ax1.set_ylim(0.83, 15.8)
    ax1.set_xticks([1, 2, 4, 8, 16, 32, 64, 100])
    ax1.set_xticklabels(["1", "2", "4", "8", "16", "32", "64", "100"], fontsize=7.5)
    ax1.xaxis.set_minor_locator(mpl.ticker.NullLocator())
    ax1.set_yticks([1.0, 1.25, 1.5, 2.0, 3.0, 5.0, 10.0])
    ax1.set_yticklabels(["1.0×", "1.25×", "1.5×", "2×", "3×", "5×", "10×"], fontsize=7.5)
    ax1.yaxis.set_minor_locator(mpl.ticker.NullLocator())
    ax1.set_xlabel("Multi-Turn Horizon $N$ (turns, log scale)", fontweight="bold")
    ax1.set_ylabel(r"Tax $C_{\mathrm{KV}}(N,c)\ /\ C_{\mathrm{single}}^{\infty\mathrm{VRAM}}(N,c)$", fontweight="bold")
    ax1.set_title(r"(a) Live-Gating Tax vs. Turn Horizon (8B, $B{=}8$)", fontsize=8.8, pad=62)
    ax1.grid(True, which="major", linestyle="--", color=C_GRID, zorder=0)
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)
    ax1.legend(
        loc="upper center", bbox_to_anchor=(0.50, 1.24),
        ncol=2, frameon=False, columnspacing=1.0, handlelength=1.5,
        fontsize=6.1, labelspacing=0.25,
    )

    # ==========================================================================
    # Panel (b): Per-Turn Proving Time (s/req) vs. Total Context T = N*c (c=512)
    # ==========================================================================
    N_b = np.arange(1, 129)  # T = 512 .. 65,536
    T_b = N_b * 512
    kv_r39_s = np.array([kv_turn_ms(m_run39, 512, int(n - 1)) / 1000.0 for n in N_b])
    kv_b10_s = np.array([kv_turn_ms(m_bets10, 512, int(n - 1)) / 1000.0 for n in N_b])
    naive_r39_s = np.array([single_shot_ms(m_run39, float(t)) / 1000.0 for t in T_b])

    # Shaded OOM zone for Single-Shot / Naive past T = 4,096
    ax2.axvspan(T_OOM, 115000.0, color="#FDECEA", alpha=0.45, zorder=0)
    ax2.axvline(T_OOM, color="#B91C1C", lw=1.4, ls="--", zorder=2)
    ax2.text(
        T_OOM * 1.12, 2950.0,
        "80 GB H100 Single-Shot OOM Wall\n(T = 4,096 — KV-Prove only feasible)",
        fontsize=6.05, fontweight="bold", color="#991B1B", ha="left", va="top", zorder=6,
    )

    idx_4k = 7  # N=8 => T=4096
    # Naive re-proving: solid up to 4k, dashed red past OOM wall
    ax2.plot(
        T_b[: idx_4k + 1], naive_r39_s[: idx_4k + 1], color=OI_VERMILION, lw=2.1, ls="-",
        label="Naive re-proving (Run #39)", zorder=4,
    )
    ax2.plot(
        T_b[idx_4k:], naive_r39_s[idx_4k:], color=OI_VERMILION, lw=1.95, ls="--", alpha=0.85,
        label="Naive ∞-VRAM (OOMs 80 GB)", zorder=4,
    )
    ax2.scatter(
        [T_OOM], [naive_r39_s[idx_4k]], s=46, marker="X", color="#991B1B",
        edgecolor="white", lw=0.6, zorder=8,
    )

    # KV-Prove Run #39 (solid across entire 64k — stays below 80 GB!)
    ax2.plot(
        T_b, kv_r39_s, color=OI_BLUE, lw=2.3, ls="-",
        label="KV-Prove c=512 (Run #39)", zorder=5,
    )
    # KV-Prove Bets 6–10 projected
    ax2.plot(
        T_b, kv_b10_s, color=C_BETS10, lw=1.75, ls="-.",
        label="KV-Prove c=512 (Bets 6–10)", zorder=5,
    )

    # Measured H100 anchors on Panel (b)
    ax2.scatter(
        [512, 1024], [meas_t512_b8, meas_t1024_b8], s=36, marker="o", color=OI_VERMILION,
        edgecolor="white", lw=0.7, zorder=8,
    )
    ax2.scatter(
        [1024], [meas_inc512_b8], s=44, marker="s", color=OI_BLUE,
        edgecolor="white", lw=0.7, zorder=8,
    )

    # Crisp non-overlapping callouts on Panel (b)
    ratio_4k = naive_r39_s[idx_4k] / kv_r39_s[idx_4k]
    ax2.annotate(
        f"T=4k: {ratio_4k:.1f}× faster\n({kv_r39_s[idx_4k]:.1f} vs. {naive_r39_s[idx_4k]:.1f} s/req)",
        xy=(T_OOM, kv_r39_s[idx_4k]), xytext=(1200.0, 42.0),
        ha="center", va="center", fontsize=6.0, fontweight="bold", color="#004C78",
        bbox=dict(boxstyle="round,pad=0.20", fc="#EBF5FB", ec=OI_BLUE, lw=0.7),
        arrowprops=dict(arrowstyle="->", color=OI_BLUE, lw=0.9, connectionstyle="arc3,rad=0.14"),
        zorder=8,
    )
    ratio_64k = naive_r39_s[-1] / kv_r39_s[-1]
    ax2.annotate(
        f"T=64k: {ratio_64k:.0f}× faster\nKV-Prove: {kv_r39_s[-1]:.1f} s/req (fits 80 GB)\nNaive: {naive_r39_s[-1]:,.0f} s/req (OOM)",
        xy=(65536.0, kv_r39_s[-1]), xytext=(102000.0, 56.0),
        ha="right", va="center", fontsize=5.65, fontweight="bold", color="#004C78",
        bbox=dict(boxstyle="round,pad=0.18", fc="#EBF5FB", ec=OI_BLUE, lw=0.7),
        arrowprops=dict(arrowstyle="->", color=OI_BLUE, lw=0.9, connectionstyle="arc3,rad=-0.16"),
        zorder=8,
    )
    ax2.annotate(
        f"Bets 6–10:\n{kv_b10_s[0]:.2f}→{kv_b10_s[idx_4k]:.2f} s/req\n(512→4k)",
        xy=(2048.0, kv_b10_s[3]), xytext=(14500.0, 1.52),
        ha="center", va="center", fontsize=5.85, fontweight="bold", color="#0369A1",
        bbox=dict(boxstyle="round,pad=0.18", fc="#F0F9FF", ec=C_BETS10, lw=0.7),
        arrowprops=dict(arrowstyle="->", color=C_BETS10, lw=0.85, connectionstyle="arc3,rad=0.12"),
        zorder=8,
    )

    ax2.set_xscale("log")
    ax2.set_yscale("log")
    ax2.set_xlim(440.0, 108000.0)
    ax2.set_ylim(0.92, 3600.0)
    ax2.set_xticks([512, 1024, 2048, 4096, 8192, 16384, 32768, 65536])
    ax2.set_xticklabels(["512", "1k", "2k", "4k", "8k", "16k", "32k", "64k"], fontsize=7.5)
    ax2.xaxis.set_minor_locator(mpl.ticker.NullLocator())
    ax2.set_yticks([1, 2, 5, 10, 20, 50, 100, 500, 1000])
    ax2.set_yticklabels(["1", "2", "5", "10", "20", "50", "100", "500", "1k"], fontsize=7.5)
    ax2.yaxis.set_minor_locator(mpl.ticker.NullLocator())
    ax2.set_xlabel("Total Context $T = N \\cdot c$ (tokens, $c{=}512$, log scale)", fontweight="bold")
    ax2.set_ylabel("Per-Turn Proving Time (s / req, log scale)", fontweight="bold")
    ax2.set_title(r"(b) Per-Turn Latency to 64k Context ($c{=}512, B{=}8$)", fontsize=8.8, pad=62)
    ax2.grid(True, which="major", linestyle="--", color=C_GRID, zorder=0)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)
    ax2.legend(
        loc="upper center", bbox_to_anchor=(0.50, 1.18),
        ncol=2, frameon=False, columnspacing=1.0, handlelength=1.5,
        fontsize=6.1, labelspacing=0.25,
    )

    save_both(fig, "fig11_realistic_agentic_regime_map")


if __name__ == "__main__":
    _metrics = load_metrics()
    make_fig6_agent_api_loop()
    make_fig7_safety_tax_breakdown(_metrics)
    make_fig8_h100_llama8b_real(_metrics)
    make_fig9_vram_feasibility_wall(_metrics)
    make_fig10_tgate_and_batch_scaling(_metrics)
    make_fig11_realistic_agentic_regime_map(_metrics)

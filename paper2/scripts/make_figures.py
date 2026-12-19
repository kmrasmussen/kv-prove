#!/usr/bin/env python3
"""Figures for paper2, in the visual style of the first paper (figures/generate_page1_hero.py there).

Inputs (never typed by hand):
  generated_metrics.json            MEASURED toy values, from data/raw_logs/ via scripts/sync_metrics.py
  data/costmodel/projection.json    PROJECTION, from the cost model (costmodel/project.py)

Measured data are drawn solid with markers; projections are drawn dashed, in their own panels, and say so.
The three regimes are always named: post-hoc single-shot, naive re-proving, incremental.

Per-turn projection curves: if a projection result carries per-turn arrays under levels[lvl]["per_turn"]
(keys "incremental", "naive", each a list over turns), they are used as given. Otherwise they are computed from
the result's unit costs with the cost model's formulas (the same ones its Lean module states), with F = 0
(cross-session batching) and the per-commitment term g*(t-1) (no merges). Re-run after the cost model changes.

Output: figures/fig_hero.pdf, fig_tax.pdf, fig_stages.pdf, fig_latency.pdf (+ .png)
"""
import json
from pathlib import Path

import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

PAPER = Path(__file__).resolve().parent.parent
FIG = PAPER / "figures"
M = json.loads((PAPER / "generated_metrics.json").read_text())
PROJ = json.loads((PAPER / "data/costmodel/projection.json").read_text())
ASSUMED_LINK_MBIT = 100  # an assumption, stated in the latency figure's caption

mpl.rcParams.update({
    "font.family": "sans-serif", "font.sans-serif": ["Helvetica", "DejaVu Sans", "Arial"],
    "font.size": 8.5, "axes.titlesize": 9.0, "axes.titleweight": "bold", "axes.labelsize": 8.5,
    "axes.edgecolor": "#cbd5e1", "axes.linewidth": 0.85, "xtick.labelsize": 7.6, "ytick.labelsize": 7.6,
    "xtick.color": "#334155", "ytick.color": "#334155", "text.color": "#0f172a", "axes.labelcolor": "#1e293b",
    "legend.fontsize": 7.3, "pdf.fonttype": 42, "ps.fonttype": 42,
})
C_INC, C_NAIVE, C_POST, C_GRID = "#2563eb", "#dc2626", "#64748b", "#94a3b8"
NAME = {"inc": "incremental", "naive": "naive re-proving", "post": "post-hoc single-shot"}
W = 5.5  # ICLR text width, inches


def style(ax):
    for side in ("top", "right"):
        ax.spines[side].set_visible(False)
    ax.tick_params(length=3, width=0.8, color="#cbd5e1")
    ax.grid(True, axis="y", lw=0.65, color=C_GRID, alpha=0.25, zorder=0)


def m(key):
    return M[key]["value"]


def save(fig, name):
    for ext in ("pdf", "png"):
        fig.savefig(FIG / f"{name}.{ext}", dpi=250, bbox_inches="tight", pad_inches=0.06)
    plt.close(fig)


# ---- measured toy data ------------------------------------------------------------------------------------------
WORDS = ["One", "Two"]  # turn 3's timings are void: it overlapped another job on the host
inc_turn = [m(f"mIncEtoE{w}") for w in WORDS]                      # per turn, end to end: witness + KV setup/tie + batch
plain = [m(f"mPlainProve{w}") for w in WORDS if f"mPlainProve{w}" in M]  # plain FP2 on turns 1..t
inc_cum = np.cumsum(inc_turn)
naive_cum = np.cumsum(plain)            # naive re-proving: turn t proves the joined text 1..t
post_cum = np.array(plain)              # post-hoc single-shot of an N-turn session = plain FP2 on turns 1..N


# ---- projection --------------------------------------------------------------------------------------------------
# The cost model's own per-turn functions, pinned beside its JSON (data/costmodel/model.py, see SOURCE.txt).
import importlib.util
_spec = importlib.util.spec_from_file_location("costmodel_model", PAPER / "data/costmodel/model.py")
import sys
CM = importlib.util.module_from_spec(_spec); sys.modules["costmodel_model"] = CM; _spec.loader.exec_module(CM)

# Turn lengths of the cost model's scenarios (costmodel/project.py SCENARIOS).
SCENARIOS = {"A": [1000] * 100, "B": [2000] * 100, "C": [20000] + [800] * 99}


def series(result, lvl):
    """Per-turn H100-seconds under cross-session batching (F = 0): incremental with merging (headline),
    incremental without merging (ablation), naive re-proving; and cumulative post-hoc single-shot of the first N turns."""
    c = SCENARIOS[result["scenario"][0]]
    u = CM.Units(F=0.0, **result["levels"][lvl]["units"])
    N = len(c)
    inc_m = np.array([CM.inc_m_turn(u, c, t) for t in range(N)])
    inc_nm = np.array([CM.inc_turn(u, c, t) for t in range(N)])
    naive = np.array([CM.reprove_turn(u, c, t) for t in range(N)])
    post = np.array([CM.post_hoc(u, c[:n]) for n in range(1, N + 1)])
    return inc_m, inc_nm, naive, post


def result(spec, letter):
    return next(r for r in PROJ["results"] if r["spec"] == spec and r["scenario"].startswith(letter))


RA = result("fastest", "A")
H = 3600.0


def hero():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(W, 2.35), gridspec_kw={"wspace": 0.62})
    # (a) PROJECTION, cumulative, dashed
    style(ax1)
    inc, _, naive, post = series(RA, "central")
    lo = series(RA, "low")[0]
    hi = series(RA, "high")[0]
    N = np.arange(1, len(inc) + 1)
    ax1.fill_between(N, np.cumsum(lo) / H, np.cumsum(hi) / H, color=C_INC, alpha=0.12, lw=0, zorder=2)
    ax1.plot(N, np.cumsum(naive) / H, color=C_NAIVE, lw=1.9, ls="--", zorder=4)
    ax1.plot(N, np.cumsum(inc) / H, color=C_INC, lw=2.1, ls="--", zorder=5)
    ax1.plot(N, post / H, color=C_POST, lw=1.6, ls=":", zorder=4)
    ax1.set_yscale("log")
    ax1.text(101, np.cumsum(naive)[-1] / H, "naive\nre-proving", color=C_NAIVE, fontsize=7, va="center")
    ax1.text(101, np.cumsum(inc)[-1] / H * 1.5, NAME["inc"], color=C_INC, fontsize=7, va="center")
    ax1.text(101, post[-1] / H / 1.6, "post-hoc\nsingle-shot", color=C_POST, fontsize=7, va="center")
    ax1.set_xlim(1, 100); ax1.set_xticks([1, 25, 50, 75, 100]); ax1.set_xlabel("turns N (1,000 tokens each)"); ax1.set_ylabel("cumulative H100-hours")
    ax1.set_title("(a) Projection (Maverick)", loc="left")
    # (b) MEASURED toy, cumulative, solid with markers
    style(ax2)
    ax2.plot(range(1, len(inc_cum) + 1), inc_cum, color=C_INC, lw=2.1, marker="o", ms=4.5, zorder=5)
    ax2.plot(range(1, len(naive_cum) + 1), naive_cum, color=C_NAIVE, lw=1.9, marker="s", ms=4, zorder=4)
    ax2.plot(range(1, len(post_cum) + 1), post_cum, color=C_POST, lw=1.6, marker="D", ms=3.8, zorder=4)
    ax2.text(2.1, inc_cum[-1], NAME["inc"], color=C_INC, fontsize=7, va="center")
    ax2.text(2.1, naive_cum[-1], NAME["naive"], color=C_NAIVE, fontsize=7, va="center", ha="left")
    ax2.text(2.1, post_cum[-1] - 18, "post-hoc\nsingle-shot", color=C_POST, fontsize=7, va="top", ha="left")
    ax2.set_xlim(0.7, 3.2); ax2.set_xticks([1, 2]); ax2.set_ylim(0, max(inc_cum) * 1.15)
    ax2.set_xlabel("turns N (61 tokens each)"); ax2.set_ylabel("cumulative prover time (s)")
    ax2.set_title("(b) Measured (toy, CPU)", loc="left")
    save(fig, "fig_hero")


def tax():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(W, 2.3), gridspec_kw={"wspace": 0.38})
    style(ax1)
    inc, _, naive, _ = series(RA, "central")
    lo = series(RA, "low")[0]
    hi = series(RA, "high")[0]
    t = np.arange(1, len(inc) + 1)
    ax1.fill_between(t, lo, hi, color=C_INC, alpha=0.12, lw=0)
    ax1.plot(t, naive, color=C_NAIVE, lw=1.9, ls="--")
    ax1.plot(t, inc, color=C_INC, lw=2.1, ls="--")
    ax1.set_yscale("log")
    ax1.text(55, naive[54] * 1.6, NAME["naive"], color=C_NAIVE, fontsize=7, ha="right", va="bottom")
    ax1.text(100, inc[-1] / 1.6, NAME["inc"], color=C_INC, fontsize=7, ha="right", va="top")
    ax1.set_xlim(1, 100); ax1.set_xlabel("turn t (1,000 tokens each)"); ax1.set_ylabel("H100-seconds, per turn")
    ax1.set_title("(a) Projection: per turn", loc="left")
    style(ax2)
    for lvl, ls, lw in (("low", ":", 1.4), ("central", "--", 2.1), ("high", "-.", 1.4)):
        i, nm, _, p = series(RA, lvl)
        taxv = np.cumsum(i) / p
        ax2.plot(t, taxv, color=C_INC, lw=lw, ls=ls)
        ax2.text(101, taxv[-1], f"{lvl} {taxv[-1]:.2f}x", color="#1e293b", fontsize=6.6, va="center")
        if lvl == "high":
            tnm = np.cumsum(nm) / p
            ax2.plot(t, tnm, color=C_POST, lw=1.2, ls="-.")
            ax2.text(101, tnm[-1], f"high, no merge\n{tnm[-1]:.1f}x (ablation)", color=C_POST, fontsize=6.6, va="center")
    ax2.axhline(1, color=C_POST, lw=0.9)
    ax2.set_yscale("log"); ax2.set_xlim(1, 100)
    ax2.set_xlabel("turns N"); ax2.set_ylabel("incremental / post-hoc single-shot")
    ax2.set_title("(b) Projection: cumulative tax", loc="left")
    save(fig, "fig_tax")


def stages():
    fig, ax = plt.subplots(figsize=(W, 1.75))
    style(ax); ax.grid(True, axis="x", lw=0.65, color=C_GRID, alpha=0.25); ax.grid(False, axis="y")
    parts = [("witness run", "mIncWitness", "#93c5fd"), ("KV commit + tie", "mIncCommitKv", "#1e3a8a"),
             ("batch proof", "mIncProve", C_INC), ("client check", "mIncVerify", "#0f172a")]
    rows = []
    for k, w in enumerate(WORDS):
        rows.append((f"incremental, turn {k + 1}", [(n, m(f"{key}{w}"), col) for n, key, col in parts]))
    for k, w in enumerate(WORDS):
        if f"mPlainProve{w}" in M:
            rows.append((f"naive re-proving, turn {k + 1}", [("batch proof", m(f"mPlainProve{w}"), C_NAIVE),
                                                              ("client check", m(f"mPlainVerify{w}"), "#0f172a")]))
    for y, (label, segs) in enumerate(reversed(rows)):
        x = 0
        for n, v, col in segs:
            ax.barh(y, v, left=x, color=col, edgecolor="white", lw=1, height=0.62)
            x += v
    ax.set_yticks(range(len(rows))); ax.set_yticklabels([r[0] for r in reversed(rows)], fontsize=7.2)
    ax.set_xlabel("seconds (measured, single runs)")
    from matplotlib.patches import Patch
    ax.legend(handles=[Patch(color=c, label=n) for n, _, c in parts] + [Patch(color=C_NAIVE, label="batch proof (naive)")],
              ncol=5, frameon=False, fontsize=6.6, loc="lower center", bbox_to_anchor=(0.45, 1.0), handlelength=1.0)
    save(fig, "fig_stages")


def latency():
    fig, ax = plt.subplots(figsize=(W * 0.62, 1.9))
    style(ax)
    for k, w in enumerate(WORDS):
        prove = m(f"mIncWitness{w}") + m(f"mIncCommitKv{w}") + m(f"mIncProve{w}")
        verify = m(f"mIncVerify{w}")
        mb = m(f"mIncProof{w}") + m(f"mIncTie{w}") / 1000
        transfer = mb * 8 / ASSUMED_LINK_MBIT
        x = k + 1
        ax.bar(x, prove, color=C_INC, width=0.55, edgecolor="white")
        ax.bar(x, verify, bottom=prove, color="#0f172a", width=0.55, edgecolor="white")
        ax.bar(x, transfer, bottom=prove + verify, color=C_POST, width=0.55, edgecolor="white")
        ax.text(x, prove + verify + transfer + 6, f"{prove + verify + transfer:.0f} s\n(verify {verify:.1f} s,\ntransfer {transfer:.2f} s)", ha="center", va="bottom", fontsize=6.4)
    from matplotlib.patches import Patch
    ax.legend(handles=[Patch(color=C_INC, label="prove (witness, commit, batch)"), Patch(color="#0f172a", label="verify"),
                       Patch(color=C_POST, label=f"transfer at {ASSUMED_LINK_MBIT} Mbit/s (assumed)")],
              frameon=False, fontsize=6.6, loc="upper left", bbox_to_anchor=(1.0, 1.0))
    ax.set_xticks([1, 2]); ax.set_xlabel("turn"); ax.set_ylabel("seconds before the action")
    ax.set_ylim(0, 520)
    ax.set_title("Measured: toy, CPU, per turn", loc="left")
    save(fig, "fig_latency")




def _check():
    """The per-turn series must reproduce the cost model's own cumulative totals."""
    for r in PROJ["results"]:
        for lvl in ("low", "central", "high"):
            inc_m, inc_nm, naive, post = series(r, lvl)
            v = r["levels"][lvl]
            for got, want in ((inc_m.sum(), v["inc_m_cum"]), (inc_nm.sum(), v["inc_nomerge_cum"]),
                              (naive.sum(), v["reprove_cum"]), (post[-1], v["posthoc_cum"])):
                assert abs(got - want) <= 1e-6 * want, (r["scenario"], lvl, got, want)


_check()


if __name__ == "__main__":
    FIG.mkdir(exist_ok=True)
    hero(); tax(); stages(); latency()
    print("figures written")

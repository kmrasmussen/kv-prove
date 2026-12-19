#!/usr/bin/env python3
"""Front-page figure. (a) MODEL: proved attention per session (closed forms of the cost model).
(b) MEASURED: per-turn prove times, read from generated_metrics.json (itself generated from raw logs)."""
import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

PAPER = Path(__file__).resolve().parent.parent
M = json.loads((PAPER / "generated_metrics.json").read_text())
INC, RE = "#2a78d6", "#eb6834"
INK, MUTED, GRID = "#222222", "#666666", "#e6e6e3"
plt.rcParams.update({"font.family": "serif", "font.size": 8.5, "axes.edgecolor": MUTED, "axes.labelcolor": INK,
                     "xtick.color": MUTED, "ytick.color": MUTED, "axes.spines.top": False, "axes.spines.right": False})

fig, (ax, bx) = plt.subplots(1, 2, figsize=(6.9, 2.35), gridspec_kw={"width_ratios": [1.15, 1]})

# (a) MODEL, units of c^2 pairs; triangles counted as n^2/2 (exact forms differ by O(1/c))
N = list(range(1, 101))
re = [n * (n + 1) * (2 * n + 1) / 12 for n in N]
inc = [n * n / 2 for n in N]
ax.plot(N, re, color=RE, lw=2, label="naive re-proving")
ax.plot(N, inc, color=INC, lw=2, label="incremental = post-hoc single-shot")
ax.set_yscale("log"); ax.set_xlabel("turns $N$"); ax.set_ylabel(r"attention pairs / $c^2$")
ax.grid(axis="y", color=GRID, lw=0.6); ax.set_axisbelow(True)
ax.text(100, re[-1], " naive\n re-proving", color=INK, va="center", ha="left", fontsize=7.5)
ax.text(100, inc[-1], " incremental =\n post-hoc\n single-shot", color=INK, va="center", ha="left", fontsize=7.5)
for n in (100,):
    r = (n + 1) * (2 * n + 1) / (6 * n)
    ax.annotate(f"{r:.1f}$\\times$", (n, (re[n - 1] * inc[n - 1]) ** 0.5), color=MUTED, fontsize=7, ha="right", va="center")
ax.set_xlim(1, 100); ax.set_title("(a) MODEL: proved attention per session", fontsize=8.5, loc="left", color=INK)

# (b) MEASURED
words = ["One", "Two", "Three"]
w = 0.36
for i, wd in enumerate(words):
    t = i + 1
    v = M[f"mIncProve{wd}"]["value"]
    bx.bar(t - w / 2 - 0.01, v, w, color=INC, edgecolor="white", linewidth=1)
    key = f"mPlainProve{wd}"
    if key in M:
        bx.bar(t + w / 2 + 0.01, M[key]["value"], w, color=RE, edgecolor="white", linewidth=1)
    else:
        bx.text(t + w / 2, 8, "not run", rotation=90, ha="center", va="bottom", color=MUTED, fontsize=7)
bx.set_xticks([1, 2, 3]); bx.set_xlabel("turn"); bx.set_ylabel("prove time per turn (s)")
bx.grid(axis="y", color=GRID, lw=0.6); bx.set_axisbelow(True)
from matplotlib.patches import Patch
bx.legend(handles=[Patch(color=INC, label="incremental"), Patch(color=RE, label="naive re-proving")],
          frameon=False, fontsize=7, loc="upper left")
bx.set_ylim(0, 260)
bx.set_title("(b) MEASURED: toy session, CPU", fontsize=8.5, loc="left", color=INK)
fig.tight_layout(w_pad=2.5)
fig.savefig(PAPER / "figures/fig_front.pdf"); fig.savefig(PAPER / "figures/fig_front.png", dpi=200)

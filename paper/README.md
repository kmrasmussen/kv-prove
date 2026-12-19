# KV-Prove Paper

- **[`main.pdf`](main.pdf)** — Compiled KV-Prove paper PDF.
- **[`main.tex`](main.tex)** — LaTeX source (`sections/`, `figures/`, `references.bib`, `Makefile`).
- **Metric Provenance Audit:** Run `python3 paper/scripts/sync_metrics.py --check` from the repository root to verify all 235 metrics and LaTeX macros directly against bundled raw logs (`paper/data/raw_logs/`) and `kv-prove/KVProve/CostModel.lean`.

*(Upstream FlashProve v1's original `paper/paper.pdf` is available at [anthropics/FlashProve](https://github.com/anthropics/FlashProve/blob/main/paper/paper.pdf).)*

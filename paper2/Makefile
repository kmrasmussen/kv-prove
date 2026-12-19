# paper2: KV-Prove on FlashProve 2
TEXBIN ?= /home/kasper/.cache/kv-prove-texlive/bin
PY_MPL = nix shell --impure --expr 'with import <nixpkgs> {}; python3.withPackages (p: [ p.matplotlib ])' --command python3

.PHONY: all metrics figures pdf
all: metrics figures pdf
metrics:
	python3 scripts/sync_metrics.py
figures: metrics
	$(PY_MPL) scripts/make_figures.py
pdf:
	$(TEXBIN)/pdflatex -interaction=nonstopmode main >/dev/null
	$(TEXBIN)/bibtex main
	$(TEXBIN)/pdflatex -interaction=nonstopmode main >/dev/null
	$(TEXBIN)/pdflatex -interaction=nonstopmode -halt-on-error main > build.log

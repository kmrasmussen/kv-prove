# Evidence ledger

Every number the paper may use, derived mechanically from raw files. No number is hand-typed.

- `raw/`: small raw files (times/series jsonl, summary tables, verdict files, Lean logs, the PR #42 projection, post-run diagnoses), copied by `snapshot.py`. `raw/SOURCES.json` gives each file's origin (path, or branch and commit), the sha256 of the original and of the copy, and every scrub applied (pod hostname, host names, home paths). It also records the cross-check of the H100 pod pull against Gemini's mirror. No key files are copied.
- `extract.py` (stdlib only) reads only `raw/` and `docs/project/{VERDICT,SKEPTIC}-2026-12-19.md`, and writes `metrics.json` and `CLAIMS.md`. Two runs give byte-identical output.
- `metrics.json`: one record per number, with name, value, unit, regime, scope (per_turn / cumulative / ...), kind (measured / planning-proxy / model / projection / diagnosis), n, keys, security, build, host, contended and source (file plus line or key; derived records list their inputs and formula).
- `CLAIMS.md`: the comparisons, the claims marked VERIFIED, UNVERIFIED or CONTRADICTED, and the open limits quoted verbatim. Every number in it carries its record id, and `extract.py` fails if CLAIMS.md holds a number that is not the rendering of a record.

Rules for anyone writing from this ledger:
1. Quote a number only with its record id, and keep its labels: n, contended, toy security, measured or not.
2. Name the regimes (post-hoc single-shot, naive re-proving, incremental); never number them.
3. A `diagnosis` record attributes a measured time or verdict to its causes after the run. It is not an on-pod timer and not a measured fix.
4. Do not edit `CLAIMS.md` or `metrics.json` by hand. To update, run `python3 ledger/snapshot.py` (lead host only, reads the raw evidence folders), then `python3 ledger/extract.py`, and commit both.

Snapshot state: H100 session 1 was still running when this snapshot was taken (incremental lane up to b5). The longer of the two copies is used only when the shorter one is an exact byte prefix of it (see `mirror_check` in `raw/SOURCES.json`).

# Spike data (MEASUREMENT, toy, read-only copy)

Copied 2026-12-19 from the FP2 spike host (`~/fp2-spike/out/`), read only; no prover was run
for this lane. Files: `s1/`, `s2/` (`times.jsonl`, `session.json`), and the run logs `*.log`.

- Toy model: L=4, d=640, q width 512, k/v width 256 per layer, vocab 5120; 2 cards x 2 slots x
  64 positions; the session's request in (card 0, slot 0), the rest filler.
- Prover: CPU (`cpu/prove`, x86 ThinkPad); another agent's jobs may have run alongside, so
  wall times carry host noise.
- s1: incremental turns 1–2 (c=64; turn 2's first verify was a spike bug, re-verified YES),
  plain re-proving of 1 and 2 turns. s2: incremental turns 1–3 (c=61), plain 1 and 2, tamper
  tests (all rejected). `docs/spike/S1-results.md` did not exist on the host at copy time.

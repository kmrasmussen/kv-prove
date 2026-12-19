Provenance re-run (lead request): eq.py compare on the EXISTING real-key outputs, no proving, from a clean checkout.
Checkout: git worktree add --detach of fix/row0-rk at 971d2d6e (eq.py with rows= declarations and eq-declared.txt
committed there); git status --porcelain empty before and after. Every report records
commit 971d2d6e7884917727c0a23bb25e6b840e80aba5, dirty false, source git.
Inputs, copied read-only from the x86 host to a scratch dir on the lead host: per session times.jsonl,
client/session.json and provider/<sid>/{t2,t3,plain2,plain3}/plan; each plan/0/weights (absolute symlinks on the host)
replaced by its dereferenced copy without kv* stacks, requests and tapes (what eq.py weight_files reads).
r0 = row0 run (out/r0, sid 4cb0f0e267375b3f); h2b = HOUR-2 run without row0 (out/h2b, sid eb411c9dd512a415), the
negative control. Command: python3 spike/eq.py compare --out <session> --t T --turns spike/turns/legacy.json --report <dir>
  r0  t=2: EQ RESULT session=legacy t=2 keys=real: ALL BIT-EQUAL (86/86 mandatory, 54/54 other equal; rows 0..63; safeguard 0/1 equal, not counted)  exit 0
  r0  t=3: EQ RESULT session=legacy t=3 keys=real: ALL BIT-EQUAL (86/86 mandatory, 54/54 other equal; rows 0..63; safeguard 0/1 equal, not counted)  exit 0
  h2b t=2: EQ RESULT session=legacy t=2 keys=real: DIFFERENT (18/86 mandatory, 21/54 other equal; rows 0..63; safeguard 0/1 equal, not counted)  exit 1
  h2b t=3: EQ RESULT session=legacy t=3 keys=real: DIFFERENT (18/86 mandatory, 21/54 other equal; rows 0..63; safeguard 0/1 equal, not counted)  exit 1
weights_sha256 (all four): 6f7960b3c2968b96...; see report.json.

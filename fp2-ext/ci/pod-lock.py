#!/usr/bin/env python3
"""CI: the pod's Python lock = upstream requirements.txt with the pins of fp2-ext/python/overrides.txt swapped in.

    python3 fp2-ext/ci/pod-lock.py REQUIREMENTS OVERRIDES OUT
"""
import re, sys

name = lambda l: (m := re.match(r"^([A-Za-z0-9_.\-]+)==", l)) and m[1].lower().replace("_", "-")
req, ovr, out = sys.argv[1:4]
over = {name(l): l.strip() for l in open(ovr) if name(l)}
lines, used = [], set()
for l in open(req):
    n = name(l)
    if n in over:
        lines.append(f"{over[n]}    # fp2-ext/python/overrides.txt; upstream: {l.split()[0]}\n"); used.add(n)
    else:
        lines.append(l)
if set(over) - used:
    sys.exit(f"overrides without an upstream line: {sorted(set(over) - used)}")
open(out, "w").write("# The pod's lock: FlashProve 2's requirements.txt with fp2-ext/python/overrides.txt applied.\n"
                     "# pip install --require-hashes --only-binary=:all: -r requirements-pod.txt\n" + "".join(lines))
print(f"{out}: {len(over)} override(s): {', '.join(sorted(used))}")

#!/bin/sh
# The CPU prover without the shared-host lock (the pod has no other agents): stamps $PROVE_STAMP like spike/prove.sh,
# niced, so EQ's replay passes run in parallel on the pod's spare cores. Set by eqhook.py as session.py's PROVER.
if [ -n "$PROVE_STAMP" ]; then date +%s.%N > "$PROVE_STAMP"; fi
exec nice -n 10 "$S1_TREE/cpu/prove" "$@"

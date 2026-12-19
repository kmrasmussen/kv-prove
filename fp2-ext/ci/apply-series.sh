#!/usr/bin/env bash
# CI: applies a patch series (fp2-ext/patches/NAME) to a checkout of upstream FlashProve 2 and proves the result.
#   fp2-ext/ci/apply-series.sh SERIES_DIR FP2_DIR
# Checks the patches against SERIES_DIR/SHA256SUMS, that FP2_DIR's HEAD is SERIES' upstream, applies them with git am,
# and checks that the result's tree is SERIES' tree (the source branch's tree when make-patches.sh ran).
set -euo pipefail
SERIES=$(cd "$1" && pwd); FP2=$2
get() { sed -n "s/^$1=//p" "$SERIES/SERIES"; }
(cd "$SERIES" && sha256sum --quiet -c SHA256SUMS)
[ "$(ls "$SERIES"/*.patch | wc -l)" = "$(get patches)" ] || { echo "patch count differs from SERIES" >&2; exit 1; }
[ "$(git -C "$FP2" rev-parse HEAD)" = "$(get upstream)" ] || { echo "FP2_DIR is not at upstream $(get upstream)" >&2; exit 1; }
GIT_COMMITTER_NAME=fp2-ext GIT_COMMITTER_EMAIL=fp2-ext@localhost GIT_AUTHOR_NAME=fp2-ext GIT_AUTHOR_EMAIL=fp2-ext@localhost \
  git -C "$FP2" am -q --keep-cr --whitespace=nowarn --committer-date-is-author-date "$SERIES"/*.patch
got=$(git -C "$FP2" rev-parse 'HEAD^{tree}')
[ "$got" = "$(get tree)" ] || { echo "series gives tree $got, SERIES says $(get tree)" >&2; exit 1; }
echo "applied $(get patches) patches onto $(get upstream); tree $got matches $(get source_branch) @ $(get source_commit)"

#!/usr/bin/env bash
# CI: packs built files of a FlashProve 2 tree into one artifact folder.
#   fp2-ext/ci/stage.sh NAME FP2_DIR OUT_DIR PATH...      (PATHs relative to FP2_DIR; folders are taken whole)
# OUT_DIR/NAME.tar.gz holds the PATHs at their places in the tree (modes and times kept, so it unpacks over a source
# tree), OUT_DIR/NAME.files.sha256 the sha256 of every file inside, OUT_DIR/BUILD-INFO.json what built it (from
# $BUILD_INFO_JSON, a JSON object the job assembles), and OUT_DIR/SHA256SUMS the sums of the files in OUT_DIR.
set -euo pipefail
NAME=$1 FP2=$2 OUT=$3; shift 3
mkdir -p "$OUT"; OUT=$(cd "$OUT" && pwd)
(cd "$FP2" && for p in "$@"; do [ -e "$p" ] || { echo "missing: $p" >&2; exit 1; }; done
  find "$@" -type f | LC_ALL=C sort > "$OUT/.list"
  xargs -d '\n' sha256sum < "$OUT/.list" > "$OUT/$NAME.files.sha256"
  tar --owner=0 --group=0 --numeric-owner -czf "$OUT/$NAME.tar.gz" -T "$OUT/.list")
rm "$OUT/.list"
info=${BUILD_INFO_JSON:-'{}'}
printf '%s\n' "$info" > "$OUT/BUILD-INFO.json"
(cd "$OUT" && sha256sum "$NAME.tar.gz" "$NAME.files.sha256" BUILD-INFO.json > SHA256SUMS)
echo "== $NAME"; cat "$OUT/$NAME.files.sha256"; ls -l "$OUT"

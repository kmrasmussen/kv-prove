#!/usr/bin/env bash
# Regenerates a patch series against upstream FlashProve 2 from a local branch that is based on it.
#   fp2-ext/make-patches.sh REPO BRANCH [NAME]
#     REPO    a local FlashProve 2 clone that holds BRANCH (e.g. ~/zk-inference/fp2-gpu-B2b)
#     BRANCH  a branch or commit whose history contains the upstream commit (e.g. gpu/B2b)
#     NAME    the series folder under fp2-ext/patches/ (default: BRANCH with / turned into -)
# Writes fp2-ext/patches/NAME/: NNNN-*.patch (git format-patch UPSTREAM..BRANCH), SERIES (upstream, source branch,
# source commit, the tree that the series must give) and SHA256SUMS. Then it checks the series: it applies it with
# git am on a detached worktree of REPO at UPSTREAM and compares the resulting tree with BRANCH's tree, byte for byte.
# Only patches leave REPO; FlashProve's own history is never copied here.
# UPSTREAM defaults to c0b9013 (the pinned FlashProve 2 commit); set UPSTREAM=... to change it.
set -euo pipefail
UPSTREAM=${UPSTREAM:-c0b901329435f3060a9b98720529ef1d5575ae69}
[ $# -ge 2 ] || { sed -n '2,11s/^# \{0,1\}//p' "$0"; exit 2; }
REPO=$(cd "$1" && git rev-parse --show-toplevel)
BRANCH=$2
NAME=${3:-${BRANCH//\//-}}
HERE=$(cd "$(dirname "$0")" && pwd)
OUT=$HERE/patches/$NAME

UPSTREAM=$(git -C "$REPO" rev-parse --verify "$UPSTREAM^{commit}")
TIP=$(git -C "$REPO" rev-parse --verify "$BRANCH^{commit}")
TREE=$(git -C "$REPO" rev-parse "$TIP^{tree}")
git -C "$REPO" merge-base --is-ancestor "$UPSTREAM" "$TIP" || { echo "$BRANCH does not contain upstream $UPSTREAM" >&2; exit 1; }
[ -z "$(git -C "$REPO" rev-list --merges "$UPSTREAM..$TIP")" ] || { echo "$BRANCH has merge commits after upstream; linearise it (git rebase) first" >&2; exit 1; }

rm -rf "$OUT"; mkdir -p "$OUT"
git -C "$REPO" format-patch -q --binary --full-index --zero-commit --no-signature -o "$OUT" "$UPSTREAM..$TIP"
n=$(ls "$OUT"/*.patch 2> /dev/null | wc -l)
[ "$n" -gt 0 ] || { echo "no commits in $UPSTREAM..$BRANCH" >&2; exit 1; }

{
  echo "upstream=$UPSTREAM"
  echo "upstream_repo=anthropics/FlashProve"
  echo "source_branch=$BRANCH"
  echo "source_commit=$TIP"
  echo "tree=$TREE"
  echo "patches=$n"
} > "$OUT/SERIES"
(cd "$OUT" && sha256sum ./*.patch | sed 's# \./# #' > SHA256SUMS)

# Hard check: no host login, host name or IPv4 address in any file of the series (kv-prove is public to its readers;
# hosts live in the owner's local machine notes). A hit means the source branch's history carries it: rewrite those
# local commits (e.g. git filter-repo --replace-text on UPSTREAM..BRANCH), never the series by hand.
HOSTS='thinkpad|coordinator@|[0-9]{1,3}(\.[0-9]{1,3}){3}'
if grep -rniE "$HOSTS" "$OUT"; then
  echo "CHECK FAILED: the series names a host (above); rewrite $BRANCH's commits, then run this again" >&2
  rm -rf "$OUT"; exit 1
fi

# Check: the series applied to upstream gives exactly BRANCH's tree.
CHECK=$(mktemp -d)
trap 'git -C "$REPO" worktree remove --force "$CHECK/wt" > /dev/null 2>&1 || true; rm -rf "$CHECK"' EXIT
git -C "$REPO" worktree add -q --detach "$CHECK/wt" "$UPSTREAM"
GIT_COMMITTER_NAME=fp2-ext GIT_COMMITTER_EMAIL=fp2-ext@localhost \
  git -C "$CHECK/wt" am -q --keep-cr --whitespace=nowarn --committer-date-is-author-date "$OUT"/*.patch
GOT=$(git -C "$CHECK/wt" rev-parse 'HEAD^{tree}')
[ "$GOT" = "$TREE" ] || { echo "CHECK FAILED: series gives tree $GOT, $BRANCH has $TREE" >&2; exit 1; }
echo "make-patches: $n patches in ${OUT#"$PWD"/}, upstream ${UPSTREAM:0:7} -> $BRANCH ${TIP:0:8}, tree $TREE (checked)"

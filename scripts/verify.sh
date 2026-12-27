#!/bin/bash
# The mechanical steps of docs/VERIFY.md. Exit code 0 if everything is in order.
#
#     scripts/verify.sh [--parallel] [DIRECTORY]
#
# To be started in a clean checkout, in which nothing has been compiled. After the checks on the text there are five
# runs, each in its own copy of the checkout, so that nothing which the library does while it is compiled in one of
# them can affect another: the comparator on the three files of the Challenge, `lake check`, and the build with the
# tests and scripts/check.sh. The copies are made in a new directory inside DIRECTORY (by default, the directory which
# contains the checkout), and are removed at the end. Each contains the packages of Lake, about 8 GB with Mathlib,
# which take no space on file systems with copy-on-write (APFS, Btrfs, XFS). With --parallel the first four runs are
# made at the same time: it takes less time and more memory (measured in docs/VERIFY.md). The last run has no sandbox,
# not even on Linux: so it always comes after the others.
set -uo pipefail
parallel=
[ "${1:-}" = "--parallel" ] && parallel=yes && shift
here=$(cd "$(dirname "$0")/.." && pwd)
parent=$(cd "${1:-$here/..}" && pwd) || exit 2
cd "$here"
if [ -e .lake/build ] || [ -n "$(git status --porcelain)" ]; then
  echo "This checkout has already been built, or has local changes: use a clean one."
  exit 2
fi
work=$(mktemp -d "$parent/verification.XXXXXX") || exit 2
trap 'rm -rf "$work"' EXIT

status=0
title() { echo; echo "== $*"; }
# Run a command; show the lines which matter, the files which contain `sorry`, and the time.
run() {
  local start=$SECONDS log result
  log=$(mktemp "$work/log.XXXXXX")
  echo "$ $*"
  "$@" 2>&1 | tee "$log" | grep -vE "^(⚠|✔|ℹ|warning|trace|info|Note|$)"
  result=${PIPESTATUS[0]}
  sed -nE 's/^warning: ([^:]*):.*declaration uses .sorry.*/\1/p' "$log" | sort | uniq -c |
    sed -E 's/^ *([0-9]+) (.*)/declarations which use `sorry`: \1 in \2/'
  echo "($(((SECONDS - start) / 60)) min $(((SECONDS - start) % 60)) s)"
  [ "$result" = 0 ] || echo "FAILED"
  return "$result"
}
sandbox=()
[ "$(uname)" = Linux ] || sandbox=(--inadvisably-no-sandbox)
clone=--reflink=auto
[ "$(uname)" = Darwin ] && clone=-c

echo "Commit $(git rev-parse HEAD)"
echo "$(date -u '+%Y-%m-%d %H:%M UTC'), $(uname -sm)"
lean --version

title "Text, before any code of the library is run"
scripts/check_text.py || { echo "FAILED"; exit 1; }

title "Dependencies: compiled files; commits and local changes"
run lake exe cache get || status=1
run scripts/check_packages.py || status=1

for name in main further labels kernel build; do
  git clone -q --no-hardlinks "$here" "$work/$name" && mkdir "$work/$name/.lake" &&
    cp -R $clone "$here/.lake/packages" "$work/$name/.lake/packages" || exit 2
done

main() {
  title "Challenge/Main.lean: statements, axioms, kernels"
  run lake comparator --paranoid ${sandbox[@]+"${sandbox[@]}"}
}
further() {
  title "Challenge/Further.lean: statements, axioms, kernels"
  run lake comparator --paranoid ${sandbox[@]+"${sandbox[@]}"} --config=Audit/comparator/further.json
}
labels() {
  title "Challenge/Labels.lean: statements, axioms, kernels"
  run lake comparator --paranoid ${sandbox[@]+"${sandbox[@]}"} --config=Audit/comparator/labels.json
}
kernel() {
  title "The whole library: axioms, kernels"
  run lake check --paranoid ${sandbox[@]+"${sandbox[@]}"}
}
build() {
  title "Build with the tests; axioms, reviewed statements and dependencies of the nodes of the graph"
  run lake build Davenport Challenge Tests && run scripts/check.sh || return
  title "Showcase.lean: axioms of the main theorems"
  lake env lean Showcase.lean 2>&1 | tr -s '\n ' ' ' |
    grep -oE "'[^']*' (depends on axioms: \[[^]]*\]|does not depend on any axioms)"
}

if [ -n "$parallel" ]; then
  pids=()
  for name in main further labels kernel; do
    (cd "$work/$name" && LEAN_NUM_THREADS=$((($(getconf _NPROCESSORS_ONLN) + 3) / 4)) $name) > "$work/$name.out" 2>&1 &
    pids+=($!)
  done
  i=0
  for name in main further labels kernel; do
    wait "${pids[i]}" || status=1
    i=$((i + 1))
    cat "$work/$name.out"
  done
else
  for name in main further labels kernel; do
    (cd "$work/$name" && $name) || status=1
  done
fi
(cd "$work/build" && build) || status=1

echo
[ $status = 0 ] && echo "Everything is in order." || echo "SOMETHING IS WRONG."
exit $status

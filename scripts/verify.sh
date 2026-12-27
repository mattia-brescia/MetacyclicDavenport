#!/bin/bash
# The mechanical steps of docs/VERIFY.md. Exit code 0 if everything is in order.
#
#     scripts/verify.sh [DIRECTORY]
#
# To be started in a clean checkout, in which nothing has been compiled. After the checks on the text there are five
# runs, each in its own copy of the checkout, so that nothing which the library does while it is compiled in one of
# them can affect another: the comparator on the three files of the Challenge, `lake check`, and the build with the
# tests and scripts/check.sh. The copies are made in a new directory inside DIRECTORY (by default, the directory which
# contains the checkout), and are removed at the end. Each contains the packages of Lake, about 8 GB with Mathlib,
# which take no space on file systems with copy-on-write (APFS, Btrfs, XFS). It takes about forty minutes.
set -uo pipefail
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
failed() { echo "FAILED"; status=1; }
# Run a command in a copy; show the lines which matter, the files which contain `sorry`, and the time.
run() {
  local start=$SECONDS
  echo "$ $*"
  "$@" 2>&1 | tee "$work/log" | grep -vE "^(⚠|✔|ℹ|warning|trace|info|Note|$)"
  [ "${PIPESTATUS[0]}" = 0 ] || failed
  sed -nE 's/^warning: ([^:]*):.*declaration uses .sorry.*/\1/p' "$work/log" | sort | uniq -c |
    sed -E 's/^ *([0-9]+) (.*)/declarations which use `sorry`: \1 in \2/'
  echo "($(((SECONDS - start) / 60)) min $(((SECONDS - start) % 60)) s)"
}
sandbox=()
[ "$(uname)" = Linux ] || sandbox=(--inadvisably-no-sandbox)
clone=--reflink=auto
[ "$(uname)" = Darwin ] && clone=-c

echo "Commit $(git rev-parse HEAD)"
echo "$(date -u '+%Y-%m-%d %H:%M UTC'), $(uname -sm)"
lean --version

title "Text, before any code of the library is run"
scripts/check_text.py || { failed; exit 1; }

title "Dependencies: compiled files; commits and local changes"
run lake exe cache get
run scripts/check_packages.py

for name in main further labels kernel build; do
  git clone -q --no-hardlinks "$here" "$work/$name" && mkdir "$work/$name/.lake" &&
    cp -R $clone "$here/.lake/packages" "$work/$name/.lake/packages" || exit 2
done

title "Challenge/Main.lean: statements, axioms, kernels"
cd "$work/main" && run lake comparator --paranoid ${sandbox[@]+"${sandbox[@]}"}

title "Challenge/Further.lean: statements, axioms, kernels"
cd "$work/further" &&
  run lake comparator --paranoid ${sandbox[@]+"${sandbox[@]}"} --config=Audit/comparator/further.json

title "Challenge/Labels.lean: statements, axioms, kernels"
cd "$work/labels" &&
  run lake comparator --paranoid ${sandbox[@]+"${sandbox[@]}"} --config=Audit/comparator/labels.json

title "The whole library: axioms, kernels"
cd "$work/kernel" && run lake check --paranoid ${sandbox[@]+"${sandbox[@]}"}

title "Build with the tests; axioms, reviewed statements and dependencies of the nodes of the graph"
cd "$work/build" && run lake build Davenport Challenge Tests && run scripts/check.sh

title "Showcase.lean: axioms of the main theorems"
lake env lean Showcase.lean 2>&1 | tr -s '\n ' ' ' |
  grep -oE "'[^']*' (depends on axioms: \[[^]]*\]|does not depend on any axioms)" || failed

cd "$here"
echo
[ $status = 0 ] && echo "Everything is in order." || echo "SOMETHING IS WRONG."
exit $status

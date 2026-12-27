#!/bin/bash
# The mechanical steps of docs/VERIFY.md. Exit code 0 if everything is in order.
#
#     scripts/verify.sh [DIRECTORY]
#
# To be started in a clean checkout, in which nothing has been compiled. After the checks on the text there are four
# runs, each in its own copy of the checkout, so that nothing which the library does while it is compiled in one of
# them can affect another: the comparator on the two files of the Challenge, `lake check`, and the build with the
# tests and scripts/check.sh. The copies are made in a new directory inside DIRECTORY (by default, the directory which
# contains the checkout), and are removed at the end. Each contains the packages of Lake, about 8 GB with Mathlib,
# which take no space on file systems with copy-on-write (APFS, Btrfs, XFS).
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
# Run a command in a copy; show the lines which matter and the time.
run() {
  local start=$SECONDS
  echo "$ $*"
  "$@" 2>&1 | grep -vE "^(⚠|✔|ℹ|warning|trace|info|Note|$)"
  [ "${PIPESTATUS[0]}" = 0 ] || failed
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

title "Dependencies: compiled files; revision and local changes, compared with lake-manifest.json"
run lake exe cache get
python3 - <<'PY' || failed
import json, subprocess, sys
def git(d, *a):
    return subprocess.run(["git", "-C", d, *a], capture_output=True, text=True).stdout.strip()
ok = True
for p in json.load(open("lake-manifest.json"))["packages"]:
    d = ".lake/packages/" + p["name"]
    good = git(d, "rev-parse", "HEAD") == p["rev"] and not git(d, "status", "--porcelain")
    print(p["name"], p["rev"][:12], "as in the manifest" if good else "DIFFERENT FROM THE MANIFEST")
    ok &= good
sys.exit(0 if ok else 1)
PY

for name in main further kernel build; do
  git clone -q --no-hardlinks "$here" "$work/$name" && mkdir "$work/$name/.lake" &&
    cp -R $clone "$here/.lake/packages" "$work/$name/.lake/packages" || exit 2
done

title "Challenge/Main.lean: statements, axioms, kernels"
cd "$work/main" && run lake comparator --paranoid ${sandbox[@]+"${sandbox[@]}"}

title "Challenge/Further.lean: statements, axioms, kernels"
cd "$work/further" &&
  run lake comparator --paranoid ${sandbox[@]+"${sandbox[@]}"} --config=Audit/comparator/further.json

title "The whole library: axioms, kernel"
cd "$work/kernel" && run lake check ${sandbox[@]+"${sandbox[@]}"}

title "Build with the tests; axioms, reviewed statements and dependencies of the nodes of the graph"
cd "$work/build" && run lake build Davenport Challenge Tests && run scripts/check.sh

title "Showcase.lean: axioms of the main theorems"
lake env lean Showcase.lean 2>&1 | tr -s '\n ' ' ' |
  grep -oE "'[^']*' (depends on axioms: \[[^]]*\]|does not depend on any axioms)" || failed

cd "$here"
echo
[ $status = 0 ] && echo "Everything is in order." || echo "SOMETHING IS WRONG."
exit $status

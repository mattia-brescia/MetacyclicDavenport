#!/bin/bash
# Integrity of the repository. Exit code 0 if everything is in order.
#   scripts/check.sh --fast    only the text (scripts/check_text.py): no code of the library is run
#   scripts/check.sh           the text; build; axioms, reviewed statements and state of the nodes; dependencies
#   scripts/check.sh --draft   the same, for work in progress: there can be nodes without a review
# This is a part of the verification described in docs/VERIFY.md, not a substitute for it: the kernel is run again on
# the finished library, and the final statements are compared, by `lake check` and `lake comparator`.
set -uo pipefail
cd "$(dirname "$0")/.."
status=0
fail() { echo "FAIL: $*"; status=1; }

draft=
[ "${1:-}" = "--draft" ] && draft=--draft
scripts/check_text.py $draft || status=1
if [ "${1:-}" != "--fast" ]; then
  lake build Davenport Challenge Tests 2>&1 | grep -E "error|Build completed" || fail "lake build"
  scripts/graph.py --check $draft || fail "scripts/graph.py --check"
  scripts/graph_deps.py || fail "scripts/graph_deps.py (dependencies declared in Audit/graph.toml)"
fi
[ $status = 0 ] && echo "All checks passed."
exit $status

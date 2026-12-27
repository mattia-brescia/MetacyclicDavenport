#!/bin/bash
# The mechanical steps of docs/VERIFY.md, in a clean checkout: revisions of the dependencies, comparator, build,
# integrity checks, axioms of the main theorems. Exit code 0 if everything is in order (about 20 minutes, after
# the download of Mathlib).
set -uo pipefail
cd "$(dirname "$0")/.."
if [ -e .lake/build ]; then
  echo "This checkout has already been built: use a clean one."
  exit 2
fi
status=0
quiet() { grep -vE "^(⚠|✔|ℹ|warning|trace|info|Note|$)"; }
run() {
  echo; echo "== $*"
  "$@" 2>&1 | quiet
  [ "${PIPESTATUS[0]}" = 0 ] || { echo "FAILED"; status=1; }
}
sandbox=()
[ "$(uname)" = Linux ] || sandbox=(--inadvisably-no-sandbox)

echo "Commit $(git rev-parse HEAD)$([ -z "$(git status --porcelain)" ] || echo ', WITH LOCAL CHANGES')"
echo "$(date -u '+%Y-%m-%d %H:%M UTC'), $(uname -sm)"
lean --version

run lake exe cache get
echo; echo "== Dependencies: revision in lake-manifest.json, local changes"
python3 - <<'PY' || status=1
import json, subprocess, sys
def git(d, *a):
    return subprocess.run(["git", "-C", d, *a], capture_output=True, text=True).stdout.strip()
ok = True
for p in json.load(open("lake-manifest.json"))["packages"]:
    d = ".lake/packages/" + p["name"]
    good = p["type"] == "git" and git(d, "rev-parse", "HEAD") == p["rev"] and not git(d, "status", "--porcelain")
    print(p["name"], p.get("rev", "")[:12], "as in the manifest" if good else "DIFFERENT FROM THE MANIFEST")
    ok &= good
sys.exit(0 if ok else 1)
PY

run lake comparator --paranoid ${sandbox[@]+"${sandbox[@]}"}
run lake comparator --paranoid ${sandbox[@]+"${sandbox[@]}"} --config=Audit/comparator/further.json
run lake build Davenport Challenge Tests
run scripts/check.sh

echo; echo "== Showcase.lean: axioms of the main theorems"
lake env lean Showcase.lean 2>&1 | tr -s '\n ' ' ' | grep -oE "'[^']*' (depends on axioms: \[[^]]*\]|does not depend on any axioms)" ||
  status=1

echo
[ $status = 0 ] && echo "Everything is in order." || echo "SOMETHING IS WRONG."
exit $status

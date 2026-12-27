#!/bin/bash
# Fast integrity checks of the repository. Exit code 0 if everything is in order.
# The complete independent verification is described in docs/VERIFY.md.
set -uo pipefail
cd "$(dirname "$0")/.."
status=0
fail() { echo "FAIL: $*"; status=1; }

# 1. The source of the paper has not been touched.
(cd sources && shasum -a 256 -c SHA256SUMS --quiet) || fail "sources/ differs from SHA256SUMS"

# 2. Words which must not occur in the library, outside comments and strings.
python3 - <<'PY' || status=1
import pathlib, re, sys
bad = re.compile(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|ofReduceBool|"
                 r"ofReduceNat|skipKernelTC|reduceBool|csimp)\b")
imp = re.compile(r"^\s*(public\s+)?(meta\s+)?import\s+(all\s+)?(Skeleton|Wip|Challenge|Tests|Audit)\b")
ok = True
for p in [pathlib.Path("Davenport.lean"), *sorted(pathlib.Path("Davenport").rglob("*.lean"))]:
    text = p.read_text()
    code = re.sub(r"/-.*?-/", lambda m: "\n" * m.group().count("\n"), text, flags=re.S)
    code = re.sub(r"--.*", "", code)
    code = re.sub(r'"(\\.|[^"\\])*"', '""', code)
    for i, line in enumerate(code.split("\n"), 1):
        if bad.search(line) or imp.search(line):
            print(f"FAIL: {p}:{i}: {line.strip()}")
            ok = False
sys.exit(0 if ok else 1)
PY

# 3. Every file of the library is imported by the root module.
for f in $(find Davenport -name '*.lean' | sort); do
  m=$(echo "${f%.lean}" | tr / .)
  grep -qx "public import $m" Davenport.lean || fail "$m is not imported by Davenport.lean"
done

# 4. Frozen statements: the files approved by the last review (Challenge/README.md) are the current ones.
for f in Main Further; do
  approved=$(grep "Challenge/$f.lean" Challenge/README.md | grep -Eo '[0-9a-f]{64}' | tail -1)
  current=$(shasum -a 256 "Challenge/$f.lean" | cut -d' ' -f1)
  [ -n "$approved" ] && [ "$approved" != "$current" ] && fail "Challenge/$f.lean is not the approved version"
done

# 5. Build, axioms, reviewed statements, state and dependencies of the nodes.
if [ "${1:-}" != "--fast" ]; then
  lake build Davenport Challenge Tests 2>&1 | grep -E "error|Build completed" || fail "lake build"
  scripts/graph.py --check > /dev/null ||
    fail "scripts/graph.py --check (axioms, reviewed statements or DEPENDENCIES.md)"
  scripts/graph_deps.py || fail "scripts/graph_deps.py (dependencies declared in Audit/graph.toml)"
fi
[ $status = 0 ] && echo "All checks passed."
exit $status

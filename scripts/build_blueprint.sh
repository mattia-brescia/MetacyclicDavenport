#!/bin/bash
# Regenerate the web version of the blueprint in blueprint/web (open blueprint/web/index.html).
# Run `lake build Davenport Challenge` first. Needs graphviz and a virtual environment with leanblueprint:
#   uv venv --python 3.12 .tools/blueprint
#   uv pip install --python .tools/blueprint/bin/python leanblueprint==0.0.20
set -euo pipefail
cd "$(dirname "$0")/.."
scripts/graph.py > /dev/null
scripts/blueprint.py
cd blueprint/src
PATH="$(brew --prefix graphviz 2>/dev/null)/bin:$PATH" ../../.tools/blueprint/bin/plastex -c plastex.cfg web.tex > ../plastex.log 2>&1 ||
  { tail -20 ../plastex.log; exit 1; }
grep -iE "error|undefined|unrecognized" ../plastex.log || true
cd ../..
scripts/source_pages.py
echo "blueprint/web/index.html"

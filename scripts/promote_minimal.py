#!/usr/bin/env -S python3 -I
"""Give files just promoted to `Davenport/` their minimal imports.

    scripts/promote_minimal.py Metacyclic/NonFaithful Metacyclic/CentralQuotients ...

The names are listed in the order in which the files depend on each other. The library imports privately
what it uses only in proofs, so a file written against `public import Mathlib` may not see lemmas which it
used to obtain through other files: here it first imports all the rest of the library, and then
`scripts/minimize_imports.py` keeps only what it needs.
"""
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
new = ["Davenport." + a.replace("/", ".") for a in sys.argv[1:]]
library = [l.split()[-1] for l in (ROOT / "Davenport.lean").read_text().splitlines()
           if l.startswith("public import Davenport.")]
old = [m for m in library if m not in new]
files = [m.replace(".", "/") + ".lean" for m in new]
for i, f in enumerate(files):
    lines = (ROOT / f).read_text().split("\n")
    first = next(k for k, l in enumerate(lines) if re.match(r"(public )?import ", l))
    rest = [l for l in lines[first:] if not re.match(r"(public )?import ", l)]
    mods = old + new[:i] + ["Mathlib"]
    (ROOT / f).write_text("\n".join(lines[:first] + ["public import " + m for m in mods] + rest))


def build():
    out = subprocess.run(["lake", "build", "Davenport"], cwd=ROOT, capture_output=True, text=True)
    text = out.stdout + out.stderr
    print("\n".join(l for l in text.splitlines() if re.match(r"error|warning: Davenport|Build completed", l)))
    if out.returncode:
        sys.exit(1)


build()
subprocess.run([str(ROOT / "scripts/minimize_imports.py"), *files], check=True)
build()

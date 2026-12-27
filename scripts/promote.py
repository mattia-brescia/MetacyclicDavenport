#!/usr/bin/env -S python3 -I
"""Move finished modules from Wip/ to Davenport/.

Usage: scripts/promote.py Frobenius/Moves Frobenius/Three ...

For each argument P, Wip/P.lean becomes Davenport/P.lean; imports of skeletons are replaced by the
modules which prove them, imports of Wip modules by the corresponding modules of Davenport; the module
is added to Davenport.lean. It stops if a replacement module does not exist (yet).
"""
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
PROVED_BY = {
    "FrobeniusTools": ["Sequences.CyclicPermutations", "Frobenius.Structure", "Frobenius.Insertion",
                       "Frobenius.Cosets", "Frobenius.HeavyClass"],
    "Extraction": ["Frobenius.ShortExtraction"],
    "Moves": ["Frobenius.Moves"],
    "LocalCore": ["Frobenius.LocalCore"],
    "LocalInput": ["Frobenius.LocalInput"],
    "Transfer": ["Transfer.LocalAlternative", "Transfer.Colours", "Transfer.LargeCofactor"],
    "Metacyclic": ["Frobenius.Class", "Metacyclic.Basic", "Metacyclic.Presentation", "Metacyclic.Quotients",
                   "Metacyclic.LowerBound"],
    "Reductions": ["Metacyclic.Reductions"],
    "Primary": ["Metacyclic.Primary"],
    "Final": ["Metacyclic.Final"],
}
todo = [a.removesuffix(".lean").removeprefix("Wip/") for a in sys.argv[1:]]
root = (ROOT / "Davenport.lean").read_text().rstrip("\n")


def exists(module):
    path = module.replace(".", "/")
    return (ROOT / f"Davenport/{path}.lean").exists() or path in todo


for p in todo:
    src, dst = ROOT / f"Wip/{p}.lean", ROOT / f"Davenport/{p}.lean"
    lines, seen = [], set()
    for line in src.read_text().split("\n"):
        m = re.fullmatch(r"(public )?import (Skeleton|Wip)\.(\S+)", line)
        if not m:
            new = [line]
        else:
            mods = [m.group(3)] if m.group(2) == "Wip" else PROVED_BY[m.group(3)]
            missing = [x for x in mods if not exists(x)]
            if missing:
                sys.exit(f"{p}: {line} needs {missing}, which does not exist yet")
            new = [f"{m.group(1) or ''}import Davenport.{x}" for x in mods]
        for x in new:
            if re.match(r"(public )?import ", x):
                if x in seen:
                    continue
                seen.add(x)
            lines.append(x)
    dst.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run(["git", "mv", str(src), str(dst)], cwd=ROOT, check=True)
    dst.write_text("\n".join(lines))
    module = "public import Davenport." + p.replace("/", ".")
    if module not in root.split("\n"):
        root += "\n" + module
(ROOT / "Davenport.lean").write_text(root + "\n")
print("promoted:", ", ".join(todo))

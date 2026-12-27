#!/usr/bin/env -S python3 -I
"""Reduce the imports of files of the library.

    lake build Davenport && scripts/minimize_imports.py Davenport/X/Y.lean ...

For each file, Lean gives the modules where the constants used by its declarations are defined. Those
used in statements and definitions become `public import`, those used only in proofs become `import`;
modules already imported through another one are left out, and the modules of the tactics which occur in
the text are added. Rebuild afterwards: a tactic may need a module that leaves no trace in the proof term.
The files with frozen definitions are skipped.
"""
import collections
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
FROZEN = {"Davenport/Sequences/PartialProducts.lean", "Davenport/Additive/InsertionConfiguration.lean"}
QUERY = """import Davenport
import Lean
open Lean
run_cmd do
  let env ← getEnv
  let names := env.header.moduleNames
  let mods := env.header.moduleData
  for i in [0:names.size] do
    for im in mods[i]!.imports do
      if im.isExported && !im.isMeta then IO.println s!"E {names[i]!} {im.module}"
    unless (`Davenport).isPrefixOf names[i]! do continue
    let mut pub : NameSet := {}
    let mut priv : NameSet := {}
    for c in mods[i]!.constNames do
      let some ci := env.find? c | continue
      let isThm := ci matches .thmInfo _
      for d in ci.type.getUsedConstants do
        if let some j := env.getModuleIdxFor? d then pub := pub.insert names[j]!
      for d in ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[] do
        if let some j := env.getModuleIdxFor? d then
          if isThm then priv := priv.insert names[j]! else pub := pub.insert names[j]!
    for m in pub do IO.println s!"P {names[i]!} {m}"
    for m in priv do IO.println s!"I {names[i]!} {m}"
"""
T = "Mathlib.Tactic."
TACTICS = {
    "positivity": "Positivity", "linarith": "Linarith", "nlinarith": "Linarith", "ring": "Ring",
    "ring_nf": "Ring", "norm_num": "NormNum", "field_simp": "FieldSimp", "field": "Field",
    "gcongr": "GCongr", "push Not": "Push", "by_contra!": "ByContra", "by_cases!": "ByCases",
    "group": "Group", "abel": "Abel", "abel_nf": "Abel", "fin_cases": "FinCases",
    "interval_cases": "IntervalCases", "zify": "Zify", "qify": "Qify", "lift": "Lift", "set": "Set",
    "choose": "Choose", "tauto": "Tauto", "nth_rewrite": "NthRewrite", "nth_rw": "NthRewrite",
    "convert": "Convert", "congr!": "CongrExclamation", "linear_combination": "LinearCombination",
    "use": "Use", "contrapose!": "Contrapose", "contrapose": "Contrapose", "wlog": "WLOG",
    "noncomm_ring": "NoncommRing", "apply_fun": "ApplyFun", "nontriviality": "Nontriviality",
    "order": "Order", "bound": "Bound", "module": "Module", "generalize_proofs": "GeneralizeProofs"}


def query():
    path = ROOT / "Audit" / "tmp_imports.lean"
    path.write_text(QUERY)
    try:
        out = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT, capture_output=True, text=True)
    finally:
        path.unlink()
    if out.returncode:
        sys.exit("Lean failed:\n" + out.stdout + out.stderr)
    tables = {k: collections.defaultdict(set) for k in "EPI"}
    for line in out.stdout.splitlines():
        kind, a, b = line.split()
        tables[kind][a].add(b)
    return tables["E"], tables["P"], tables["I"]


def main(files):
    edges, public, private = query()
    memo = {}

    def closure(m):
        """The modules visible to a file which imports `m`."""
        if m not in memo:
            seen, stack = {m}, [m]
            while stack:
                for n in edges[stack.pop()]:
                    if n not in seen:
                        seen.add(n)
                        stack.append(n)
            memo[m] = seen
        return memo[m]

    def reduce(mods):
        return {m for m in mods if not any(n != m and m in closure(n) for n in mods)}

    def ours_first(m):
        return (not m.startswith("Davenport."), m)

    frozen = [f for f in files if f in FROZEN or f.endswith("Defs.lean")]
    names = {f.removesuffix(".lean").replace("/", "."): f for f in files if f not in frozen}
    order = []

    def visit(m):
        """Each file comes after the files on which it depends, whose imports have changed."""
        if m in names and m not in order:
            for d in sorted(public[m] | private[m]):
                if d != m:
                    visit(d)
            order.append(m)

    for m in names:
        visit(m)
    for f in frozen:
        print(f"skipped (frozen): {f}")
    for name in order:
        f = names[name]
        path = ROOT / f
        text = path.read_text()
        code = re.sub(r"--.*", " ", re.sub(r"/-.*?-/", " ", text, flags=re.S)).split("public section", 1)[-1]
        tactics = {T + v for t, v in TACTICS.items()
                   if re.search(r"(?<![\w.'`])" + re.escape(t) + r"(?![\w'!])", code)}

        def outside_core(mods):
            return {m for m in mods if m != name and m.split(".")[0] not in ("Init", "Std", "Lean")}

        pub = reduce(outside_core(public[name]))
        visible = set().union(*map(closure, pub))
        priv = reduce({m for m in outside_core(private[name]) | tactics if m not in visible})
        lines = text.split("\n")
        is_import = [bool(re.match(r"(public )?import ", l)) for l in lines]
        first = is_import.index(True)
        rest = [l for l, b in zip(lines[first:], is_import[first:]) if not b]
        new = ["public import " + m for m in sorted(pub, key=ours_first)]
        new += ["import " + m for m in sorted(priv, key=ours_first)]
        path.write_text("\n".join(lines[:first] + new + rest))
        print(f"{len(new):3d} imports: {f}")
        edges[name] = pub
        memo.clear()


if __name__ == "__main__":
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    main(sys.argv[1:])

#!/usr/bin/env -S python3 -I
"""Compare the dependencies declared in Audit/graph.toml with those of the Lean proofs.

    lake build Davenport && scripts/graph_deps.py [-v] [GRAPH]

For each node, Lean follows the constants which occur in its declarations, through all the declarations of
the library (and of `PaperLib`) which belong to no node, and stops at the first ones which belong to a
node: these are the direct dependencies of the formalized proof. The script reports, for each node,

  +label   a theorem of `label` occurs in the proof, but `label` is not in `deps`;
  -label   `label` is in `deps`, but does not occur in the proof;
  ~label   a definition of `label` occurs, but `label` cannot be reached from the node through `deps`;

and the cycles, if any. With `-v` it prints also the declarations responsible for a (+) or a (~).
"""
import collections
import pathlib
import subprocess
import sys
import tomllib

ROOT = pathlib.Path(__file__).resolve().parent.parent
QUERY = """import Davenport
import Lean
open Lean
def targets : NameSet := NameSet.ofList [%s]
partial def visit (env : Environment) (start : Name) (n : Name) (s : NameSet × NameSet) :
    NameSet × NameSet := Id.run do
  let some ci := env.find? n | return s
  let mut s := s
  for d in ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[] do
    if s.1.contains d then continue
    s := (s.1.insert d, s.2)
    if d != start && targets.contains d then
      s := (s.1, s.2.insert d)
    else if let some j := env.getModuleIdxFor? d then
      let m := env.header.moduleNames[j]!
      if (`Davenport).isPrefixOf m || (`PaperLib).isPrefixOf m then s := visit env start d s
  return s
run_cmd do
  let env ← getEnv
  for n in targets do
    for d in (visit env n n ({}, {})).2 do
      IO.println s!"@@ {n} {d} {if (env.find? d) matches some (.thmInfo _) then "T" else "D"}"
"""


def occurrences(names):
    """For each name, the names of the list which its proof uses directly, theorems and definitions."""
    path = ROOT / "Audit" / "tmp_deps.lean"
    path.write_text(QUERY % ", ".join("`" + d for d in names))
    try:
        out = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT, capture_output=True, text=True)
    finally:
        path.unlink()
    if out.returncode:
        sys.exit("Lean failed:\n" + out.stdout[-3000:] + out.stderr[-3000:])
    uses = {"T": collections.defaultdict(set), "D": collections.defaultdict(set)}
    for line in out.stdout.splitlines():
        _, a, b, kind = line.split()
        uses[kind][a].add(b)
    return uses


def main():
    args = [a for a in sys.argv[1:] if a != "-v"]
    graph = pathlib.Path(args[0]) if args else ROOT / "Audit/graph.toml"
    nodes = tomllib.loads(graph.read_text())["node"]
    deps = {n["label"]: set(n["deps"]) for n in nodes}
    owners = collections.defaultdict(set)
    for n in nodes:
        for d in n["lean"]:
            owners[d].add(n["label"])
    uses = occurrences(sorted(owners))

    def reachable(label):
        seen, todo = {label}, [label]
        while todo:
            for d in deps[todo.pop()] - seen:
                seen.add(d)
                todo.append(d)
        return seen

    differences = 0
    for n in nodes:
        label = n["label"]
        thms, defs = (set().union(*(uses[k][d] for d in n["lean"])) - set(n["lean"]) for k in "TD")
        # a declaration which belongs to several nodes is a dependency on any of them
        plus = sorted(d for d in thms if not owners[d] & (deps[label] | {label}))
        tilde = sorted(d for d in defs if not owners[d] & reachable(label))
        minus = sorted(m for m in deps[label] if not any(m in owners[d] for d in thms | defs))
        cycle = any(label in reachable(d) for d in deps[label])
        if not (plus or tilde or minus or cycle):
            continue
        differences += 1
        names = lambda ds: sorted({"/".join(sorted(owners[d])) for d in ds})
        print(f"{label}: " + " ".join(["+" + p for p in names(plus)] + ["~" + p for p in names(tilde)]
                                      + ["-" + m for m in minus] + ["CYCLE"] * cycle))
        if "-v" in sys.argv:
            for d in plus + tilde:
                print(f"    {d} (" + ", ".join(sorted(owners[d])) + ")")
    print(f"{differences} nodes with differences")
    sys.exit(1 if differences else 0)


main()

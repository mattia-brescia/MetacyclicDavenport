#!/usr/bin/env -S python3 -I
"""Compute the state of every node of Audit/graph.toml; write DEPENDENCIES.md, Audit/state.json.

Usage: scripts/graph.py [--check [--draft] | --fingerprints | --reviewed COMMIT LABEL...]

The script asks Lean, for each declaration named in the graph, whether it exists in the library
`Davenport`, in which module, which axioms it uses, and the fingerprint of its statement: the SHA-256 hash of its
type and of all the definitions of the library on which the type depends. The names which do not exist are
searched in the text of `Skeleton/` and `Wip/`. Run `lake build Davenport` first.

The axioms are found by following the terms, proofs included, and not read from the table which Lean stores with
the compiled files. The same is done for all the declarations of the library, also those of no node.

A node counts as reviewed if it has a field `review` and the fingerprints of all its declarations are
those recorded in Audit/reviewed.json at the time of the review: if a statement, or a definition on which it
depends, changes after the review, the node loses the state SEMANTICALLY REVIEWED.

  --check         write nothing; the exit code is 1 if DEPENDENCIES.md is not up to date, if a declaration of the
                  library uses a non-standard axiom, if a node is not FULLY VERIFIED, for instance because a
                  statement has no review or has changed after it, or if a reviewed declaration has left the graph
  --draft         with --check: nodes which are not FULLY VERIFIED are only listed
  --fingerprints  print the fingerprints of all the declarations
  --reviewed      record the present statements of the nodes LABEL... (`all`: of the nodes which have a field
                  `review`) as those reviewed at COMMIT
"""
import collections
import hashlib
import json
import pathlib
import re
import subprocess
import sys
import tempfile
import tomllib

ROOT = pathlib.Path(__file__).resolve().parent.parent
REVIEWED = ROOT / "Audit/reviewed.json"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
ORDER = ["NOT STARTED", "BLOCKED", "STATEMENT DRAFTED", "STATEMENT REVIEWED", "IN PROGRESS",
         "COMPILED WITH PLACEHOLDERS", "KERNEL VERIFIED", "SEMANTICALLY REVIEWED", "FULLY VERIFIED"]

LEAN = """{imports}
import Lean
open Lean Elab Command

/-- The expressions which determine the meaning of a declaration: for a theorem, only its type. -/
def meaning (ci : ConstantInfo) : List Expr :=
  match ci with
  | .defnInfo i => [i.type, i.value]
  | ci => [ci.type]

/-- `n` and the declarations of the library on which the meaning of `n` depends. -/
partial def support (env : Environment) (n : Name) (root : Bool) (s : NameSet) : NameSet := Id.run do
  if s.contains n then return s
  let some ci := env.find? n | return s
  let some j := env.getModuleIdxFor? n | return s
  let m := env.header.moduleNames[j]!
  unless root || (`Davenport).isPrefixOf m || (`PaperLib).isPrefixOf m do return s
  let mut s := s.insert n
  for e in meaning ci do
    for d in e.getUsedConstants do s := support env d false s
  if let .inductInfo i := ci then
    for d in i.ctors do s := support env d false s
  return s

/-- Write one line for each subterm of `e`, after those of its own subterms, and return the number of the line of `e`.
Two expressions have the same lines if and only if they differ at most in the names and in the kind of the binders. -/
partial def describe (e : Expr) : StateM (Std.HashMap Expr Nat × Array String) Nat := do
  if let .mdata _ e := e then return ← describe e
  if let some i := (← get).1[e]? then return i
  let line ← match e with
    | .bvar i => pure s!"var {{i}}"
    | .sort u => pure s!"sort {{u}}"
    | .const n us => pure s!"const {{n}} {{us}}"
    | .app f a => do pure s!"app {{← describe f}} {{← describe a}}"
    | .lam _ t b _ => do pure s!"fun {{← describe t}} {{← describe b}}"
    | .forallE _ t b _ => do pure s!"forall {{← describe t}} {{← describe b}}"
    | .letE _ t v b _ => do pure s!"let {{← describe t}} {{← describe v}} {{← describe b}}"
    | .lit (.natVal n) => pure s!"number {{n}}"
    | .lit (.strVal t) => pure s!"string {{repr t}}"
    | .proj n i a => do pure s!"proj {{n}} {{i}} {{← describe a}}"
    | _ => pure "?"
  let i := (← get).2.size
  modify fun (m, a) => (m.insert e i, a.push line)
  return i

/-- The text of which the fingerprint is the hash, for a single declaration. -/
def descriptionOf (ci : ConstantInfo) : List String := Id.run do
  let kind := match ci with
    | .defnInfo _ => "definition" | .thmInfo _ => "theorem" | .axiomInfo _ => "axiom" | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quotient" | .inductInfo i => s!"inductive {{i.numParams}} {{i.ctors}}"
    | .ctorInfo i => s!"constructor {{i.induct}} {{i.cidx}}" | .recInfo _ => "recursor"
  let mut out := [s!"{{kind}} {{ci.name}} {{ci.levelParams}}"]
  for e in meaning ci do
    let (i, _, lines) := (describe e).run ({{}}, #[])
    out := out ++ lines.toList ++ [s!"end {{i}}"]
  return out

/-- The constants which occur in a declaration; for an inductive type, in the whole mutual block. -/
def occurring (env : Environment) (ci : ConstantInfo) : Array Name :=
  match ci with
  | .inductInfo i => i.all.toArray.flatMap fun t => match env.find? t with
    | some (.inductInfo j) => j.type.getUsedConstants ++
        j.ctors.toArray.flatMap fun c => ((env.find? c).map (·.type.getUsedConstants)).getD #[]
    | _ => #[]
  | .ctorInfo c => #[c.induct]
  | ci => ci.type.getUsedConstants ++
      ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]

/-- The axioms on which `n` depends, found by following the terms, proofs included. -/
partial def axiomsOf (env : Environment) (n : Name) : StateM (NameMap NameSet) NameSet := do
  if let some a := (← get).find? n then return a
  modify (·.insert n {{}})
  let some ci := env.find? n | return {{}}
  let mut ax : NameSet := if ci matches .axiomInfo _ then NameSet.empty.insert n else {{}}
  for d in occurring env ci do
    ax := (← axiomsOf env d).foldl (·.insert ·) ax
  modify (·.insert n ax)
  return ax

def show' (a : NameSet) : String := ",".intercalate (a.toList.map toString)

-- The answer goes to a file: Lean is slow in showing long messages.
run_cmd do
  let env ← getEnv
  let mut out : Array String := #[]
  let mut st : NameMap NameSet := {{}}
  let mut described : NameSet := {{}}
  for n in [{names}] do
    unless env.contains n do continue
    let (ax, st') := (axiomsOf env n).run st
    st := st'
    let mod := match env.getModuleIdxFor? n with
      | some i => toString (env.header.moduleNames[i.toNat]!)
      | none => "?"
    let s := (support env n true {{}}).toList
    for d in s do
      if described.contains d then continue
      described := described.insert d
      if let some ci := env.find? d then
        out := out ++ (descriptionOf ci).map (s!"@: {{d}} | " ++ ·)
    out := out.push s!"@@ {{n}} | {{mod}} | {{show' ax}} | {{",".intercalate (s.map toString)}}"
  let library := env.constants.fold (init := #[]) fun (a : Array Name) n _ =>
    match env.getModuleIdxFor? n with
    | some i => if (`Davenport).isPrefixOf env.header.moduleNames[i.toNat]! ||
        (`PaperLib).isPrefixOf env.header.moduleNames[i.toNat]! then a.push n else a
    | none => a
  let mut all : NameSet := {{}}
  for n in library do
    let (ax, st') := (axiomsOf env n).run st
    st := st'
    all := ax.foldl (·.insert ·) all
  out := out.push s!"@@ * | {{library.size}} | {{show' all}} |"
  IO.FS.writeFile {answer} ("\\n".intercalate out.toList)
"""


def query(imports, names):
    """Return {name: (module, axioms, fingerprint)} for the names which exist after importing `imports`; under `*`,
    the number of all the declarations of the library, and the axioms which they use."""
    if not names:
        return {}
    with tempfile.TemporaryDirectory() as directory:
        question, answer = pathlib.Path(directory) / "question.lean", pathlib.Path(directory) / "answer"
        question.write_text(LEAN.format(imports="\n".join(f"import {i}" for i in imports),
                                        names=", ".join("`" + n for n in names), answer=json.dumps(str(answer))))
        run = subprocess.run(["lake", "env", "lean", str(question)], cwd=ROOT, text=True, capture_output=True)
        if run.returncode or not answer.exists():
            sys.exit("Lean failed:\n" + run.stdout[-3000:] + run.stderr[-3000:])
        lines = answer.read_text().split("\n")
    res, described = {}, collections.defaultdict(hashlib.sha256)
    for line in lines:
        if line.startswith("@: "):
            n, text = line[3:].split(" | ", 1)
            described[n].update((text + "\n").encode())
        else:
            n, mod, ax, support = [t.strip() for t in line[3:].split("|")]
            fingerprint = hashlib.sha256("".join(
                f"{d} {described[d].hexdigest()}\n" for d in sorted(support.split(","))).encode()).hexdigest()
            res[n] = (mod, set(filter(None, ax.split(","))), fingerprint)
    return res


def drafts(names):
    """Names declared in Wip/ or Skeleton/, found by a textual search, with their module."""
    res = {}
    for lib in ["Skeleton", "Wip"]:
        for p in sorted((ROOT / lib).rglob("*.lean")):
            text = p.read_text()
            for n in names:
                if re.search(r"^(theorem|lemma|def|structure) (\S+\.)?" + re.escape(n.split(".")[-1])
                             + r"\b", text, flags=re.M):
                    res[n] = (str(p.relative_to(ROOT)).removesuffix(".lean").replace("/", "."), set(), "")
    return res


def link(module):
    """The name of a module, with a link to its file if it is in this repository."""
    for folder in ["", "vendor/formal-papers/"]:
        path = folder + module.replace(".", "/") + ".lean"
        if (ROOT / path).exists():
            return f"[{module.removeprefix('Davenport.')}]({path})"
    return module


def main():
    check = "--check" in sys.argv
    nodes = tomllib.loads((ROOT / "Audit/graph.toml").read_text())["node"]
    names = sorted({d for n in nodes for d in n["lean"]})
    main_lib = query(["Davenport"], names)
    total, used, _ = main_lib.pop("*")
    rest = [n for n in names if n not in main_lib]
    draft = drafts(rest)

    by_label = {n["label"]: n for n in nodes}
    if "--fingerprints" in sys.argv:
        print(json.dumps({d: main_lib[d][2] for d in names if d in main_lib}, indent=1))
        return
    reviewed = json.loads(REVIEWED.read_text()) if REVIEWED.exists() else {}
    if "--reviewed" in sys.argv:
        commit, *labels = sys.argv[sys.argv.index("--reviewed") + 1:]
        if labels == ["all"]:
            labels = [n["label"] for n in nodes if n.get("review")]
        for label in labels:
            for d in by_label[label]["lean"]:
                reviewed[d] = {"statement": main_lib[d][2], "commit": commit}
        REVIEWED.write_text(json.dumps(dict(sorted(reviewed.items())), indent=1) + "\n")
    bad, changed_since = [], []
    for n in nodes:
        found = [d for d in n["lean"] if d in main_lib]
        drafted = [d for d in n["lean"] if d in draft]
        ok = [d for d in found if main_lib[d][1] <= ALLOWED]
        bad += [d for d in found if d not in ok]
        stale = [d for d in found if reviewed.get(d, {}).get("statement") != main_lib[d][2]]
        review = n.get("review", "")
        if review and stale:
            review = ""
            changed_since += stale
        if n.get("blocked"):
            n["state"] = "BLOCKED"
        elif not n["lean"]:
            n["state"] = "NOT STARTED"
        elif len(ok) == len(n["lean"]):
            n["state"] = "SEMANTICALLY REVIEWED" if review else "KERNEL VERIFIED"
        elif found or any("Wip" in draft[d][0] for d in drafted):
            n["state"] = "IN PROGRESS"
        elif drafted:
            n["state"] = "STATEMENT REVIEWED" if review else "STATEMENT DRAFTED"
        else:
            n["state"] = "IN PROGRESS" if n.get("owner") else "NOT STARTED"

    # A node is fully verified if it is reviewed and all its dependencies are fully verified.
    changed = True
    while changed:
        changed = False
        for n in nodes:
            if n["state"] == "SEMANTICALLY REVIEWED" and all(
                    by_label[d]["state"] == "FULLY VERIFIED" for d in n["deps"]):
                n["state"] = "FULLY VERIFIED"
                changed = True

    out = ["# Dependencies", "",
           "The Lean statements, with the labels of the paper, are in `Challenge/Labels.lean`.", "",
           "Generated by `scripts/graph.py` from `Audit/graph.toml`; do not edit by hand. The state of",
           "each node is computed by asking Lean whether the declarations exist and which axioms they",
           "use. KERNEL VERIFIED: all the declarations are proved without `sorry`, in `Davenport/` or, for some",
           "external results, in Mathlib and `vendor/`, and use only `propext`, `Classical.choice`,",
           "`Quot.sound`. SEMANTICALLY REVIEWED: moreover the statement has passed the independent review",
           "recorded in the last column, with the commit at which it was made, and has not changed since.",
           "FULLY VERIFIED: moreover all the dependencies are FULLY VERIFIED.", "",
           "The direct dependencies are those of the formalized proofs (`scripts/graph_deps.py` compares them",
           "with the terms accepted by Lean). *Paper* marks a result quoted in the proof of the paper which the",
           "formalized proof does not use directly; see `docs/DIFFERENCES.md`.", ""]
    for role, title in [("main", "Needed for `thm:main` and `thm:one-faithful-prime`"),
                        ("external", "External results"), ("accessory", "Accessory results")]:
        sel = [n for n in nodes if n["role"] == role]
        done = sum(ORDER.index(n["state"]) >= ORDER.index("KERNEL VERIFIED") for n in sel)
        out += [f"## {title}", "", f"{done} of {len(sel)} closed.", "",
                "| Paper | Label (line) | Statement | Lean | Direct dependencies | State | Review |",
                "|---|---|---|---|---|---|---|"]
        for n in sorted(sel, key=lambda n: n["line"]):
            lean = "<br>".join(f"`{d.removeprefix('Davenport.')}`" + (
                f" ({link(main_lib[d][0])})" if d in main_lib else
                f" (*{draft[d][0]}*)" if d in draft else " (—)") for d in n["lean"])
            deps = ", ".join(f"`{d}`" for d in n["deps"])
            if n.get("paper_only"):
                deps += "<br>*Paper*: " + ", ".join(f"`{d}`" for d in n["paper_only"])
            note = n["statement"] + (f". Source: {n['source']}" if "source" in n else "")
            note += f". **Obstacle**: {n['blocked']}" if n.get("blocked") else ""
            note = note.replace("|", "\\|")
            review = n.get("review", "")
            if review:
                commits = sorted({reviewed[d]["commit"] for d in n["lean"] if d in reviewed})
                review += "".join(f", `{c}`" for c in commits)
            out.append(f"| {n['ref']} | `{n['label']}` ({n['line']}) | **{n['title']}.** {note} | {lean} | {deps} "
                       f"| {n['state']} | {review} |")
        out.append("")
    out += ["## Graph", "", "```mermaid", "graph BT"]
    ids = {n["label"]: f"n{i}" for i, n in enumerate(nodes)}
    for n in nodes:
        if n["role"] != "accessory":
            out.append(f'  {ids[n["label"]]}["{n["label"]}"]')
    for n in nodes:
        if n["role"] != "accessory":
            out += [f'  {ids[d]} --> {ids[n["label"]]}' for d in n["deps"]]
    closed = [ids[n["label"]] for n in nodes if n["role"] != "accessory"
              and ORDER.index(n["state"]) >= ORDER.index("KERNEL VERIFIED")]
    out += ["  classDef closed fill:#bfe3c0,stroke:#2e7d32;",
            "  class " + ",".join(closed) + " closed;", "```", ""]
    text = "\n".join(out)
    target = ROOT / "DEPENDENCIES.md"

    lost = sorted(set(reviewed) - set(names))
    failed = bool(bad or changed_since or lost or used - ALLOWED)
    for d in bad:
        print("non-standard axioms:", d, sorted(main_lib[d][1] - ALLOWED))
    if used - ALLOWED:
        print("non-standard axioms in the library:", sorted(used - ALLOWED))
    for d in changed_since:
        print("not reviewed in its present form:", d)
    for d in lost:
        print("reviewed, but in no node of the graph:", d)
    incomplete = [n for n in nodes if n["state"] != "FULLY VERIFIED"]
    for n in incomplete:
        print(f"{n['state']}: {n['label']}")
    states = collections.Counter(n["state"] for n in nodes)
    print(f"{len(nodes)} nodes with {len(names)} declarations: " + ", ".join(
        f"{k} {state}" for state, k in states.items()) + f". The {total} declarations of the library use the axioms "
        + (", ".join(sorted(used)) or "none") + ".")
    if check:
        if not target.exists() or target.read_text() != text:
            print("DEPENDENCIES.md is not up to date")
            failed = True
        failed |= bool(incomplete) and "--draft" not in sys.argv
    else:
        target.write_text(text)
        state = {n["label"]: {"state": n["state"], "lean": {d: main_lib[d][0] for d in n["lean"]
                                                            if d in main_lib}} for n in nodes}
        (ROOT / "Audit/state.json").write_text(json.dumps(state, indent=1, ensure_ascii=False) + "\n")
    sys.exit(1 if failed else 0)


main()

#!/usr/bin/env -S python3 -I
"""Write `Challenge/Labels.lean` and `Audit/comparator/labels.json`: all the statements of the paper in one file.

The statements and the definitions are copied from the library: for each declaration of `Audit/graph.toml`, and for each
declaration of the library on which the meaning of one of these depends, the text of the statement, with `sorry` in the
place of the proof, and the commands (`namespace`, `open`, `variable`, ...) which are in force there. The result
depends only on Mathlib, and `lake comparator` checks that the library proves exactly these statements. The file is
frozen like the others of the Challenge: to write it again is a change of the approved statements.
"""
import json
import pathlib
import re
import subprocess
import sys
import tempfile
import tomllib

ROOT = pathlib.Path(__file__).resolve().parent.parent

LEAN = """import Davenport
import Lean
open Lean Elab Command

def meaning (ci : ConstantInfo) : List Expr :=
  match ci with
  | .defnInfo i => [i.type, i.value]
  | ci => [ci.type]

partial def support (env : Environment) (n : Name) (s : NameSet) : NameSet := Id.run do
  if s.contains n then return s
  let some ci := env.find? n | return s
  let some j := env.getModuleIdxFor? n | return s
  let m := env.header.moduleNames[j]!
  unless (`Davenport).isPrefixOf m || (`PaperLib).isPrefixOf m do return s
  let mut s := s.insert n
  for e in meaning ci do
    for d in e.getUsedConstants do s := support env d s
  if let .inductInfo i := ci then
    for d in i.ctors do s := support env d s
  return s

run_cmd do
  let env ← getEnv
  let mut s : NameSet := {{}}
  for n in [{names}] do s := support env n s
  let mut out : Array String := #[]
  for n in s.toList do
    let some j := env.getModuleIdxFor? n | continue
    let range ← liftCoreM (findDeclarationRanges? n)
    let lines := match range with | some r => s!"{{r.range.pos.line}} {{r.range.endPos.line}}" | none => "0 0"
    out := out.push s!"{{n}} {{j.toNat}} {{env.header.moduleNames[j]!}} {{lines}}"
  IO.FS.writeFile {answer} ("\\n".intercalate out.toList)
"""


THEOREMS = """import Challenge.Labels
import Lean
open Lean

run_cmd do
  let env ← getEnv
  let names := env.constants.fold (init := #[]) fun (a : Array String) n ci =>
    if (env.getModuleIdxFor? n).any (env.header.moduleNames[·]! == `Challenge.Labels) && ci matches .thmInfo _ &&
      !n.isInternalDetail then a.push n.toString else a
  IO.FS.writeFile {answer} ("\\n".intercalate names.toList)
"""


def ask(question, **fields):
    """The lines which Lean writes in the file `answer`."""
    with tempfile.TemporaryDirectory() as directory:
        path, answer = pathlib.Path(directory) / "question.lean", pathlib.Path(directory) / "answer"
        path.write_text(question.format(answer=json.dumps(str(answer)), **fields))
        run = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT, text=True, capture_output=True)
        if run.returncode:
            sys.exit(run.stdout + run.stderr)
        return answer.read_text().split("\n")


def needed(names):
    """The declarations of the library on which the meaning of `names` depends, these included.

    [(index of the module, module, name, first line, last line)]"""
    rows = [line.split() for line in ask(LEAN, names=", ".join("`" + n for n in names))]
    return sorted((int(j), module, name, int(a), int(b)) for name, j, module, a, b in rows)


CONTEXT = re.compile(r"(?:@\[expose\] )?(?:public )?(?:noncomputable )?"
                     r"(?:namespace|section|end|open|variable|universe|omit|include)\b")


def commands(text):
    """[(first line, last line, text)] for the commands of a file: they begin at the beginning of a line."""
    lines, starts, inside = text.split("\n"), [], False
    for i, line in enumerate(lines):
        if not inside and line and not line[0].isspace():
            starts.append(i)
        for mark in re.findall(r"/-|-/", line):
            inside = mark == "/-"
    out = []
    for a, b in zip(starts, starts[1:] + [len(lines)]):
        out.append([a + 1, b, "\n".join(lines[a:b]).rstrip()])
    joined = []
    for a, b, t in out:
        if joined and not bare(joined[-1][2]) and not joined[-1][2].startswith("/-!"):
            joined[-1][1:] = [b, joined[-1][2] + "\n" + t]
        else:
            joined.append([a, b, t])
    return joined


def bare(text):
    """A command without documentation, attributes and prefixes like `omit ... in`: empty if there is nothing else."""
    text = re.sub(r"@\[[^\]]*(?:\]|\Z)", " ", re.sub(r"/-[\s\S]*?-/", " ", text))
    return re.sub(r"(?m)^\s*(?:set_option|omit|open|include|variable)\b.*\bin$", " ", text).strip()


def statement(text):
    """A theorem without its proof."""
    depth, i = 0, text.index("-/") + 2 if text.startswith("/--") else 0
    while i < len(text):
        if text[i] in "([{⟨":
            depth += 1
        elif text[i] in ")]}⟩":
            depth -= 1
        elif depth == 0 and text.startswith(":=", i):
            return text[:i].rstrip() + " := sorry"
        elif depth == 0 and text.startswith("\n  | ", i):
            return text[:i].rstrip() + " := sorry"
        i += 1
    sys.exit(f"no proof found in:\n{text}")


def pruned(kept):
    """Drop the scopes without declarations, and what follows the last declaration of a scope. `kept`: [(text, is it a
    declaration?)]; the scopes which are open at the end are closed."""
    stack = [[]]  # for each open scope, its commands: (text, is there a declaration?)
    for text, declaration in kept:
        if re.match(r"(?:noncomputable )?section\b|namespace\b", text) and not declaration:
            stack.append([(text, False)])
        elif re.match(r"end\b", text):
            close(stack, text)
        else:
            stack[-1].append((text, declaration))
    while len(stack) > 1:
        close(stack, "end" + "".join(re.findall(r"\A(?:namespace|section)( \S+)", stack[-1][0][0])))
    return [text for text, _ in stack[0]]


def close(stack, end):
    scope = stack.pop()
    while scope and not scope[-1][1]:
        scope.pop()
    if scope:
        stack[-1].append(("\n\n".join(text for text, _ in scope) + "\n\n" + end, True))


def main():
    nodes = tomllib.loads((ROOT / "Audit/graph.toml").read_text())["node"]
    labels = {}
    for n in nodes:
        for d in n["lean"]:
            labels.setdefault(d, []).append(f"-- `{n['label']}`, {n['ref']}: `{d}`")
    modules = {}
    for j, module, name, a, b in needed(sorted(labels)):
        modules.setdefault((j, module), []).append((name, a, b))
    imports, parts = set(), []
    for (_, module), declarations in sorted(modules.items()):
        folder = "vendor/formal-papers/" if module.startswith("PaperLib") else ""
        path = ROOT / (folder + module.replace(".", "/") + ".lean")
        text = path.read_text()
        imports |= set(re.findall(r"(?m)^(?:public )?import (Mathlib\S*)", text))
        kept = []
        for a, b, t in commands(text):
            here = [d for d in declarations if a <= d[2] and d[1] <= b]
            if here:
                if re.match(r"(?:protected )?(?:theorem|lemma)\b", bare(t)):
                    t = statement(t)
                kept.append(("\n".join([line for d in here for line in labels.pop(d[0], [])] + [t]), True))
            elif CONTEXT.match(t) and CONTEXT.match(bare(t)):
                kept.append((re.sub(r"^@\[expose\] public ", "", t), False))
        parts.append(f"/-! ### `{path.relative_to(ROOT)}` -/\n\n" + "\n\n".join(pruned(kept)) + "\n")
    parts.append("\n".join(["/-! ### Results of Mathlib -/", "", *(x for lines in labels.values() for x in lines), ""]))
    body = "\n".join(parts)
    library = "\n".join(path.read_text() for path in (ROOT / "Davenport").rglob("*.lean"))
    for name in set(re.findall(r"(?m)^namespace (?:\S+\.)?(\S+)$", library)):
        if not re.search(rf"(?m)^namespace (?:\S+\.)?{name}$", body):  # nothing of it is here: it cannot be opened
            body = body.replace(f"\nopen {name}\n", "")
    text = (ROOT / "Challenge/Main.lean").read_text()
    header = text[:text.index("public import")] + "".join(f"public import {m}\n" for m in sorted(imports))
    (ROOT / "Challenge/Labels.lean").write_text(header + DOC + body)
    if subprocess.run(["lake", "build", "Challenge.Labels"], cwd=ROOT, capture_output=True).returncode:
        sys.exit("Challenge/Labels.lean does not compile")
    names = ask(THEOREMS)
    compared = {row[2] for row in needed(names)}
    if missing := [d[0] for v in modules.values() for d in v if d[0] not in compared]:
        sys.exit(f"The comparator would not look at {missing}: they occur in no statement of a theorem")
    config = json.loads((ROOT / "Audit/comparator/further.json").read_text())
    config |= {"challenge_module": "Challenge.Labels", "theorem_names": sorted(names)}
    (ROOT / "Audit/comparator/labels.json").write_text(json.dumps(config, indent=2) + "\n")
    print(f"{len(names)} theorems from {len(modules)} files, {sum(len(v) for v in modules.values())} declarations; "
          f"{len(labels)} declarations of the graph are in Mathlib")


DOC = """
/-!
# All the statements of the paper

This file contains the Lean statements of all the results of arXiv:2612.37532v1, in the form in which the library proves
them, with all their definitions. It imports only Mathlib, and all the proofs are `sorry` on purpose: see
`Challenge/README.md`. The order is that of the library.

Before a declaration which corresponds to a label of the paper there is a line with the label, the number in the paper
and the full name of the declaration. A label can correspond to several declarations, and a declaration to several
labels. The labels without a colon, or which are not in the source of the paper, are those of `Audit/graph.toml` for
definitions, results of the literature and claims made in the text; the last section lists those for which there is a
theorem of Mathlib. The declarations without a label are needed by the others.

The file has been written by `scripts/challenge_labels.py` from the statements reviewed at commit `f226bcd`.
-/

@[expose] public section

"""

if __name__ == "__main__":
    main()

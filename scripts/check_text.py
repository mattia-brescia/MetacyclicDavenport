#!/usr/bin/env python3
"""Checks on the text of the repository. No code of the library is run. Exit code 0 if everything is in order.

1. The source of the paper and the files taken from other authors are the original ones, and there are no others
   (`sources/SHA256SUMS`, `vendor/SHA256SUMS`).
2. The files of the Challenge are the approved versions (table of `Challenge/README.md`), and the configurations of
   the comparator name all their theorems and permit only the three standard axioms.
3. `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` contain a release of Lean, fixed commits of official
   repositories, the libraries of the project, and only options which do not concern the kernel.
4. No Lean file contains a word by which a proof can avoid the kernel or assume something, code can be run during the
   compilation, or the usual notation can change its meaning. Only the Challenge contains `sorry`.
5. `Davenport.lean` imports every file of the library, and the library imports only itself, Mathlib and `PaperLib`.
6. Every label of the paper, except those of the sections, is a node of `Audit/graph.toml`.

These checks find mistakes and simple tricks. They do not replace `lake comparator` and `lake check`: see
docs/VERIFY.md.
"""
import hashlib
import json
import pathlib
import re
import sys
import tomllib

ROOT = pathlib.Path(__file__).resolve().parent.parent
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
problems = []


def fail(message):
    problems.append(message)


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


# 1. Files which are not ours.

def check_sums(folder, tree):
    """The files under `folder/tree` are those listed in `folder/SHA256SUMS`, with the same content."""
    listed = {}
    for line in (ROOT / folder / "SHA256SUMS").read_text().splitlines():
        digest, name = line.split(maxsplit=1)
        listed[name] = digest
    present = {str(p.relative_to(ROOT / folder)) for p in (ROOT / folder / tree).rglob("*")
               if p.is_file() and p.name != ".DS_Store"}
    for name in sorted(present ^ set(listed)):
        fail(f"{folder}/{name}: " + ("not listed in SHA256SUMS" if name in present else "missing"))
    for name in sorted(present & set(listed)):
        if sha256(ROOT / folder / name) != listed[name]:
            fail(f"{folder}/{name} is not the original file")


# 2. The Challenge.

def code(text):
    """The text of a Lean file without comments (which can be nested); the line breaks are kept."""
    out, i, n = [], 0, len(text)
    while i < n:
        if text.startswith("--", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
        elif text.startswith("/-", i):
            depth, j = 1, i + 2
            while j < n and depth:
                if text.startswith("/-", j):
                    depth, j = depth + 1, j + 2
                elif text.startswith("-/", j):
                    depth, j = depth - 1, j + 2
                else:
                    j += 1
        else:
            out.append(text[i])
            i += 1
            continue
        out.append(" " + "\n" * text.count("\n", i, j))
        i = j
    return "".join(out)


def theorems(path):
    """Full names of the theorems of a file whose commands begin at the beginning of a line."""
    names, scopes = [], []
    for line in code(path.read_text()).split("\n"):
        if m := re.match(r"(?:@\[[^\]]*\]\s*)?(?:theorem|lemma)\s+(\S+)", line):
            names.append(".".join([s for s in scopes if s] + [m[1]]))
        elif m := re.match(r"namespace\s+(\S+)", line):
            scopes.append(m[1])
        elif re.match(r"(?:@\[expose\]\s+)?(?:public\s+|noncomputable\s+)*section\b", line):
            scopes.append("")
        elif re.match(r"end\b", line):
            scopes.pop()
    return names


def check_challenge():
    approved = {}
    for line in (ROOT / "Challenge/README.md").read_text().splitlines():
        if m := re.match(r"\|[^|]*\| `(Challenge/\w+\.lean)` \| `([0-9a-f]{64})` \|", line):
            approved[m[1]] = m[2]
    configs = {}
    for path in [ROOT / "comparator.json", *sorted((ROOT / "Audit/comparator").glob("*.json"))]:
        config = json.loads(path.read_text())
        module, name = config.pop("challenge_module"), path.relative_to(ROOT)
        if module in configs:
            fail(f"{name}: a second configuration for {module}")
        configs[module] = config["theorem_names"]
        if config.pop("solution_module") != "Davenport" or config.pop("definition_names") != []:
            fail(f"{name}: the solution is not `Davenport`, or there are definitions to be filled in")
        if not set(config.pop("permitted_axioms")) <= AXIOMS:
            fail(f"{name}: permits an axiom which is not standard")
        config.pop("theorem_names")
        if config:
            fail(f"{name}: unknown fields {sorted(config)}")
    total = 0
    for path in sorted((ROOT / "Challenge").rglob("*.lean")):
        name = str(path.relative_to(ROOT))
        if name not in approved:
            fail(f"{name}: no approved version in Challenge/README.md")
        elif approved[name] != sha256(path):
            fail(f"{name} is not the approved version")
        module = name.removesuffix(".lean").replace("/", ".")
        found, listed = theorems(path), configs.pop(module, [])
        total += len(found)
        if sorted(found) != sorted(listed):
            fail(f"{name}: the comparator is not asked about {sorted(set(found) - set(listed))}, "
                 f"or is asked about {sorted(set(listed) - set(found))}")
    for module in configs:
        fail(f"there is a configuration of the comparator for {module}, which does not exist")
    return total


# 3. Lake.

def check_lake():
    if not re.fullmatch(r"leanprover/lean4:v\d+\.\d+\.\d+", (ROOT / "lean-toolchain").read_text().strip()):
        fail("lean-toolchain is not a release of Lean")
    lake = tomllib.loads((ROOT / "lakefile.toml").read_text())
    options = {"pp.unicode.fun", "autoImplicit", "relaxedAutoImplicit", "maxSynthPendingDepth"}

    def flat(table, prefix=""):
        for key, value in table.items():
            if isinstance(value, dict):
                yield from flat(value, prefix + key + ".")
            else:
                yield prefix + key
    for option in flat(lake.pop("leanOptions", {})):
        if option not in options and not option.startswith("weak.linter."):
            fail(f"lakefile.toml: option {option}")
    for library in lake.pop("lean_lib"):
        if not set(library) <= {"name", "srcDir", "globs"}:
            fail(f"lakefile.toml: library {library['name']} has fields {sorted(library)}")
    if lake.pop("defaultTargets", []) != ["Davenport"]:
        fail("lakefile.toml: the default target, on which `lake check` works, is not `Davenport`")
    required = lake.pop("require")
    for key in ["name", "version", "description", "keywords"]:
        lake.pop(key, None)
    if lake:
        fail(f"lakefile.toml: unknown fields {sorted(lake)}")
    packages = {p["name"]: p for p in json.loads((ROOT / "lake-manifest.json").read_text())["packages"]}
    if [(r["name"], r["git"], r["rev"]) for r in required] != [
            ("mathlib", "https://github.com/leanprover-community/mathlib4.git", packages["mathlib"]["rev"])]:
        fail("lakefile.toml: the only requirement should be Mathlib, at the commit of lake-manifest.json")
    for name, p in packages.items():
        if (p["type"] != "git" or not re.match(r"https://github\.com/leanprover(-community)?/[\w-]+(\.git)?$", p["url"])
                or not re.fullmatch(r"[0-9a-f]{40}", p["rev"])):
            fail(f"lake-manifest.json: {name} is not a fixed commit of an official repository")


# 4 and 5. The Lean files.

KERNEL = """sorry admit axiom native_decide native bv_decide opaque unsafe partial implemented_by extern csimp
    ofReduceBool ofReduceNat reduceBool reduceNat trustCompiler skipKernelTC"""
COMPILATION = """run_cmd run_tac run_elab run_meta by_elab elab elab_rules macro macro_rules syntax
    declare_syntax_cat initialize builtin_initialize simproc dsimproc simproc_decl dsimproc_decl #eval #exit meta
    Lean Elab Meta IO"""
MEANING = """notation notation3 infix infixl infixr prefix postfix unif_hint instance attribute local export
    renaming"""
WORDS = set(f"{KERNEL} {COMPILATION} {MEANING}".split())
OPTIONS = r"linter\.[\w.]+|maxHeartbeats|maxRecDepth|synthInstance\.\w+"


def check_lean(paths, imports, allowed=()):
    for path in paths:
        name = path.relative_to(ROOT)
        for i, line in enumerate(code(path.read_text()).split("\n"), 1):
            words = {w for w in re.findall(r"(?<![\w.'])#?[A-Za-z_][\w']*", line)} & (WORDS - set(allowed))
            if re.search(r"\bscoped\s+(?=instance|notation|infix|prefix|postfix|macro|syntax|elab)", line):
                words.add("scoped")
            for option in re.findall(r"\bset_option\s+(\S+)", line):
                if not re.fullmatch(OPTIONS, option):
                    words.add(f"set_option {option}")
            for mark in '"«':
                if mark in line:  # the comments cannot be recognized with certainty
                    words.add(mark)
            if m := re.match(r"\s*(?:public\s+)?import\s+(?:all\s+)?([\w.]+)", line):
                if m[1].split(".")[0] not in imports:
                    words.add(f"import {m[1]}")
            for word in sorted(words):
                fail(f"{name}:{i}: `{word}` is not allowed here")


def check_library():
    library = sorted((ROOT / "Davenport").rglob("*.lean"))
    check_lean([ROOT / "Davenport.lean", *library], {"Mathlib", "Davenport", "PaperLib"})
    check_lean(sorted((ROOT / "vendor").rglob("*.lean")), {"Mathlib", "PaperLib"})
    check_lean(sorted((ROOT / "Challenge").rglob("*.lean")), {"Mathlib", "Challenge"}, {"sorry"})
    check_lean(sorted((ROOT / "Tests").rglob("*.lean")), {"Mathlib", "Davenport", "PaperLib", "Tests"})
    check_lean([ROOT / "Showcase.lean"], {"Davenport"})
    imported = set(re.findall(r"(?m)^public import (\S+)$", code((ROOT / "Davenport.lean").read_text())))
    for path in library:
        module = str(path.relative_to(ROOT)).removesuffix(".lean").replace("/", ".")
        if module not in imported:
            fail(f"{module} is not imported by Davenport.lean")
    return len(library)


# 6. The graph.

def check_labels():
    source = (ROOT / "sources/arXiv-2612.37532v1/Bass_multiwise.tex").read_text()
    nodes = {n["label"] for n in tomllib.loads((ROOT / "Audit/graph.toml").read_text())["node"]}
    formulas = {"eq:bass", "eq:cost"}  # part of the statements of `thm:main` and `loc:thm:main`
    labels = [s for s in re.findall(r"\\label\{([^}]*)\}", source) if "sec:" not in s and s not in formulas]
    for label in labels:
        if label not in nodes:
            fail(f"Audit/graph.toml: the label {label} of the paper has no node")
    return len(labels)


check_sums("sources", "arXiv-2612.37532v1")
check_sums("vendor", "formal-papers")
in_challenge = check_challenge()
check_lake()
files = check_library()
labels = check_labels()
for problem in problems:
    print("FAIL:", problem)
if not problems:
    print(f"Text: in order ({files} files of the library, {in_challenge} theorems in the Challenge, "
          f"{labels} labels of the paper).")
sys.exit(1 if problems else 0)

#!/usr/bin/env -S python3 -I
"""Checks on the text of the repository. No code of the library is run. Exit code 0 if everything is in order.

With the option --draft, for work in progress, the graph can contain nodes and declarations which are not yet in the
Challenge.

1. The source of the paper and the files taken from other authors are the original ones, and there are no others
   (`sources/SHA256SUMS`, `vendor/SHA256SUMS`).
2. The files of the Challenge are the approved versions (table of `Challenge/README.md`), and the configurations of
   the comparator name all their theorems and permit only the three standard axioms.
3. `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` contain a release of Lean, fixed commits of official
   repositories, the libraries of the project, and only options which do not concern the kernel; no other file
   configures Lake.
4. No Lean file contains a word or an attribute by which a proof can avoid the kernel or assume something, code can be
   run during the compilation, or the usual notation can change its meaning. Only the Challenge contains `sorry`. The
   comments have a form which leaves no doubt about where they end.
5. `Davenport.lean` imports every file of the library; the library imports only itself, Mathlib and `PaperLib`, and
   nothing which has not been examined.
6. Every label of the paper, except those of the sections, is in `Challenge/Labels.lean`, and corresponds there to the
   same declarations as in `Audit/graph.toml`.

These checks find mistakes and simple tricks. They do not replace `lake comparator` and `lake check`: see
docs/VERIFY.md.
"""
import functools
import hashlib
import json
import pathlib
import re
import sys
import tomllib
import unicodedata

ROOT = pathlib.Path(__file__).resolve().parent.parent
LABELS = "Challenge/Labels.lean"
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


# Reading a Lean file.

MARK = re.compile(r"--|/-|-/")
OPENING = re.compile(r"/-[-!]?[ \n]+[^-/ \n]")


@functools.cache
def code(path):
    """The text of a Lean file without comments; the line breaks are kept.

    Lean has its own ways of reading a comment: `/-/- -/` is closed, `//-` opens nothing. The comments of this
    repository are plain: the opening follows a blank and is followed by a blank, and the text neither begins with `-`
    or `/` nor contains another opening. For any other form, or for characters which are not visible, there is an error.
    """
    name, text = path.relative_to(ROOT), path.read_bytes().decode()
    for c in sorted(set(text) - {" ", "\n"}):
        if unicodedata.category(c)[0] in "CZ":
            fail(f"{name}: the character U+{ord(c):04X} is not allowed")
    out, i = [], 0
    while m := MARK.search(text, i):
        start = m.start()
        plain = start == 0 or text[start - 1] in " \n"
        if m[0] == "--":
            end = text.find("\n", start)
            end = len(text) if end < 0 else end
        else:
            close = text.find("-/", start + 2)
            end = len(text) if close < 0 else close + 2
            plain = plain and close > 0 and OPENING.match(text, start) and "/-" not in text[start + 2:close + 1]
        if not plain:
            fail(f"{name}:{text.count(chr(10), 0, start) + 1}: a comment of an unusual form")
        out += [text[i:start], " ", "\n" * text.count("\n", start, end)]
        i = end
    return "".join(out) + text[i:]


# 2. The Challenge.

def theorems(path):
    """Full names of the theorems of a file whose commands begin at the beginning of a line."""
    names, scopes = [], []
    for line in code(path).split("\n"):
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
        found, listed = set(theorems(path)), set(configs.pop(module, []))
        total += len(listed)
        if found - listed:  # there can be others in the list: those generated by `to_additive`
            fail(f"{name}: the comparator is not asked about {sorted(found - listed)}")
    for module in configs:
        fail(f"there is a configuration of the comparator for {module}, which does not exist")
    return total


# 3. Lake.

LIBRARIES = [("Davenport", {}), ("PaperLib", {"srcDir": "vendor/formal-papers", "globs": ["PaperLib.+"]})] + [
    (name, {"globs": [name + ".+"]}) for name in ["Challenge", "Skeleton", "Wip", "Tests", "Audit"]]


def check_lake():
    for name in ["lakefile.lean", ".lake/package-overrides.json"]:
        if (ROOT / name).exists():
            fail(f"{name}: Lake would use it in addition to the files examined here, or instead of them")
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
    if [(library.pop("name"), library) for library in lake.pop("lean_lib")] != LIBRARIES:
        fail("lakefile.toml: the libraries are not those which this script knows")
    if lake.pop("defaultTargets", []) != ["Davenport"]:
        fail("lakefile.toml: the default target, on which `lake check` works, is not `Davenport`")
    required = lake.pop("require")
    for key in ["name", "version", "description", "keywords"]:
        lake.pop(key, None)
    if lake:
        fail(f"lakefile.toml: unknown fields {sorted(lake)}")
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    if manifest["lakeDir"] != ".lake" or manifest["packagesDir"] != ".lake/packages":
        fail("lake-manifest.json: unusual directories")
    packages = {p["name"]: p for p in manifest["packages"]}
    if [(r["name"], r["git"], r["rev"]) for r in required] != [
            ("mathlib", "https://github.com/leanprover-community/mathlib4.git", packages["mathlib"]["rev"])]:
        fail("lakefile.toml: the only requirement should be Mathlib, at the commit of lake-manifest.json")
    for name, p in packages.items():
        if (p["type"] != "git" or not re.fullmatch(r"\w+", name) or not re.fullmatch(r"[0-9a-f]{40}", p["rev"])
                or not re.fullmatch(r"https://github\.com/leanprover(-community)?/[\w-]+(\.git)?", p["url"])
                or p["subDir"] is not None or p["manifestFile"] != "lake-manifest.json"
                or p["configFile"] not in ("lakefile.toml", "lakefile.lean")):
            fail(f"lake-manifest.json: {name} is not a fixed commit of an official repository")


# 4 and 5. The Lean files.

# Not even as a part of another word.
PARTS = """sorry unsafe opaque implemented_by native_decide bv_decide ofReduce reduceBool reduceNat trustCompiler
    skipKernelTC run_cmd run_tac run_elab run_meta by_elab elab_rules macro_rules eval% declare_ register_ initialize
    simproc unif_hint"""
# As words: what assumes something or is not seen by the kernel; what is run during the compilation, options of tactics
# included; what changes the meaning of the notation.
WORDS = """admit axiom native partial extern csimp
    elab macro syntax meta Lean Elab Meta IO prelude
    config oracle preprocessors discharge discharger proc suspend
    notation notation3 infix infixl infixr prefix postfix instance attribute local export renaming"""
FORBIDDEN = re.compile("|".join(map(re.escape, PARTS.split())) + r"|(?<![A-Za-z_])(?:" + "|".join(WORDS.split())
                       + r")(?![A-Za-z0-9_'])" + r"|#[a-z]{2}\w*|\b0[xX]")
OPTIONS = re.compile(r"linter\.[\w.]+|maxHeartbeats|maxRecDepth|synthInstance\.\w+")
ATTRIBUTE = r"expose|simp|grind =|to_additive(?: \(attr := (?:simp|simp high|grind =|simp, grind =)\))?(?: [\w.]+)?"
ATTRIBUTES = re.compile(rf"(?:{ATTRIBUTE})(?:, ?(?:{ATTRIBUTE}))*")


def modules(paths, folder=""):
    return {str(p.relative_to(ROOT / folder)).removesuffix(".lean").replace("/", "."): p for p in paths}


def check_lean(files, others, allowed=()):
    """`files`: {module: path}. They may import only each other, Mathlib and the modules in `others`."""
    for path in files.values():
        name, text = path.relative_to(ROOT), code(path)

        def error(position, what):
            fail(f"{name}:{text.count(chr(10), 0, position) + 1}: `{what}` is not allowed here")
        for m in FORBIDDEN.finditer(text):
            if m[0] not in allowed:
                error(m.start(), m[0])
        for m in re.finditer(r"set_option\s+(\S+)", text):
            if not OPTIONS.fullmatch(m[1]):
                error(m.start(), m[0])
        for m in re.finditer(r"@\[([^\]]*)\]?", text):
            if not ATTRIBUTES.fullmatch(" ".join(m[1].split())):
                error(m.start(), m[0])
        for m in re.finditer(r"\bimport\s+(?:all\s+)?(\S+)", text):
            if not re.fullmatch(r"Mathlib(\.\w+)*", m[1]) and m[1] not in files and m[1] not in others:
                error(m.start(), m[0])
        for m in re.finditer(r'["«]', text):  # with these, the comments cannot be recognized with certainty
            error(m.start(), m[0])


def check_library():
    def files(folder, base=""):
        return modules(sorted((ROOT / folder).rglob("*.lean")), base)
    library = {"Davenport": ROOT / "Davenport.lean", **files("Davenport")}
    vendor, challenge = files("vendor/formal-papers", "vendor/formal-papers"), files("Challenge")
    check_lean(library, vendor)
    check_lean(vendor, {})
    check_lean(challenge, {}, {"sorry"})
    check_lean(files("Tests"), library)
    check_lean({"Showcase": ROOT / "Showcase.lean"}, library, {"#check", "#print"})
    imported = set(re.findall(r"(?m)^public import (\S+)$", code(library.pop("Davenport"))))
    for module in sorted(set(library) - imported):
        fail(f"{module} is not imported by Davenport.lean")
    return len(library)


# 6. The graph.

def check_labels():
    source = (ROOT / "sources/arXiv-2612.37532v1/Bass_multiwise.tex").read_text()
    graph = {n["label"]: set(n["lean"]) for n in tomllib.loads((ROOT / "Audit/graph.toml").read_text())["node"]}
    nodes = {}
    for label, declaration in re.findall(r"(?m)^-- `([^`]*)`, .*: `([^`]*)`$", (ROOT / LABELS).read_text()):
        nodes.setdefault(label, set()).add(declaration)
    for label in sorted(set(graph) | set(nodes)):
        in_graph, in_challenge = graph.get(label, set()), nodes.get(label, set())
        if in_graph != in_challenge and not ("--draft" in sys.argv and in_challenge < in_graph):
            fail(f"Audit/graph.toml: {label} does not have the same declarations as in {LABELS}")
    formulas = {"eq:bass", "eq:cost"}  # part of the statements of `thm:main` and `loc:thm:main`
    labels = [s for s in re.findall(r"\\label\{([^}]*)\}", source) if "sec:" not in s and s not in formulas]
    for label in labels:
        if label not in nodes:
            fail(f"{LABELS}: the label {label} of the paper is missing")
    return len(labels)


def main():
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


if __name__ == "__main__":
    main()

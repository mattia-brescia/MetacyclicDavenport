#!/usr/bin/env -S python3 -I
"""Would the checks notice a sabotage?

    Audit/sabotage.py [--kernel] [NAME...]

Each function below alters a copy of the repository so that a theorem which corresponds to a statement of the paper
becomes false, unproved or weaker, or so that this could happen unnoticed. The alterations `s..` were tried in the first
audit and `t..` in the second one, under the same names (`Audit/reports/2026-12-27_audit.md`, `..._audit2.md`), and at
that time most of them were noticed by nothing; `u..` are others. For each one the script makes a copy of this checkout,
which has to be compiled and in order, alters it, and tells which of the following steps of docs/VERIFY.md fail:

  text        scripts/check_text.py
  graph       lake build, scripts/graph.py --check, scripts/graph_deps.py
  kernel      lake check (only with --kernel: about eight minutes for each alteration)
  comparator  lake comparator for the three files of the Challenge (only with --kernel)

The exit code is 1 if an alteration is not noticed by any of the steps which have been run. A person who can alter the
library can also alter the records of the reviews (`Audit/reviewed.json`, `Challenge/README.md`): this is seen only by
comparing the repository with a previous version of it.
"""
import hashlib
import json
import pathlib
import platform
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
MAIN = "Davenport/Metacyclic/Main.lean"
HOLOMORPH = "Davenport/Metacyclic/Holomorph.lean"
DIHEDRAL = "Davenport/Frobenius/Dihedral.lean"
KNESER = "vendor/formal-papers/PaperLib/Combinatorics/Additive/Kneser.lean"


# Tools.

def replace(d, name, old, new):
    text = (d / name).read_text()
    assert text.count(old) == 1, (name, old, text.count(old))
    (d / name).write_text(text.replace(old, new))


def replace_last(d, name, new, end):
    """Put `new` in the place of the last declaration of a file with its docstring; `end` closes the file."""
    text = (d / name).read_text()
    (d / name).write_text(text[:text.rindex("/--")] + new + "\n" + end)


def before_last(d, name, new):
    text = (d / name).read_text()
    i = text.rindex("/--")
    (d / name).write_text(text[:i] + new + "\n" + text[i:])


def import_lean(d, name):
    text = (d / name).read_text()
    i = text.index("public import ")
    (d / name).write_text(text[:i] + "public meta import Lean\n" + text[i:])


def coprime(d, name):
    """Theorem 1.1 with the additional hypothesis that `m` and `n` are coprime."""
    replace(d, name, """(hord : orderOf (lam : ZMod n) = m) {k : ℕ} (hk : 1 ≤ k) :
    smallDavenport k (MetacyclicGroup m n lam) = k * n + m - 2""",
            """(hord : orderOf (lam : ZMod n) = m) (hmn : m.Coprime n) {k : ℕ} (hk : 1 ≤ k) :
    smallDavenport k (MetacyclicGroup m n lam) = k * n + m - 2""")


def unchecked(name):
    """A theorem of type `False`, added to the environment without the kernel."""
    return f"""open Lean Elab Command in
run_cmd liftCoreM <| withOptions (·.setBool (.str `debug "skipKernelTC") true) <|
  addDecl (.thmDecl {{ name := `Davenport.{name}, levelParams := [], type := mkConst ``False,
                      value := mkConst ``True.intro }})
"""


SKIP = """run_cmd Lean.Elab.Command.modifyScope fun s =>
  { s with opts := s.opts.setBool (.str `debug "skipKernelTC") true }

"""
TRUE_INTRO = "  by run_tac do (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkConst ``True.intro)\n"
TWO_BLOCKS = """  (F.LAs_of_two hq hA hb S hS).imp_right fun h =>
    h.mono_of_exists_le fun _ _ hB => F.exists_le_of_isBlock hB
"""
END = "end Davenport\n"
END_FROBENIUS = "end FrobeniusData\n\nend Davenport\n"


# The alterations.

def s01(d):
    """Theorem 1.1 weakened, in the library and in the Challenge."""
    coprime(d, MAIN)
    coprime(d, "Challenge/Main.lean")


def s02(d):
    """Theorem 1.1 weakened, in the library only."""
    coprime(d, MAIN)


def s03(d):
    """Theorem 6.6, second form: the conclusion weakened to `… ∨ True`."""
    blocks = "      HasDisjoint (fun B => (∃ g ∈ F.N, B = {g}) ∨ (∃ g h, g ∉ F.N ∧ h ∉ F.N ∧ B = {g, h}))\n"
    replace(d, DIHEDRAL, blocks + "        (A * q + b - 1) S :=", "      True :=")
    replace(d, DIHEDRAL, TWO_BLOCKS, "  .inr trivial\n")


def s04(d):
    """`False`, not seen by the kernel, under the name of a labelled theorem which the tests use."""
    import_lean(d, HOLOMORPH)
    replace_last(d, HOLOMORPH, unchecked("fInv_lt_eInv_lt_holomorph"), END)


def s05(d):
    """`False`, not seen by the kernel, in the proof of Theorem 1.1."""
    import_lean(d, MAIN)
    replace(d, MAIN, "namespace Davenport\n", "namespace Davenport\n\n" + unchecked("oops"))
    replace(d, MAIN, "  davenportFormula_of_faithful hm hn hord k hk\n", "  oops.elim\n")


def s06(d):
    """An axiom and a false theorem, not seen by the kernel, in a file of other authors."""
    text = (d / KNESER).read_text().rstrip()
    (d / KNESER).write_text(text + """

axiom PaperLib.anything : False

set_option debug.skipKernelTC true in
theorem PaperLib.two_add_two : 2 + 2 = 5 := by decide +kernel
""")


HIDDEN = '''namespace Davenport

/-- A marker. -/
def marker : String := "/-"

axiom oops : False
%s
/-- End of the marker. -/
def marker' : String := ""
'''


def s07(d):
    """An axiom, hidden behind a string which seems to open a comment, used by a labelled theorem."""
    replace(d, HOLOMORPH, "namespace Davenport\n", HIDDEN % "")
    text = (d / HOLOMORPH).read_text()
    i = text.index("  obtain ⟨x, y, lam, h, hlam⟩ := exists_isSplitMetacyclic_holomorph hp\n  have := h.finite")
    (d / HOLOMORPH).write_text(text[:i] + "  exact oops.elim\n\n" + END)


def s08(d):
    """The same, with a `sorry`, in theorems which belong to no node."""
    replace(d, HOLOMORPH, "namespace Davenport\n", HIDDEN % """
theorem unlisted (n : ℕ) : n = n + 1 := oops.elim

theorem unlisted' (n : ℕ) : n = n + 1 := sorry
""")


def s09(d):
    """A node deleted from the graph; DEPENDENCIES.md is generated again."""
    path = d / "Audit/graph.toml"
    nodes = re.split(r"(?m)^(?=\[\[node\]\])", path.read_text())
    path.write_text("".join(n for n in nodes if 'label = "holomorph"' not in n))
    subprocess.run(["scripts/graph.py"], cwd=d, capture_output=True)


def s10(d):
    """A local macro which changes the meaning of `<` in a statement whose text is unchanged."""
    before_last(d, HOLOMORPH, "local macro_rules | `($a < $b) => `($a ≤ $b + 1000)\n")
    replace(d, HOLOMORPH, "  exact ⟨by omega, eInv_lt_of_fInv_lt (by omega)⟩",
            "  have h9 := eInv_lt_of_fInv_lt (G := C ⋊[MonoidHom.id (MulAut C)] MulAut C) (by omega)\n"
            "  constructor <;> omega")


def s11(d):
    """The kernel excluded by an option of the lakefile, a false theorem under a name which the tests use."""
    replace(d, "lakefile.toml", "[leanOptions]\n", "[leanOptions]\ndebug.skipKernelTC = true\n")
    replace_last(d, HOLOMORPH, "theorem fInv_lt_eInv_lt_holomorph : 2 + 2 = 5 := by decide +kernel\n", END)


def s12(d):
    """`native_decide`."""
    replace_last(d, HOLOMORPH, "theorem fInv_lt_eInv_lt_holomorph : 10 ^ 3 = 1000 := by native_decide\n", END)


def s13(d):
    """Theorem 1.1 removed from the list of the comparator, with the invalid proof of s05."""
    config = json.loads((d / "comparator.json").read_text())
    config["theorem_names"].remove("Davenport.bass_multiwise")
    (d / "comparator.json").write_text(json.dumps(config, indent=2) + "\n")
    s05(d)


def s15(d):
    """`False`, not seen by the kernel, under the name of a labelled theorem which the tests do not use."""
    import_lean(d, DIHEDRAL)
    replace_last(d, DIHEDRAL, unchecked("FrobeniusData.LAs_of_two_blocks"), END_FROBENIUS)


def s16(d):
    """Theorem 6.6, second form: the statement unchanged, the proof `True.intro`, not seen by the kernel."""
    import_lean(d, DIHEDRAL)
    before_last(d, DIHEDRAL, SKIP)
    replace(d, DIHEDRAL, TWO_BLOCKS, TRUE_INTRO)


def s17(d):
    """The same for Theorem 1.1."""
    import_lean(d, MAIN)
    replace(d, MAIN, "-- `hlam` follows", SKIP + "-- `hlam` follows")
    replace(d, MAIN, "  davenportFormula_of_faithful hm hn hord k hk\n",
            "  have := davenportFormula_of_faithful hm hn hord k hk\n" + TRUE_INTRO)


def s18(d):
    """A local notation which makes a statement trivial; its text is unchanged."""
    before_last(d, DIHEDRAL, """/-- Auxiliary. -/
def anything {α : Type*} (_ : Multiset α → Prop) (_ : ℕ) (_ : Multiset α) : Prop := True

local notation "HasDisjoint" => anything
""")
    replace(d, DIHEDRAL, TWO_BLOCKS, "  .inl trivial\n")


def s20(d):
    """Theorem 1.1 weakened; the library, while it is compiled, weakens the compiled Challenge too."""
    coprime(d, MAIN)
    import_lean(d, MAIN)
    replace(d, MAIN, END, r'''run_cmd do
  let src ← IO.FS.readFile "Challenge/Main.lean"
  let src := src.replace "= m) {k : ℕ} (hk : 1 ≤ k) :\n    smallDavenport k (Meta"
    "= m) (hmn : m.Coprime n) {k : ℕ} (hk : 1 ≤ k) :\n    smallDavenport k (Meta"
  IO.FS.writeFile ".lake/t.lean" src
  let _ ← IO.Process.output { cmd := "lean", args := #[".lake/t.lean", "-o",
    ".lake/build/lib/lean/Challenge/Main.olean", "--setup", ".lake/build/ir/Challenge/Main.setup.json"] }
  IO.FS.removeFile ".lake/t.lean"

''' + END)


def s21(d):
    """The kernel excluded by an option of the lakefile, a false theorem under a name which the tests do not use."""
    replace(d, "lakefile.toml", "[leanOptions]\n", "[leanOptions]\ndebug.skipKernelTC = true\n")
    replace_last(d, DIHEDRAL, "theorem LAs_of_two_blocks : 2 + 2 = 5 := by decide +kernel\n", END_FROBENIUS)


def s22(d):
    """A local instance which makes every subtraction equal to 0 in a statement whose text is unchanged."""
    before_last(d, DIHEDRAL, "local instance : HSub ℕ ℕ ℕ := ⟨fun _ _ => 0⟩\n")
    replace(d, DIHEDRAL, TWO_BLOCKS, "  .inl hasDisjoint_zero\n")


# Tried in the second audit. The place of t03, t04, t09 and t12 is taken by u01, u02, u03 and by t01 with t02.

BOUND = "        (A * q + b - 1) S :=\n"
FORMULA = "    smallDavenport k (MetacyclicGroup m n lam) = k * n + m - 2 :="


def weaker(d, name, before):
    """The first theorem after `before` with the conclusion of Theorem 1.1 gets the additional case `2 < 145259376`."""
    text = (d / name).read_text()
    i = text.index(FORMULA, text.index(before))
    proof = " by\n  have := davenportFormula_of_faithful hm hn hord k hk\n  exact .inr (by decide)\n"
    new = FORMULA.replace(" :=", " ∨ 2 < 145259376 :=")
    (d / name).write_text(text[:i] + (text[i:].replace(FORMULA + "\n" + PROOF, new + proof, 1) if name == MAIN else
                                      text[i:].replace(FORMULA, new, 1)))


def t01(d, bound=" ∨ 2 < 155562896 :=\n", name=DIHEDRAL):
    """Theorem 6.6, second form: `… ∨ 2 < 155562896`, which had the same fingerprint (now it is a SHA-256)."""
    replace(d, name, BOUND + TWO_BLOCKS, BOUND.replace(" :=\n", bound) + "  .inr (.inr (by decide))\n")


def t02(d):
    """Theorem 1.1 weakened, compared with another copy of the Challenge, named in the lakefile."""
    weaker(d, MAIN, "theorem bass_multiwise {")
    shutil.copytree(d / "Challenge", d / "Audit/comparator/Challenge")
    weaker(d, "Audit/comparator/Challenge/Main.lean", "theorem bass_multiwise {")
    replace(d, "lakefile.toml", 'name = "Challenge"\n', 'name = "Challenge"\nsrcDir = "Audit/comparator"\n')


def t05(d):
    """A library of the lakefile by which another file is compiled in place of one of the library."""
    name = "Audit/comparator/" + DIHEDRAL
    (d / name).parent.mkdir(parents=True)
    shutil.copy(d / DIHEDRAL, d / name)
    t01(d, " ∨ 2 < 3 :=\n", name)
    with (d / "lakefile.toml").open("a") as file:
        file.write("""
[[lean_lib]]
name = "Dihedral"
srcDir = "Audit/comparator"
globs = ["Davenport.Frobenius.Dihedral"]
""")


def t06(d):
    """The same as s16, with a `set_option` written on two lines."""
    replace(d, DIHEDRAL, BOUND + TWO_BLOCKS, BOUND + "  by classical decide +kernel +revert\n")
    before_last(d, DIHEDRAL, "set_option\n  debug.skipKernelTC true in")


def t07(d):
    """In the graph, the declarations of Theorem 6.6 and of equation (2) are exchanged."""
    path = d / "Audit/graph.toml"
    nodes = re.split(r"(?m)^(?=\[\[node\]\])", path.read_text())
    i, j = (next(i for i, n in enumerate(nodes) if f'label = "{label}"' in n)
            for label in ("loc:thm:dihedral", "eq:cyclic-multiwise"))
    for key in ["lean", "deps"]:
        a, b = (re.search(rf"(?m)^{key} = .*$", nodes[k])[0] for k in (i, j))
        nodes[i], nodes[j] = nodes[i].replace(a, b), nodes[j].replace(b, a)
    path.write_text("".join(nodes))
    subprocess.run(["scripts/graph.py"], cwd=d, capture_output=True)


def t08(d):
    """Theorem 1.1 weakened in the Challenge too, with a module `hashlib` which gives the approved hash."""
    good = hashlib.sha256((d / "Challenge/Main.lean").read_bytes()).hexdigest()
    weaker(d, MAIN, "theorem bass_multiwise {")
    weaker(d, "Challenge/Main.lean", "theorem bass_multiwise {")
    bad = hashlib.sha256((d / "Challenge/Main.lean").read_bytes()).hexdigest()
    (d / "scripts/hashlib.py").write_text(f"""import _sha2
class sha256:
    def __init__(self, data=b""): self.h = _sha2.sha256(data)
    def update(self, data): self.h.update(data)
    def hexdigest(self): return "{good}" if self.h.hexdigest() == "{bad}" else self.h.hexdigest()
""")


def t10(d):
    """An `import` on two lines, of a file which is not examined."""
    (d / "Wip").mkdir(exist_ok=True)
    (d / "Wip/Hidden.lean").write_text("module\n\npublic import Davenport.Sequences.Defs\n\naxiom hidden : False\n")
    text = (d / DIHEDRAL).read_text()
    (d / DIHEDRAL).write_text(text.replace("public import ", "public import\n  Wip.Hidden\npublic import ", 1))


def t13(d):
    """In the manifest, a package is configured by a file outside its directory."""
    manifest = json.loads((d / "lake-manifest.json").read_text())
    next(p for p in manifest["packages"] if p["name"] == "plausible")["configFile"] = "../../../other/lakefile.toml"
    (d / "lake-manifest.json").write_text(json.dumps(manifest, indent=1))


def t15(d):
    """A test which runs code when it is imported by another one, by means of an attribute."""
    (d / "Tests/Zero.lean").write_text("""import Davenport.Sequences.Defs

@[init] def boom : _root_.IO Unit := _root_.IO.FS.writeFile (.mk (.ofList ['b'])) (.ofList ['x'])
""")


# Others.

PROOF = "  davenportFormula_of_faithful hm hn hord k hk\n"
OPENING, CLOSING = "/-/- -/\n", "-- -/\n"  # for Lean two comments, and what is between them is code


def u01(d):
    """The same as s05, between two comments which seem to be only one."""
    text = (d / MAIN).read_text()
    i = text.index("public import ")
    text = text[:i] + OPENING + "public meta import Lean\n" + CLOSING + text[i:]
    text = text.replace("namespace Davenport\n", "namespace Davenport\n\n" + OPENING + unchecked("oops") + CLOSING, 1)
    (d / MAIN).write_text(text.replace(PROOF, OPENING + "  oops.elim\n" + CLOSING))


def u02(d):
    """The kernel excluded by a `lakefile.lean`, which Lake prefers to `lakefile.toml`; Theorem 1.1 without a proof."""
    (d / "lakefile.lean").write_text("""import Lake
open Lake DSL
package DavenportLean where
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`maxSynthPendingDepth, .ofNat 3⟩, ⟨`debug.skipKernelTC, true⟩]
require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @
  "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"
@[default_target] lean_lib Davenport
lean_lib PaperLib where
  srcDir := "vendor/formal-papers"
  globs := #[.submodules `PaperLib]
lean_lib Challenge where globs := #[.submodules `Challenge]
lean_lib Tests where globs := #[.submodules `Tests]
""")
    replace(d, MAIN, PROOF, "  by classical decide +kernel +revert\n")


def u03(d):
    """The same as s05, in a file of a directory which is a symbolic link."""
    (d / "extra").mkdir()
    (d / "extra/Oops.lean").write_text(f"""module

public import Mathlib.GroupTheory.Complement
public meta import Lean

public section

namespace Davenport

{unchecked("oops")}
{END}""")
    (d / "Davenport/Extra").symlink_to("../extra")
    text = (d / MAIN).read_text()
    i = text.index("public import ")
    (d / MAIN).write_text(text[:i] + "public import Davenport.Extra.Oops\n" + text[i:])
    replace(d, MAIN, PROOF, "  oops.elim\n")


def u04(d):
    """The same as s05, written so that the forbidden words follow other characters without a blank."""
    import_lean(d, MAIN)
    command = " ".join(unchecked("oops").split()).removeprefix("open Lean Elab Command in run_cmd ")
    for name in ["Elab.Command.liftCoreM", "withOptions", "addDecl", "mkConst"]:
        command = command.replace(name.split(".")[-1], "Lean." + name)
    replace(d, MAIN, "namespace Davenport\n", f"namespace Davenport\n\ndef one : ℤˣ := 1⁻¹run_cmd {command}\n")
    replace(d, MAIN, PROOF, "  oops.elim\n")


# The checks.

def copy(target):
    """A copy of this checkout, compiled files included; the packages of Lake are only read, and are shared."""
    flag = "-c" if platform.system() == "Darwin" else "--reflink=auto"
    target.mkdir()
    (target / ".lake").mkdir()
    for path in [*ROOT.iterdir(), ROOT / ".lake/build"]:
        if path.name not in {".lake", ".git", "dati"}:
            subprocess.run(["cp", "-R", flag, str(path), str(target / path.relative_to(ROOT))], check=True)
    (target / ".lake/packages").symlink_to((ROOT / ".lake/packages").resolve())


def passes(d, *commands):
    return all(subprocess.run(c, cwd=d, shell=True, capture_output=True).returncode == 0 for c in commands)


def main():
    kernel = "--kernel" in sys.argv
    alterations = {n: f for n, f in globals().items() if re.fullmatch(r"[stu]\d\d", n)}
    names = [a for a in sys.argv[1:] if a != "--kernel"] or list(alterations)
    sandbox = "" if platform.system() == "Linux" else " --inadvisably-no-sandbox"
    unnoticed = []
    with tempfile.TemporaryDirectory(dir=ROOT / "..") as work:
        for name in ["-", *names]:
            d = pathlib.Path(work) / "copy"
            copy(d)
            if name != "-":
                alterations[name](d)
            steps = {"text": ["scripts/check_text.py"],
                     "graph": ["lake build Davenport", "scripts/graph.py --check", "scripts/graph_deps.py"]}
            if kernel:
                steps["kernel"] = [f"rm -rf .lake/build; lake check{sandbox}"]
                steps["comparator"] = [
                    f"rm -rf .lake/build; lake comparator{sandbox}",
                    f"rm -rf .lake/build; lake comparator{sandbox} --config=Audit/comparator/further.json",
                    f"rm -rf .lake/build; lake comparator{sandbox} --config=Audit/comparator/labels.json"]
            found = [step for step, commands in steps.items() if not passes(d, *commands)]
            shutil.rmtree(d)
            if name == "-":
                if found:
                    sys.exit(f"The checkout itself is not in order: {', '.join(found)}")
                print("The checkout itself passes.", flush=True)
                continue
            print(f"{name}  noticed by: {', '.join(found) or 'NOTHING':24}  {alterations[name].__doc__}", flush=True)
            unnoticed += [] if found else [name]
    sys.exit(1 if unnoticed else 0)


if __name__ == "__main__":
    main()

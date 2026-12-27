#!/usr/bin/env -S python3 -I
"""Are the packages in `.lake/packages` those of `lake-manifest.json`, without local changes?

To be run after `lake exe cache get`. Exit code 0 if everything is in order. The release of Lean has to be that of
Mathlib; Mathlib has to be at the commit of `lake-manifest.json`, which is the one to which GitHub assigns the tag with
the name of that release; the other packages at the commits which Mathlib requires. So nothing is left to be trusted
but a release of Mathlib.
"""
import json
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
PACKAGES = ROOT / ".lake/packages"


def git(directory, *arguments):
    return subprocess.run(["git", "-C", directory, *arguments], capture_output=True, text=True).stdout.strip()


def manifest(directory):
    return {p["name"]: p["rev"] for p in json.loads((directory / "lake-manifest.json").read_text())["packages"]}


ours, theirs = manifest(ROOT), manifest(PACKAGES / "mathlib")
status = 0
for name, commit in ours.items():
    problems = []
    if git(PACKAGES / name, "rev-parse", "HEAD") != commit:
        problems.append("NOT THE COMMIT OF lake-manifest.json")
    if git(PACKAGES / name, "status", "--porcelain", "--ignored=no"):
        problems.append("LOCAL CHANGES")
    if name != "mathlib" and theirs.pop(name, None) != commit:
        problems.append("NOT THE COMMIT REQUIRED BY MATHLIB")
    print(name, commit[:12], ", ".join(problems) or "in order")
    status |= bool(problems)
if theirs:
    print("Packages of Mathlib which are not in lake-manifest.json:", sorted(theirs))
    status = 1
lean = (ROOT / "lean-toolchain").read_text().strip()
if lean != (PACKAGES / "mathlib/lean-toolchain").read_text().strip():
    print("The release of Lean is not that of Mathlib.")
    status = 1
tag = "refs/tags/" + lean.partition(":")[2]
answer = git(PACKAGES / "mathlib", "ls-remote", "https://github.com/leanprover-community/mathlib4", tag, tag + "^{}")
commits = [line.split()[0] for line in answer.splitlines()]  # the last one is that of the tag, if it is annotated
if commits[-1:] != [ours["mathlib"]]:
    print(f"The commit of Mathlib is not that of {tag}:", commits or "no answer from GitHub")
    status = 1
sys.exit(status)

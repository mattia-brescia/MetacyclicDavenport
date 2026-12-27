#!/usr/bin/env -S python3 -I
"""Are the packages in `.lake/packages` those of `lake-manifest.json`, without local changes?

To be run after `lake exe cache get`. Exit code 0 if everything is in order. Mathlib has to be at the commit required
by `lakefile.toml` (see scripts/check_text.py), the other packages at those which this commit of Mathlib requires, and
the release of Lean has to be that of Mathlib: so there is only one commit to be trusted.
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
if (ROOT / "lean-toolchain").read_text().strip() != (PACKAGES / "mathlib/lean-toolchain").read_text().strip():
    print("The release of Lean is not that of Mathlib.")
    status = 1
sys.exit(status)

#!/bin/bash
# Usage: scripts/new_worktree.sh NAME
# Creates ../worktrees/NAME on the branch work/NAME, sharing the Mathlib packages of this checkout.
set -euo pipefail
cd "$(dirname "$0")/.."
root="$(pwd)"
name="$1"
dest="$root/../worktrees/$name"
git worktree add -b "work/$name" "$dest" HEAD
mkdir -p "$dest/.lake"
ln -s "$root/.lake/packages" "$dest/.lake/packages"
# APFS clone: instantaneous and without using space.
[ -d "$root/.lake/build" ] && cp -Rc "$root/.lake/build" "$dest/.lake/build"
echo "$(cd "$dest" && pwd)"

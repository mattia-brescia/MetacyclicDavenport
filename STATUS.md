# Status

Updated 27 December 2026. The state of every node is computed by `scripts/graph.py` and is in
[DEPENDENCIES.md](DEPENDENCIES.md).

## Where the work stands

* **Theorem 1.1 (`thm:main`), Theorem 1.2 (`thm:one-faithful-prime`) and Corollary 1.3
  (`cor:short-constants`) are proved** in `Davenport/`, with the statements of `Challenge/Main.lean`,
  without `sorry` and with the axioms `propext`, `Classical.choice`, `Quot.sound` only. All the 53 nodes of
  the paper on which they depend are KERNEL VERIFIED.
* Not yet FULLY VERIFIED: the independent semantic review is in progress (below).
* Nothing depends on `Skeleton/` or `Wip/` any more.

## In progress (agents, one worktree each in `../worktrees/`)

| Worktree | Task | Output |
|---|---|---|
| `referee` | semantic review of the definitions and of `Challenge/Main.lean` | `Audit/reports/`, `Tests/SemanticChecks.lean` |
| `referee2` | semantic review of every labelled statement | `Audit/reports/2026-12-27_semantic_review_labels.md` |
| `applicationsA` | Section 9: `app:prop:nonfaithful`, `app:cor:primary-nonfaithful`, `app:cor:central-quotients`, `cor:eta` | `Wip/Metacyclic/{NonFaithful,CentralQuotients,Exponent}.lean` |
| `applicationsB` | Section 9: `cor:congruence`, `app:prop:nonsplit`, `app:cor:dimitrov` | `Wip/Metacyclic/{NonSplit,Congruence}.lean`, `Davenport/Primary/LoewyLength.lean` |

## Next steps, in this order

1. Read the verdict of `lake comparator --paranoid --inadvisably-no-sandbox` (all seven theorems, all the
   kernels distributed with Lean).
2. Act on the two semantic reports: correct what is not faithful (procedure in `Challenge/README.md`),
   then freeze: add to the table of `Challenge/README.md` the commit and the hash of `Main.lean`, and
   set `review = "…"` on the nodes of `Audit/graph.toml` with a favourable verdict.
3. Known defect to fix together with the review: in `IsInsertionConfiguration.le` the coercion of `W`
   elaborates as a monadic bind; write `fun w : List A => (w : Multiset A)`.
4. Merge Section 9; add its Lean names to `Audit/graph.toml`.
5. Verification from a clean checkout (`docs/VERIFY.md`).
6. Cleaning: minimal imports (`lake shake`), duplicated small lemmas (`Three.lean` and `CoreBlocks.lean`),
   modules of general interest separated for Mathlib, `Showcase.lean` with the main theorems.
7. Final mathematical and technical report; blueprint regenerated with `scripts/build_blueprint.sh`.

## How to merge a finished branch

`git merge work/NAME`; `scripts/promote.py P ...` moves `Wip/P.lean` to `Davenport/P.lean` and replaces
the imports; `lake build Davenport`; `scripts/graph.py`; `scripts/check.sh`; commit.

# Status

Updated 27 December 2026. The state of every node is computed by `scripts/graph.py` and is in
[DEPENDENCIES.md](DEPENDENCIES.md); the report is [docs/REPORT.md](docs/REPORT.md).

## Where the work stands

* **The formalization of the paper is complete.** Theorem 1.1 (`thm:main`), Theorem 1.2
  (`thm:one-faithful-prime`), Corollary 1.3 and all the other numbered statements, Section 9 included, are
  proved in `Davenport/`, without `sorry` and with the axioms `propext`, `Classical.choice`, `Quot.sound` only.
* **The statements have been reviewed** by agents who had not written them (`Audit/reports/`) and are frozen
  (`Challenge/README.md`, `Audit/reviewed.json`). All the nodes of the graph are FULLY VERIFIED.
* **Verification**: the output of `scripts/verify.sh` on a clean clone is in
  `Audit/reports/2026-12-27_final_verification.txt`.
* **Audit**: a first one has been made (`Audit/reports/2026-12-27_audit.md`). It had no objection to the theorems;
  the holes which it found in the procedure of verification have been closed.
* No agent is at work, no process is running, `Skeleton/` and `Wip/` are empty. There is no remote.

## What waits for the author

1. To read `Challenge/Main.lean` (140 lines, only Mathlib): the only part of the verification which a
   machine cannot do.
2. The licence (Apache-2.0 is proposed).
3. Publication, if and when wanted: before it, remove the absolute paths and the name of the machine from the
   records in `dati/`.
4. The remarks on the paper in `docs/DIFFERENCES.md`: no error was found, some proofs can be shortened.
5. If wanted, an audit by Codex or by another reviewer: `Audit/BRIEF.md` is ready to be handed over. The first
   auditor was an instance of the model which wrote the library.
6. A run of `scripts/verify.sh`, or of the workflow in `.github/`, on Linux: there the sandbox excludes any
   interference of the library with the verification. It has not been possible on this Mac.

## How to resume

Read `AGENTS.md`, then `PLAN.md` for what could come next. After any change: `scripts/graph.py`,
`scripts/check.sh` (a few seconds if everything is compiled), commit, and before a release `scripts/verify.sh` in a
clean clone.

A new development starts with `scripts/new_worktree.sh NAME`, with
its statements as skeletons in `Skeleton/`, the proofs which depend on them in `Wip/`, and new nodes in
`Audit/graph.toml`. To merge it: `git merge work/NAME`; `scripts/promote.py P ...` moves `Wip/P.lean` to
`Davenport/P.lean`; `lake build Davenport`; `scripts/graph.py`; `scripts/check.sh --draft`; commit. The new nodes
need a review by someone who has not written them; then the field `review` in the graph, and
`scripts/graph.py --reviewed COMMIT LABEL...`.

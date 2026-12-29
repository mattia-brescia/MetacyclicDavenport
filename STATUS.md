# Status

Updated 29 December 2026. The state of every node is computed by `scripts/graph.py` and is in
[DEPENDENCIES.md](DEPENDENCIES.md); the report is [docs/REPORT.md](docs/REPORT.md).

## Where the work stands

* **The formalization of the paper is complete.** Theorem 1.1 (`thm:main`), Theorem 1.2
  (`thm:one-faithful-prime`), Corollary 1.3 and all the other numbered statements, Section 9 included, are
  proved in `Davenport/`, without `sorry` and with the axioms `propext`, `Classical.choice`, `Quot.sound` only.
* **The statements have been reviewed** by agents who had not written them (`Audit/reports/`) and are frozen: the three
  files of `Challenge/` contain all of them, with the labels of the paper. All the nodes of the graph are FULLY VERIFIED.
* **Verification**: `scripts/verify.sh` accepts a clean clone on macOS (output in
  `Audit/reports/2026-12-27_final_verification.txt`) and on Linux, where the comparator and `lake check` compile the
  library in a sandbox (`2026-12-27_linux_verification.txt`); on macOS again after the licence was added to the headers
  (`2026-12-27_release_verification.txt`).
* **Audit**: two rounds, by an agent with no part in the work (`Audit/reports/2026-12-27_audit.md`,
  `2026-12-27_audit2.md`). It had no objection to the theorems. With altered copies of the library it deceived the
  procedure of verification, the second time after a first correction. The ways which it found are closed, and
  `Audit/sabotage.py` tries them again; nobody but their author has examined the last corrections.
* **The author has read and approved `Challenge/Main.lean`** (28 December 2026), and has had an external audit made with
  another model, GPT 6.3, which found no error. The author reported its outcome; its text is not in the repository.
* No agent is at work, no process is running, `Skeleton/` and `Wip/` are empty.

## What waits for the author

1. The blueprint in the web, if wanted (`docs/RELEASE.md`). The version 1.0.0 is released on 29 December 2026 at
   https://github.com/mattia-brescia/MetacyclicDavenport and archived by Zenodo (doi:10.5281/zenodo.25755665).

Version 2 of the paper, submitted to arXiv on 29 December 2026, has the same statements as version 1 and takes some proofs
from the library (`docs/DIFFERENCES.md`). `sources/` keeps version 1, which is the one formalized.

## How to resume

Read `AGENTS.md`, then `PLAN.md` for what could come next. After any change: `scripts/graph.py`,
`scripts/check.sh` (ten seconds if everything is compiled), commit, and before a release `scripts/verify.sh` in a
clean clone.

A new development starts with `scripts/new_worktree.sh NAME`, with
its statements as skeletons in `Skeleton/`, the proofs which depend on them in `Wip/`, and new nodes in
`Audit/graph.toml`. To merge it: `git merge work/NAME`; `scripts/promote.py P ...` moves `Wip/P.lean` to
`Davenport/P.lean`; `lake build Davenport`; `scripts/graph.py`; `scripts/check.sh --draft`; commit. The new nodes
need a review by someone who has not written them; then the field `review` in the graph,
`scripts/graph.py --reviewed COMMIT LABEL...`, and `scripts/challenge_labels.py`, which writes `Challenge/Labels.lean`
with the new statements; its new hash goes in the table of `Challenge/README.md`.

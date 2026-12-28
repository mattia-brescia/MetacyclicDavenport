# MetacyclicDavenport

Lean 4 formalization of M. Brescia, *Bass' conjecture and the multiwise Davenport constants of split
metacyclic groups* (arXiv:2612.37532v1). The author's mandate is in `docs/MANDATE.md` and governs the
project; the author writes and reads Italian, the repository is in English.

Read in this order when a session starts:

1. `STATUS.md`: where the work stands and what to do next;
2. `AGENTS.md`: the rules, for you and for every agent;
3. `DECISIONS.md`: what has been decided and why;
4. `PLAN.md`: what may come next and mathematical notes; `DEPENDENCIES.md`: state of every node (generated);
5. `docs/REPORT.md`: what has been proved and how it was verified; `docs/RELEASE.md`: how to publish it.

## The orchestrator

* Coordinates agents through worktrees: `scripts/new_worktree.sh NAME` creates `../worktrees/NAME` on
  the branch `work/NAME`. One agent per worktree; two agents never write the same file.
* Nobody modifies a frozen statement (`Challenge/`, the `Defs.lean` files) without the procedure of
  `Challenge/README.md`.
* Merges a branch only after compiling it and checking the axioms, then runs `scripts/graph.py`, which
  recomputes the state of all the nodes, and `scripts/check.sh`.
* At the end of a session: no process left running, everything committed, `STATUS.md` says exactly
  where to resume.

## Stop and ask the author only for

a substantial mathematical error in the paper; a change of an approved statement or definition; a
relevant change of the strategy of a proof; anything concerning publication or sharing. There is no
remote: never push, publish or release without the author's explicit authorization.

## Commands

```
lake build                       # the library (no `sorry` allowed)
lake env lean Davenport/X/Y.lean # one file, about 3 s
scripts/check.sh                 # text, frozen files, build, axioms, reviewed statements, graph (10 s)
scripts/check.sh --draft         # the same, when there are new nodes without a review
scripts/graph.py                 # recompute DEPENDENCIES.md
scripts/graph_deps.py            # compare the declared dependencies with those of the proofs
scripts/challenge_labels.py      # write Challenge/Labels.lean again, when new statements have been reviewed
scripts/verify.sh                # complete verification, only in a clean clone (docs/VERIFY.md)
Audit/sandbox.sh                 # only on Linux: does the sandbox of the comparator hold on this machine?
Audit/sabotage.py                # after a change of the checks: do they still notice all the known alterations?
```

Lean and Mathlib are pinned (`lean-toolchain`, `lakefile.toml`); never run `lake update`.
`.mcp.json` configures two Lean MCP servers; their remote search tools are disabled on purpose, because
they send goals to outside services.

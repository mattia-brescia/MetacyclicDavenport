# Independent verification

Nothing in this procedure requires trust in the agents who wrote the proofs. What has to be trusted is
listed at the end. In a clean checkout `scripts/verify.sh` performs steps 4, 5 and 6.

1. **Clean checkout.** Clone the repository in a new directory; do not copy `.lake`.
2. **Toolchain.** Install `elan`; the file `lean-toolchain` selects Lean v4.37.1. `lake-manifest.json`
   fixes every dependency by commit (Mathlib `58f6e1ab`). The scripts need Python 3.11 or later.
3. **Read the statements.** `Challenge/Main.lean` is self-contained: 140 lines, with all the
   definitions. Compare it with the introduction of the paper in `sources/`. The statements of the other
   main results (`thm:phase-lemma`, `tr:prop:local-input`, `pp:thm:ordinary`, Section 9) and the
   definitions which they need are in `Challenge/Further.lean`.
4. **Compare and check**, before any other build: the comparator supposes that nothing of the project has been
   compiled yet. On Linux, with `bubblewrap` installed:

   ```
   lake exe cache get
   lake comparator --paranoid
   lake comparator --paranoid --config=Audit/comparator/further.json
   ```

   The first line downloads the compiled Mathlib. The second is about `Challenge/Main.lean`, the third about
   `Challenge/Further.lean`: they verify that the library proves exactly the statements of the Challenge, with
   axioms among `propext`, `Classical.choice`, `Quot.sound`, and replay the proofs in the kernel of Lean and in
   the independent checkers distributed with it. The verdict must be `Your solution is okay!`. For the
   strictest guarantee each of the two runs should have its own clean checkout.

   `bubblewrap` needs unprivileged user namespaces, which some systems forbid (Ubuntu from 24.04 on, where an
   AppArmor profile for `bwrap` is needed). On macOS there is no sandbox: add `--inadvisably-no-sandbox`.
5. **Build.** `lake build Davenport Challenge Tests`. The only warnings about `sorry` are those of the
   Challenge.
6. **Integrity.** `scripts/check.sh` verifies the hash of the paper, the frozen statements, the absence
   of `sorry` and of anything that could bypass the kernel, the axioms of every declaration listed in
   `Audit/graph.toml`, that no statement has changed after its review (`Audit/reviewed.json`), and that the
   dependencies declared in the graph are those of the proofs (`scripts/graph_deps.py`).
7. **Tests of the definitions.** `Tests/` contains small computations with the definitions (not needed
   for the proofs) which would fail if a definition did not mean what it should. The three files
   `SemanticChecks*.lean` were written by the reviewers of the statements.

## What has to be trusted

* The kernel of Lean, or one of the independent checkers (the comparator runs `lean4lean`, `nanoda`,
  `con-leche` and `con-ron` besides the kernel of Lean).
* `lakefile.toml` and `lake-manifest.json`, short files which only name official repositories and commits, and
  those repositories.
* The definitions of Mathlib which occur in the Challenge: `Multiset`, `List`, `PresentedGroup`, `ZMod`,
  `orderOf`, `Nat.card`, `sSup`, `iInf`, …
* That the statements of the Challenge say what the paper says, which is a matter of reading.

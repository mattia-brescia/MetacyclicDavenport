# Use of AI in the formalization

* **Mathematics.** The theorems and their proofs are those of the paper arXiv:2612.37532v1, which has
  its own statement on the use of AI. The formalization has not used unpublished notes. Where a formalized
  proof differs from the one of the paper (`docs/DIFFERENCES.md`), the change was found by the agents while
  they were writing the Lean proof.
* **Lean code.** Definitions, statements, proofs, scripts and documentation were written by Claude
  (Anthropic), model Opus 5.6, run in Claude Code as one orchestrator and several agents: thirteen branches of
  formalization, each on a separate nucleus of the paper, and three of review. The history of the
  repository records who did what: every nucleus was developed on a branch `work/NAME`, and the commits
  carry the line `Co-Authored-By: Claude`.
* **Author.** The author of the paper gave the mandate (`docs/MANDATE.md`), which fixes the aim, the
  standards of correctness and what may not be changed, and takes the decisions listed under "Author" in
  `DECISIONS.md`. No line of Lean was written by the author.
* **Checks of the proofs.** The correctness of the proofs does not depend on the AI: it is established by the
  kernel of Lean and by independent checkers (`docs/VERIFY.md`).
* **Checks of the statements.** The correspondence between the Lean statements and the paper was reviewed by
  three agents who had not written them (`Audit/reports/`). They are instances of the same model which wrote
  the statements: this review is not a substitute for reading `Challenge/Main.lean`, which is short and
  self-contained. As long as the author, or another mathematician, has not read it, the faithfulness of the
  statements rests on these reviews.
* **External code.** See `vendor/README.md`. It was written by others, with their own use of AI; its proofs are
  checked by the same kernels.

# Use of AI in the formalization

* **Mathematics.** The theorems and their proofs are those of the paper arXiv:2612.37532v1, which has
  its own statement on the use of AI. The formalization has not used unpublished notes.
* **Lean code.** Definitions, statements and proofs in Lean were written by Claude (Anthropic),
  model Opus 5.6, run in Claude Code as one orchestrator and several agents, each working on a
  separate branch. The history of the repository records who did what: every nucleus was developed on
  a branch `work/NAME`, and commits by agents carry the line `Co-Authored-By: Claude`.
* **Author.** The author gave the mandate (`docs/MANDATE.md`) and takes the decisions listed under
  "Author" in `DECISIONS.md`.
* **Checks.** Correctness of the proofs does not depend on the AI: it is established by the kernel of
  Lean (`docs/VERIFY.md`). The correspondence between the Lean statements and the paper was reviewed by
  agents who had not written them (`Audit/reports/`); this review is not a substitute for reading
  `Challenge/Main.lean`.
* **External code.** See `vendor/README.md`.

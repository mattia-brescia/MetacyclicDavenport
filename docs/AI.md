# Use of AI in the formalization

* **Mathematics.** The theorems and their proofs are those of the paper arXiv:2612.37532v1, which has
  its own statement on the use of AI. The formalization has not used unpublished notes. Where a formalized
  proof differs from the one of the paper (`docs/DIFFERENCES.md`), the change was found by the agents while
  they were writing the Lean proof.
* **Lean code.** Definitions, statements, proofs, scripts and documentation were written by Claude
  (Anthropic), model Opus 5.6, run in Claude Code as one orchestrator and several agents: thirteen branches of
  formalization, each on a separate nucleus of the paper, three of review, and an auditor. The history of the
  repository records who did what: every nucleus was developed on a branch `work/NAME`, and the commits
  carry the line `Co-Authored-By: Claude`. The commits were written again before the publication to remove private data:
  [HISTORY.md](HISTORY.md).
* **Author.** The author of the paper gave the mandate (`docs/MANDATE.md`), which fixes the aim, the
  standards of correctness and what may not be changed, and takes the decisions listed under "Author" in
  `DECISIONS.md`. No line of Lean was written by the author.
* **Checks of the proofs.** The correctness of the proofs does not depend on the AI: it is established by the
  kernel of Lean and by independent checkers (`docs/VERIFY.md`, which says also what remains to be trusted).
* **Checks of the statements.** The correspondence between the Lean statements and the paper was reviewed by
  three agents who had not written them, and again by the auditor (`Audit/reports/`). They are instances of the
  same model which wrote the statements: this review is not a substitute for reading `Challenge/Main.lean`, which is
  short and self-contained. The author read and approved that file on 28 December 2026, and reported that an external
  audit made with another model, GPT 6.3, found no error (its text is not in the repository). For the statements which
  are not in that file the correspondence with the paper rests on the reviews and on the audits.
* **Checks of the procedure.** The scripts which verify the repository were written by the orchestrator. The auditor
  tried twice to deceive them and succeeded; `docs/REPORT.md`, Section 4, says how, and what has been changed.
* **External code.** See `vendor/README.md`. It was written by others, with their own use of AI; its proofs are
  checked by the kernel with those of the library (`lake check`).

## Chronology

Everything was written on 27 December 2026. Each file has one main author, as shown by `git blame`; the
orchestrator then changed imports, names and docstrings, and added what the reviews found missing.

| Branch | Commits | Merged at | Files of `Davenport/` |
|---|---|---|---|
| `main` (orchestrator) | | from 14:16 | definitions and basic results: `Sequences/{Defs,Basic,PartialProducts}`, `Invariants/`, `Additive/InsertionConfiguration`, `Transfer/{ShortPacking,BlockInsertion,KernelReduction}`, `Frobenius/{Defs,Class,Reduced,MinimalProductOne}`, `Primary/Olson`, `Metacyclic/{Defs,Formula,Coordinate,Frobenius,Introduction,Holomorph}` |
| `additive` | 5 | 14:29 | `Additive/{CauchyDavenport,Kneser,Scherk,ErdosGinzburgZiv,Concentration}` |
| `algebra` | 4 | 14:38 | `Primary/{GroupAlgebraFiltration,OrderedDavenport,ElementaryAbelian}` |
| `phase` | 5 | 14:47, 14:54 | `Additive/{PrefixSets,PhaseThreeFactors,PhaseLemma}` |
| `local` | 7 | 14:52, 14:54 | `Frobenius/{Moves,Dihedral,CofactorOne,Three,LocalInput}` |
| `transfer` | 4 | 14:55 | `Transfer/{LocalAlternative,Colours,LargeCofactor}` |
| `reductions` | 5 | 14:55 | `Metacyclic/{Reductions,Transfer,Final,Main}` |
| `primary` | 3 | 14:55 | `Metacyclic/{OneFaithfulPrime,Primary}` |
| `metacyclic` | 3 | 15:00 | `Metacyclic/{Basic,Presentation,Quotients,LowerBound}` |
| `extraction` | 2 | 15:01 | `Frobenius/{Concentration,ShortExtraction}` |
| `frobenius` | 6 | 15:01 | `Sequences/CyclicPermutations`, `Frobenius/{Structure,Insertion,Cosets,HeavyClass}` |
| `core` | 7 | 15:03 | `Frobenius/{CoreSaving,CoreBlocks,CoreClass,CorePairs,LocalCore}` |
| `applicationsA` | 5 | 15:18 | `Metacyclic/{NonFaithful,NonFaithfulPrimary,CentralQuotients,Exponent}` |
| `applicationsB` | 3 | 15:20 | `Primary/LoewyLength`, `Metacyclic/{NonSplit,Congruence}` |

| Review | Object | Report and tests |
|---|---|---|
| `referee` | the definitions and `Challenge/Main.lean` | `Audit/reports/2026-12-27_semantic_review_definitions.md`, `Tests/SemanticChecks.lean` |
| `referee2` | the 53 labels of Sections 1–8, in three rounds; in a fourth one, the statements proposed by the third reviewer | `Audit/reports/2026-12-27_semantic_review_labels.md`, `Tests/SemanticChecksLabels.lean` |
| `referee3` | Section 9 and the introduction, in two rounds | `Audit/reports/2026-12-27_semantic_review_section9.md`, `Tests/SemanticChecksSection9.lean` |
| auditor, first round (commit `f226bcd`) | everything, following `Audit/BRIEF.md`: the Challenge, the graph, the procedure of verification, the documents; the proofs of the paper, read by hand | `Audit/reports/2026-12-27_audit.md`; its alterations of the library are in `Audit/sabotage.py` |
| the same auditor, second round (commits `0e7e264` and `f71c0a4`) | the corrected procedure and documents | `Audit/reports/2026-12-27_audit2.md`; `Audit/sabotage.py` |

Decisions of the author: the mandate, the verification on Linux, the licence, the approval of `Challenge/Main.lean`, what the
public history contains. Those which are waiting for the author are in `STATUS.md`.

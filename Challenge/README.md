# Challenge

This directory contains the statements which this project claims to prove, together with every
definition they depend on. It imports only Mathlib, so it can be read and judged without reading the
library.

* `Challenge/Main.lean`: Theorem 1.1, Theorem 1.2 and Corollary 1.3, with the basic definitions.
* `Challenge/Further.lean`: the characterization of zero-sum sequences (`thm:phase-lemma`), the cases
  of the local alternative (`tr:prop:local-input`), the ordered Davenport constant (`pp:thm:ordinary`),
  the results of Section 9, and `f(Hol(C_p)) = p`.
* `Challenge/Labels.lean`: all the statements of the paper, with the label and the number of each. It is
  long, since it contains also the auxiliary notions of Sections 2–8; it is written by a script
  (`scripts/challenge_labels.py`), which copies the reviewed statements of the library.

All the proofs are `sorry` on purpose. The library `Davenport` proves theorems with the same names, and

```
lake comparator                                          # reads comparator.json, for Main.lean
lake comparator --config=Audit/comparator/further.json   # for Further.lean
lake comparator --config=Audit/comparator/labels.json    # for Labels.lean
```

check, on the exported terms and not on the source text, that the statements and all the definitions
which occur in them coincide, that the proofs use only `propext`, `Classical.choice` and `Quot.sound`,
and that the kernel accepts them. Each command must start from a clean checkout, in which nothing of the
project has been compiled. On Linux it runs in a `bwrap` sandbox; on macOS it needs
`--inadvisably-no-sandbox`, and then one has to trust that the library does not interfere while it is
compiled. See `docs/VERIFY.md`.

## What the comparator cannot check

It cannot check that the statements say what the paper says. This is the object of the semantic review
in `Audit/reports/`, which is made by someone who did not write them.

It does not look at `lakefile.toml`, which decides from which file each module is compiled, nor at the
configurations, which decide what it is asked: `scripts/check_text.py` does.

## Freezing

The three files, and the files of the library which repeat their definitions (`Sequences/Defs.lean`,
`Sequences/PartialProducts.lean`, `Invariants/Defs.lean`, `Metacyclic/Defs.lean`, `Frobenius/Defs.lean`,
`Additive/InsertionConfiguration.lean`), are frozen once the review is favourable. After that a change
requires: a reason recorded in `DECISIONS.md`; a new review; for a change of the meaning of a
statement, the approval of the author. The table records the approved versions; `scripts/check_text.py`
compares the last line of each file with the current version, and fails if there is none.

| Date | File | SHA-256 | Review |
|---|---|---|---|
| 2026-12-27 | `Challenge/Main.lean` | `6a6248999135bbd777bbcf9a803c2861a1891bb14688ece201726393087328dd` | [definitions](../Audit/reports/2026-12-27_semantic_review_definitions.md), [labels](../Audit/reports/2026-12-27_semantic_review_labels.md), [audit](../Audit/reports/2026-12-27_audit.md) |
| 2026-12-27 | `Challenge/Further.lean` | `654e7153e51e9d9672cccf4f02867be8afc0a0a50f7863b7fdd91ae184d5e909` | [labels](../Audit/reports/2026-12-27_semantic_review_labels.md) (Theorems 5.5, 7.1, Proposition 3.5, `f(Hol(C_p))`), [Section 9](../Audit/reports/2026-12-27_semantic_review_section9.md), [audit](../Audit/reports/2026-12-27_audit.md) |
| 2026-12-27 | `Challenge/Labels.lean` | `faedbe3a6e51e4a9e7b48ed8cbe8754f3b372acf6122a3fc1a5d4b23ea5ee8d6` | the declarations are those reviewed in the library, term by term: [labels](../Audit/reports/2026-12-27_semantic_review_labels.md), [Section 9](../Audit/reports/2026-12-27_semantic_review_section9.md), [audit](../Audit/reports/2026-12-27_audit.md) |
| 2026-12-27 | `Challenge/Main.lean` | `f2369a30f2bfe4b5b85cc912783f7a0948d62d169238680f563e1b77e701744c` | the version above, with the licence in the second line of the header (D28); nothing else differs |
| 2026-12-27 | `Challenge/Further.lean` | `a0fb266664dc286943616e415c20d809a28e02b90394e0acd1c6e40e869a1076` | the version above, with the licence in the second line of the header (D28); nothing else differs |
| 2026-12-27 | `Challenge/Labels.lean` | `e58f4a5579a7e3dabe3bd893ed1f2bb55957070804fe971f2f1176e04c614d38` | the version above, with the licence in the second line of the header (D28); nothing else differs |

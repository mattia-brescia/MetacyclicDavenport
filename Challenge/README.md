# Challenge

This directory contains the statements which this project claims to prove, together with every
definition they depend on. It imports only Mathlib, so it can be read and judged without reading the
library.

* `Challenge/Main.lean`: Theorem 1.1, Theorem 1.2 and Corollary 1.3, with the basic definitions.
* `Challenge/Further.lean`: the characterization of zero-sum sequences (`thm:phase-lemma`), the cases
  of the local alternative (`tr:prop:local-input`), the ordered Davenport constant (`pp:thm:ordinary`),
  the results of Section 9, and `f(Hol(C_p)) = p`.

All the proofs are `sorry` on purpose. The library `Davenport` proves theorems with the same names, and

```
lake comparator                                          # reads comparator.json, for Main.lean
lake comparator --config=Audit/comparator/further.json   # for Further.lean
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

It says nothing about the labels of the paper which are not here: the lower bound (1) of the introduction and the
results of Sections 2–8 which are steps of the proofs. Theorems 5.1 and 7.2 are not here either, but the first
is the case in which `n` is prime of Theorems 1.1, 1.2 and Corollary 1.3, and the second is a part of Corollary
9.2. The statements of all these results in the library have been reviewed, and `lake check` verifies their proofs.

## Freezing

The two files, and the files of the library which repeat their definitions (`Sequences/Defs.lean`,
`Sequences/PartialProducts.lean`, `Invariants/Defs.lean`, `Metacyclic/Defs.lean`, `Frobenius/Defs.lean`,
`Additive/InsertionConfiguration.lean`), are frozen once the review is favourable. After that a change
requires: a reason recorded in `DECISIONS.md`; a new review; for a change of the meaning of a
statement, the approval of the author. The table records the approved versions; `scripts/check_text.py`
compares the last line of each file with the current version, and fails if there is none.

| Date | File | SHA-256 | Review |
|---|---|---|---|
| 2026-12-27 | `Challenge/Main.lean` | `6a6248999135bbd777bbcf9a803c2861a1891bb14688ece201726393087328dd` | [definitions](../Audit/reports/2026-12-27_semantic_review_definitions.md), [labels](../Audit/reports/2026-12-27_semantic_review_labels.md), [audit](../Audit/reports/2026-12-27_audit.md) |
| 2026-12-27 | `Challenge/Further.lean` | `654e7153e51e9d9672cccf4f02867be8afc0a0a50f7863b7fdd91ae184d5e909` | [labels](../Audit/reports/2026-12-27_semantic_review_labels.md) (Theorems 5.5, 7.1, Proposition 3.5, `f(Hol(C_p))`), [Section 9](../Audit/reports/2026-12-27_semantic_review_section9.md), [audit](../Audit/reports/2026-12-27_audit.md) |

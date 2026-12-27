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
and that the kernel accepts them. On Linux the command runs in a `bwrap` sandbox; on macOS it needs
`--inadvisably-no-sandbox`, which is adequate here because the code being checked is our own.

## What the comparator cannot check

It cannot check that the statements say what the paper says. This is the object of the semantic review
in `Audit/reports/`, which is made by someone who did not write them.

## Freezing

The two files, and the files of the library which repeat their definitions (`Sequences/Defs.lean`,
`Sequences/PartialProducts.lean`, `Invariants/Defs.lean`, `Metacyclic/Defs.lean`, `Frobenius/Defs.lean`,
`Additive/InsertionConfiguration.lean`), are frozen once the review is favourable. After that a change
requires: a reason recorded in `DECISIONS.md`; a new review; for a change of the meaning of a
statement, the approval of the author. The table records the approved versions; `scripts/check.sh`
compares the last line of each file with the current version.

| Date | File | SHA-256 | Review |
|---|---|---|---|

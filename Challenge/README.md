# Challenge

`Challenge/Main.lean` contains the statements which this project claims to prove, together with every
definition they depend on. It imports only Mathlib, so it can be read and judged without reading the
library. All its proofs are `sorry` on purpose. The library `Davenport` proves theorems with the same
names, and

```
lake comparator            # reads comparator.json
```

checks, on the exported terms and not on the source text, that the statements and all the definitions
which occur in them coincide, that the proofs use only `propext`, `Classical.choice` and `Quot.sound`,
and that the kernel accepts them. On Linux the command runs in a `bwrap` sandbox; on macOS it needs
`--inadvisably-no-sandbox`, which is adequate here because the code being checked is our own.

## What the comparator cannot check

It cannot check that the statements say what the paper says. This is the object of the semantic review
in `Audit/reports/`, which is made by someone who did not write them.

## Freezing

The file and the definitions repeated in it (`Davenport/Sequences/Defs.lean`,
`Davenport/Invariants/Defs.lean`, `Davenport/Metacyclic/Defs.lean`) are frozen once the review is
favourable. After that a change requires: a reason recorded in `DECISIONS.md`; a new review; for a
change of the meaning of a statement, the approval of the author. The table records the approved
versions.

| Date | Commit | SHA-256 of `Main.lean` | Review |
|---|---|---|---|

# Brief for an independent audit

To be handed as it is to a reviewer (a person, Codex, another model) who has had no part in the work.

## What the project claims

The Lean library `Davenport/` proves the theorems of M. Brescia, *Bass' conjecture and the multiwise Davenport
constants of split metacyclic groups* (arXiv:2612.37532v1; source in `sources/arXiv-2612.37532v1/`), with the
three standard axioms of Lean only, and the Lean statements say what the paper says.

The kernel checks the first half of the claim. **The object of the audit is what the kernel does not see**:
the statements, the definitions, the procedure, the documents. Try to refute the claim, not to confirm it.

## Rules

* Work on a clean clone, and leave it as it is; the only output is a report. The experiments of C.3 are made in copies
  of the clone (on a Mac `cp -Rc` takes no space).
* Form your own verdict on A and B before you read `Audit/reports/`, `docs/REPORT.md` and
  `docs/DIFFERENCES.md`.
* Every objection needs a proof. For A and B: the words of the paper, the Lean statement, and a group, a sequence or a
  value of the parameters which separates them; if possible a Lean file which compiles. For C: the changed copy and the
  output of the checks. For D: the fact which contradicts the sentence.
* No opinions on style, names or length of the proofs.

## A. The final statements (essential)

`Challenge/Main.lean` against Section 1 of the paper. For each of the nine definitions and of the seven
theorems: FAITHFUL, STRONGER, WEAKER, DIFFERENT or EMPTY. In particular:

1. `HasDisjoint`: is it the notion of pairwise disjoint subsequences, repeated terms included?
2. `prodSet`, `IsProductOne`: all the orders, and never the empty sequence?
3. `smallDavenport`: is the supremum in `ℕ` a true maximum in all the cases covered by the theorems? What
   happens for an unbounded set, and can it occur?
4. `sInv`, `sLE`, `fInv`: the least length "at least `s`", the value `⊤`, the infimum of an empty set.
5. `metacyclicRels`: is the action `x⁻¹yx = y^λ`, and not the inverse one? Does the group have order `mn`?
6. `orderOf (lam : ZMod n) = m`: is it `ord_n(λ) = m` also for `n = 1`, and for `λ` negative or not reduced?
7. The subtractions of natural numbers: can one of them be truncated under the hypotheses?
8. Are all the cases of the paper there: `m` and `n` not coprime, action faithful modulo `n` but modulo no
   prime divisor of `n`, `m = 1`, `n = 1`, every `k ≥ 1`?

## B. The other statements

1. `Challenge/Further.lean` against Theorems 5.5 and 7.1, Propositions 3.5 and 9.6, Corollaries 9.2–9.5 and 9.7,
   Proposition 9.1, and against the statements of the introduction.
2. `Challenge/Labels.lean`, which contains the statements of all the labels, copied from the library by a script. A
   sample chosen by you: at least ten labels, among them `lem:block-insertion`, `loc:def:alternative`,
   `loc:def:reduced`, `tr:prop:transfer`, `loc:prop:core`, `cl:lem:large-cofactor`, `eq:intro-lower`,
   `thm:prime-kernel-short-extraction-general` (Theorem 5.1), `loc:thm:dihedral` (Theorem 6.6), `pp:thm:primary`
   (Theorem 7.2). Do the declarations which carry a label cover the whole statement of the paper? Does each of them
   belong to that label?

## C. The procedure

1. Follow `docs/VERIFY.md` from the clean clone, on Linux with the sandbox if you can. Report the output. Is each run of
   `lake comparator` and of `lake check` started from a tree in which nothing of the project has been compiled?
2. `comparator.json`, `Audit/comparator/further.json`, `Audit/comparator/labels.json`: do they name all the theorems of
   the three files, and only the three axioms?
3. The scripts (`verify.sh`, `check.sh`, `check_text.py`, `check_packages.py`, `graph.py`, `graph_deps.py`), the
   comparator and `lake check`: find a change of the library, of the lakefile or of the lists which would make a labelled
   theorem false, unproved or weaker, and which none of them would notice. `Audit/sabotage.py` contains the changes tried
   in the first two audits, which are all noticed now. Find another. (Whoever changes also the records, that is the
   table of `Challenge/README.md`, the files `SHA256SUMS`, `Audit/graph.toml`, `Audit/reviewed.json`, or the scripts
   themselves, can deceive them: `docs/VERIFY.md` says so.)
4. `vendor/formal-papers`: are the six files identical to those of `google-deepmind/formal-papers` at the commit
   in `vendor/README.md`? Which axioms do they use?
5. `lake-manifest.json`: official repositories, and commits which exist there?

## D. The documents

After A–C, read `README.md`, `STATUS.md`, `Challenge/README.md`, and in `docs/` the files `REPORT.md`, `VERIFY.md`,
`DIFFERENCES.md`, `AI.md`; then `Audit/reports/`. Is any sentence false, or stronger than what has been verified? In
particular: what is said about the correctness of the paper, and the simplifications which
`docs/DIFFERENCES.md` attributes to the formalized proofs.

## The report

One line for each item of A, B, C, D with the verdict; then the objections, the most serious first, each with
file and line, label of the paper, evidence. At the end: what you did not check.

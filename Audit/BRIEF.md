# Brief for an independent audit

To be handed as it is to a reviewer (a person, Codex, another model) who has had no part in the work.

## What the project claims

The Lean library `Davenport/` proves the theorems of M. Brescia, *Bass' conjecture and the multiwise Davenport
constants of split metacyclic groups* (arXiv:2612.37532v1; source in `sources/arXiv-2612.37532v1/`), with the
three standard axioms of Lean only, and the Lean statements say what the paper says.

The kernel checks the first half of the claim. **The object of the audit is what the kernel does not see**:
the statements, the definitions, the procedure, the documents. Try to refute the claim, not to confirm it.

## Rules

* Work on a clean clone. Change nothing in the repository; the only output is a report.
* Form your own verdict on A and B before you read `Audit/reports/`, `docs/REPORT.md` and
  `docs/DIFFERENCES.md`.
* Every objection needs a proof: the words of the paper, the Lean statement, and a group, a sequence or a value of
  the parameters which separates them; if possible a Lean file which compiles.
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
2. A sample of the labels in `DEPENDENCIES.md`, chosen by you: at least ten, among them `lem:block-insertion`,
   `loc:def:alternative`, `loc:def:reduced`, `tr:prop:transfer`, `loc:prop:core`, `cl:lem:large-cofactor`.
   Do the declarations listed cover the whole statement of the paper?

## C. The procedure

1. Follow `docs/VERIFY.md` from the clean clone, on Linux with the sandbox if you can. Report the output.
2. `comparator.json`, `Audit/comparator/further.json`: do they name all the theorems of the two files, and
   only the three axioms?
3. `scripts/check.sh`, `scripts/graph.py`, `scripts/graph_deps.py`: find a change to the library which would make
   a theorem false or unproved and which these scripts and the comparator would not notice.
4. `vendor/formal-papers`: are the six files identical to those of `google-deepmind/formal-papers` at the commit
   in `vendor/README.md`? Which axioms do they use?
5. `lake-manifest.json`: official repositories, and commits which exist there?

## D. The documents

After A–C, read `docs/REPORT.md`, `docs/DIFFERENCES.md`, `docs/AI.md`, `Audit/reports/`. Is any sentence false,
or stronger than what has been verified? In particular: "no step of the paper turned out to be wrong", and
the simplifications which `docs/DIFFERENCES.md` attributes to the formalized proofs.

## The report

One line for each item of A, B, C, D with the verdict; then the objections, the most serious first, each with
file and line, label of the paper, evidence. At the end: what you did not check.

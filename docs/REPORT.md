# Report on the formalization

M. Brescia, *Bass' conjecture and the multiwise Davenport constants of split metacyclic groups*,
arXiv:2612.37532v1. State of the work on 27 December 2026.

## 1. What has been proved

For every `m, n ≥ 1`, every `λ` with `λ^m ≡ 1 (mod n)` and every `k ≥ 1`, in the group
`G = ⟨x, y ∣ x^m = y^n = 1, x⁻¹yx = y^λ⟩`:

| Paper | Lean | Statement |
|---|---|---|
| Theorem 1.1 | `bass_multiwise` | if `ord_n(λ) = m`, then `𝖽ₖ(G) = kn + m - 2` |
| Theorem 1.2 | `one_faithful_prime` | if `ord_q(λ) = m` for a prime `q ∣ n`, every sequence of length at least `kn + m - 1` contains `k` disjoint product-one subsequences of length at most `n` |
| Corollary 1.3 | `short_constants` | in the same case `f(G) = n` and `𝗌_{≤n}(G) = n + m - 1` |

The first two theorems are also proved for a finite group `G = NC` with `N` normal cyclic and `C` a cyclic
complement, without coordinates (`bass_multiwise_internal`, `one_faithful_prime_internal`). The statements
include the cases in which `m` and `n` are not coprime, those in which the action is faithful modulo `n` but
modulo no prime divisor of `n`, and the trivial cases `m = 1`, `n = 1`.

All the 50 numbered statements of the paper are in the library: Sections 2–8, on which the two theorems
depend, and Section 9. So are the assertions which the paper makes without a number, in the introduction and
after Corollaries 9.5 and 9.6. [DEPENDENCIES.md](../DEPENDENCIES.md) gives the Lean names for each label;
[DIFFERENCES.md](DIFFERENCES.md) says what has been left out, which is only literature quoted without use.

## 2. Do the statements say what the paper says?

The kernel cannot answer this question. What has been done about it:

* **One file to read.** `Challenge/Main.lean` contains the three results above and the nine definitions on
  which they depend, 140 lines in all, and imports only Mathlib. `Challenge/Further.lean` does the same for
  thirteen other theorems of the paper. The comparator checks that the library proves exactly these
  statements.
* **Conventions.** Sequences are multisets; `π(S)` is the set of the products in all orders; a product-one
  sequence is not empty; `𝖽ₖ(G)` is not increased by one; the action is `x⁻¹yx = y^λ`; faithful means
  `ord_n(λ) = m`, which is proved to be equivalent to the faithfulness of the action
  (`IsSplitMetacyclic.faithful_iff`). `𝖽ₖ(G)` is defined as a supremum, and it is proved to be a maximum.
  Subtraction of natural numbers never truncates in the final statements.
* **Independent review.** Three reviewers, who had not written the statements, compared them with the source of
  the paper: the definitions and the final statements, the 53 labels of Sections 1–8 with the external
  theorems, and Section 9 with the introduction. No statement was found to be weaker than the one of the
  paper or different from it. Twelve labels were found incomplete, because a secondary assertion had been
  left out, and four assertions without a number were missing; all of them have been added and reviewed
  again. The reports are in [Audit/reports](../Audit/reports).
* **Tests.** `Tests/` contains the statements of the paper written again by the reviewers in its own words and
  deduced from the library, small cases computed by hand, and counterexamples showing that some hypotheses
  cannot be omitted. The definitions were altered in 42 ways, one at a time: the tests detected every
  alteration.
* **Changes after the review.** `scripts/graph.py` keeps a fingerprint of each reviewed statement and of the
  definitions on which it depends. If one of them changes, the state FULLY VERIFIED is lost.

The reviewers are instances of the model which wrote the statements. Reading `Challenge/Main.lean` is the
part of the verification which only a mathematician can do.

## 3. The proofs

The structure is that of the paper. Theorem 1.2 follows from the short extraction over `C_M ⋉ C_q`
(Theorem 5.1) and from the reduction to a quotient (Proposition 2.4). Theorem 1.1 is proved by induction on
`mn` through the primary case (Theorem 7.2), the transfer to a Frobenius quotient (Proposition 3.4) with the
cases of the local alternative (Proposition 3.5), and the case of a large prime (Proposition 8.2).

**No step of the paper turned out to be wrong.** The points at which the formalized proof takes another way are
listed in [DIFFERENCES.md](DIFFERENCES.md). The main ones:

* Proposition 5.2 quotes a theorem of Grynkiewicz, Marchan and Ordaz which is not available in Lean. It is
  deduced instead from the theorem of DeVos, Goddyn and Mohar on the products of `ℓ` terms. The statement is
  the same.
* Theorem 6.6 is proved without the tree, by strengthening the inductive statement.
* In Lemma 8.1 the constants of `L/U_p` follow from those of `W`, since the two groups have the same type.
* Theorem 5.5 and Proposition 5.4 hold for every finite abelian group with at least two elements, with nearly the
  same proof.
* Some results quoted by the paper are proved: the constants of `C_p²`, the inequality
  `D_ord(G) ≤ L(G)` of Dimitrov, Olson's formula for abelian `p`-groups, and
  `e(Hol(C_p)) ≥ p + 1`, which with `f(G) < 𝖽(G) + 1 ⟹ e(G) < 𝖽(G) + 1` gives the inequalities after
  Corollary 9.5 without the results of Babu, Bera, Ghosh and Sury.

External results:

| Result | Source of the Lean proof |
|---|---|
| Cauchy–Davenport | Mathlib for two sets; here for several |
| Erdős–Ginzburg–Ziv | Mathlib; here for `s` disjoint subsequences and for terms in a coset |
| Kneser, Kemperman–Scherk | `google-deepmind/formal-papers` for two sets; here for several |
| DeVos–Goddyn–Mohar | `google-deepmind/formal-papers` |
| Chevalley–Warning | not used by the paper, nor here: Section 7 works in the group algebra |

The six files taken from that library are in `vendor/`, byte-identical to the originals. They are checked by the
same kernels as the rest.

## 4. Verification

The procedure of [VERIFY.md](VERIFY.md) was followed on a clean clone of commit `@@COMMIT@@` (macOS, Apple
silicon). The output is in
[Audit/reports/2026-12-27_final_verification.txt](../Audit/reports/2026-12-27_final_verification.txt).

* **Build.** The library, the Challenge and the tests compile. The only `sorry` are in `Challenge/`, which
  states the theorems without proving them.
* **Integrity** (`scripts/check.sh`). The source of the paper and the Challenge are the approved versions;
  nothing in the library can bypass the kernel; the 184 declarations listed in the graph use only the axioms
  `propext`, `Classical.choice`, `Quot.sound`; no reviewed statement has changed; the dependencies in the
  graph are those of the proofs.
* **Comparator**, option `--paranoid`, for the two files of the Challenge. The statements and the definitions
  coincide with those of the library. The proofs, with everything they use in Mathlib (23 782 declarations
  for the first file), are checked again from their exported form by the kernel of Lean and by four other
  programs, `lean4lean`, `nanoda`, `con-leche` and `con-ron`. All of them accept.

So the correctness of the proofs does not depend on trust in whoever wrote them. On macOS the comparator
runs without a sandbox; this matters only for code written to deceive, but before a publication the run
should be repeated on Linux, as `.github/workflows/ci.yml` does.

## 5. The library

`Davenport/` has 70 files, about 18 400 lines, 841 theorems and 55 definitions. It is ordered by subject, not
by the pages of the paper:

| Directory | Files | Lines | Theorems |
|---|---|---|---|
| `Sequences/` | 4 | 1010 | 71 |
| `Invariants/` | 4 | 620 | 46 |
| `Additive/` | 9 | 3298 | 121 |
| `Transfer/` | 6 | 1221 | 46 |
| `Frobenius/` | 20 | 5322 | 221 |
| `Primary/` | 5 | 1982 | 87 |
| `Metacyclic/` | 22 | 4964 | 249 |

The definitions are about arbitrary groups or monoids, and a good part of the library does not depend on the
paper. What can be used for other groups:

| Tool | Hypotheses |
|---|---|
| `𝖽ₖ(G) ≤ 𝖽_{𝖽ₖ(A)+1}(G/A)`, `𝖽ₖ(A) + 𝖽(G/A) ≤ 𝖽ₖ(G)`, the bounds for `𝗌_{≤ℓ}` (`Transfer/ShortPacking.lean`) | `A` normal in the finite group `G` |
| Insertion of blocks (`Transfer/BlockInsertion.lean`) | a commutative normal subgroup |
| Transfer through two normal subgroups (`Transfer/LocalAlternative.lean`) | a Frobenius quotient `C_M ⋉ C_q` |
| Number of terms outside the preimage of the Frobenius kernel (`Transfer/Colours.lean`) | the same, with `q` prime |
| Types of the coordinate subgroups and of their quotients, normality, centralizers (`Metacyclic/Quotients.lean`) | every action, `m` and `n` arbitrary |
| `𝖽ₖ(G) ≥ kn + m - 2`, `𝖽ₖ(G) ≥ km + n - 2` | every action |
| From a normal coordinate subgroup and its quotient to the whole group (`davenportFormula_of_normal`) | every action |
| Corollary 9.2: the actions for which the formula holds | `n = p^b` |
| Proposition 9.6 | `G = N⟨x⟩` not necessarily split, with `N` normal cyclic of order `n` and index `m`, `m ∣ n` and `x^m ∈ N^m` |
| `D_ord` and `𝖽` from a filtration of the group algebra (`Primary/GroupAlgebraFiltration.lean`) | an abelian `p`-group extended by a cyclic group |
| Zero-sum sequences of length `|Γ|` without heavy insertion configurations (`Additive/PhaseLemma.lean`) | every finite abelian group `Γ ≠ 1` |

Two things are missing for general metacyclic groups: a type for the groups given by a presentation with `x^m = y^s`, and the large Davenport constant.
[MATHLIB.md](MATHLIB.md) lists the results which could be proposed for Mathlib.

## 6. How the work was done

One orchestrator and sixteen branches, thirteen of formalization and three of review; every branch in its own
worktree, at most one Lean process for each. The statements of all the nuclei were fixed first, as skeletons
with `sorry` in a separate directory, so that each nucleus could be developed before those on which it
depends. This is why the time was short: first commit at 14:16, Theorem 1.2 at 15:02, Theorem 1.1 at 15:03,
the last result of Section 9 at 15:20; reviews and corrections took the rest of the afternoon.

What was learnt:

* Describing the groups by their types `(m, n, λ)`, and the subgroups and quotients by congruences between
  types, removed every transport along isomorphisms from the inductions.
* Disjoint subsequences as a multiset of multisets with sum `≤ S` made the counting arguments short. The
  equivalence with disjoint sets of occurrences is a theorem (`hasDisjoint_iff_indexed`); the proofs did
  not need it.
* The longest proofs are those of Theorem 5.5 (one file of 1500 lines), of Proposition 6.3 (five files, 1300
  lines) and of Theorem 5.1 (700 lines).
* One skeleton was false in a degenerate case (`ord_p(λ) = 0` in Lean when `p ∣ λ`); two agents found it
  independently while proving it, with a counterexample.
* The comparator found nothing wrong in the proofs, but forced the Challenge and the library to elaborate the
  same terms: one import has to stay for this reason (decision D12).

## 7. For the author

Decisions which only the author can take:

1. to read and approve `Challenge/Main.lean`;
2. the licence (Apache-2.0 is proposed: it is that of Mathlib and of the files in `vendor/`);
3. publication, and before it the removal of the absolute paths and of the name of the machine from the
   records in `dati/`;
4. whether to propose something for Mathlib, and what.

Remarks on the paper, none of which affects its correctness (details in [DIFFERENCES.md](DIFFERENCES.md)):

* the simplifications of Theorem 6.6, Lemma 8.1, Proposition 6.3 and Proposition 9.1;
* in the proof of Proposition 8.2 the inequality `|Ω(Wᵢ)Ω(T)⁻¹| ≥ 2` uses `|T| ≥ 2`, which is implicit;
* the proof of Corollary 1.3 quotes Theorem 1.1, but the lower bound (1) is enough;
* the inequalities `f < e < 𝖽 + 1` for `Hol(C_p)`, `p ≥ 5`, can be proved in a few lines;
* the last assertion of Corollary 9.2 holds whenever `C_C(N)` is a `p`-group, also for `m > p^b`;
* the hypothesis of Theorem 7.1 on the action on `A/Φ(A)` cannot be dropped, not even for `p`-groups: there is
  an example of order 16 (one of the two inequalities is formalized, the other is an exhaustive computation).

## 8. For an independent audit

The proofs need no audit beyond the kernel. An error can only be in what the kernel does not see:

1. **The definitions and the statements of the Challenge.** For each of the nine definitions of
   `Challenge/Main.lean`: does it say what the paper says for every group and for all the values of the
   parameters allowed by the theorems? Is a theorem empty for some value?
2. **The correspondence for the other labels.** Take labels at random from `DEPENDENCIES.md` and compare the
   Lean statement with the paper. The reports in `Audit/reports/` say how each one was judged, and can be
   contested.
3. **The trusted base.** `lean-toolchain`, `lake-manifest.json`, the absence of local changes to
   `.lake/packages`, the six files of `vendor/` compared with the originals, `scripts/check.sh`.
4. **The claims of the documents**, in particular `docs/DIFFERENCES.md` and this report.

The commands are in [VERIFY.md](VERIFY.md).

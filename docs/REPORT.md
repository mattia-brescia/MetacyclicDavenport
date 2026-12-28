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
depend, and Section 9. The claims which the paper makes in the text without a number are proved too, in the
library or, for a few minor ones, in the tests. The end of [DIFFERENCES.md](DIFFERENCES.md) lists these, and what
has been left out: besides the results quoted only as history, above all the upper bound
`e(Hol(C_p)) ≤ (3p - 3)/2` of Babu, Bera, Ghosh and Sury, which the formalized proof does not need.
[DEPENDENCIES.md](../DEPENDENCIES.md) gives the Lean names for each label.

## 2. Do the statements say what the paper says?

The kernel cannot answer this question. What has been done about it:

* **One file to read.** `Challenge/Main.lean` contains the three results above and the nine definitions on
  which they depend, 140 lines in all, and imports only Mathlib. `Challenge/Further.lean` does the same for
  thirteen other theorems of the paper, and `Challenge/Labels.lean`, much longer, for all its statements, each with its
  label and its number. The comparator checks that the library proves exactly these statements.
* **Conventions.** Sequences are multisets; `π(S)` is the set of the products in all orders; a product-one
  sequence is not empty; `𝖽ₖ(G)` is not increased by one; the action is `x⁻¹yx = y^λ`; faithful means
  `ord_n(λ) = m`, which is proved to be equivalent to the faithfulness of the action
  (`IsSplitMetacyclic.faithful_iff`). `𝖽ₖ(G)` is defined as a supremum, and it is proved to be a maximum.
  Subtraction of natural numbers never truncates in the final statements.
* **Independent review.** Three reviewers, who had not written the statements, compared them with the source of
  the paper: the definitions and the final statements, the 53 labels of Sections 1–8 with the external
  theorems, and Section 9 with the introduction. No statement was found to be weaker than the one of the
  paper or different from it. Twelve labels were found incomplete, because a secondary assertion had been
  left out, and some claims without a number were missing; all of them have been added, and reviewed
  again. Finally an auditor, who had seen neither the library nor these reviews, wrote down from the paper what
  the statements should say, and then compared with them the 20 theorems of `Main.lean` and `Further.lean` and the 64
  nodes of the graph: it found no difference. The reports are in [Audit/reports](../Audit/reports).
* **Tests.** `Tests/` contains the statements of the paper written again by the reviewers in its own words and
  deduced from the library, small cases computed by hand, and counterexamples showing that some hypotheses
  cannot be omitted. The definitions were altered in 42 ways, one at a time: the tests detected every
  alteration.
* **Changes after the review.** The files of the Challenge are frozen: their hashes are in `Challenge/README.md`. For the
  daily work `scripts/graph.py` keeps also a fingerprint of each reviewed statement and of the definitions on which it
  depends; if one of them changes, the state FULLY VERIFIED is lost.

The reviewers and the auditor are instances of the model which wrote the statements. Reading
`Challenge/Main.lean` is the part of the verification which only a mathematician can do.

## 3. The proofs

The structure is that of the paper. Theorem 1.2 follows from the short extraction over `C_M ⋉ C_q`
(Theorem 5.1) and from the reduction to a quotient (Proposition 2.4). Theorem 1.1 is proved by induction on
`mn` through the primary case (Theorem 7.2), the transfer to a Frobenius quotient (Proposition 3.4) with the
cases of the local alternative (Proposition 3.5), and the case of a large prime (Proposition 8.2).

**No statement of the paper turned out to be false, and no step which the formalized proofs follow turned out to be
wrong.** Where the formalized proof takes another way, Lean verifies the statement and not the step of the paper;
these steps have been read by the agents who replaced them and by the auditor, who found no error. The points are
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

The six files taken from that library are in `vendor/`, byte-identical to the originals. `lake check` replays all
their proofs in the kernel, together with those of the library.

## 4. Verification

The procedure of [VERIFY.md](VERIFY.md) was followed three times, with `scripts/verify.sh`, on clean clones, and the results
are the same:

* on macOS (Apple silicon), without a sandbox, at commit `3e8cbf7`:
  [output](../Audit/reports/2026-12-27_final_verification.txt). The sources and the compiled files of Mathlib came from
  local copies; the script checks their commits;
* on Linux (Ubuntu 24.04 in a virtual machine on the same computer), with the sandbox, at commit `46f65f1`:
  [output](../Audit/reports/2026-12-27_linux_verification.txt). Lean and Mathlib were downloaded from their official
  sources;
* on macOS again, at commit `3cba68b`, which prepares the publication:
  [output](../Audit/reports/2026-12-27_release_verification.txt).

Between the first two commits only documents and the scripts which organize the runs have changed. The third has the
licence in the header of our Lean files, one line in each, and no other difference in a Lean file; after it only
documents have changed. Each run starts from its own copy of the repository, in which nothing of the project has been compiled.

* **The Challenge** (`lake comparator --paranoid`, once for each of the three files). The statements and the
  definitions coincide with those of the library. The proofs, with everything they use in Mathlib (24 182
  declarations for `Main.lean`, 37 527 for `Further.lean`, 38 346 for `Labels.lean`), are checked again from
  their exported form by the kernel of Lean and by four other programs, `lean4lean`, `nanoda`, `con-leche` and
  `con-ron`. All of them accept.
* **The whole library** (`lake check --paranoid`). All the declarations of the library, of the vendored files and of
  the part of Mathlib which they import, 355 059 in all, are accepted by the same five programs. The only axioms
  are `propext`, `Classical.choice`, `Quot.sound`. (Lean itself declares also `sorryAx`; `nanoda` writes that it skips
  it, and nothing uses it.)
* **Integrity** (`scripts/check.sh`). The source of the paper and the vendored files are the original ones, the
  Challenge is the approved version, the packages are those required by Mathlib. The 193 declarations listed in the
  graph have been reviewed, and no statement has changed since; the dependencies in the graph are those of the proofs.
  The library contains no `sorry`, no code which is run during the compilation, no notation of its own.
* **Tests.** The library, the Challenge and the tests compile. The only `sorry` are in `Challenge/`, which states
  the theorems without proving them.

So the correctness of the proofs does not depend on trust in whoever wrote them. A library written to deceive could
interfere with these programs while it is compiled; on Linux the comparator and `lake check` compile it in a sandbox,
where it sees neither the files of the user nor the network, and can change only the compiled files of its own copy.
`Audit/sandbox.sh` tries this with a small library which attempts to do harm: without the sandbox it succeeds, with it it
does not. The last step, the build with `scripts/check.sh`, has no sandbox: it notices mistakes, and no claim on the
theorems rests on it. The workflow `.github/workflows/ci.yml` repeats the runs on GitHub; it has never been run.

**The two audits.** An agent with no part in the work followed [Audit/BRIEF.md](../Audit/BRIEF.md) and tried to
refute the claims of the project. It could not refute those about the theorems. It showed instead, by altering copies
of the repository, that the procedure of verification could be deceived: the first time because a library could replace
the compiled Challenge, and because for the labelled theorems outside the Challenge a false statement would have been
noticed by nothing; the second time, against the corrected procedure, because the fingerprints of the statements were
too short, and because the lakefile could name another file as the Challenge: a weakened Theorem 1.1 went through the
whole of `scripts/verify.sh`. None of this concerned the library as it is. After the second audit the statements of all
the labels have become a file of the Challenge, so that the comparator, and not a script of ours, vouches for them.
`Audit/sabotage.py` repeats the alterations, and each of them is now noticed. The reports, with the answers, are
[the first](../Audit/reports/2026-12-27_audit.md) and [the second](../Audit/reports/2026-12-27_audit2.md).

## 5. The library

`Davenport/` has 70 files, about 18 600 lines, 852 theorems and 54 definitions. It is ordered by subject, not
by the pages of the paper:

| Directory | Files | Lines | Theorems |
|---|---|---|---|
| `Sequences/` | 4 | 1010 | 71 |
| `Invariants/` | 4 | 638 | 49 |
| `Additive/` | 9 | 3324 | 122 |
| `Transfer/` | 6 | 1256 | 50 |
| `Frobenius/` | 20 | 5356 | 222 |
| `Primary/` | 5 | 2015 | 88 |
| `Metacyclic/` | 22 | 4993 | 250 |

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
| Zero-sum sequences of length `\|Γ\|` without heavy insertion configurations (`Additive/PhaseLemma.lean`) | every finite abelian group `Γ ≠ 1` |

Two things are missing for general metacyclic groups: a type for the groups given by a presentation with `x^m = y^s`, and the large Davenport constant.
[MATHLIB.md](MATHLIB.md) lists the results which could be proposed for Mathlib.

## 6. How the work was done

One orchestrator, thirteen branches of formalization, three of review and an auditor; every branch in its own
worktree, at most one Lean process for each. The statements of all the nuclei were fixed first, as skeletons
with `sorry` in a separate directory, so that each nucleus could be developed before those on which it
depends. This is why the time was short: first commit at 14:16, Theorem 1.2 at 15:02, Theorem 1.1 at 15:03,
the last result of Section 9 at 15:20; reviews, audit and corrections took the rest of the day.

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
* A procedure of verification has to be tested as a program is, by giving it something false to accept. The first two
  versions of ours passed all their own checks and failed this test.

## 7. For the author

The author read and approved `Challenge/Main.lean` on 28 December 2026, and reported that an external audit made with
GPT 6.3 found no error (its text is not in the repository). Decisions which only the author can take:

1. publication ([RELEASE.md](RELEASE.md)); the licence, Apache-2.0, has been chosen;
2. whether to propose something for Mathlib, and what.

Remarks on the paper, none of which affects its correctness (details in [DIFFERENCES.md](DIFFERENCES.md)):

* the simplifications of Theorem 6.6, Lemma 8.1, Proposition 6.3 and Proposition 9.1;
* in the proof of Proposition 8.2 the inequality `|Ω(Wᵢ)Ω(T)⁻¹| ≥ 2` uses `|T| ≥ 2`, which is implicit;
* the proof of Corollary 1.3 quotes Theorem 1.1, but the lower bound (1) is enough;
* the inequalities `f < e < 𝖽 + 1` for `Hol(C_p)`, `p ≥ 5`, can be proved in a few lines;
* the last assertion of Corollary 9.2 holds whenever `C_C(N)` is a `p`-group, also for `m > p^b`;
* the hypothesis of Theorem 7.1 on the action on `A/Φ(A)` cannot be dropped, not even for `p`-groups: there is
  an example of order 16 (one of the two inequalities is formalized, the other is an exhaustive computation).

## 8. For an independent audit

[Audit/BRIEF.md](../Audit/BRIEF.md) can be handed as it is to an independent reviewer, Codex for example; it has
been corrected after each of its uses. The proofs need no audit beyond the kernel. An error can only be in what the
kernel does not see: the definitions and the statements of the Challenge, with the labels which they carry, the
procedure of verification, the claims of the documents.

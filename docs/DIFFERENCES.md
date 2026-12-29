# Differences between the proofs of the paper and the formalized proofs

The statements are those of arXiv:2612.37532v1. This file lists the points where the formalized proof
does something else, with the reason. Labels are those of `Bass_multiwise.tex`; the details are in the
docstrings of the files quoted.

No statement of the paper turned out to be false, and no step which the formalized proofs follow turned out to
be wrong. The steps which are replaced here by another argument are not verified by Lean: the agents who
replaced them and the auditor (`Audit/reports/2026-12-27_audit.md`) have read them and found no error.

Except where version 2 is named, "the paper" in this file is version 1.

## Version 2 of the paper

Version 2 (arXiv:2612.37532v2) has the same numbered statements as version 1, with the same numbers, so that the formalization
corresponds to both. The author has taken some of the proofs from the formalization. In these points version 2 no longer
differs from the library, or differs less:

* **`cor:short-constants`**: only the lower bound `eq:intro-lower` is used.
* **`prop:concentration`**: deduced from the theorem of DeVos, Goddyn and Mohar.
* **`loc:prop:core`**: the convexity argument is gone. The bound `M + c` comes from `(ℓ - c)(M - ℓ) ≥ 0`, which is neither
  the argument of version 1 nor the one of the library; the rest of the proof is that of version 1.
* **`pp:thm:ordinary`**: the filtration is defined by generators, without bases.
* **`cl:lem:centralizer`**: `L/U_p` and `W` are isomorphic, and the separate argument is gone.
* **`cl:lem:large-cofactor`**: `|T| ≥ 2` is stated and proved.
* **`app:prop:nonfaithful`**: induction, one prime at a time.
* **`app:cor:central-quotients`**: congruences instead of the argument on the Sylow subgroups of `N`.

The proof of **`loc:thm:dihedral`** by means of a tree is kept, with a reference to the inductive proof of the library.
The other simplifications listed below have not been adopted, and the corresponding proofs are those of version 1.

## Simplifications which could be useful in the paper

* **`loc:thm:dihedral`** (`Frobenius/Dihedral.lean`). No tree is needed. The paper builds a tree on
  `|R₀| + 1` external elements, with edges labelled by the normal terms, and pairs `2t` vertices by
  edge-disjoint paths, minimizing the total length. The existence of the pairing can be made part of
  the inductive statement by which the vertices are constructed: when the vertex `gz` and the label `z`
  are added, a set `X` of vertices with an even number of elements which contains `gz` is treated by
  pairing `g` and `gz` if `g ∈ X`, and otherwise by replacing `gz` with `g`.
* **`cl:lem:centralizer`** (`Metacyclic/Final.lean`). The groups `L/U_p` and `W` have the same type
  `(m/d, n/p, λ^d)`, hence they are isomorphic. The constants of `L/U_p` are therefore given by
  `tr:lem:normal`, as those of `W`, and the separate argument is not needed.
* **`loc:prop:core`** (`Frobenius/CoreBlocks.lean`, `Frobenius/LocalCore.lean`). A minimal `N`-block of
  length `ℓ` is completed with `a + b - ℓ` normal terms, where `q - 1 = ab` and `a ≤ ℓ ≤ b`, instead of
  `⌈(q-1)/ℓ⌉`. The bounds `(q-1)/2 + 2` and `M + c` for the length of the completed block follow at once,
  without the convexity argument. For `h ≥ 2` it is enough to know that `U` contains an `N`-block of
  length at least three; if this block is not minimal, its two factors are completed instead. The
  minimality of `u^[M-j] a` and `u^[j] (-a)` is not used.
* **`thm:phase-lemma`** and **`prop:phase-three-factors`** (`Additive/PhaseLemma.lean`,
  `Additive/PhaseThreeFactors.lean`). The classification of the zero-sum sequences of length `|Γ|`
  without insertion configurations of weight at least `|Γ|` holds for every finite abelian group `Γ`
  with at least two elements, with the same answer. The changes needed are small: `⟨b⟩ = ⟨c⟩` comes
  from the invariance of `𝒫(Z)` and `𝒫(W)`, not from divisibilities in a cyclic group, and two
  translations of order two are treated through the subgroup of order four which they generate.
* **`app:prop:nonfaithful`** (`Metacyclic/NonFaithful.lean`). The series from `G` to `N^M C^M` can be
  followed one prime at a time: `⟨x^p, y^p⟩` inherits the hypotheses, and the induction stops as soon as
  the action is faithful. The faithfulness of `C^M` on `N^M` is not needed.
* **`app:cor:central-quotients`** (`Metacyclic/CentralQuotients.lean`). The argument on the Sylow
  subgroups of `N` becomes a remark on congruences: if `n = sr` and `λ^{m/p} ≡ 1` modulo `s` and modulo
  `r`, while `λ^{m/p} ≢ 1 (mod n)`, then `p ∣ gcd(s,r)`.
* **`loc:lem:multiplicity`** (`Frobenius/Cosets.lean`). Part (1) follows from part (2): with
  `q - 1 = Mc`, more than the allowed number of terms in a class would give more than `q - 1` elements
  of `N ∖ {1}`.
* **`cor:short-constants`** does not depend on Theorem 1.1: the lower bound `eq:intro-lower` is enough.

## Other changes

* **`prop:concentration`** (`Additive/Concentration.lean`). The paper quotes Theorem 2.4 of
  Grynkiewicz, Marchan and Ordaz, which is not available in Lean. The proposition is deduced instead
  from the theorem of DeVos, Goddyn and Mohar for sequences, which is. The derivation is in the
  docstring of the file.
* **`pre:lem:ranktwo`** (`Primary/ElementaryAbelian.lean`). The paper quotes the constants of `C_p²`. They
  are proved here, by means of the case `x = 1` of `pp:thm:ordinary`, which is Olson's theorem.
* **`app:cor:dimitrov`** (`Primary/LoewyLength.lean`). Dimitrov's inequality `D_ord(G) ≤ L(G)`, quoted in
  the paper, is proved for every finite `p`-group.
* **`pp:thm:ordinary`** (`Primary/GroupAlgebraFiltration.lean`). The filtration `V_t` is defined as a span.
  Only three facts are used (`1 ∈ V_0`, the action on `V_t/V_{t+1}`, `V_{m+δ} = 0`), so that no basis of
  the group algebra is needed. The form given in the introduction, `D_ord(C ⋉ A) = 𝖽(C ⋉ A) + 1 =
  |C| + 𝖽(A)`, is proved separately (`Primary/Olson.lean`): `|C| = r p^a` is deduced there from the
  hypothesis that the kernel of the action is a `p`-group.
* **`eq:intro-lower`** (`Metacyclic/LowerBound.lean`). It is a case of the general inequality
  `𝖽ₖ(A) + 𝖽(G/A) ≤ 𝖽ₖ(G)` for a normal subgroup `A`.
* **`lem:inductive-short-packing`** (`Transfer/ShortPacking.lean`). The invariants `𝗌_{≤ℓ}` have values in
  `ℕ∞`, so that parts (1) and (2) need no finiteness.
* **`tr:lem:normal`, `tr:prop:transfer`, Sections 3 and 8**. The coordinate subgroups are handled through
  their types: `⟨x^t, y^s⟩` has type `(m/t, n/s, λ^t)`. Statements on subgroups become congruences.
* **`cl:lem:large-cofactor`** (`Transfer/LargeCofactor.lean`) is stated for a finite group `G` with two
  normal subgroups `Z` and `W` such that `G/W` is a Frobenius group with kernel `C_G(Z)/W`. The estimate
  `|Ω(Wᵢ)Ω(T)⁻¹| ≥ 2` is proved directly; it uses `|T| ≥ 2`, which the paper leaves implicit and which
  holds because a term outside `L` is not in `Z`.
* **`thm:prime-kernel-short-extraction-general`** (`Frobenius/ShortExtraction.lean`). The case of `M` prime
  is not separated, since `M = |J| [C_M : J]` with both factors at least two gives `M = 4` or `M ≥ 6`. For
  `M = 4` the class `u ∈ {1,3}` which occurs most often is used, instead of replacing `x` with its
  inverse.
* **`prop:general-identity-free-heavy-class`** (`Frobenius/HeavyClass.lean`). The inequality
  `|π(X)| ≥ min {|X|, r}` is proved for terms of one non-zero class which are not all equal, and the
  blocks of length `r` are added by induction.
* **`pre:lem:divisible`, `tr:prop:transfer` (1), `app:prop:nonfaithful`** (`Metacyclic/Reductions.lean`,
  `Metacyclic/NonFaithful.lean`). The passage from a normal coordinate subgroup and its quotient to the
  whole group, repeated in the three proofs of the paper, is one lemma (`davenportFormula_of_normal`).
* **`loc:pre:completion`** (`Frobenius/Insertion.lean`). That `|𝒫(F)| = |F|` for a minimal `N`-block `F` is
  proved directly: two partial products of `F` in the same coset of `N` would give a smaller `N`-block.
* **`cor:congruence`** (`Metacyclic/Congruence.lean`). The constants of `C_h²` come from
  `app:prop:nonsplit` instead of `pre:lem:divisible`. For the lower bound the images over `G/N` and
  `G/(N^h C)` replace the quotient `X/⟨(y,z)⟩`. The faithfulness of `C` on `N^h` is proved as
  `ord_{n/h}(λ) = m`.
* **`app:prop:nonsplit`** (`Metacyclic/NonSplit.lean`). In the induction `m` is any divisor of `n` with
  `x^m ∈ N^m`, so that neither the index of `N^p` in `H` nor the order of `G/H` has to be computed.

## Redundant hypotheses

They are kept in the Lean statements. The condition `λ^m ≡ 1 (mod n)`, which is part of the definition of
`G(m,n,λ)`, follows from `ord_n(λ) = m`. The hypothesis `k ≥ 1` is not needed in `thm:one-faithful-prime`, in
`loc:int:transfer` and for the inequality `𝖽ₖ(G) ≤ kn + m - 2` of `cl:lem:large-cofactor`. It is needed for the
equality `𝖽ₖ(G) = kn + m - 2`, here as in `thm:main`: `𝖽₀(G) = 0` for every group, while `m - 2` can be positive.

## Remarks on statements of the paper

* **The invariant `e(G)`** (after `cor:eta`; `Frobenius/MinimalProductOne.lean`,
  `Metacyclic/Holomorph.lean`). The inequalities `f(Hol(C_p)) < e(Hol(C_p)) < 𝖽(Hol(C_p)) + 1` for `p ≥ 5`
  do not need the results of Babu, Bera, Ghosh and Sury. For every finite group, `f(G) < 𝖽(G) + 1`
  implies `e(G) < 𝖽(G) + 1`, since a minimal product-one sequence of length `𝖽(G) + 1` would contain a
  product-one subsequence of length at most `f(G)`. On the other hand, over `C_M ⋉ C_q` with `M ≥ 3` the
  sequence `x^[M-1] · xy · xy⁻¹ · x⁻¹w` is product-one and has no proper product-one subsequence, for a
  suitable `w ∈ N`; hence `e(C_M ⋉ C_q) ≥ M + 2`, which is `p + 1` for `Hol(C_p)`.
* **`pp:thm:ordinary`**. The hypothesis that `x` induces a scalar automorphism on `A/Φ(A)` cannot be
  dropped, not even for `p`-groups. For the group `(C₂ × C₂) ⋊ C₄` of order 16, in which a generator of
  `C₄` exchanges the two coordinates, `D_ord ≥ 7` (`Tests/SemanticChecks.lean`), while `𝖽 + 1 = 6` by an
  exhaustive computation (`dati/2026-12-27-costanti-gruppi-piccoli`, not formalized).
* **`app:cor:primary-nonfaithful`**, last assertion. The equality `D_ord(G) = p^b + m - 1` holds
  whenever `C_C(N)` is a `p`-group, also if `m > p^b`.

## What the library does not contain

* The history of the conjecture and the cases known before, and the references to other invariants in Sections 7
  and 9.
* The upper bound in `p + 1 ≤ e(Hol(C_p)) ≤ (3p - 3)/2` of Babu, Bera, Ghosh and Sury, which the paper uses for
  `f(Hol(C_p)) < e(Hol(C_p)) < 𝖽(Hol(C_p)) + 1`. The lower bound and the two inequalities are proved in the
  library.
* The notion of a Frobenius group. Line 107 of the source implies that `G(6,14,3)` is not a Frobenius group: the
  library proves that the centre is not trivial; the statement itself, with the usual definition, is in
  `Tests/SemanticChecksSection9.lean`.
* The comments which follow the definition of the local alternative and `loc:thm:dihedral` (the length in the
  definition is the best possible, (I) and (II) may fail): they are in `Tests/SemanticChecks.lean`.

The other claims which the paper makes without a label are in the library, except for those below. The table in the
fourth round of `Audit/reports/2026-12-27_semantic_review_labels.md` gives the declaration for each of them, and the
node of the graph which lists it, if there is one. The exceptions are proved in `Tests/SemanticChecksLabels.lean`:

* the conclusions of the local alternative hold also for longer sequences (line 382), the conditions on `A` in
  `tr:prop:local-input` are preserved when `A` increases (line 414), and `c_M = c` (line 484);
* `Ω(V)` consists of the multiplications by the elements of `λ^{𝒫(V)}` (line 479); the library has the consequence
  `eq:insertion-partial-sums`;
* the kernel of the restriction `Aut(C_{q^e}) → Aut(C_q)` has order `q^{e-1}` (line 706); the library uses only that
  `ord_{q^e}(λ) / ord_q(λ)` is a power of `q`;
* for `M = 2` the group `Q` is a dihedral group of order `2q` (line 850);
* in `pp:thm:ordinary` the kernel of the action of `⟨x⟩` on `A/Φ(A)` is `⟨x^r⟩` (line 1020).

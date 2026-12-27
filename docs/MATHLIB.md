# Parts of the library of general interest

Which files do not concern the theorems of the paper only, and what could be proposed for Mathlib. The
comparison is with the pinned commit (`58f6e1a`); it has to be repeated on the current `master` before any
proposal. Nothing has been proposed: every contact outside this repository needs the decision of the author.

## 1. Results on known objects

They do not use the definitions of this library, apart from the names of a few auxiliary notions.

| Result | File | In Mathlib |
|---|---|---|
| Cauchy–Davenport for several subsets of a group of prime order | `Additive/CauchyDavenport.lean` | the case of two sets |
| Over `𝔽_p`, a finite `p`-group acts trivially on every simple module; the Jacobson radical of `𝔽_p[P]` is the augmentation ideal, and it is nilpotent | `Primary/LoewyLength.lean` | not found |
| `I ^ (1 + ∑ᵢ (p^{bᵢ} - 1)) = 0` for the augmentation ideal of an abelian `p`-group of type `(p^{b₁}, …, p^{b_s})` | `Primary/GroupAlgebraFiltration.lean` | not found; `RingTheory/Ideal/IsAugmentation.lean` has the notion of augmentation ideal |
| An endomorphism of an abelian group of exponent `q ^ e` which is trivial modulo the `q`-th powers has order dividing `q ^ e` | `Primary/Olson.lean` | not found |
| The two factors of a semidirect product are complements of each other | `Metacyclic/Holomorph.lean` | not found |

## 2. Zero-sum sequences over abelian groups

Statements on `Multiset A` which only mention sums and cardinalities. Mathlib has the Erdős–Ginzburg–Ziv
theorem and nothing else in this direction.

* **Olson's theorem** `𝖽(A) = ∑ᵢ (p^{bᵢ} - 1)` for abelian `p`-groups (`Primary/Olson.lean`; the upper bound
  alone is `exists_zero_sum_of_closure_eq_top` in `Primary/ElementaryAbelian.lean`).
* The short zero-sum constant of `C_p²`: every sequence of length `3p - 2` has a non-empty zero-sum
  subsequence of length at most `p` (`Primary/ElementaryAbelian.lean`).
* `s` disjoint zero-sum subsequences of length `h` in every sequence of length `(s + 1)h - 1` over `C_h`
  (`Additive/ErdosGinzburgZiv.lean`).
* The Kemperman–Scherk theorem for `r` sets (`Additive/Scherk.lean`; the case of two sets is in `PaperLib`).
* Minimal zero-sum sequences and their partial sums (`Additive/PrefixSets.lean`).

The first is the most natural contribution: a classical theorem with a short statement.

## 3. Sequences over non-abelian groups

`Sequences/{Defs,Basic}.lean` and `Invariants/{Defs,Basic,Cyclic,MinimalProductOne}.lean`: product sets of a
multiset, blocks, disjoint subsequences, the constants `𝖽ₖ(G)`, `𝗌_L(G)`, `f(G)`, `e(G)`, their invariance, the
general bounds and the case of cyclic groups. `Transfer/{ShortPacking,KernelReduction}.lean` treats extensions, and
`Transfer/BlockInsertion.lean` the insertion of blocks. They hold for every finite group, or for every group.

The interface should be discussed with the maintainers first. The choices made here are in `DECISIONS.md`:
sequences are multisets and not lists up to permutation or indexed families; `𝖽ₖ(G)` is a natural number
defined as a supremum, `𝗌_L(G)` is in `ℕ∞`; the empty sequence is not product-one.

## 4. Split metacyclic groups

`Metacyclic/{Defs,Basic,Presentation}.lean`: the group `G(m,n,λ)` defined by its presentation, its order, the
normal form, the characterization of the groups isomorphic to it. `Frobenius/{Defs,Class,Structure}.lean`
treats the groups `C_M ⋉ C_q`. Mathlib has dihedral and quaternion groups, but no metacyclic groups.

## 5. Results which are not ours

The theorems of Kneser, of Kemperman (two sets) and of DeVos, Goddyn and Mohar come from
`google-deepmind/formal-papers` (`vendor/formal-papers`, Apache-2.0). If they are to be proposed for
Mathlib, this is for their authors to do.

## 6. Results which belong to this library

The characterization of the zero-sum sequences without heavy insertion configurations (`Additive/PhaseLemma.lean`),
the short extraction and the local alternative over Frobenius groups, the transfer to two normal subgroups
and the final theorems. They are research results: they are meant to be used by importing this library.

## Before a proposal

* Multiplicative and additive versions obtained from each other with `to_additive`, names according to the
  conventions of Mathlib, no `Davenport` namespace.
* Long proofs divided into lemmas; the longest are in `Additive/PhaseLemma.lean` and in `Frobenius/`.
* The policy of Mathlib on contributions prepared with the assistance of AI has to be checked and followed:
  the person who proposes the code must be able to explain and defend it.

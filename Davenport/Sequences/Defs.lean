/-
Copyright (c) 2026 Mattia Brescia. Released under the Apache 2.0 license (see the file LICENSE).
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Sequences over a group

A *sequence* over a group `G` is a finite multiset of elements of `G`: an element of the free
abelian monoid on `G`. We use `Multiset G`; the length of `S` is `S.card`, `T ≤ S` means that `T`
is a subsequence of `S`, and concatenation is `S + T`.

Since the group is not assumed to be commutative, a sequence does not have a product, but a *set*
of products `π(S)`, one for each ordering of its terms. An *ordered* sequence is a `List G`, whose
product `List.prod` is a single element.

These are the definitions of Section 2 of arXiv:2612.37532v1. They make sense in every monoid and
no finiteness is built into them.

## Main definitions

* `Davenport.prodSet S` : the set `π(S)` of the products of `S` in all orders.
* `Davenport.IsProductOne S` : `S` is non-empty and `1 ∈ π(S)`.
* `Davenport.HasDisjoint P k S` : `S` contains `k` pairwise disjoint subsequences satisfying `P`.
* `Davenport.IsBlock A B` : `B` is an `A`-block, i.e. non-empty with `π(B) ∩ A ≠ ∅`.
* `Davenport.IsMinimalBlock A B` : an `A`-block none of whose proper subsequences is an `A`-block.
-/

@[expose] public section

namespace Davenport

variable {G : Type*}

section Monoid

variable [Monoid G]

/-- `π(S)`: the set of the products of the terms of the sequence `S`, in all possible orders. -/
def prodSet (S : Multiset G) : Set G :=
  {g | ∃ l : List G, (l : Multiset G) = S ∧ l.prod = g}

/-- A sequence is *product-one* if it is non-empty and its terms can be ordered with product `1`. -/
def IsProductOne (S : Multiset G) : Prop :=
  S ≠ 0 ∧ (1 : G) ∈ prodSet S

end Monoid

/-- `S` contains `k` pairwise disjoint subsequences, each of which satisfies `P`.

Subsequences are disjoint when they use distinct occurrences of terms, so that a disjoint family
of `k` subsequences is a family of `k` multisets whose *sum* is a subsequence of `S`. The family is
itself a multiset, because equal subsequences on different occurrences are allowed. The
equivalence with families of disjoint sets of indices is `Davenport.hasDisjoint_iff_indexed`. -/
def HasDisjoint (P : Multiset G → Prop) (k : ℕ) (S : Multiset G) : Prop :=
  ∃ F : Multiset (Multiset G), F.card = k ∧ (∀ T ∈ F, P T) ∧ F.sum ≤ S

section Group

variable [Group G]

/-- A sequence `B` over `G` is an *`A`-block* if it is non-empty and some ordering of its terms has
product in `A` (`def:H-blocks`). -/
def IsBlock (A : Subgroup G) (B : Multiset G) : Prop :=
  B ≠ 0 ∧ ∃ a ∈ prodSet B, a ∈ A

/-- An `A`-block is *minimal* if none of its proper non-empty subsequences is an `A`-block. -/
def IsMinimalBlock (A : Subgroup G) (B : Multiset G) : Prop :=
  IsBlock A B ∧ ∀ T < B, ¬ IsBlock A T

end Group

end Davenport

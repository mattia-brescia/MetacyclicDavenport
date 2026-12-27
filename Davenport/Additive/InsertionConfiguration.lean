/-
Copyright (c) 2026 Mattia Brescia. Released under the Apache 2.0 license (see the file LICENSE).
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Sequences.PartialProducts
-- This instance makes `insertionWeight` elaborate as in `Challenge/Further.lean`.
public import Mathlib.Algebra.GroupWithZero.Nat

/-!
# Insertion configurations

`def:insertion-configuration` of the paper. An insertion configuration in a sequence `V` over an
abelian group is a family `(Z; W₁, …, W_ℓ)`, `ℓ ≥ 0`, of pairwise disjoint non-empty *ordered*
zero-sum subsequences of `V`. Its weight is `∑ⱼ |𝒫(Z) - 𝒫(Wⱼ)|` and its length is
`|Z| + ∑ⱼ |Wⱼ|`.
-/

@[expose] public section

open scoped Pointwise

namespace Davenport

variable {A : Type*} [AddCommGroup A]

/-- `(Z; W₁, …, W_ℓ)` is an insertion configuration in `V`. -/
structure IsInsertionConfiguration (V : Multiset A) (Z : List A) (W : List (List A)) : Prop where
  head_ne_nil : Z ≠ []
  head_sum : Z.sum = 0
  ne_nil : ∀ w ∈ W, w ≠ []
  sum_eq_zero : ∀ w ∈ W, w.sum = 0
  le : (Z : Multiset A) + (W.map fun w : List A => (w : Multiset A)).sum ≤ V

/-- The weight `∑ⱼ |𝒫(Z) - 𝒫(Wⱼ)|` of the configuration `(Z; W₁, …, W_ℓ)`. -/
def insertionWeight [DecidableEq A] (Z : List A) (W : List (List A)) : ℕ :=
  (W.map fun w => (partialSums Z - partialSums w).card).sum

/-- The length `|Z| + ∑ⱼ |Wⱼ|` of the configuration `(Z; W₁, …, W_ℓ)`. -/
def insertionLength (Z : List A) (W : List (List A)) : ℕ :=
  Z.length + (W.map List.length).sum

end Davenport

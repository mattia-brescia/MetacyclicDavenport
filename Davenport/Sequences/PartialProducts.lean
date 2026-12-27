/-
Copyright (c) 2026 Mattia Brescia. Released under the Apache 2.0 license (see the file LICENSE).
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Sequences.Defs
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
# Partial products of ordered sequences

For an ordered sequence `v₁ ⋯ v_ℓ` over a group, `partialProds` is the set of the products of its
proper initial segments, `{1, v₁, v₁v₂, …, v₁⋯v_{ℓ-1}}`; the empty initial segment is always
included, also for the empty sequence. In additive notation this is the set `𝒫(X)` of
Section 4.1 of the paper.

`Omega N V` is the set `Ω(V)` of Section 2.4: the automorphisms of the normal subgroup `N` induced
by conjugation by the proper partial products of `V`.

## Conventions

In the paper automorphisms act on the right and `g ↦ (w ↦ w^g = g⁻¹wg)` is a homomorphism. In
Mathlib `MulAut N` acts on the left and is multiplied by composition, so that this map reverses
products. Accordingly the set written `Ω(W)Ω(Z)⁻¹` in the paper is `(Omega N Z)⁻¹ * Omega N W`
here: both consist of the automorphisms `w ↦ w^{b a⁻¹} = a b⁻¹ w b a⁻¹`, with `b` a proper partial
product of `W` and `a` a proper partial product of `Z` (see `Davenport.mem_inv_Omega_mul_Omega`).
-/

@[expose] public section

open scoped Pointwise

namespace Davenport

/-- The finite set of the partial products `1, v₁, v₁v₂, …, v₁⋯v_{ℓ-1}` of the ordered sequence
`v₁ ⋯ v_ℓ` (proper initial segments, the empty one included). -/
@[to_additive partialSums /-- The finite set `𝒫(X) = {0, x₁, x₁ + x₂, …, x₁ + ⋯ + x_{ℓ-1}}` of the
partial sums of the proper initial segments of the ordered sequence `X = x₁ ⋯ x_ℓ`. -/]
def partialProds {G : Type*} [Monoid G] [DecidableEq G] (l : List G) : Finset G :=
  (l.dropLast.inits.map List.prod).toFinset

/-- `Ω(V)`: the set of the automorphisms `w ↦ g⁻¹wg` of the normal subgroup `N`, where `g` ranges
over the proper partial products of the ordered sequence `V`. -/
def Omega {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (V : List G) : Set (MulAut N) :=
  {φ | ∃ p : List G, p <+: V.dropLast ∧ φ = MulAut.conjNormal p.prod⁻¹}

end Davenport

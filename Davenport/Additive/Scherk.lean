/-
Copyright (c) 2026 Mattia Brescia. Released under the Apache 2.0 license (see the file LICENSE).
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.BigOperators
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import PaperLib.Combinatorics.Additive.KempermanProduct


/-!
# The Kemperman–Scherk theorem

`scherk` of the paper: if `A₁, …, A_r` are subsets of a finite abelian group, all of them contain
`0`, and `a₁ + ⋯ + a_r = 0` with `aᵢ ∈ Aᵢ` only for `a₁ = ⋯ = a_r = 0`, then
`|A₁ + ⋯ + A_r| ≥ ∑ᵢ |Aᵢ| - r + 1`.

The case `r = 2` is proved in the vendored library `PaperLib`, for an arbitrary group. The general
case follows from it by induction on `r`: the hypothesis on `A₁, …, A_r` gives the hypothesis on
`A₂, …, A_r` (choose `a₁ = 0`) and the hypothesis on the two sets `A₁` and `A₂ + ⋯ + A_r`. The
number `∑ᵢ |Aᵢ| - r + 1` is written `∑ᵢ (|Aᵢ| - 1) + 1`: every `Aᵢ` is non-empty, so that no
subtraction is truncated.
-/

@[expose] public section

open scoped Pointwise

namespace Davenport

/-- The **Kemperman–Scherk theorem** (`scherk`), in multiplicative notation: if the finite subsets
`Aᵢ`, `i ∈ s`, of a commutative group contain `1` and `∏ᵢ aᵢ = 1` with `aᵢ ∈ Aᵢ` holds only when
every `aᵢ` is `1`, then their product set has at least `∑ᵢ (|Aᵢ| - 1) + 1` elements. -/
@[to_additive kemperman_scherk_add /-- The **Kemperman–Scherk theorem** (`scherk`): if the finite
subsets `Aᵢ`, `i ∈ s`, of an additive commutative group contain `0` and `∑ᵢ aᵢ = 0` with `aᵢ ∈ Aᵢ`
holds only when every `aᵢ` is `0`, then their sumset has at least `∑ᵢ (|Aᵢ| - 1) + 1` elements. -/]
theorem kemperman_scherk {G : Type*} [CommGroup G] [DecidableEq G] {ι : Type*} (s : Finset ι)
    (A : ι → Finset G) (h1 : ∀ i ∈ s, (1 : G) ∈ A i)
    (huniq : ∀ a : ι → G, (∀ i ∈ s, a i ∈ A i) → ∏ i ∈ s, a i = 1 → ∀ i ∈ s, a i = 1) :
    ∑ i ∈ s, ((A i).card - 1) + 1 ≤ (∏ i ∈ s, A i).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have h1j : (1 : G) ∈ A j := h1 j (Finset.mem_insert_self j s)
    have h1s : ∀ i ∈ s, (1 : G) ∈ A i := fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    -- Any choice of `x ∈ A j` and `a i ∈ A i`, `i ∈ s`, with product `1` is trivial.
    have key : ∀ x ∈ A j, ∀ a : ι → G, (∀ i ∈ s, a i ∈ A i) → x * ∏ i ∈ s, a i = 1 →
        x = 1 ∧ ∀ i ∈ s, a i = 1 := by
      intro x hx a ha hxa
      have hupd : ∀ i ∈ s, Function.update a j x i = a i := fun i hi =>
        Function.update_of_ne (ne_of_mem_of_not_mem hi hj) x a
      have h := huniq (Function.update a j x)
        (by
          intro i hi
          rcases Finset.mem_insert.1 hi with rfl | hi
          · rwa [Function.update_self]
          · rw [hupd i hi]
            exact ha i hi)
        (by rw [Finset.prod_insert hj, Function.update_self, Finset.prod_congr rfl hupd, hxa])
      refine ⟨?_, fun i hi => ?_⟩
      · simpa using h j (Finset.mem_insert_self j s)
      · rw [← hupd i hi]
        exact h i (Finset.mem_insert_of_mem hi)
    have hs := ih h1s fun a ha hprod => (key 1 h1j a ha (by rw [hprod, one_mul])).2
    have h1P : (1 : G) ∈ ∏ i ∈ s, A i := by
      rw [← Finset.mem_coe, Finset.coe_prod, Set.mem_finsetProd]
      exact ⟨fun _ => 1, fun hi => h1s _ hi, Finset.prod_const_one⟩
    have h2 := Finset.kemperman_card_add_card_sub_one_le_card_mul_of_unique_one h1j h1P
      (by
        intro x hx y hy hxy
        rw [← Finset.mem_coe, Finset.coe_prod, Set.mem_finsetProd] at hy
        obtain ⟨a, ha, rfl⟩ := hy
        obtain ⟨hx1, ha1⟩ := key x hx a (fun i hi => ha hi) hxy
        exact ⟨hx1, Finset.prod_eq_one ha1⟩)
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    have := Finset.card_pos.2 ⟨1, h1j⟩
    omega

end Davenport

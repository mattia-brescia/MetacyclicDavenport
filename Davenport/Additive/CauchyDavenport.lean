/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.GroupTheory.Order.Min

import Mathlib.Combinatorics.Additive.CauchyDavenport

/-!
# The Cauchy–Davenport theorem for several sets

The first displayed formula of Section 2.2 (`sec:additive-tools`) of the paper: if `q` is prime and
`A₁, …, A_r` are non-empty subsets of `C_q`, then `|A₁ + ⋯ + A_r| ≥ min {q, ∑ᵢ |Aᵢ| - r + 1}`.

The theorem is stated for an arbitrary commutative group `N` of prime order, because it is applied
to the kernel of a Frobenius group, which is a subgroup of a larger group rather than `ZMod q`.
The number `∑ᵢ |Aᵢ| - r + 1` is written `∑ᵢ (|Aᵢ| - 1) + 1`: every `Aᵢ` is non-empty, so that no
subtraction is truncated.

## Main statements

* `Davenport.min_card_le_card_prod`, `Davenport.min_card_le_card_sum` : the inequality.
* `Davenport.prod_eq_univ_of_card_le`, `Davenport.sum_eq_univ_of_card_le` : the product set is the
  whole group as soon as `q ≤ ∑ᵢ (|Aᵢ| - 1) + 1`.
-/

@[expose] public section

open scoped Pointwise

namespace Davenport

/-- In a group of prime order every element different from the identity generates the group; in
particular the least order of such an element is the order of the group. -/
@[to_additive natCard_le_addMinOrder /-- In an additive group of prime order every non-zero element
generates the group; in particular the least order of such an element is the order of the group. -/]
theorem natCard_le_minOrder {N : Type*} [Group N] (hN : (Nat.card N).Prime) :
    (Nat.card N : ℕ∞) ≤ Monoid.minOrder N := by
  rw [Monoid.le_minOrder]
  intro a ha _
  rw [((Nat.dvd_prime hN).1 (orderOf_dvd_natCard a)).resolve_left (mt orderOf_eq_one_iff.1 ha)]

/-- The **Cauchy–Davenport theorem** for several sets (Section 2.2 of the paper): if `N` is a group
of prime order `q` and `Aᵢ`, `i ∈ s`, are non-empty subsets of `N`, then their product set has at
least `min {q, ∑ᵢ (|Aᵢ| - 1) + 1}` elements. -/
@[to_additive /-- The **Cauchy–Davenport theorem** for several sets (Section 2.2 of the paper): if
`N` is an additive group of prime order `q` and `Aᵢ`, `i ∈ s`, are non-empty subsets of `N`, then
their sumset has at least `min {q, ∑ᵢ (|Aᵢ| - 1) + 1}` elements. -/]
theorem min_card_le_card_prod {N : Type*} [CommGroup N] [DecidableEq N]
    (hN : (Nat.card N).Prime) {ι : Type*} (s : Finset ι) (A : ι → Finset N)
    (hA : ∀ i ∈ s, (A i).Nonempty) :
    min (Nat.card N) (∑ i ∈ s, ((A i).card - 1) + 1) ≤ (∏ i ∈ s, A i).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hAa : (A a).Nonempty := hA a (Finset.mem_insert_self a s)
    have h1 := ih fun i hi => hA i (Finset.mem_insert_of_mem hi)
    have hP : (∏ i ∈ s, A i).Nonempty := by
      rw [← Finset.card_pos]
      have := hN.pos
      omega
    have h2 : min (Nat.card N) ((A a).card + (∏ i ∈ s, A i).card - 1) ≤
        (A a * ∏ i ∈ s, A i).card := by
      simpa only [min_le_iff, Nat.cast_le] using
        (min_le_min_right _ (natCard_le_minOrder hN)).trans (cauchy_davenport_minOrder_mul hAa hP)
    have := hAa.card_pos
    omega

/-- If `N` is a group of prime order `q` and the non-empty subsets `Aᵢ`, `i ∈ s`, of `N` satisfy
`q ≤ ∑ᵢ (|Aᵢ| - 1) + 1`, then every element of `N` is a product of elements of the `Aᵢ`. -/
@[to_additive /-- If `N` is an additive group of prime order `q` and the non-empty subsets `Aᵢ`,
`i ∈ s`, of `N` satisfy `q ≤ ∑ᵢ (|Aᵢ| - 1) + 1`, then every element of `N` is a sum of elements of
the `Aᵢ`. -/]
theorem prod_eq_univ_of_card_le {N : Type*} [CommGroup N] [Fintype N] [DecidableEq N]
    (hN : (Nat.card N).Prime) {ι : Type*} (s : Finset ι) (A : ι → Finset N)
    (hA : ∀ i ∈ s, (A i).Nonempty) (h : Nat.card N ≤ ∑ i ∈ s, ((A i).card - 1) + 1) :
    ∏ i ∈ s, A i = Finset.univ := by
  have := min_card_le_card_prod hN s A hA
  rw [min_eq_left h, Nat.card_eq_fintype_card] at this
  exact (Finset.card_eq_iff_eq_univ _).1 (le_antisymm (Finset.card_le_univ _) this)

end Davenport

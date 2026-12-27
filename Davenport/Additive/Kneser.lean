/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Pointwise.Stabilizer
public import Mathlib.Data.Set.Card

import PaperLib.Combinatorics.Additive.Kneser
import PaperLib.Combinatorics.Additive.TupleSubproduct

/-!
# Kneser's theorem

`thm:Kneser` of the paper: if `A, B` are non-empty subsets of a finite abelian group and
`E = Stab(A + B)`, then `|A + B| ≥ |A + E| + |B + E| - |E|`; and the formula displayed after it: if
`A₁, …, A_t` are non-empty and `H = Stab(A₁ + ⋯ + A_t)`, then
`|A₁ + ⋯ + A_t| ≥ ∑ᵢ |Aᵢ + H| - (t - 1)|H|`.

Both are proved in the vendored library `PaperLib`, for an arbitrary commutative group; here we give
them the form of the paper. The inequalities are written without subtractions. The stabilizer
`Stab(X) = {g : g + X = X}` is presented in two ways:

* as a finite set `E` with the property `∀ g, g ∈ E ↔ g + X = X`, which is the definition of the
  paper (`kneser_mul`, `kneser_prod` and their additive versions);
* as a subgroup, namely `MulAction.stabilizer G X` (`kneser_mul_stabilizer`,
  `kneser_prod_stabilizer` and their additive versions).
-/

@[expose] public section

open scoped Pointwise

namespace Davenport

variable {G : Type*} [CommGroup G] [DecidableEq G]

/-! ### Two sets -/

/-- **Kneser's theorem** (`thm:Kneser`), in multiplicative notation: if `A, B` are non-empty finite
subsets of a commutative group and `E` is the stabilizer of `AB`, then
`|AE| + |BE| ≤ |AB| + |E|`. -/
@[to_additive /-- **Kneser's theorem** (`thm:Kneser`): if `A, B` are non-empty finite subsets of an
additive commutative group and `E` is the stabilizer of `A + B`, then
`|A + E| + |B + E| ≤ |A + B| + |E|`. -/]
theorem kneser_mul {A B E : Finset G} (hA : A.Nonempty) (hB : B.Nonempty)
    (hE : ∀ g, g ∈ E ↔ g • (A * B) = A * B) :
    (A * E).card + (B * E).card ≤ (A * B).card + E.card := by
  obtain rfl : E = (A * B).mulStabilizer := by
    ext g
    rw [hE, Finset.mem_mulStabilizer_iff (hA.mul hB)]
  exact Finset.card_mul_stabilizer_add_le hA hB

/-- **Kneser's theorem** (`thm:Kneser`), in multiplicative notation and with the stabilizer as a
subgroup: if `A, B` are non-empty finite subsets of a commutative group and `E` is the stabilizer of
`AB`, then `|AE| + |BE| ≤ |AB| + |E|`. -/
@[to_additive /-- **Kneser's theorem** (`thm:Kneser`), with the stabilizer as a subgroup: if `A, B`
are non-empty finite subsets of an additive commutative group and `E` is the stabilizer of `A + B`,
then `|A + E| + |B + E| ≤ |A + B| + |E|`. -/]
theorem kneser_mul_stabilizer {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) {E : Subgroup G}
    (hE : E = MulAction.stabilizer G (A * B)) :
    (A * E : Set G).ncard + (B * E : Set G).ncard ≤ (A * B).card + Nat.card E := by
  subst hE
  have h := Finset.card_mul_stabilizer_add_le hA hB
  rwa [← Finset.coe_mulStabilizer (hA.mul hB), ← Finset.coe_mul, ← Finset.coe_mul,
    Set.ncard_coe_finset, Set.ncard_coe_finset,
    ← Finset.card_mulStabilizer_eq_natCard (hA.mul hB)]

/-! ### Several sets -/

variable {ι : Type*}

/-- **Kneser's theorem** for several sets (formula displayed after `thm:Kneser`), in multiplicative
notation: if `Aᵢ`, `i ∈ s`, are `t` non-empty finite subsets of a commutative group and `H` is the
stabilizer of their product, then `∑ᵢ |AᵢH| + |H| ≤ |∏ᵢ Aᵢ| + t|H|`. This holds also for `t = 0`. -/
@[to_additive /-- **Kneser's theorem** for several sets (formula displayed after `thm:Kneser`): if
`Aᵢ`, `i ∈ s`, are `t` non-empty finite subsets of an additive commutative group and `H` is the
stabilizer of their sum, then `∑ᵢ |Aᵢ + H| + |H| ≤ |∑ᵢ Aᵢ| + t|H|`. This holds also for
`t = 0`. -/]
theorem kneser_prod (s : Finset ι) (A : ι → Finset G) (hA : ∀ i ∈ s, (A i).Nonempty)
    {H : Finset G} (hH : ∀ g, g ∈ H ↔ g • ∏ i ∈ s, A i = ∏ i ∈ s, A i) :
    ∑ i ∈ s, (A i * H).card + H.card ≤ (∏ i ∈ s, A i).card + s.card * H.card := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · have hle : H ⊆ 1 := by
      intro g hg
      simpa [← Finset.singleton_one] using (hH g).1 hg
    simpa using Finset.card_le_card hle
  · have hL : ∀ B ∈ s.toList.map A, B.Nonempty := by
      intro B hB
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hB
      exact hA i (Finset.mem_toList.1 hi)
    have hprod : (s.toList.map A).prod = ∏ i ∈ s, A i := Finset.prod_map_toList s A
    have hne : (∏ i ∈ s, A i).Nonempty := hprod ▸ Finset.list_prod_nonempty hL
    obtain rfl : H = (∏ i ∈ s, A i).mulStabilizer := by
      ext g
      rw [hH, Finset.mem_mulStabilizer_iff hne]
    have h := Finset.list_prod_card_mul_stabilizer_le rfl
      (by simpa using hs.ne_empty : s.toList.map A ≠ []) hL
    rw [hprod, List.map_map, Finset.sum_map_toList, List.length_map, Finset.length_toList] at h
    have h1 : (s.card - 1) * (∏ i ∈ s, A i).mulStabilizer.card +
        (∏ i ∈ s, A i).mulStabilizer.card = s.card * (∏ i ∈ s, A i).mulStabilizer.card := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hs.card_pos]
    simp only [Function.comp_apply] at h
    omega

/-- **Kneser's theorem** for several sets, in multiplicative notation and in the form displayed
after `thm:Kneser`: if `Aᵢ`, `i ∈ s`, are `t ≥ 1` non-empty finite subsets of a commutative group
and `H` is the stabilizer of their product, then `∑ᵢ |AᵢH| ≤ |∏ᵢ Aᵢ| + (t - 1)|H|`. -/
@[to_additive /-- **Kneser's theorem** for several sets, in the form displayed after `thm:Kneser`:
if `Aᵢ`, `i ∈ s`, are `t ≥ 1` non-empty finite subsets of an additive commutative group and `H` is
the stabilizer of their sum, then `∑ᵢ |Aᵢ + H| ≤ |∑ᵢ Aᵢ| + (t - 1)|H|`. -/]
theorem kneser_prod_of_nonempty {s : Finset ι} (hs : s.Nonempty) (A : ι → Finset G)
    (hA : ∀ i ∈ s, (A i).Nonempty) {H : Finset G}
    (hH : ∀ g, g ∈ H ↔ g • ∏ i ∈ s, A i = ∏ i ∈ s, A i) :
    ∑ i ∈ s, (A i * H).card ≤ (∏ i ∈ s, A i).card + (s.card - 1) * H.card := by
  have h := kneser_prod s A hA hH
  have h1 : (s.card - 1) * H.card + H.card = s.card * H.card := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hs.card_pos]
  omega

/-- **Kneser's theorem** for several sets (formula displayed after `thm:Kneser`), in multiplicative
notation and with the stabilizer as a subgroup: if `Aᵢ`, `i ∈ s`, are `t ≥ 1` non-empty finite
subsets of a commutative group and `H` is the stabilizer of their product, then
`∑ᵢ |AᵢH| ≤ |∏ᵢ Aᵢ| + (t - 1)|H|`. -/
@[to_additive /-- **Kneser's theorem** for several sets (formula displayed after `thm:Kneser`), with
the stabilizer as a subgroup: if `Aᵢ`, `i ∈ s`, are `t ≥ 1` non-empty finite subsets of an additive
commutative group and `H` is the stabilizer of their sum, then
`∑ᵢ |Aᵢ + H| ≤ |∑ᵢ Aᵢ| + (t - 1)|H|`. -/]
theorem kneser_prod_stabilizer {s : Finset ι} (hs : s.Nonempty) (A : ι → Finset G)
    (hA : ∀ i ∈ s, (A i).Nonempty) {H : Subgroup G}
    (hH : H = MulAction.stabilizer G (∏ i ∈ s, A i)) :
    ∑ i ∈ s, (A i * H : Set G).ncard ≤ (∏ i ∈ s, A i).card + (s.card - 1) * Nat.card H := by
  subst hH
  have hne : (∏ i ∈ s, A i).Nonempty := by
    rw [← Finset.prod_map_toList]
    refine Finset.list_prod_nonempty fun B hB => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hB
    exact hA i (Finset.mem_toList.1 hi)
  have h := kneser_prod_of_nonempty hs A hA fun g => Finset.mem_mulStabilizer_iff hne
  rw [← Finset.card_mulStabilizer_eq_natCard hne]
  simpa only [← Finset.coe_mulStabilizer hne, ← Finset.coe_mul, Set.ncard_coe_finset] using h

end Davenport

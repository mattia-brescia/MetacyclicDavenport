/-
Copyright (c) 2026 Mattia Brescia. Released under the Apache 2.0 license (see the file LICENSE).
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Sequences.PartialProducts
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Card
import Davenport.Additive.CauchyDavenport
import Mathlib.Algebra.Group.Equiv.Finite
import Mathlib.Algebra.Group.Pointwise.Finset.BigOperators
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
# Insertion of blocks in an abelian normal subgroup

Let `N` be an abelian normal subgroup of `G`, let `Z` be an ordered sequence with product `u ∈ N`
and let `W i` be ordered sequences with products `w i ∈ N`. The initial segment of `W i` with
product `b` can be moved to its end, and the resulting ordered block can be inserted after the
initial segment of `Z` with product `a`; its contribution to the product is then the conjugate
`a b⁻¹ (w i) b a⁻¹`, whatever the choices made for the other blocks are. This file proves
`lem:block-insertion`.

The group `G` is arbitrary: finiteness is used only for part (2).

## Main statements

* `Davenport.exists_insert_blocks` : the ordered sequence obtained by inserting the blocks, together
  with its product.
* `Davenport.block_insertion_subset` : `lem:block-insertion`, part (1).
* `Davenport.exists_mem_prodSet_of_card_le` : if `|N| = q` is prime, `w i ≠ 1` and
  `∑ᵢ |Ω(Wᵢ)Ω(Z)⁻¹| ≥ q - 1`, every element of `N` is a product of the union of `Z` and of some of
  the `W i`.
* `Davenport.exists_isProductOne_of_card_le` : `lem:block-insertion`, part (2).
-/

@[expose] public section

open scoped Pointwise IsMulCommutative

namespace Davenport

variable {G ι : Type*} [Group G] {N : Subgroup G} [N.Normal]

/-- The elements of the set written `Ω(W)Ω(Z)⁻¹` in the paper are the automorphisms
`w ↦ a b⁻¹ w b a⁻¹`, where `a` and `b` are proper partial products of `Z` and `W` respectively. -/
theorem mem_inv_Omega_mul_Omega {Z W : List G} {φ : MulAut N} :
    φ ∈ (Omega N Z)⁻¹ * Omega N W ↔ ∃ p r : List G, p <+: Z.dropLast ∧ r <+: W.dropLast ∧
      φ = MulAut.conjNormal (p.prod * r.prod⁻¹) := by
  constructor
  · intro h
    obtain ⟨α, hα, β, ⟨r, hr, rfl⟩, rfl⟩ := Set.mem_mul.1 h
    obtain ⟨p, hp, hpα⟩ := Set.mem_inv.1 hα
    refine ⟨p, r, hp, hr, ?_⟩
    rw [map_mul, ← inv_inv α, hpα, ← map_inv, inv_inv]
  · rintro ⟨p, r, hp, hr, rfl⟩
    rw [map_mul]
    refine Set.mul_mem_mul (Set.mem_inv.2 ⟨p, hp, ?_⟩) ⟨r, hr, rfl⟩
    rw [map_inv]

variable [IsMulCommutative N]

/-- The elements of an abelian normal subgroup act trivially on it. -/
theorem conjNormal_eq_one_of_mem {g : G} (hg : g ∈ N) : (MulAut.conjNormal g : MulAut N) = 1 := by
  ext n
  have h : (⟨g, hg⟩ : N) * n = n * ⟨g, hg⟩ := mul_comm _ _
  have h' : g * n = n * g := congrArg Subtype.val h
  rw [MulAut.conjNormal_apply, h', mul_inv_cancel_right]
  rfl

/-- Insertion of one block. Let `p` be an initial segment of `Z` with product `a` and let `r` be an
initial segment of `W` with product `b`, where the product `w` of `W` lies in `N`. Moving `r` to
the end of `W` and inserting the result after `p` gives an ordering `Z'` of `Z · W` with product
`a b⁻¹ w b a⁻¹ · Z.prod`. Every initial segment of `Z` acts on `N` as some initial segment of
`Z'`, so that the operation can be repeated. -/
theorem exists_insert_block {Z W p r : List G} {w : N} (hW : W.prod = w) (hp : p <+: Z)
    (hr : r <+: W) :
    ∃ Z' : List G, (Z' : Multiset G) = Z + W ∧
      Z'.prod = (MulAut.conjNormal (p.prod * r.prod⁻¹) w : N) * Z.prod ∧
      ∀ q, q <+: Z → ∃ q', q' <+: Z' ∧
        (MulAut.conjNormal q'.prod : MulAut N) = MulAut.conjNormal q.prod := by
  obtain ⟨Z₂, rfl⟩ := hp
  obtain ⟨W₂, rfl⟩ := hr
  refine ⟨p ++ (W₂ ++ r) ++ Z₂, ?_, ?_, ?_⟩
  · simp only [← Multiset.coe_add]
    abel
  · rw [MulAut.conjNormal_apply, ← hW]
    simp only [List.prod_append]
    group
  · intro q hq
    rcases List.prefix_or_prefix_of_prefix hq (List.prefix_append p Z₂) with hqp | ⟨q₂, rfl⟩
    · refine ⟨q, ?_, rfl⟩
      rw [List.append_assoc]
      exact hqp.trans (List.prefix_append _ _)
    · refine ⟨p ++ (W₂ ++ r) ++ q₂, ?_, ?_⟩
      · rw [List.prefix_append_right_inj] at hq ⊢
        exact hq
      · have h1 : (W₂ ++ r).prod ∈ N := by
          have h2 : (W₂ ++ r).prod = r.prod⁻¹ * w * r.prod⁻¹⁻¹ := by
            rw [← hW]
            simp only [List.prod_append]
            group
          rw [h2]
          exact Subgroup.Normal.conj_mem _ w.property _
        rw [List.prod_append, List.prod_append, map_mul, map_mul, conjNormal_eq_one_of_mem h1,
          mul_one, ← map_mul, ← List.prod_append]

/-- Insertion of several blocks. If `W i` has product `w i ∈ N` and `φ i` belongs to the set
`Ω(Wᵢ)Ω(Z)⁻¹` for every `i ∈ I`, there is an ordering of `Z · ∏_{i ∈ I} W i` whose product is
`(∏_{i ∈ I} φ i (w i)) · Z.prod`. -/
theorem exists_insert_blocks (I : Finset ι) {Z : List G} {W : ι → List G} {w : ι → N}
    (hW : ∀ i ∈ I, (W i).prod = w i) {φ : ι → MulAut N}
    (hφ : ∀ i ∈ I, φ i ∈ (Omega N Z)⁻¹ * Omega N (W i)) :
    ∃ Z' : List G, (Z' : Multiset G) = Z + ∑ i ∈ I, (W i : Multiset G) ∧
      Z'.prod = (∏ i ∈ I, φ i (w i) : N) * Z.prod ∧
      ∀ q, q <+: Z → ∃ q', q' <+: Z' ∧
        (MulAut.conjNormal q'.prod : MulAut N) = MulAut.conjNormal q.prod := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨Z, by simp, by simp, fun q hq => ⟨q, hq, rfl⟩⟩
  | insert i I hi ih =>
    obtain ⟨Z₁, hZ₁, hprod, hpre⟩ := ih (fun j hj => hW j (Finset.mem_insert_of_mem hj))
      fun j hj => hφ j (Finset.mem_insert_of_mem hj)
    obtain ⟨p, r, hp, hr, hφi⟩ := mem_inv_Omega_mul_Omega.1 (hφ i (Finset.mem_insert_self i I))
    obtain ⟨p', hp', hpp'⟩ := hpre p (hp.trans (List.dropLast_prefix Z))
    obtain ⟨Z₂, hZ₂, hprod₂, hpre₂⟩ := exists_insert_block
      (hW i (Finset.mem_insert_self i I)) hp' (hr.trans (List.dropLast_prefix (W i)))
    refine ⟨Z₂, ?_, ?_, fun q hq => ?_⟩
    · rw [hZ₂, hZ₁, Finset.sum_insert hi, add_assoc, add_comm (∑ j ∈ I, (W j : Multiset G))]
    · rw [hprod₂, hprod, map_mul, hpp', ← map_mul, ← hφi, Finset.prod_insert hi,
        Subgroup.coe_mul, mul_assoc]
    · obtain ⟨q', hq', h1⟩ := hpre q hq
      obtain ⟨q'', hq'', h2⟩ := hpre₂ q' hq'
      exact ⟨q'', hq'', h2.trans h1⟩

/-- `lem:block-insertion`, part (1). Let `N` be an abelian normal subgroup of `G` and let `Z` and
`W i`, `i ∈ s`, be ordered sequences with products `u` and `w i` in `N`. The union of the product
sets of `Z · ∏_{i ∈ I} W i`, for `I ⊆ s`, contains `u · ∏ᵢ ({1} ∪ (w i)^{Ω(Wᵢ)Ω(Z)⁻¹})`. -/
theorem block_insertion_subset (s : Finset ι) {Z : List G} {W : ι → List G} {u : N} {w : ι → N}
    (hZ : Z.prod = u) (hW : ∀ i ∈ s, (W i).prod = w i) :
    {u} * ∏ i ∈ s, insert 1 ((fun φ : MulAut N => φ (w i)) '' ((Omega N Z)⁻¹ * Omega N (W i))) ⊆
      {n : N | ∃ I ⊆ s, (n : G) ∈ prodSet ((Z : Multiset G) + ∑ i ∈ I, (W i : Multiset G))} := by
  classical
  intro n hn
  obtain ⟨u', hu', v, hv, rfl⟩ := Set.mem_mul.1 hn
  rw [Set.mem_singleton_iff] at hu'
  subst hu'
  obtain ⟨g, hg, rfl⟩ := (Set.mem_finsetProd _ _ _).1 hv
  have h1 : ∀ i ∈ s.filter (fun i => g i ≠ 1), ∃ φ ∈ (Omega N Z)⁻¹ * Omega N (W i),
      φ (w i) = g i := by
    intro i hi
    obtain ⟨his, hi1⟩ := Finset.mem_filter.1 hi
    exact (Set.mem_insert_iff.1 (hg his)).resolve_left hi1
  choose! φ hφ hφw using h1
  obtain ⟨Z', hZ', hprod, -⟩ := exists_insert_blocks (s.filter fun i => g i ≠ 1)
    (fun i hi => hW i (Finset.mem_filter.1 hi).1) hφ
  refine ⟨s.filter fun i => g i ≠ 1, Finset.filter_subset _ _, Z', hZ', ?_⟩
  rw [hprod, hZ, Finset.prod_congr rfl hφw, Finset.prod_filter_ne_one, ← Subgroup.coe_mul,
    mul_comm]

/-- If `N` has prime order, an automorphism of `N` is determined by the image of an element
different from `1`. -/
theorem apply_injective_of_prime {N : Type*} [Group N] (hN : (Nat.card N).Prime) {w : N}
    (hw : w ≠ 1) : Function.Injective fun φ : MulAut N => φ w := by
  intro φ ψ h
  have hw' : ∀ n : N, n ∈ Subgroup.zpowers w := by
    have := (Nat.dvd_prime hN).1 (orderOf_dvd_natCard w)
    have h1 : orderOf w = Nat.card N := this.resolve_left (mt orderOf_eq_one_iff.1 hw)
    have : Finite N := Nat.finite_of_card_ne_zero hN.ne_zero
    have h2 : Subgroup.zpowers w = ⊤ := by
      rw [← Subgroup.card_eq_iff_eq_top, Nat.card_zpowers, h1]
    intro n
    rw [h2]
    exact Subgroup.mem_top n
  ext n
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hw' n)
  have h' : φ w = ψ w := h
  simp only [map_zpow, h']

/-- Under the hypotheses of `lem:block-insertion`, part (2), every element of `N` is a product of
`Z · ∏_{i ∈ I} W i` for some `I ⊆ s`. -/
theorem exists_mem_prodSet_of_card_le (hN : (Nat.card N).Prime) (s : Finset ι) {Z : List G}
    {W : ι → List G} {u : N} {w : ι → N} (hZ : Z.prod = u) (hW : ∀ i ∈ s, (W i).prod = w i)
    (hw : ∀ i ∈ s, w i ≠ 1)
    (hcard : Nat.card N - 1 ≤ ∑ i ∈ s, ((Omega N Z)⁻¹ * Omega N (W i)).ncard) (n : N) :
    ∃ I ⊆ s, (n : G) ∈ prodSet ((Z : Multiset G) + ∑ i ∈ I, (W i : Multiset G)) := by
  classical
  have : Finite N := Nat.finite_of_card_ne_zero hN.ne_zero
  have := Fintype.ofFinite N
  set A : ι → Set N := fun i =>
    insert 1 ((fun φ : MulAut N => φ (w i)) '' ((Omega N Z)⁻¹ * Omega N (W i))) with hA
  have hAcard : ∀ i ∈ s, (A i).toFinset.card = ((Omega N Z)⁻¹ * Omega N (W i)).ncard + 1 := by
    intro i hi
    rw [← Set.ncard_eq_toFinset_card', hA]
    rw [Set.ncard_insert_of_notMem _ (Set.toFinite _),
      Set.ncard_image_of_injective _ (apply_injective_of_prime hN (hw i hi))]
    rintro ⟨φ, -, hφ⟩
    exact hw i hi ((MulEquiv.map_eq_one_iff φ).1 hφ)
  have huniv : ∏ i ∈ s, (A i).toFinset = Finset.univ := by
    refine prod_eq_univ_of_card_le hN s _ (fun i _ => ⟨1, by simp [hA]⟩) ?_
    rw [Finset.sum_congr rfl fun i hi => by rw [hAcard i hi, Nat.add_sub_cancel]]
    omega
  refine block_insertion_subset s hZ hW ?_
  have h1 : u⁻¹ * n ∈ ((∏ i ∈ s, (A i).toFinset : Finset N) : Set N) := by
    rw [huniv]; exact Finset.mem_coe.2 (Finset.mem_univ _)
  rw [Finset.coe_prod] at h1
  simp only [Set.coe_toFinset] at h1
  exact Set.mem_mul.2 ⟨u, rfl, u⁻¹ * n, h1, mul_inv_cancel_left u n⟩

/-- `lem:block-insertion`, part (2). If `|N| = q` is prime, `w i ≠ 1` for every `i ∈ s` and
`∑ᵢ |Ω(Wᵢ)Ω(Z)⁻¹| ≥ q - 1`, then `Z · ∏_{i ∈ I} W i` is product-one for some `I ⊆ s`. -/
theorem exists_isProductOne_of_card_le (hN : (Nat.card N).Prime) (s : Finset ι) {Z : List G}
    {W : ι → List G} {u : N} {w : ι → N} (hZ0 : Z ≠ []) (hZ : Z.prod = u)
    (hW : ∀ i ∈ s, (W i).prod = w i) (hw : ∀ i ∈ s, w i ≠ 1)
    (hcard : Nat.card N - 1 ≤ ∑ i ∈ s, ((Omega N Z)⁻¹ * Omega N (W i)).ncard) :
    ∃ I ⊆ s, IsProductOne ((Z : Multiset G) + ∑ i ∈ I, (W i : Multiset G)) := by
  obtain ⟨I, hI, h⟩ := exists_mem_prodSet_of_card_le hN s hZ hW hw hcard 1
  refine ⟨I, hI, fun h0 => hZ0 ?_, by simpa using h⟩
  simpa using (add_eq_zero.1 h0).1

end Davenport

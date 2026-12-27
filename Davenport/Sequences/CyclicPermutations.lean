/-
Copyright (c) 2026 Mattia Brescia. Released under the Apache 2.0 license (see the file LICENSE).
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Sequences.Defs
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Commutator.Basic
import Davenport.Additive.Scherk
import Davenport.Sequences.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.List
import Mathlib.Tactic.Group

/-!
# Blocks and cyclic permutations

This file covers the subsection "Blocks and cyclic permutations" of Section 2 of the paper. Let `N`
be a normal subgroup of `G` such that `G/N` is abelian and `N` contains the centralizer of each of
its non-identity elements. The cyclic permutations of an ordering of a minimal `N`-block with
product `z ≠ 1` have products conjugate to `z` by elements lying in distinct cosets of `N`; these
products are therefore distinct.

The group `G` is not assumed to be finite.

## Main statements

* `Davenport.finite_prodSet` : the set `π(S)` is finite.
* `Davenport.prod_drop_append_take` : the product of a cyclic permutation is a conjugate.
* `Davenport.IsMinimalBlock.eq_of_inv_mul_mem` : the proper initial segments of an ordering of a
  minimal `N`-block have products in distinct cosets of `N`.
* `Davenport.card_le_ncard_prodSet_of_isMinimalBlock` : `lem:minimal-normal-block-cyclic-width`.
* `Davenport.exists_isProductOne_le_of_isBlock` : `lem:strong-bass-normal-subgroup`.
-/

@[expose] public section

open scoped Pointwise IsMulCommutative

namespace Davenport

/-! ### Product sets are finite -/

/-- A sequence has finitely many products. -/
theorem finite_prodSet {G : Type*} [Monoid G] (S : Multiset G) : (prodSet S).Finite := by
  classical
  refine (S.lists.toFinset.finite_toSet.image List.prod).subset ?_
  rintro _ ⟨l, hl, rfl⟩
  refine ⟨l, ?_, rfl⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_lists_iff]
  exact hl.symm

variable {G : Type*} [Group G] {N : Subgroup G}

/-! ### Cyclic permutations -/

/-- The product of the cyclic permutation which moves an initial segment with product `w` to the end
is the conjugate `z^w = w⁻¹zw` of the product `z`. -/
theorem prod_drop_append_take (l : List G) (i : ℕ) :
    (l.drop i ++ l.take i).prod = (l.take i).prod⁻¹ * l.prod * (l.take i).prod := by
  have h : l.prod = (l.take i).prod * (l.drop i).prod := by
    rw [← List.prod_append, List.take_append_drop]
  rw [List.prod_append, h]
  group

/-- The conjugates `z^w`, where `z` is a product of `S` and `w` is the product of an initial segment
of the same ordering, are products of `S`. -/
theorem conj_take_mem_prodSet (l : List G) (i : ℕ) :
    (l.take i).prod⁻¹ * l.prod * (l.take i).prod ∈ prodSet (l : Multiset G) := by
  refine ⟨l.drop i ++ l.take i, ?_, prod_drop_append_take l i⟩
  rw [← Multiset.coe_add, add_comm, Multiset.coe_add, List.take_append_drop]

/-- The proper initial segments of an ordering of a minimal `N`-block have products in pairwise
distinct cosets of `N`. -/
theorem IsMinimalBlock.eq_of_inv_mul_mem {l : List G} (hl : IsMinimalBlock N (l : Multiset G))
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length)
    (h : (l.take i).prod⁻¹ * (l.take j).prod ∈ N) : i = j := by
  wlog hij : i ≤ j generalizing i j
  · refine (this hj hi ?_ (not_le.1 hij).le).symm
    simpa using N.inv_mem h
  by_contra hne
  have hlt : i < j := lt_of_le_of_ne hij hne
  have hlen : ((l.drop i).take (j - i)).length = j - i := by
    rw [List.length_take, List.length_drop]
    omega
  have hprod : ((l.drop i).take (j - i)).prod = (l.take i).prod⁻¹ * (l.take j).prod := by
    have h1 : l.take j = l.take i ++ (l.drop i).take (j - i) := by
      have h2 : j = i + (j - i) := by omega
      conv_lhs => rw [h2, List.take_add]
    rw [h1, List.prod_append, inv_mul_cancel_left]
  refine hl.2 ((l.drop i).take (j - i) : List G) (lt_of_le_of_ne ?_ ?_)
    ⟨?_, _, prod_mem_prodSet _, ?_⟩
  · exact Multiset.coe_le.2 ((List.take_sublist _ _).trans (List.drop_sublist _ _)).subperm
  · intro h0
    have := congrArg Multiset.card h0
    rw [Multiset.coe_card, Multiset.coe_card, hlen] at this
    omega
  · intro h0
    have := congrArg Multiset.card h0
    rw [Multiset.coe_card, hlen, Multiset.card_zero] at this
    omega
  · rw [hprod]
    exact h

variable [N.Normal]

/-- `lem:minimal-normal-block-cyclic-width`. Let `N ⊴ G` be such that `G/N` is abelian and
`C_G(h) ≤ N` for every `1 ≠ h ∈ N`. If `B` is a minimal `N`-block and `1 ∉ π(B)`, then
`|π(B)| ≥ |B|`. -/
theorem card_le_ncard_prodSet_of_isMinimalBlock (hab : commutator G ≤ N)
    (hcent : ∀ h ∈ N, h ≠ 1 → ∀ g : G, Commute g h → g ∈ N) {B : Multiset G}
    (hB : IsMinimalBlock N B) (h1 : (1 : G) ∉ prodSet B) : B.card ≤ (prodSet B).ncard := by
  induction B using Quotient.inductionOn with | h l =>
  replace hB : IsMinimalBlock N (l : Multiset G) := hB
  replace h1 : (1 : G) ∉ prodSet (l : Multiset G) := h1
  change l.length ≤ (prodSet (l : Multiset G)).ncard
  have hz : l.prod ∈ N := hB.1.prodSet_subset hab (prod_mem_prodSet l)
  have hz1 : l.prod ≠ 1 := fun h => h1 (h ▸ prod_mem_prodSet l)
  let f : Fin l.length → G := fun i => (l.take i).prod⁻¹ * l.prod * (l.take i).prod
  have hf : Function.Injective f := by
    intro i j hij
    have hcomm : Commute ((l.take j).prod * (l.take i).prod⁻¹) l.prod := by
      have h2 : (l.take i).prod⁻¹ * l.prod * (l.take i).prod =
        (l.take j).prod⁻¹ * l.prod * (l.take j).prod := hij
      calc (l.take j).prod * (l.take i).prod⁻¹ * l.prod
          = (l.take j).prod * ((l.take i).prod⁻¹ * l.prod * (l.take i).prod) *
              (l.take i).prod⁻¹ := by group
        _ = l.prod * ((l.take j).prod * (l.take i).prod⁻¹) := by rw [h2]; group
    have h3 := (‹N.Normal›.mem_comm_iff).1 (hcent _ hz hz1 _ hcomm)
    exact Fin.ext (hB.eq_of_inv_mul_mem i.isLt j.isLt h3)
  calc l.length = (Set.range f).ncard := by
        rw [← Set.image_univ, Set.ncard_image_of_injective _ hf, Set.ncard_univ, Nat.card_fin]
    _ ≤ (prodSet (l : Multiset G)).ncard := by
        refine Set.ncard_le_ncard ?_ (finite_prodSet _)
        rintro _ ⟨i, rfl⟩
        exact conj_take_mem_prodSet l i

/-- If `G/N` is abelian, every `N`-block is a concatenation of minimal `N`-blocks. -/
theorem IsBlock.exists_sum_eq (hab : commutator G ≤ N) {W : Multiset G} (hW : IsBlock N W) :
    ∃ F : Multiset (Multiset G), F.sum = W ∧ ∀ B ∈ F, IsMinimalBlock N B := by
  let _ : CommGroup (G ⧸ N) :=
    { (inferInstance : Group (G ⧸ N)) with
      mul_comm := (Subgroup.Normal.quotient_commutative_iff_commutator_le.2 hab).is_comm.comm }
  have h1 : IsBlock (QuotientGroup.mk' N).ker W := by rwa [QuotientGroup.ker_mk']
  have h2 := exists_sum_eq_of_prod_map_eq_one (QuotientGroup.mk' N) ((isBlock_ker_iff _).1 h1).2
  rwa [QuotientGroup.ker_mk'] at h2

/-- `lem:strong-bass-normal-subgroup`. Let `N ⊴ G` be finite and abelian, with `G/N` abelian and
`C_G(h) ≤ N` for every `1 ≠ h ∈ N`. If `W` is an `N`-block over `G` with `|W| ≥ |N|`, then `W`
contains a product-one subsequence. -/
theorem exists_isProductOne_le_of_isBlock [Finite N] [IsMulCommutative N] (hab : commutator G ≤ N)
    (hcent : ∀ h ∈ N, h ≠ 1 → ∀ g : G, Commute g h → g ∈ N) {W : Multiset G} (hW : IsBlock N W)
    (hcard : Nat.card N ≤ W.card) : ∃ T ≤ W, IsProductOne T := by
  classical
  have := Fintype.ofFinite N
  by_contra hcon
  push Not at hcon
  obtain ⟨F, hF, hFm⟩ := hW.exists_sum_eq hab
  -- the blocks are indexed by their occurrences in the factorization `F`
  have hsum : ∑ B : F, (B : Multiset G) = W := by rw [← Multiset.sum_eq_sum_coe, hF]
  have hle : ∀ I : Finset F, ∑ B ∈ I, (B : Multiset G) ≤ W := fun I =>
    hsum ▸ Finset.sum_le_sum_of_subset (Finset.subset_univ I)
  have hmin : ∀ B : F, IsMinimalBlock N (B : Multiset G) := fun B => hFm _ (Multiset.coe_mem)
  -- no block has product one
  have h1 : ∀ B : F, (1 : G) ∉ prodSet (B : Multiset G) := fun B h =>
    hcon B (by simpa using hle {B}) ⟨(hmin B).1.1, h⟩
  let P : F → Set N := fun B => {n | (n : G) ∈ prodSet (B : Multiset G)}
  have hP : ∀ B : F, (B : Multiset G).card ≤ (P B).ncard := fun B => by
    have h2 : (Subtype.val '' P B : Set G) = prodSet (B : Multiset G) := by
      ext g
      constructor
      · rintro ⟨n, hn, rfl⟩
        exact hn
      · intro hg
        exact ⟨⟨g, (hmin B).1.prodSet_subset hab hg⟩, hg, rfl⟩
    rw [← Set.ncard_image_of_injective (P B) Subtype.val_injective, h2]
    exact card_le_ncard_prodSet_of_isMinimalBlock hab hcent (hmin B) (h1 B)
  let A : F → Finset N := fun B => insert 1 (P B).toFinset
  have hA : ∀ B : F, (B : Multiset G).card ≤ (A B).card - 1 := fun B => by
    have h2 : (1 : N) ∉ (P B).toFinset := by
      rw [Set.mem_toFinset]
      exact h1 B
    rw [Finset.card_insert_of_notMem h2, Nat.add_sub_cancel, ← Set.ncard_eq_toFinset_card']
    exact hP B
  have key := kemperman_scherk Finset.univ A (fun B _ => Finset.mem_insert_self _ _) (by
    intro a ha hprod
    by_contra hne
    push Not at hne
    obtain ⟨B₀, -, hB₀⟩ := hne
    let I : Finset F := Finset.univ.filter fun B => a B ≠ 1
    have haI : ∀ B ∈ I.val, (a B : G) ∈ prodSet (B : Multiset G) := by
      intro B hB
      have hB1 : a B ≠ 1 := (Finset.mem_filter.1 hB).2
      have hB2 : a B ∈ (P B).toFinset :=
        (Finset.mem_insert.1 (ha B (Finset.mem_univ B))).resolve_left hB1
      rwa [Set.mem_toFinset] at hB2
    refine hcon _ (hle I) (isProductOne_sum_map (F := I.val) (a := a) (fun B _ => (hmin B).1.1) haI
      (isProductOne_iff_prod_eq_one.2 ⟨?_, ?_⟩))
    · rw [ne_eq, Multiset.map_eq_zero, Finset.val_eq_zero]
      exact Finset.Nonempty.ne_empty ⟨B₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hB₀⟩⟩
    · change ∏ B ∈ I, a B = 1
      rw [Finset.prod_filter_ne_one, hprod])
  have h2 : W.card ≤ ∑ B : F, ((A B).card - 1) := by
    rw [← hsum, ← Multiset.cardHom_apply, map_sum]
    exact Finset.sum_le_sum fun B _ => hA B
  have h3 := (∏ B : F, A B).card_le_univ
  rw [← Nat.card_eq_fintype_card] at h3
  omega

end Davenport

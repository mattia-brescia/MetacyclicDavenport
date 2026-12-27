/-
Copyright (c) 2026 Mattia Brescia. Released under the Apache 2.0 license (see the file LICENSE).
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Sequences.PartialProducts
public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Data.ZMod.QuotientGroup

/-!
# Partial sums and minimal zero-sum sequences

This file covers `lem:prefix-sets` of the paper (Section 4.1): the elementary properties of the set
`𝒫(X)` of the proper partial sums of an ordered zero-sum sequence `X` over an abelian group, and of
minimal zero-sum sequences.

## Main definitions

* `Davenport.IsMinimalZeroSum S` : `S` is a non-empty zero-sum sequence without proper non-empty
  zero-sum subsequences.

## Main results

* `Davenport.IsMinimalZeroSum.card_partialSums` : `lem:prefix-sets`, part (1).
* `Davenport.closure_partialSums` : `lem:prefix-sets`, part (2).
* `Davenport.IsMinimalZeroSum.card_le_card_closure` and
  `Davenport.IsMinimalZeroSum.card_eq_card_closure_iff` : `lem:prefix-sets`, part (3).
* `Davenport.sub_eq_univ_of_card_lt` and `Davenport.sub_ne_univ_iff_of_card_eq` :
  `lem:prefix-sets`, part (4).
* `Davenport.card_partialSums_replicate` : `|𝒫(W)| = ord(b)` if all the terms of `W` are equal to
  `b`.
* `Davenport.partialSums_cons_eq_vadd` : the effect on `𝒫(X)` of a cyclic permutation of `X`.
* `Davenport.IsMinimalZeroSum.partialSums_swap_sdiff` : the effect on `𝒫(X)` of the exchange of two
  consecutive distinct terms, from the proof of `lem:prefix-sets`.
* `Davenport.exists_minimalZeroSum_factorization` : every zero-sum sequence is a product of minimal
  zero-sum sequences.

The finiteness of the group is assumed only where it is needed: parts (1) and (2) hold in every
abelian group.
-/

@[expose] public section

open scoped Pointwise

namespace Davenport

/-! ### The set of partial sums -/

section PartialSums

variable {A : Type*} [DecidableEq A]

section Monoid

variable [AddMonoid A] {l : List A} {x : A}

theorem mem_partialSums : x ∈ partialSums l ↔ ∃ p, p <+: l.dropLast ∧ p.sum = x := by
  simp [partialSums]

theorem zero_mem_partialSums (l : List A) : (0 : A) ∈ partialSums l :=
  mem_partialSums.2 ⟨[], List.nil_prefix, rfl⟩

theorem partialSums_nonempty (l : List A) : (partialSums l).Nonempty :=
  ⟨0, zero_mem_partialSums l⟩

theorem card_partialSums_le (hl : l ≠ []) : (partialSums l).card ≤ l.length := by
  refine (List.toFinset_card_le _).trans ?_
  have := List.length_pos_iff.2 hl
  simp only [List.length_map, List.length_inits, List.length_dropLast]
  omega

/-- For a zero-sum sequence the complete sum may be counted among the partial sums. -/
theorem mem_partialSums_of_sum_eq_zero (hl : l.sum = 0) :
    x ∈ partialSums l ↔ ∃ p, p <+: l ∧ p.sum = x := by
  rw [mem_partialSums]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp.trans (List.dropLast_prefix l), rfl⟩
  · rintro ⟨p, hp, rfl⟩
    rcases List.eq_nil_or_concat l with rfl | ⟨l', a, rfl⟩
    · exact ⟨p, by simpa using hp, rfl⟩
    · rw [List.concat_eq_append] at hp hl ⊢
      rcases List.prefix_concat_iff.1 hp with rfl | hp
      · exact ⟨[], List.nil_prefix, hl.symm⟩
      · exact ⟨p, by simpa using hp, rfl⟩

/-- The partial sums of a zero-sum sequence `x₁ ⋯ x_ℓ` in terms of `x₂ ⋯ x_ℓ`. -/
theorem mem_partialSums_cons {a : A} (hl : (a :: l).sum = 0) :
    x ∈ partialSums (a :: l) ↔ x = 0 ∨ ∃ p, p <+: l ∧ a + p.sum = x := by
  rw [mem_partialSums_of_sum_eq_zero hl]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases List.prefix_cons_iff.1 hp with rfl | ⟨q, rfl, hq⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨q, hq, by simp⟩
  · rintro (rfl | ⟨p, hp, rfl⟩)
    · exact ⟨[], List.nil_prefix, rfl⟩
    · exact ⟨a :: p, List.cons_prefix_cons.2 ⟨rfl, hp⟩, by simp⟩

/-- The partial sums of a zero-sum sequence `x₁ x₂ ⋯ x_ℓ` in terms of `x₃ ⋯ x_ℓ`. -/
theorem mem_partialSums_cons_cons {a b : A} (hl : (a :: b :: l).sum = 0) :
    x ∈ partialSums (a :: b :: l) ↔ x = 0 ∨ x = a ∨ ∃ p, p <+: l ∧ a + b + p.sum = x := by
  rw [mem_partialSums_cons hl]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨p, hp, rfl⟩
    rcases List.prefix_cons_iff.1 hp with rfl | ⟨q, rfl, hq⟩
    · exact Or.inl (by simp)
    · exact Or.inr ⟨q, hq, by simp [add_assoc]⟩
  · rintro (rfl | ⟨p, hp, rfl⟩)
    · exact ⟨[], List.nil_prefix, by simp⟩
    · exact ⟨b :: p, List.cons_prefix_cons.2 ⟨rfl, hp⟩, by simp [add_assoc]⟩

end Monoid

section Group

variable [AddCommGroup A] {l : List A}

/-- A cyclic permutation of a zero-sum sequence translates its set of partial sums. -/
theorem partialSums_cons_eq_vadd {a : A} (hl : (a :: l).sum = 0) :
    partialSums (a :: l) = a +ᵥ partialSums (l ++ [a]) := by
  have hl' : (l ++ [a]).sum = 0 := by simpa [add_comm] using hl
  ext x
  rw [mem_partialSums_cons hl, Finset.mem_vadd_finset]
  simp only [mem_partialSums_of_sum_eq_zero hl', vadd_eq_add]
  constructor
  · rintro (rfl | ⟨p, hp, rfl⟩)
    · exact ⟨l.sum, ⟨l, List.prefix_append l [a], rfl⟩, by simpa using hl⟩
    · exact ⟨p.sum, ⟨p, hp.trans (List.prefix_append l [a]), rfl⟩, rfl⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    rcases List.prefix_concat_iff.1 hp with rfl | hp
    · exact Or.inr ⟨[], List.nil_prefix, by rw [hl', List.sum_nil]⟩
    · exact Or.inr ⟨p, hp, rfl⟩

/-- `lem:prefix-sets`, part (2): the partial sums of a zero-sum sequence generate the same subgroup
as its terms. -/
theorem closure_partialSums (hl : l.sum = 0) :
    AddSubgroup.closure (partialSums l : Set A) = AddSubgroup.closure {x | x ∈ l} := by
  apply le_antisymm
  · rw [AddSubgroup.closure_le]
    intro x hx
    obtain ⟨p, hp, rfl⟩ := (mem_partialSums_of_sum_eq_zero hl).1 (Finset.mem_coe.1 hx)
    exact AddSubgroup.list_sum_mem _ fun y hy =>
      AddSubgroup.subset_closure (hp.subset hy)
  · rw [AddSubgroup.closure_le]
    intro x hx
    obtain ⟨p, q, rfl⟩ := List.append_of_mem (show x ∈ l from hx)
    have h₁ : p.sum ∈ AddSubgroup.closure (partialSums (p ++ x :: q) : Set A) :=
      AddSubgroup.subset_closure <| Finset.mem_coe.2 <|
        (mem_partialSums_of_sum_eq_zero hl).2 ⟨p, List.prefix_append _ _, rfl⟩
    have h₂ : (p ++ [x]).sum ∈ AddSubgroup.closure (partialSums (p ++ x :: q) : Set A) :=
      AddSubgroup.subset_closure <| Finset.mem_coe.2 <|
        (mem_partialSums_of_sum_eq_zero hl).2 ⟨p ++ [x], ⟨q, by simp⟩, rfl⟩
    have h₃ := AddSubgroup.sub_mem _ h₂ h₁
    simpa using h₃

/-- If all the terms of the non-empty zero-sum sequence `W` are equal to `b`, then
`|𝒫(W)| = ord(b)`. -/
theorem card_partialSums_replicate {b : A} {k : ℕ} (hk : 0 < k) (h : k • b = 0) :
    (partialSums (List.replicate k b)).card = addOrderOf b := by
  have hb : 0 < addOrderOf b :=
    addOrderOf_pos_iff.2 (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨k, hk, h⟩)
  have h1 : partialSums (List.replicate k b) = (Finset.range (addOrderOf b)).image (· • b) := by
    ext x
    rw [mem_partialSums, Finset.mem_image, List.dropLast_replicate]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨-, hp⟩ := List.prefix_replicate_iff.1 hp
      refine ⟨p.length % addOrderOf b, Finset.mem_range.2 (Nat.mod_lt _ hb), ?_⟩
      rw [hp, List.sum_replicate, List.length_replicate]
      exact mod_addOrderOf_nsmul b _
    · rintro ⟨i, hi, rfl⟩
      have := Nat.le_of_dvd hk (addOrderOf_dvd_of_nsmul_eq_zero h)
      have := Finset.mem_range.1 hi
      exact ⟨List.replicate i b, List.prefix_replicate_iff.2 ⟨by simp; omega, by simp⟩,
        List.sum_replicate _ _⟩
  rw [h1, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  exact nsmul_injOn_Iio_addOrderOf (by simpa using hi) (by simpa using hj) hij

end Group

end PartialSums

/-! ### Minimal zero-sum sequences -/

section Minimal

variable {A : Type*} [AddCommGroup A]

/-- A sequence over an abelian group is a *minimal zero-sum sequence* if it is non-empty, its sum is
zero and none of its proper non-empty subsequences has sum zero. -/
structure IsMinimalZeroSum (S : Multiset A) : Prop where
  ne_zero : S ≠ 0
  sum_eq_zero : S.sum = 0
  sum_ne_zero_of_lt : ∀ T : Multiset A, T ≠ 0 → T < S → T.sum ≠ 0

namespace IsMinimalZeroSum

variable {X : Multiset A}

theorem card_pos (hX : IsMinimalZeroSum X) : 0 < X.card :=
  Multiset.card_pos.2 hX.ne_zero

/-- A zero-sum subsequence of a minimal zero-sum sequence is empty or the entire sequence. -/
theorem eq_of_le (hX : IsMinimalZeroSum X) {T : Multiset A} (hT : T ≤ X) (hT0 : T ≠ 0)
    (hs : T.sum = 0) : T = X := by
  by_contra hne
  exact hX.sum_ne_zero_of_lt T hT0 (lt_of_le_of_ne hT hne) hs

/-- The terms of a minimal zero-sum sequence of length at least two are different from zero. -/
theorem ne_zero_of_mem (hX : IsMinimalZeroSum X) (h2 : 2 ≤ X.card) {a : A} (ha : a ∈ X) :
    a ≠ 0 := by
  rintro rfl
  have := hX.eq_of_le (Multiset.singleton_le.2 ha) (Multiset.singleton_ne_zero _) (by simp)
  rw [← this, Multiset.card_singleton] at h2
  omega

/-- The exchange of two consecutive distinct terms `u, v` of a minimal zero-sum sequence removes
exactly the partial sum between them from the set of partial sums. This is the observation in the
middle of the proof of `lem:prefix-sets`; by `partialSums_cons_eq_vadd` it is enough to consider the
first two terms. -/
theorem partialSums_swap_sdiff [DecidableEq A] {u v : A} {l : List A}
    (hX : IsMinimalZeroSum ((u :: v :: l : List A) : Multiset A)) (huv : u ≠ v) :
    partialSums (u :: v :: l) \ partialSums (v :: u :: l) = {u} := by
  have h : (u :: v :: l).sum = 0 := by simpa using hX.sum_eq_zero
  have h' : (v :: u :: l).sum = 0 := by simpa [add_left_comm] using hX.sum_eq_zero
  ext x
  rw [Finset.mem_sdiff, mem_partialSums_cons_cons h, mem_partialSums_cons_cons h',
    Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | ⟨p, hp, rfl⟩, h₂⟩
    · exact absurd (Or.inl rfl) h₂
    · rfl
    · exact absurd (Or.inr (Or.inr ⟨p, hp, by rw [add_comm v u]⟩)) h₂
  · rintro rfl
    refine ⟨Or.inr (Or.inl rfl), ?_⟩
    rintro (h₀ | h₀ | ⟨p, hp, h₀⟩)
    · exact hX.ne_zero_of_mem (by simp) (by simp) h₀
    · exact huv h₀
    · refine hX.sum_ne_zero_of_lt ((v :: p : List A) : Multiset A) (by simp) ?_ ?_
      · rw [Multiset.lt_iff_cons_le]
        exact ⟨x, Multiset.coe_le.2 ((hp.sublist.cons_cons v).cons_cons x).subperm⟩
      · have : x + (v + p.sum) = x + 0 := by
          rw [add_zero, ← add_assoc, add_comm x v]
          exact h₀
        simpa using add_left_cancel this

/-- `lem:prefix-sets`, part (1): the proper partial sums of a minimal zero-sum sequence `X` are
pairwise distinct, that is `|𝒫(X)| = |X|`, for every ordering of `X`. -/
theorem card_partialSums [DecidableEq A] (hX : IsMinimalZeroSum X) {l : List A}
    (hl : (l : Multiset A) = X) : (partialSums l).card = X.card := by
  subst hl
  have hne : l ≠ [] := fun h => hX.ne_zero (by simp [h])
  have hpos := List.length_pos_iff.2 hne
  -- two prefixes of `l.dropLast` with the same sum are equal
  have key : ∀ p q : List A, p <+: q → q <+: l.dropLast → p.sum = q.sum → p = q := by
    rintro p q ⟨t, rfl⟩ hq hs
    have ht : t.sum = 0 := by simpa using hs
    by_contra hne'
    have ht0 : t ≠ [] := by rintro rfl; simp at hne'
    refine hX.sum_ne_zero_of_lt (t : Multiset A) (by simpa using ht0) ?_ (by simpa using ht)
    refine lt_of_le_of_ne ?_ fun h => ?_
    · exact Multiset.coe_le.2 (((List.sublist_append_right p t).trans hq.sublist).trans
        (List.dropLast_sublist l)).subperm
    · have h₁ := hq.length_le
      have h₂ := congrArg Multiset.card h
      simp only [List.length_append, List.length_dropLast, Multiset.coe_card] at h₁ h₂
      omega
  have hnd : l.dropLast.inits.Nodup := by
    refine List.Nodup.of_map List.length ?_
    have : l.dropLast.inits.map List.length = List.range (l.dropLast.length + 1) := by
      refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
      simp only [List.length_map, List.length_inits] at h₁
      simp only [List.getElem_map, List.getElem_inits, List.length_take, List.getElem_range]
      omega
    rw [this]
    exact List.nodup_range
  have hinj : (l.dropLast.inits.map List.sum).Nodup := by
    refine List.Nodup.map_on ?_ hnd
    intro p hp q hq hs
    rw [List.mem_inits] at hp hq
    rcases List.prefix_or_prefix_of_prefix hp hq with h | h
    · exact key p q h hq hs
    · exact (key q p h hp hs.symm).symm
  rw [partialSums, List.toFinset_card_of_nodup hinj]
  simp only [List.length_map, List.length_inits, List.length_dropLast, Multiset.coe_card]
  omega

/-- The partial sums of an ordered sequence belong to the subgroup generated by its terms. -/
theorem _root_.Davenport.partialSums_subset_closure [DecidableEq A] {l : List A}
    (hl : l.sum = 0) {H : AddSubgroup A} (hH : ∀ x ∈ l, x ∈ H) :
    ∀ x ∈ partialSums l, x ∈ H := by
  intro x hx
  obtain ⟨p, hp, rfl⟩ := (mem_partialSums_of_sum_eq_zero hl).1 hx
  exact AddSubgroup.list_sum_mem _ fun y hy => hH y (hp.subset hy)

/-- `lem:prefix-sets`, part (3), first half: the length of a minimal zero-sum sequence over a finite
abelian group is at most the order of the subgroup generated by its terms. -/
theorem card_le_card_closure [Finite A] (hX : IsMinimalZeroSum X) :
    X.card ≤ Nat.card (AddSubgroup.closure {x | x ∈ X}) := by
  classical
  have hs : X.toList.sum = 0 := by simpa using hX.sum_eq_zero
  rw [← hX.card_partialSums (Multiset.coe_toList X), ← Set.ncard_coe_finset,
    ← Nat.card_coe_set_eq]
  refine Nat.card_mono (Set.toFinite _) fun x hx => ?_
  exact partialSums_subset_closure hs
    (fun y hy => AddSubgroup.subset_closure (by simpa using hy)) x (Finset.mem_coe.1 hx)

/-- `lem:prefix-sets`, part (3), second half: a minimal zero-sum sequence over a finite abelian
group has as many terms as the order of the subgroup which they generate if and only if it is
homogeneous. -/
theorem card_eq_card_closure_iff [Finite A] (hX : IsMinimalZeroSum X) :
    X.card = Nat.card (AddSubgroup.closure {x | x ∈ X}) ↔ ∀ x ∈ X, ∀ y ∈ X, x = y := by
  classical
  constructor
  · intro h u hu v hv
    by_contra huv
    obtain ⟨T, rfl⟩ := Multiset.exists_cons_of_mem hu
    obtain ⟨T, rfl⟩ := Multiset.exists_cons_of_mem
      ((Multiset.mem_cons.1 hv).resolve_left (Ne.symm huv))
    -- the set of partial sums is the entire subgroup, for every ordering
    have key : ∀ l : List A, (l : Multiset A) = u ::ₘ v ::ₘ T →
        ∀ x ∈ AddSubgroup.closure {x | x ∈ u ::ₘ v ::ₘ T}, x ∈ partialSums l := by
      intro l hl x hx
      have hs : l.sum = 0 := by
        rw [← Multiset.sum_coe, hl]; exact hX.sum_eq_zero
      have hsub : (partialSums l : Set A) ⊆ AddSubgroup.closure {x | x ∈ u ::ₘ v ::ₘ T} := by
        intro y hy
        exact partialSums_subset_closure hs
          (fun z hz => AddSubgroup.subset_closure (by rw [← hl]; exact hz)) y
            (Finset.mem_coe.1 hy)
      have heq := Set.eq_of_subset_of_ncard_le hsub (by
        rw [Set.ncard_coe_finset, hX.card_partialSums hl, h, ← Nat.card_coe_set_eq]
        rfl) (Set.toFinite _)
      exact Finset.mem_coe.1 (heq ▸ hx)
    have hl₁ : ((u :: v :: T.toList : List A) : Multiset A) = u ::ₘ v ::ₘ T := by
      simp [← Multiset.cons_coe]
    have hl₂ : ((v :: u :: T.toList : List A) : Multiset A) = u ::ₘ v ::ₘ T := by
      rw [Multiset.cons_swap]
      simp [← Multiset.cons_coe]
    have hu' : u ∈ partialSums (u :: v :: T.toList) \ partialSums (v :: u :: T.toList) := by
      rw [partialSums_swap_sdiff (by rwa [hl₁]) huv]
      exact Finset.mem_singleton_self u
    exact (Finset.mem_sdiff.1 hu').2 (key _ hl₂ u (AddSubgroup.subset_closure (by simp)))
  · intro h
    refine le_antisymm hX.card_le_card_closure ?_
    obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hX.ne_zero
    have hrep : X = Multiset.replicate X.card b :=
      Multiset.eq_replicate.2 ⟨rfl, fun x hx => h x hx b hb⟩
    have hset : {x | x ∈ X} = {b} := by
      ext x
      exact ⟨fun hx => h x hx b hb, fun hx => by rw [Set.mem_singleton_iff.1 hx]; exact hb⟩
    rw [hset, ← AddSubgroup.zmultiples_eq_closure, Nat.card_zmultiples]
    refine addOrderOf_le_of_nsmul_eq_zero hX.card_pos ?_
    have := hX.sum_eq_zero
    rwa [hrep, Multiset.sum_replicate] at this

/-- If all the terms of the minimal zero-sum sequence `X` are equal to `b`, then
`X = b^[ord b]`. -/
theorem eq_replicate_addOrderOf (hX : IsMinimalZeroSum X) {b : A} (hb : ∀ x ∈ X, x = b) :
    X = Multiset.replicate (addOrderOf b) b := by
  have hrep : X = Multiset.replicate X.card b := Multiset.eq_replicate_card.2 hb
  have hs : X.card • b = 0 := by rw [← Multiset.sum_replicate, ← hrep, hX.sum_eq_zero]
  have hpos : 0 < addOrderOf b :=
    addOrderOf_pos_iff.2 (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, hX.card_pos, hs⟩)
  refine (hX.eq_of_le ?_ ?_ ?_).symm
  · rw [hrep]
    exact Multiset.replicate_le_replicate b |>.2 (addOrderOf_le_of_nsmul_eq_zero hX.card_pos hs)
  · rw [← Multiset.card_pos, Multiset.card_replicate]
    exact hpos
  · rw [Multiset.sum_replicate, addOrderOf_nsmul_eq_zero]

/-- If the terms of the minimal zero-sum sequence `X` belong to the subgroup `L` and `|X| = |L|`,
then `X = g^[|L|]` for a generator `g` of `L`. -/
theorem exists_eq_replicate_of_card_eq [Finite A] (hX : IsMinimalZeroSum X) {L : AddSubgroup A}
    (hXL : ∀ x ∈ X, x ∈ L) (hcard : X.card = Nat.card L) :
    ∃ g, X = Multiset.replicate (Nat.card L) g ∧ addOrderOf g = Nat.card L ∧
      AddSubgroup.zmultiples g = L := by
  have hle : AddSubgroup.closure {x | x ∈ X} ≤ L := (AddSubgroup.closure_le L).2 hXL
  have h₁ : X.card = Nat.card (AddSubgroup.closure {x | x ∈ X}) :=
    le_antisymm hX.card_le_card_closure (hcard ▸ AddSubgroup.card_le_of_le hle)
  have h₂ := hX.card_eq_card_closure_iff.1 h₁
  obtain ⟨g, hg⟩ := Multiset.exists_mem_of_ne_zero hX.ne_zero
  have h₃ := hX.eq_replicate_addOrderOf fun x hx => h₂ x hx g hg
  have h₄ : addOrderOf g = Nat.card L := by
    rw [← hcard]
    conv_rhs => rw [h₃, Multiset.card_replicate]
  refine ⟨g, h₄ ▸ h₃, h₄, ?_⟩
  refine AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le_of_mem (hXL g hg)) ?_
  rw [Nat.card_zmultiples, h₄]

end IsMinimalZeroSum

/-- Every non-empty zero-sum sequence contains a minimal zero-sum subsequence. -/
theorem exists_isMinimalZeroSum_le {S : Multiset A} (h0 : S ≠ 0) (hS : S.sum = 0) :
    ∃ T ≤ S, IsMinimalZeroSum T := by
  obtain ⟨T, hTS, hT⟩ := exists_minimal_le_of_wellFoundedLT
    (fun T : Multiset A => T ≠ 0 ∧ T.sum = 0) S ⟨h0, hS⟩
  exact ⟨T, hTS, hT.prop.1, hT.prop.2, fun U hU0 hUT hU =>
    hUT.not_ge (hT.le_of_le ⟨hU0, hU⟩ hUT.le)⟩

/-- Every zero-sum sequence over an abelian group has a factorization into minimal zero-sum
sequences. -/
theorem exists_minimalZeroSum_factorization {S : Multiset A} (hS : S.sum = 0) :
    ∃ F : Multiset (Multiset A), (∀ T ∈ F, IsMinimalZeroSum T) ∧ F.sum = S := by
  induction S using Multiset.strongInductionOn with
  | ih S ih =>
    by_cases h0 : S = 0
    · exact ⟨0, by simp, by simp [h0]⟩
    · obtain ⟨T, hTS, hT⟩ := exists_isMinimalZeroSum_le h0 hS
      obtain ⟨U, rfl⟩ := Multiset.le_iff_exists_add.1 hTS
      have hU : U.sum = 0 := by simpa [hT.sum_eq_zero] using hS
      have hlt : U < T + U := by
        refine lt_of_le_of_ne (Multiset.le_add_left U T) fun h => hT.ne_zero ?_
        simpa using h
      obtain ⟨F, hF, hFU⟩ := ih U hlt hU
      refine ⟨T ::ₘ F, ?_, by simp [hFU]⟩
      intro R hR
      rcases Multiset.mem_cons.1 hR with rfl | hR
      · exact hT
      · exact hF R hR

/-- A non-empty zero-sum sequence which is not minimal has a factorization into at least two minimal
zero-sum sequences. -/
theorem exists_minimalZeroSum_factorization_two_le {S : Multiset A} (h0 : S ≠ 0) (hS : S.sum = 0)
    (hmin : ¬ IsMinimalZeroSum S) :
    ∃ F : Multiset (Multiset A), (∀ T ∈ F, IsMinimalZeroSum T) ∧ F.sum = S ∧ 2 ≤ F.card := by
  obtain ⟨F, hF, rfl⟩ := exists_minimalZeroSum_factorization hS
  refine ⟨F, hF, rfl, ?_⟩
  by_contra hlt
  have : F.card = 0 ∨ F.card = 1 := by omega
  rcases this with h | h
  · exact h0 (by simp [Multiset.card_eq_zero.1 h])
  · obtain ⟨T, rfl⟩ := Multiset.card_eq_one.1 h
    exact hmin (by simpa using hF T (by simp))

end Minimal

/-! ### Differences of sets with many elements -/

section Pigeonhole

variable {A : Type*} [AddCommGroup A] [DecidableEq A]

/-- If `B` and `g + C` are contained in `L` and `|B| + |C| > |L|`, then `g ∈ B - C`. -/
theorem mem_sub_of_card_lt {B C L : Finset A} {g : A} (hB : B ⊆ L) (hC : g +ᵥ C ⊆ L)
    (h : L.card < B.card + C.card) : g ∈ B - C := by
  have hne : ¬ Disjoint B (g +ᵥ C) := by
    intro hdis
    have h₁ := Finset.card_le_card (Finset.union_subset hB hC)
    rw [Finset.card_union_of_disjoint hdis, Finset.card_vadd_finset] at h₁
    omega
  obtain ⟨b, hb, hb'⟩ := Finset.not_disjoint_iff.1 hne
  obtain ⟨c, hc, rfl⟩ := Finset.mem_vadd_finset.1 hb'
  exact Finset.mem_sub.2 ⟨_, hb, c, hc, by simp⟩

/-- `lem:prefix-sets`, part (4), first half: if `|B| + |C| > |Γ|`, then `B - C = Γ`. -/
theorem sub_eq_univ_of_card_lt [Fintype A] {B C : Finset A}
    (h : Fintype.card A < B.card + C.card) : B - C = Finset.univ :=
  Finset.eq_univ_of_forall fun _ =>
    mem_sub_of_card_lt (Finset.subset_univ _) (Finset.subset_univ _) (by rwa [Finset.card_univ])

/-- `lem:prefix-sets`, part (4), second half: if `|B| + |C| = |Γ|`, then `B - C ≠ Γ` if and only if
some translate of `C` is the complement of `B`. -/
theorem sub_ne_univ_iff_of_card_eq [Fintype A] {B C : Finset A}
    (h : B.card + C.card = Fintype.card A) :
    B - C ≠ Finset.univ ↔ ∃ g : A, g +ᵥ C = Bᶜ := by
  have key : ∀ g : A, g ∉ B - C ↔ g +ᵥ C ⊆ Bᶜ := by
    intro g
    rw [Finset.mem_sub]
    constructor
    · intro hg x hx
      obtain ⟨c, hc, rfl⟩ := Finset.mem_vadd_finset.1 hx
      exact Finset.mem_compl.2 fun hb => hg ⟨_, hb, c, hc, by simp⟩
    · rintro hg ⟨b, hb, c, hc, rfl⟩
      exact Finset.mem_compl.1 (hg (Finset.mem_vadd_finset.2 ⟨c, hc, by simp⟩)) hb
  rw [Ne, Finset.eq_univ_iff_forall, not_forall]
  refine exists_congr fun g => (key g).trans ⟨fun hg => ?_, fun hg => hg.subset⟩
  refine Finset.eq_of_subset_of_card_le hg ?_
  rw [Finset.card_compl, Finset.card_vadd_finset]
  omega

end Pigeonhole

end Davenport

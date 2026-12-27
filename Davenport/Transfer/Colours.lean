/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Frobenius.Defs
public import Davenport.Invariants.Basic
public import Davenport.Sequences.CyclicPermutations
public import Davenport.Frobenius.Structure
public import Davenport.Frobenius.Insertion
public import Davenport.Frobenius.Cosets
public import Davenport.Frobenius.HeavyClass
public import Mathlib

/-!
# Terms outside the preimage of a Frobenius kernel

Let `K` be a normal subgroup of `X` such that `X/K` is a Frobenius group `C_d ⋉ C_q`, and let `L`
be the preimage of its kernel. The non-identity elements of the `q` conjugates of a complement form
a partition of the elements of `X/K` outside the kernel. Hence the terms outside `L` of a sequence
over `X` are divided into `q` subsequences, the image of each of which is a sequence over a cyclic
group of order `d`, and all but at most `d - 1` terms of each of them can be arranged in disjoint
`K`-blocks of length at most `d`. This file proves `pre:lem:colours`.

## Main statements

* `Davenport.HasDisjoint.finsetSum` : disjoint families in several sequences give a disjoint family
  in their concatenation.
* `Davenport.sum_filter_eq_self` : the fibres of a map on the terms of `S` have concatenation `S`.
* `Davenport.hasDisjoint_isBlock_ker_of_forall_mem` : if `f` maps the terms of `S` into a finite
  subgroup `C`, then `S` contains `⌊|S| / |C|⌋` disjoint `ker f`-blocks of length at most `|C|`.
* `Davenport.card_filter_notMem_le` : `pre:lem:colours`.
-/

@[expose] public section

namespace Davenport

/-! ### Disjoint families and partitions of a sequence -/

section Partition

variable {α ι : Type*}

/-- If `S i` contains `r i` disjoint subsequences satisfying `P` for every `i ∈ s`, the
concatenation of the `S i` contains `∑ i ∈ s, r i` of them. -/
theorem HasDisjoint.finsetSum {P : Multiset α → Prop} (s : Finset ι) {r : ι → ℕ}
    {S : ι → Multiset α} (h : ∀ i ∈ s, HasDisjoint P (r i) (S i)) :
    HasDisjoint P (∑ i ∈ s, r i) (∑ i ∈ s, S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact hasDisjoint_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The fibres of a map on the terms of `S` form a partition of `S`. -/
theorem sum_filter_eq_self [Fintype ι] [DecidableEq ι] (c : α → ι) (S : Multiset α) :
    ∑ i, S.filter (fun a => c a = i) = S := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    simp only [Multiset.filter_cons, Finset.sum_add_distrib, ih, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Multiset.singleton_add]

end Partition

/-! ### Blocks in the preimage of a finite subgroup -/

/-- If the homomorphism `f` maps all the terms of `S` into a finite subgroup `C`, then `S` contains
`⌊|S| / |C|⌋` pairwise disjoint `ker f`-blocks, each of length at most `|C|`. -/
theorem hasDisjoint_isBlock_ker_of_forall_mem {G H : Type*} [Group G] [Group H] (f : G →* H)
    (C : Subgroup H) [Finite C] {S : Multiset G} (h : ∀ g ∈ S, f g ∈ C) :
    HasDisjoint (fun B => IsBlock f.ker B ∧ B.card ≤ Nat.card C) (S.card / Nat.card C) S := by
  obtain ⟨T, hT⟩ : ∃ T : Multiset C, T.map C.subtype = S.map f := by
    refine ⟨S.pmap (fun g hg => (⟨f g, hg⟩ : C)) h, ?_⟩
    rw [Multiset.map_pmap]
    exact Multiset.pmap_eq_map _ _ _ _
  have hcard : T.card = S.card := by
    rw [← Multiset.card_map C.subtype T, hT, Multiset.card_map]
  have h1 := hasDisjoint_isProductOne_of_mul_card_le (G := C) (k := S.card / Nat.card C) (S := T)
    (by rw [hcard]; exact Nat.div_mul_le_self _ _)
  have h2 : HasDisjoint (fun B => IsProductOne B ∧ B.card ≤ Nat.card C) (S.card / Nat.card C)
      (T.map C.subtype) := by
    rw [hasDisjoint_map_iff]
    refine h1.mono fun U _ hU => ⟨hU.1.map _, ?_⟩
    rw [Multiset.card_map]
    exact hU.2
  rw [hT, hasDisjoint_map_iff] at h2
  refine h2.mono fun U _ hU => ⟨(isBlock_ker_iff_isProductOne_map f).2 hU.1, ?_⟩
  rw [← Multiset.card_map f U]
  exact hU.2

/-! ### Terms outside the kernel -/

open scoped Classical in
/-- `pre:lem:colours`. Let `K` be a normal subgroup of `X` such that `X/K` is a Frobenius group
`C_d ⋉ C_q`, and let `L` be the preimage of its kernel. If `S` is `u`-short-free and
`d(𝖽(K) + 1) ≤ u`, then `S` has at most `d𝖽(K) + q(d-1)` terms outside `L`. -/
theorem card_filter_notMem_le {X : Type*} [Group X] [Finite X] (K : Subgroup X) [K.Normal]
    {d q : ℕ} (F : FrobeniusData (X ⧸ K) d q) (hd : 0 < d) (hq : q.Prime) {L : Subgroup X}
    (hL : F.N.comap (QuotientGroup.mk' K) = L) {u : ℕ} {S : Multiset X} (hS : IsShortFree u S)
    (hu : d * (smallDavenport 1 K + 1) ≤ u) :
    (S.filter fun g => g ∉ L).card ≤ d * smallDavenport 1 K + q * (d - 1) := by
  obtain ⟨C, col, -, hCcard, hcol⟩ := F.exists_colouring hd hq
  set E := S.filter fun g => g ∉ L with hE
  set c : X → Fin q := fun g => col (QuotientGroup.mk' K g) with hc
  -- the terms of each colour are arranged in blocks of length at most `d`
  have h1 : ∀ j ∈ (Finset.univ : Finset (Fin q)),
      HasDisjoint (fun B => IsBlock K B ∧ B.card ≤ d) ((E.filter fun g => c g = j).card / d)
        (E.filter fun g => c g = j) := by
    intro j _
    have h2 : ∀ g ∈ E.filter (fun g => c g = j), QuotientGroup.mk' K g ∈ C j := by
      intro g hg
      obtain ⟨hgE, hgj⟩ := Multiset.mem_filter.1 hg
      rw [← hgj]
      refine hcol _ fun hgN => (Multiset.mem_filter.1 hgE).2 ?_
      rw [← hL]
      exact Subgroup.mem_comap.2 hgN
    have : Finite (C j) := Nat.finite_of_card_ne_zero (by rw [hCcard]; exact hd.ne')
    have h3 := hasDisjoint_isBlock_ker_of_forall_mem (QuotientGroup.mk' K) (C j) h2
    rwa [QuotientGroup.ker_mk', hCcard] at h3
  have h2 := HasDisjoint.finsetSum _ h1
  rw [sum_filter_eq_self] at h2
  by_contra hcon
  -- there are more than `𝖽(K)` blocks
  have h3 : smallDavenport 1 K + 1 ≤ ∑ j, (E.filter fun g => c g = j).card / d := by
    by_contra hlt
    refine hcon ?_
    calc E.card = ∑ j, (E.filter fun g => c g = j).card := by
          conv_lhs => rw [← sum_filter_eq_self c E]
          exact map_sum Multiset.cardHom _ _
      _ ≤ ∑ j, (d * ((E.filter fun g => c g = j).card / d) + (d - 1)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h4 := Nat.div_add_mod (E.filter fun g => c g = j).card d
          have h5 := Nat.mod_lt (E.filter fun g => c g = j).card hd
          omega
      _ = d * ∑ j, (E.filter fun g => c g = j).card / d + q * (d - 1) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul]
      _ ≤ d * smallDavenport 1 K + q * (d - 1) :=
          Nat.add_le_add_right (Nat.mul_le_mul_left d (by omega)) _
  -- a product-one sequence of products of blocks gives a short product-one subsequence of `S`
  obtain ⟨T, hTE, hT, hTcard⟩ := hasDisjoint_one.1 <|
    (h2.mono_num h3).of_blocks_card_le (j := 1) (ℓ' := smallDavenport 1 K + 1) fun T hT =>
      hasDisjoint_one.2 (exists_isProductOne_card_le_of_smallDavenport_lt (by omega))
  exact hS ⟨T, hTE.trans (Multiset.filter_le _ _), hT, hTcard.trans hu⟩

end Davenport

/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Frobenius.Class
import Davenport.Transfer.BlockInsertion
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Group

/-!
# Structure of the Frobenius groups `C_M ⋉ C_q`

This file contains the facts on the group `Q = C_M ⋉ C_q` recalled at the beginning of Section 4 of
the paper (`loc:sec:prelim`), deduced from `Davenport.FrobeniusData Q M q`: the group has order
`Mq`, its kernel `N` is cyclic of order `q` and contains the commutator subgroup, `M` divides
`q - 1`, an element `g ∉ N` has the same order as its class, and the elements outside `N` are
distributed among the `q` conjugates of a complement of `N`.

## Main statements

* `Davenport.FrobeniusData.natCard_eq`, `Davenport.FrobeniusData.finite`.
* `Davenport.FrobeniusData.commutator_le_N`, `Davenport.FrobeniusData.isCyclic_N`,
  `Davenport.FrobeniusData.isMulCommutative_N`.
* `Davenport.FrobeniusData.eq_of_commute_of_cl_eq` : distinct elements of the same non-zero class do
  not commute.
* `Davenport.FrobeniusData.conjNormal_eq_iff` : the action of an element on `N` depends only on its
  class, and determines it.
* `Davenport.FrobeniusData.dvd_sub_one` : `M ∣ q - 1`.
* `Davenport.FrobeniusData.orderOf_eq_addOrderOf_cl` : `ord(g) = ord(gN)` for `g ∉ N`.
* `Davenport.FrobeniusData.exists_conj_eq_of_cl_eq` : elements of the same non-zero class are
  conjugate under `N`.
* `Davenport.FrobeniusData.exists_colouring` : the conjugates of a complement cover `Q ∖ N`.
-/

@[expose] public section

namespace Davenport

namespace FrobeniusData

variable {Q : Type*} [Group Q] {M q : ℕ} (F : FrobeniusData Q M q)

/-! ### The kernel and the class group -/

/-- `|Q/N| = M`. -/
theorem index_N : F.N.index = M := by
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 F.cls_surjective, Subgroup.card_top,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- `|Q| = Mq`. -/
theorem natCard_eq (F : FrobeniusData Q M q) : Nat.card Q = M * q := by
  rw [← F.N.index_mul_card, F.index_N, F.card_ker]

/-- `Q` is a finite group. -/
theorem finite (F : FrobeniusData Q M q) (hM : 0 < M) (hq : 0 < q) : Finite Q :=
  Nat.finite_of_card_ne_zero (F.natCard_eq.trans_ne (Nat.mul_pos hM hq).ne')

/-- `|N| = q`. -/
theorem natCard_N : Nat.card F.N = q := F.card_ker

/-- The kernel `N` is finite. -/
theorem finite_N (hq : 0 < q) : Finite F.N :=
  Nat.finite_of_card_ne_zero (F.natCard_N.trans_ne hq.ne')

/-- `Q/N` is abelian. -/
theorem commutator_le_N : commutator Q ≤ F.N := by
  rw [commutator_eq_normalClosure]
  refine Subgroup.normalClosure_le_normal ?_
  rintro _ ⟨g, h, rfl⟩
  rw [SetLike.mem_coe, MonoidHom.mem_ker, map_commutatorElement,
    commutatorElement_eq_one_iff_mul_comm, mul_comm]

/-- The kernel `N` is cyclic, because its order is prime. -/
theorem isCyclic_N (hq : q.Prime) : IsCyclic F.N :=
  have : Fact q.Prime := ⟨hq⟩
  isCyclic_of_prime_card F.card_ker

/-- The kernel `N` is abelian. -/
theorem isMulCommutative_N (hq : q.Prime) : IsMulCommutative F.N := by
  have := F.isCyclic_N hq
  infer_instance

/-- The kernel contains an element different from `1`. -/
theorem exists_mem_N_ne_one (hq : q.Prime) : ∃ h ∈ F.N, h ≠ 1 := by
  have := F.finite_N hq.pos
  have : Nontrivial F.N :=
    Finite.one_lt_card_iff_nontrivial.1 (by rw [F.natCard_N]; exact hq.one_lt)
  obtain ⟨h, hh⟩ := exists_ne (1 : F.N)
  exact ⟨h, h.property, fun h1 => hh (Subtype.ext h1)⟩

/-- Two elements have the same class if and only if they lie in the same coset of `N`. -/
theorem cl_eq_iff {g h : Q} : F.cl g = F.cl h ↔ g⁻¹ * h ∈ F.N := by
  rw [mem_N_iff, cl_mul, cl_inv, neg_add_eq_zero]

/-- Two elements of the same non-zero class which commute are equal. -/
theorem eq_of_commute_of_cl_eq {g h : Q} (hg : g ∉ F.N) (hcomm : Commute g h)
    (hcl : F.cl g = F.cl h) : g = h := by
  by_contra hne
  refine hg (F.mem_ker_of_commute (g⁻¹ * h) (F.cl_eq_iff.1 hcl) ?_ g ?_)
  · rwa [ne_eq, inv_mul_eq_one]
  · exact (Commute.refl g).inv_right.mul_right hcomm

/-! ### The action on the kernel -/

/-- An element acts trivially on `N` if and only if it belongs to `N`. -/
theorem conjNormal_eq_one_iff (hq : q.Prime) {g : Q} :
    (MulAut.conjNormal g : MulAut F.N) = 1 ↔ g ∈ F.N := by
  have := F.isMulCommutative_N hq
  refine ⟨fun h => ?_, conjNormal_eq_one_of_mem⟩
  obtain ⟨n, hn, hn1⟩ := F.exists_mem_N_ne_one hq
  refine F.mem_ker_of_commute n hn hn1 g ?_
  have h1 := congrArg Subtype.val (DFunLike.congr_fun h ⟨n, hn⟩)
  rw [MulAut.conjNormal_apply] at h1
  exact mul_inv_eq_iff_eq_mul.1 h1

/-- Two elements induce the same automorphism of `N` if and only if they have the same class. -/
theorem conjNormal_eq_iff (hq : q.Prime) {g h : Q} :
    (MulAut.conjNormal g : MulAut F.N) = MulAut.conjNormal h ↔ F.cl g = F.cl h := by
  rw [cl_eq_iff, ← F.conjNormal_eq_one_iff hq, map_mul, map_inv, inv_mul_eq_one]

/-- `M` divides `q - 1`: the class group acts faithfully on `N`. (The hypothesis `0 < M` is
redundant, because it follows from the finiteness of `Aut(N)`.) -/
theorem dvd_sub_one (F : FrobeniusData Q M q) (hM : 0 < M) (hq : q.Prime) : M ∣ q - 1 := by
  have _ := hM
  have := F.isCyclic_N hq
  have := F.finite_N hq.pos
  have h1 : (MulAut.conjNormal : Q →* MulAut F.N).ker = F.N := by
    ext g
    rw [MonoidHom.mem_ker, F.conjNormal_eq_one_iff hq]
  have h2 := Subgroup.card_subgroup_dvd_card (MulAut.conjNormal : Q →* MulAut F.N).range
  rwa [← Subgroup.index_ker, h1, F.index_N, IsCyclic.card_mulAut, F.card_ker,
    Nat.totient_prime hq] at h2

/-! ### Elements outside the kernel -/

/-- An element outside the kernel has the same order as its class. -/
theorem orderOf_eq_addOrderOf_cl {g : Q} (hg : g ∉ F.N) : orderOf g = addOrderOf (F.cl g) := by
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ?_) (addOrderOf_dvd_of_nsmul_eq_zero ?_)
  · by_contra h
    refine hg (F.mem_ker_of_commute _ (F.mem_N_iff.2 ?_) h g ((Commute.refl g).pow_right _))
    rw [cl_pow, addOrderOf_nsmul_eq_zero]
  · rw [← cl_pow, pow_orderOf_eq_one, cl_one]

/-- The elements of a non-zero class form a single orbit under conjugation by `N`: the map
`n ↦ n⁻¹gn` is injective from `N` to the class of `g`, and both sets have `q` elements. -/
theorem exists_conj_eq_of_cl_eq (hq : 0 < q) {g g' : Q} (hg : g ∉ F.N) (h : F.cl g' = F.cl g) :
    ∃ n ∈ F.N, g' = n⁻¹ * g * n := by
  have := F.finite_N hq
  let f : F.N → F.N := fun n =>
    ⟨(n : Q)⁻¹ * g * n * g⁻¹, F.mem_N_iff.2 (by simp [F.mem_N_iff.1 n.property])⟩
  have hf : Function.Injective f := by
    intro n m hnm
    have h1 : (n : Q)⁻¹ * g * n = (m : Q)⁻¹ * g * m :=
      mul_right_cancel (congrArg Subtype.val hnm)
    by_contra hne
    refine hg (F.mem_ker_of_commute ((m : Q) * (n : Q)⁻¹)
      (F.N.mul_mem m.property (F.N.inv_mem n.property)) ?_ g ?_)
    · rw [ne_eq, mul_inv_eq_one]
      exact fun h2 => hne (Subtype.ext h2.symm)
    · calc g * ((m : Q) * (n : Q)⁻¹) = m * ((m : Q)⁻¹ * g * m) * (n : Q)⁻¹ := by group
        _ = (m : Q) * (n : Q)⁻¹ * g := by rw [← h1]; group
  obtain ⟨n, hn⟩ := Finite.injective_iff_surjective.1 hf
    ⟨g' * g⁻¹, F.mem_N_iff.2 (by rw [cl_mul, cl_inv, h, add_neg_cancel])⟩
  exact ⟨n, n.property, (mul_right_cancel (congrArg Subtype.val hn)).symm⟩

/-- There is an element of order `M` whose class is the generator `1` of `ℤ/Mℤ`. -/
theorem exists_cl_eq_one : ∃ x : Q, F.cl x = 1 ∧ orderOf x = M := by
  rcases eq_or_ne M 1 with rfl | hM
  · exact ⟨1, Subsingleton.elim _ _, orderOf_one⟩
  · obtain ⟨x, hx⟩ := F.cl_surjective 1
    refine ⟨x, hx, ?_⟩
    have : Nontrivial (ZMod M) := ZMod.nontrivial_iff.2 hM
    have hxN : x ∉ F.N := by
      rw [mem_N_iff, hx]
      exact one_ne_zero
    rw [F.orderOf_eq_addOrderOf_cl hxN, hx, ZMod.addOrderOf_one]

/-- The elements outside `N` are partitioned by the `q` conjugates of a complement, which are cyclic
of order `M`: `col g` is the index of the conjugate containing `g`. -/
theorem exists_colouring (hM : 0 < M) (hq : q.Prime) :
    ∃ (C : Fin q → Subgroup Q) (col : Q → Fin q), (∀ j, IsCyclic (C j)) ∧
      (∀ j, Nat.card (C j) = M) ∧ ∀ g, g ∉ F.N → g ∈ C (col g) := by
  have := F.finite_N hq.pos
  have : NeZero M := ⟨hM.ne'⟩
  obtain ⟨x, hx, hxM⟩ := F.exists_cl_eq_one
  let e : F.N ≃ Fin q := Finite.equivFinOfCardEq F.card_ker
  let C : Fin q → Subgroup Q := fun j =>
    Subgroup.zpowers ((e.symm j : Q)⁻¹ * x * ((e.symm j : Q)⁻¹)⁻¹)
  have hcol : ∀ g, ∃ j, g ∉ F.N → g ∈ C j := by
    intro g
    by_cases hg : g ∈ F.N
    · exact ⟨⟨0, hq.pos⟩, fun h => absurd hg h⟩
    · have h1 : F.cl g = F.cl (x ^ (F.cl g).val) := by
        rw [cl_pow, hx, nsmul_one, ZMod.natCast_zmod_val]
      have h2 : x ^ (F.cl g).val ∉ F.N := by
        rwa [mem_N_iff, ← h1, ← mem_N_iff]
      obtain ⟨n, hn, hgn⟩ := F.exists_conj_eq_of_cl_eq hq.pos h2 h1
      refine ⟨e ⟨n, hn⟩, fun _ => Subgroup.mem_zpowers_iff.2 ⟨(F.cl g).val, ?_⟩⟩
      rw [Equiv.symm_apply_apply, zpow_natCast, conj_pow, inv_inv, ← hgn]
  choose col hcol using hcol
  refine ⟨C, col, fun j => inferInstance, fun j => ?_, hcol⟩
  rw [Nat.card_zpowers, ← MulAut.conj_apply, MulEquiv.orderOf_eq, hxM]

end FrobeniusData

end Davenport

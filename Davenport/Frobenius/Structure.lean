/-
Copyright (c) 2026 Mattia Brescia. Released under the Apache 2.0 license (see the file LICENSE).
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Frobenius.Class
public import Mathlib.GroupTheory.Complement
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
* `Davenport.FrobeniusData.centralizer_eq_N` : `C_Q(h) = N` for every `1 ≠ h ∈ N`.
* `Davenport.FrobeniusData.exists_isComplement'` : `N` has a complement, cyclic of order `M`.
* `Davenport.FrobeniusData.existsUnique_mem_conj_smul` and
  `Davenport.FrobeniusData.conj_smul_eq_centralizer` : every `g ∉ N` belongs to a unique conjugate
  of a given complement of `N`, which is the centralizer of `g`.
* `Davenport.FrobeniusData.exists_colouring` : the conjugates of a complement cover `Q ∖ N`.
-/

@[expose] public section

open scoped Pointwise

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

/-! ### Complements of the kernel and centralizers -/

/-- `C_Q(h) = N` for every `1 ≠ h ∈ N`. -/
theorem centralizer_eq_N (hq : q.Prime) {h : Q} (hh : h ∈ F.N) (h1 : h ≠ 1) :
    Subgroup.centralizer {h} = F.N := by
  have := F.isMulCommutative_N hq
  ext g
  rw [Subgroup.mem_centralizer_singleton_iff]
  exact ⟨fun hg => F.mem_ker_of_commute h hh h1 g hg, fun hg => setLike_mul_comm hg hh⟩

/-- An element of order `M` whose class is the generator `1` of `ℤ/Mℤ` generates a complement
of `N`. -/
theorem isComplement'_zpowers {x : Q} (hx : F.cl x = 1) (hxM : orderOf x = M) :
    F.N.IsComplement' (Subgroup.zpowers x) := by
  refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ (Set.eq_univ_of_forall fun g => ?_)
  · rw [Subgroup.disjoint_def]
    rintro _ hg ⟨k, rfl⟩
    have h1 : F.cl (x ^ k) = 0 := F.mem_N_iff.1 hg
    rw [cl_zpow, hx, zsmul_one, ZMod.intCast_zmod_eq_zero_iff_dvd, ← hxM] at h1
    exact orderOf_dvd_iff_zpow_eq_one.1 h1
  · obtain ⟨k, hk⟩ := ZMod.intCast_surjective (F.cl g)
    refine ⟨g * (x ^ k)⁻¹, F.mem_N_iff.2 ?_, x ^ k, ⟨k, rfl⟩, inv_mul_cancel_right g _⟩
    rw [cl_mul, cl_inv, cl_zpow, hx, zsmul_one, hk, add_neg_cancel]

/-- The kernel `N` has a complement, cyclic of order `M`. -/
theorem exists_isComplement' :
    ∃ x : Q, F.cl x = 1 ∧ orderOf x = M ∧ F.N.IsComplement' (Subgroup.zpowers x) := by
  obtain ⟨x, hx, hxM⟩ := F.exists_cl_eq_one
  exact ⟨x, hx, hxM, F.isComplement'_zpowers hx hxM⟩

variable {F} in
/-- A complement `C` of `N` is the centralizer of each of its non-identity elements. -/
theorem centralizer_eq_of_isComplement' {C : Subgroup Q} (hC : F.N.IsComplement' C) {g : Q}
    (hg : g ∈ C) (h1 : g ≠ 1) : Subgroup.centralizer {g} = C := by
  have hgN : g ∉ F.N := fun h => h1 (Subgroup.disjoint_def.1 hC.disjoint h hg)
  -- `C` is abelian, because so is `Q/N`
  have hcomm : ∀ c ∈ C, Commute g c := fun c hc => commutatorElement_eq_one_iff_commute.1 <|
    Subgroup.disjoint_def.1 hC.disjoint
      (F.commutator_le_N (Subgroup.commutator_mem_commutator (Subgroup.mem_top g)
        (Subgroup.mem_top c)))
      (C.mul_mem (C.mul_mem (C.mul_mem hg hc) (C.inv_mem hg)) (C.inv_mem hc))
  ext z
  rw [Subgroup.mem_centralizer_singleton_iff]
  refine ⟨fun hz => ?_, fun hz => (hcomm z hz).eq.symm⟩
  obtain ⟨⟨⟨n, hn⟩, ⟨c, hc⟩⟩, rfl⟩ := hC.2 z
  -- if `z = nc` commutes with `g`, then so does `n`
  have hng : Commute g n := by
    have h2 := (show Commute g (n * c) from hz.symm).mul_right (hcomm c hc).inv_right
    rwa [mul_inv_cancel_right] at h2
  by_cases hn1 : n = 1
  · subst hn1
    simpa using hc
  · exact absurd (F.mem_ker_of_commute n hn hn1 g hng) hgN

variable {F} in
/-- Let `C` be a complement of `N`. If a conjugate of `C` contains the element `g ∉ N`, then it is
the centralizer of `g`. -/
theorem conj_smul_eq_centralizer {C : Subgroup Q} (hC : F.N.IsComplement' C) {g h : Q}
    (hg : g ∉ F.N) (hgh : g ∈ MulAut.conj h • C) :
    MulAut.conj h • C = Subgroup.centralizer {g} := by
  obtain ⟨c, hc, rfl⟩ := hgh
  have hc1 : c ≠ 1 := by
    rintro rfl
    exact hg (by simp)
  ext z
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← centralizer_eq_of_isComplement' hC hc hc1,
    Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff]
  change (MulAut.conj h)⁻¹ z * c = c * (MulAut.conj h)⁻¹ z ↔
    z * MulAut.conj h c = MulAut.conj h c * z
  rw [← (MulAut.conj h).injective.eq_iff, map_mul, map_mul, MulAut.apply_inv_self]

variable {F} in
/-- Let `C` be a complement of `N`. The centralizer of an element `g ∉ N` is a conjugate of `C`. -/
theorem exists_conj_smul_eq_centralizer {C : Subgroup Q} (hC : F.N.IsComplement' C) (hq : 0 < q)
    {g : Q} (hg : g ∉ F.N) : ∃ n ∈ F.N, MulAut.conj n • C = Subgroup.centralizer {g} := by
  obtain ⟨⟨⟨n, hn⟩, ⟨c, hc⟩⟩, hgc⟩ := hC.2 g
  have hcl : F.cl g = F.cl c := by
    rw [← hgc, cl_mul, F.mem_N_iff.1 hn, zero_add]
  have hcN : c ∉ F.N := by rwa [F.mem_N_iff, ← hcl, ← F.mem_N_iff]
  obtain ⟨u, hu, rfl⟩ := F.exists_conj_eq_of_cl_eq hq hcN hcl
  exact ⟨u⁻¹, F.N.inv_mem hu, conj_smul_eq_centralizer hC hg ⟨c, hc, by simp⟩⟩

variable {F} in
/-- Let `C` be a complement of `N`. Every element `g ∉ N` belongs to a unique conjugate of `C`; by
`conj_smul_eq_centralizer`, it is the centralizer of `g`. -/
theorem existsUnique_mem_conj_smul {C : Subgroup Q} (hC : F.N.IsComplement' C) (hq : 0 < q)
    {g : Q} (hg : g ∉ F.N) : ∃! D : Subgroup Q, (∃ h : Q, MulAut.conj h • C = D) ∧ g ∈ D := by
  obtain ⟨n, -, hn⟩ := exists_conj_smul_eq_centralizer hC hq hg
  refine ⟨Subgroup.centralizer {g}, ⟨⟨n, hn⟩, Subgroup.mem_centralizer_singleton_iff.2 rfl⟩, ?_⟩
  rintro _ ⟨⟨h, rfl⟩, hgh⟩
  exact conj_smul_eq_centralizer hC hg hgh

/-- The elements outside `N` are partitioned by the `q` conjugates of a complement, which are cyclic
of order `M`: `col g` is the index of the conjugate containing `g`. -/
theorem exists_colouring (hq : q.Prime) :
    ∃ (C : Fin q → Subgroup Q) (col : Q → Fin q), (∀ j, IsCyclic (C j)) ∧
      (∀ j, Nat.card (C j) = M) ∧ ∀ g, g ∉ F.N → g ∈ C (col g) := by
  have := F.finite_N hq.pos
  obtain ⟨x, -, hxM, hC⟩ := F.exists_isComplement'
  let e : F.N ≃ Fin q := Finite.equivFinOfCardEq F.card_ker
  have hcol : ∀ g, ∃ j, g ∉ F.N → g ∈ MulAut.conj (e.symm j : Q) • Subgroup.zpowers x := by
    intro g
    by_cases hg : g ∈ F.N
    · exact ⟨⟨0, hq.pos⟩, fun h => absurd hg h⟩
    · obtain ⟨n, hn, h⟩ := exists_conj_smul_eq_centralizer hC hq.pos hg
      refine ⟨e ⟨n, hn⟩, fun _ => ?_⟩
      rw [Equiv.symm_apply_apply, h]
      exact Subgroup.mem_centralizer_singleton_iff.2 rfl
  choose col hcol using hcol
  refine ⟨fun j => MulAut.conj (e.symm j : Q) • Subgroup.zpowers x, col, fun j => ?_, fun j => ?_,
    hcol⟩
  · exact (Subgroup.equivSMul (MulAut.conj (e.symm j : Q)) (Subgroup.zpowers x)).isCyclic.1
      inferInstance
  · exact (Nat.card_congr (Subgroup.equivSMul (MulAut.conj (e.symm j : Q))
      (Subgroup.zpowers x)).symm.toEquiv).trans ((Nat.card_zpowers x).trans hxM)

end FrobeniusData

end Davenport

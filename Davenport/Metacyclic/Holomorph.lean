/-
Copyright (c) 2026 Mattia Brescia. Released under the Apache 2.0 license (see the file LICENSE).
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Invariants.MinimalProductOne
public import Davenport.Metacyclic.Defs
public import Mathlib.GroupTheory.SemidirectProduct
import Davenport.Frobenius.MinimalProductOne
import Davenport.Metacyclic.Final
import Davenport.Metacyclic.OneFaithfulPrime
import Davenport.Metacyclic.Quotients
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Units
import Mathlib.RingTheory.IntegralDomain

/-!
# The holomorph of a group of prime order

Let `C` be a group of prime order `p` and let `Hol(C) = Aut(C) ⋉ C` with the natural action. It is
a split metacyclic group of type `(p - 1, p, λ)` with faithful action, so that the theorems of
arXiv:2612.37532v1 give its invariants. The paper states these consequences in the introduction and
in Section 9, after `cor:eta`.

## Main statements

* `Davenport.exists_isSplitMetacyclic_holomorph` : the type of `Hol(C)`.
* `Davenport.fInv_holomorph` : `f(Hol(C)) = p`.
* `Davenport.smallDavenport_holomorph` : `𝖽ₖ(Hol(C)) = kp + p - 3`.
* `Davenport.fInv_lt_eInv_lt_holomorph` : `f(Hol(C)) < e(Hol(C)) < 𝖽(Hol(C)) + 1` if `p ≥ 5`.
-/

@[expose] public section

namespace Davenport

/-- The two factors of a semidirect product are complements of each other. -/
theorem isComplement'_range_inl_range_inr {N H : Type*} [Group N] [Group H] (φ : H →* MulAut N) :
    (SemidirectProduct.inl : N →* N ⋊[φ] H).range.IsComplement'
      (SemidirectProduct.inr : H →* N ⋊[φ] H).range := by
  refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
  · rw [Subgroup.disjoint_def]
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    have h1 : a = 1 := by simpa using (congrArg SemidirectProduct.left hb).symm
    rw [h1, map_one]
  · refine Set.eq_univ_of_forall fun g => ?_
    rw [← SemidirectProduct.inl_left_mul_inr_right g]
    exact Set.mul_mem_mul ⟨_, rfl⟩ ⟨_, rfl⟩

/-- If `C` has prime order `p`, then `Hol(C)` has type `(p - 1, p, λ)`, where `λ` has order `p - 1`
modulo `p`. -/
theorem exists_isSplitMetacyclic_holomorph {C : Type*} [Group C] (hp : (Nat.card C).Prime) :
    ∃ (x y : C ⋊[MonoidHom.id (MulAut C)] MulAut C) (lam : ℤ),
      IsSplitMetacyclic (Nat.card C - 1) (Nat.card C) lam x y ∧
        orderOf (lam : ZMod (Nat.card C)) = Nat.card C - 1 := by
  have : Fact (Nat.card C).Prime := ⟨hp⟩
  have : Finite C := Nat.finite_of_card_ne_zero hp.ne_zero
  have : IsCyclic C := isCyclic_of_prime_card rfl
  have : IsCyclic (MulAut C) := (IsCyclic.mulAutMulEquiv C).isCyclic.2 inferInstance
  have : Finite (MulAut C) := Finite.of_equiv _ (IsCyclic.mulAutMulEquiv C).symm.toEquiv
  have : Finite (C ⋊[MonoidHom.id (MulAut C)] MulAut C) :=
    Finite.of_equiv _ SemidirectProduct.equivProd.symm
  set A := (SemidirectProduct.inl : C →* C ⋊[MonoidHom.id (MulAut C)] MulAut C).range with hA
  set B := (SemidirectProduct.inr : MulAut C →* C ⋊[MonoidHom.id (MulAut C)] MulAut C).range with hB
  have hAn : A.Normal := by
    rw [hA, SemidirectProduct.range_inl_eq_ker_rightHom]
    infer_instance
  have hAc : Nat.card A = Nat.card C :=
    (Nat.card_congr (MonoidHom.ofInjective SemidirectProduct.inl_injective).toEquiv).symm
  have hBc : Nat.card B = Nat.card C - 1 := by
    rw [← Nat.totient_prime hp, ← IsCyclic.card_mulAut]
    exact (Nat.card_congr (MonoidHom.ofInjective SemidirectProduct.inr_injective).toEquiv).symm
  have : IsCyclic A := isCyclic_of_surjective _ (SemidirectProduct.inl.rangeRestrict_surjective)
  have : IsCyclic B := isCyclic_of_surjective _ (SemidirectProduct.inr.rangeRestrict_surjective)
  obtain ⟨x, y, lam, hy, hx, h⟩ :=
    exists_isSplitMetacyclic A B (isComplement'_range_inl_range_inr _)
  rw [hAc, hBc] at h
  refine ⟨x, y, lam, h, h.faithful_iff.1 ?_⟩
  rw [hx, hy]
  rintro _ ⟨σ, rfl⟩ hσ
  have h1 : σ⁻¹ = 1 := by
    ext a
    have h2 := congrArg SemidirectProduct.left (hσ (SemidirectProduct.inl a) ⟨a, rfl⟩)
    simpa using h2
  rw [inv_eq_one.1 h1, map_one]

/-- `f(Hol(C)) = p`, where `C` is a group of prime order `p` and `Hol(C) = Aut(C) ⋉ C` with the
natural action. -/
theorem fInv_holomorph {C : Type*} [Group C] (hp : (Nat.card C).Prime) :
    fInv (C ⋊[MonoidHom.id (MulAut C)] MulAut C) = Nat.card C := by
  obtain ⟨x, y, lam, h, hlam⟩ := exists_isSplitMetacyclic_holomorph hp
  exact h.fInv_eq_of_one_faithful_prime hp dvd_rfl hlam

/-- `𝖽ₖ(Hol(C)) = kp + p - 3`, where `C` is a group of prime order `p`; in particular,
`𝖽(Hol(C)) + 1 = 2p - 2`. -/
theorem smallDavenport_holomorph {C : Type*} [Group C] (hp : (Nat.card C).Prime) {k : ℕ}
    (hk : 1 ≤ k) : smallDavenport k (C ⋊[MonoidHom.id (MulAut C)] MulAut C) =
      k * Nat.card C + Nat.card C - 3 := by
  obtain ⟨x, y, lam, h, hlam⟩ := exists_isSplitMetacyclic_holomorph hp
  rw [h.smallDavenport_eq, davenportFormula_of_faithful h.pos_left h.pos_right hlam k hk]
  have := hp.two_le
  omega

/-- If `C` is a group of prime order `p ≥ 5`, then `f(Hol(C)) < e(Hol(C)) < 𝖽(Hol(C)) + 1`. In the
paper this follows from the results of Babu et al. on `e(Hol(C))`: the three invariants are distinct
for `p = 5`, and `p + 1 ≤ e(Hol(C)) ≤ (3p - 3)/2` for `p > 5`. Here the first inequality comes from
an explicit sequence of length `p + 1` (`Davenport.FrobeniusData.add_two_le_eInv`), and the second
one from `f(Hol(C)) < 𝖽(Hol(C)) + 1` (`Davenport.eInv_lt_of_fInv_lt`). -/
theorem fInv_lt_eInv_lt_holomorph {C : Type*} [Group C] (hp : (Nat.card C).Prime)
    (h5 : 5 ≤ Nat.card C) :
    fInv (C ⋊[MonoidHom.id (MulAut C)] MulAut C) < eInv (C ⋊[MonoidHom.id (MulAut C)] MulAut C) ∧
      eInv (C ⋊[MonoidHom.id (MulAut C)] MulAut C) <
        smallDavenport 1 (C ⋊[MonoidHom.id (MulAut C)] MulAut C) + 1 := by
  obtain ⟨x, y, lam, h, hlam⟩ := exists_isSplitMetacyclic_holomorph hp
  have := h.finite
  have hf := fInv_holomorph hp
  have hd := smallDavenport_holomorph hp le_rfl
  have he := (h.frobeniusData hp hlam).add_two_le_eInv hp (by omega)
  exact ⟨by omega, eInv_lt_of_fInv_lt (by omega)⟩

end Davenport

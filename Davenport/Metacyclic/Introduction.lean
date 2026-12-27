/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Invariants.Defs
public import Davenport.Metacyclic.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.SemidirectProduct
import Davenport.Invariants.Basic
import Davenport.Metacyclic.Final
import Davenport.Metacyclic.NonFaithful
import Davenport.Metacyclic.OneFaithfulPrime
import Davenport.Metacyclic.Presentation
import Davenport.Sequences.Basic
import Davenport.Transfer.KernelReduction
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.Nilpotent
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Tactic.NormNum.Prime

/-!
# Remarks from the introduction

This file contains the consequences of the main theorems which the introduction of
arXiv:2612.37532v1 states without a label.

## Main statements

* `Davenport.IsSplitMetacyclic.faithful_iff` : `C` acts faithfully on `N` if and only if
  `ord_n(λ) = m`.
* `Davenport.IsSplitMetacyclic.fInv_eq_iff` : for a given group with faithful action, the equality
  `f(G) = n` conjectured by Babu et al. is equivalent to the statement that, for every `k ≥ 1`,
  every sequence of length at least `kn + m - 1` contains `k` disjoint product-one subsequences of
  length at most `n`.
* `Davenport.fInv_holomorph` : `f(Hol(C_p)) = p` for every prime `p`.
* `Davenport.nonempty_metacyclicGroup_six_fourteen_mulEquiv` : `G(6,14,3) ≃ C₂ × Hol(C₇)`.
* `Davenport.fInv_metacyclicGroup_six_fourteen` and
  `Davenport.smallDavenport_metacyclicGroup_six_fourteen` : for `G = G(6,14,3)`, `f(G) = 14` and
  `𝖽ₖ(G) = 14k + 4`.
-/

@[expose] public section

namespace Davenport

namespace IsSplitMetacyclic

variable {G : Type*} [Group G] {m n : ℕ} {lam : ℤ} {x y : G}

/-- The complement `C = ⟨x⟩` acts faithfully on `N = ⟨y⟩` if and only if `ord_n(λ) = m`. -/
theorem faithful_iff (h : IsSplitMetacyclic m n lam x y) :
    (∀ c ∈ Subgroup.zpowers x, (∀ a ∈ Subgroup.zpowers y, c⁻¹ * a * c = a) → c = 1) ↔
      orderOf (lam : ZMod n) = m := by
  constructor
  · intro hf
    refine h.orderOf_eq_of_faithful dvd_rfl fun c hc hfix => hf c hc fun a ha => hfix a ?_
    rwa [Nat.div_self h.pos_right, pow_one]
  · intro hord c hc hfix
    have h1 := h.natCard_zpowers_inf_centralizer
    rw [hord, Nat.div_self h.pos_left, Subgroup.card_eq_one] at h1
    refine (Subgroup.mem_bot.1 (h1 ▸ Subgroup.mem_inf.2 ⟨hc, ?_⟩) : c = 1)
    rw [Subgroup.mem_centralizer_iff]
    intro a ha
    have h2 := hfix a ha
    rw [mul_assoc, inv_mul_eq_iff_eq_mul] at h2
    exact h2

/-- For a split metacyclic group with faithful action, `f(G) = n` if and only if, for every
`k ≥ 1`, every sequence of length at least `kn + m - 1` contains `k` pairwise disjoint product-one
subsequences, each of length at most `n`. -/
theorem fInv_eq_iff (h : IsSplitMetacyclic m n lam x y) (hord : orderOf (lam : ZMod n) = m) :
    fInv G = n ↔ ∀ k : ℕ, 1 ≤ k → ∀ S : Multiset G, k * n + m - 1 ≤ S.card →
      HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ n) k S := by
  have := h.finite
  have hm := h.pos_left
  have hn := h.pos_right
  have hd : smallDavenport 1 G + 1 = n + m - 1 := by
    rw [h.smallDavenport_eq, davenportFormula_of_faithful hm hn hord 1 le_rfl]
    omega
  constructor
  · intro hf k _ S hS
    refine hasDisjoint_short_of_sLE_le_add hm (sLE_le_natCast_iff.2 fun U hU => ?_) hS
    obtain ⟨V, hVU, hV⟩ := exists_le_card_eq hU
    have hmem : fInv G ∈ {t : ℕ | 1 ≤ t ∧ ∀ S : Multiset G, S.card = smallDavenport 1 G + 1 →
        ∃ T ≤ S, IsProductOne T ∧ T.card ≤ t} := by
      refine Nat.sInf_mem ⟨smallDavenport 1 G + 1, by omega, fun S hS => ?_⟩
      obtain ⟨T, hTS, hT⟩ := exists_isProductOne_of_smallDavenport_lt (S := S) (by omega)
      exact ⟨T, hTS, hT, (Multiset.card_le_card hTS).trans hS.le⟩
    obtain ⟨T, hTV, hT, hTn⟩ := hmem.2 V (by omega)
    exact ⟨T, hTV.trans hVU, hT, hf ▸ hTn⟩
  · intro hS
    refine h.fInv_eq_of_sLE_le (sLE_le_natCast_iff.2 fun U hU => ?_)
    exact hasDisjoint_one.1 (hS 1 le_rfl U (by omega))

end IsSplitMetacyclic

/-! ### The holomorph of a group of prime order -/

section Holomorph

variable {N H : Type*} [Group N] [Group H] (φ : H →* MulAut N)

/-- The two factors of a semidirect product are complements of each other. -/
theorem isComplement'_range_inl_range_inr :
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

/-- `f(Hol(C)) = p`, where `C` is a group of prime order `p` and `Hol(C) = Aut(C) ⋉ C` with the
natural action. -/
theorem fInv_holomorph {C : Type*} [Group C] (hp : (Nat.card C).Prime) :
    fInv (C ⋊[MonoidHom.id (MulAut C)] MulAut C) = Nat.card C := by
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
  have : IsCyclic A := isCyclic_of_surjective _ (SemidirectProduct.inl.rangeRestrict_surjective)
  have : IsCyclic B := isCyclic_of_surjective _ (SemidirectProduct.inr.rangeRestrict_surjective)
  obtain ⟨x, y, lam, hy, hx, h⟩ :=
    exists_isSplitMetacyclic A B (isComplement'_range_inl_range_inr _)
  rw [← hAc] at hp ⊢
  refine h.fInv_eq_of_one_faithful_prime hp dvd_rfl (h.faithful_iff.1 ?_)
  rw [hx, hy]
  rintro _ ⟨σ, rfl⟩ hσ
  have h1 : σ⁻¹ = 1 := by
    ext a
    have h2 := congrArg SemidirectProduct.left (hσ (SemidirectProduct.inl a) ⟨a, rfl⟩)
    simpa using h2
  rw [inv_eq_one.1 h1, map_one]

end Holomorph

/-! ### An example which is not a Frobenius group -/

/-- `ord₇(3) = 6`. -/
theorem orderOf_three_zmod_seven : orderOf ((3 : ℤ) : ZMod 7) = 6 := by
  refine (orderOf_eq_iff (by norm_num)).2 ⟨by decide, ?_⟩
  decide

/-- `G(6,14,3) ≃ C₂ × Hol(C₇)`, where `Hol(C₇) = Aut(C₇) ⋉ C₇` with the natural action. -/
theorem nonempty_metacyclicGroup_six_fourteen_mulEquiv :
    Nonempty (MetacyclicGroup 6 14 3 ≃* Multiplicative (ZMod 2) ×
      (Multiplicative (ZMod 7) ⋊[MonoidHom.id (MulAut (Multiplicative (ZMod 7)))]
        MulAut (Multiplicative (ZMod 7)))) := by
  -- `σ⁻¹` is the automorphism `a ↦ a³` of `C₇`
  let u : (ZMod 7)ˣ := ⟨5, 3, by decide, by decide⟩
  let σ : MulAut (Multiplicative (ZMod 7)) :=
    (MulAutMultiplicative (ZMod 7)).symm (AddAut.mulLeft u)
  have hσ1 : σ⁻¹ (.ofAdd 1) = (.ofAdd 1) ^ 3 := by
    rw [MulAut.inv_apply, MulEquiv.symm_apply_eq]
    decide
  have hσ : orderOf σ = 6 := by
    refine (orderOf_eq_iff (by norm_num)).2 ⟨?_, fun k hk hk0 h1 => ?_⟩
    · ext b
      revert b
      decide
    · have h2 := DFunLike.congr_fun h1 (.ofAdd 1)
      revert h2
      interval_cases k <;> decide
  have : Finite (MulAut (Multiplicative (ZMod 7))) := inferInstance
  have hcard : Nat.card (MulAut (Multiplicative (ZMod 7))) = 6 := by
    rw [IsCyclic.card_mulAut, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
    decide
  have : Finite (Multiplicative (ZMod 7) ⋊[MonoidHom.id (MulAut (Multiplicative (ZMod 7)))]
      MulAut (Multiplicative (ZMod 7))) := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let x : Multiplicative (ZMod 2) ×
      (Multiplicative (ZMod 7) ⋊[MonoidHom.id (MulAut (Multiplicative (ZMod 7)))]
        MulAut (Multiplicative (ZMod 7))) := (1, SemidirectProduct.inr σ)
  let y : Multiplicative (ZMod 2) ×
      (Multiplicative (ZMod 7) ⋊[MonoidHom.id (MulAut (Multiplicative (ZMod 7)))]
        MulAut (Multiplicative (ZMod 7))) := (.ofAdd 1, SemidirectProduct.inl (.ofAdd 1))
  have hx : orderOf x = 6 := by
    rw [Prod.orderOf_mk, orderOf_one, Nat.lcm_one_left,
      orderOf_injective _ SemidirectProduct.inr_injective, hσ]
  have hy : orderOf y = 14 := by
    rw [Prod.orderOf_mk, orderOf_injective _ SemidirectProduct.inl_injective,
      orderOf_ofAdd_eq_addOrderOf, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one,
      ZMod.addOrderOf_one]
    norm_num
  have hdisj : Disjoint (Subgroup.zpowers y) (Subgroup.zpowers x) := by
    rw [Subgroup.disjoint_def]
    rintro _ ⟨j, rfl⟩ ⟨i, hi⟩
    -- the component of `y ^ j` in `Aut(C₇)` is trivial, that of `x ^ i` is `σ ^ i`
    have h1 : σ ^ i = 1 := by
      have h2 := congrArg (fun g => SemidirectProduct.rightHom g.2) hi
      simpa [x, y, ← map_zpow] using h2
    change x ^ i = y ^ j at hi
    change y ^ j = 1
    rw [← hi]
    refine Prod.ext (one_zpow i) ?_
    change (SemidirectProduct.inr σ : _ ⋊[MonoidHom.id _] _) ^ i = 1
    rw [← map_zpow, h1, map_one]
  have hcompl := Subgroup.isComplement'_of_card_mul_and_disjoint (by
    rw [Nat.card_zpowers, Nat.card_zpowers, hx, hy, Nat.card_prod, SemidirectProduct.card, hcard,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
      Fintype.card_multiplicative, ZMod.card, ZMod.card]) hdisj
  refine IsSplitMetacyclic.nonempty_mulEquiv (x := x) (y := y)
    ⟨by norm_num, by norm_num, hx, hy, ?_, hdisj.eq_bot, hcompl.sup_eq_top⟩
  refine Prod.ext (by decide) ?_
  have h1 := SemidirectProduct.inl_aut_inv
    (φ := MonoidHom.id (MulAut (Multiplicative (ZMod 7)))) σ (.ofAdd 1)
  rw [MonoidHom.id_apply, hσ1, map_pow, map_inv] at h1
  exact h1.symm

/-- For `G = G(6,14,3) ≃ C₂ × Hol(C₇)` one has `f(G) = 14`. -/
theorem fInv_metacyclicGroup_six_fourteen : fInv (MetacyclicGroup 6 14 3) = 14 :=
  (short_constants (by norm_num) (by norm_num) (by decide) (by norm_num : Nat.Prime 7) (by norm_num)
    orderOf_three_zmod_seven).1

/-- For `G = G(6,14,3) ≃ C₂ × Hol(C₇)` one has `𝖽ₖ(G) = 14k + 4` for every `k ≥ 1`. -/
theorem smallDavenport_metacyclicGroup_six_fourteen {k : ℕ} (hk : 1 ≤ k) :
    smallDavenport k (MetacyclicGroup 6 14 3) = 14 * k + 4 := by
  rw [davenportFormula_of_one_faithful_prime (by norm_num) (by norm_num) (by decide)
    (by norm_num : Nat.Prime 7) (by norm_num) orderOf_three_zmod_seven k hk]
  omega

end Davenport

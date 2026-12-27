/-
Copyright (c) 2026 Mattia Brescia. Released under the Apache 2.0 license (see the file LICENSE).
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Frobenius.Defs
public import Davenport.Metacyclic.Defs
import Davenport.Frobenius.Structure
import Davenport.Metacyclic.Quotients
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.Group

/-!
# Frobenius groups with kernel of prime order

The library describes the groups `Q = C_M ⋉ C_q` of Sections 4, 5 and 6 of the paper, with `q` prime
and faithful action, by means of the structure `Davenport.FrobeniusData Q M q`. This file shows that
nothing is lost and nothing is added: for `q` prime, a group `Q` admits such a structure if and only
if it is the split extension of a group of order `q` by a cyclic group of order `M` which acts
faithfully on it. Moreover, `Q` is determined by `q` and `M` up to isomorphism, and the kernel is
determined by `Q`.

## Main statements

* `Davenport.nonempty_frobeniusData_iff` : the groups with a `FrobeniusData Q M q` are those of type
  `(M, q, λ)` with `ord_q(λ) = M`.
* `Davenport.FrobeniusData.nonempty_mulEquiv` : two such groups with the same `M` and `q` are
  isomorphic.
* `Davenport.FrobeniusData.N_eq` : the kernel does not depend on the `FrobeniusData`.
-/

@[expose] public section

namespace Davenport

namespace FrobeniusData

variable {Q : Type*} [Group Q] {M q : ℕ}

/-- If `q` is prime, then `M > 0`, because `Q/N` embeds in the finite group `Aut(N)`. -/
theorem pos_of_prime (F : FrobeniusData Q M q) (hq : q.Prime) : 0 < M := by
  have := F.finite_N hq.pos
  have hf : Function.Injective fun i : ZMod M =>
      (MulAut.conjNormal (Function.surjInv F.cl_surjective i) : MulAut F.N) := by
    intro i j hij
    have h := (F.conjNormal_eq_iff hq).1 hij
    rwa [Function.surjInv_eq F.cl_surjective, Function.surjInv_eq F.cl_surjective] at h
  have hfin := Finite.of_injective _ hf
  refine Nat.pos_of_ne_zero ?_
  rintro rfl
  exact Infinite.not_finite (α := ℤ) hfin

/-- If `q` is prime, a group with a `FrobeniusData Q M q` has type `(M, q, λ)`, for some `λ` of
order `M` modulo `q`, and its kernel is the subgroup `⟨y⟩` of order `q`. -/
theorem exists_isSplitMetacyclic (F : FrobeniusData Q M q) (hq : q.Prime) :
    ∃ (x y : Q) (lam : ℤ), IsSplitMetacyclic M q lam x y ∧ orderOf (lam : ZMod q) = M ∧
      Subgroup.zpowers y = F.N := by
  have := F.finite (F.pos_of_prime hq) hq.pos
  have := F.isCyclic_N hq
  obtain ⟨c, -, hcM, hC⟩ := F.exists_isComplement'
  obtain ⟨x, y, lam, hy, hx, h⟩ := Davenport.exists_isSplitMetacyclic F.N _ hC
  rw [Nat.card_zpowers, hcM, F.natCard_N] at h
  refine ⟨x, y, lam, h, h.orderOf_eq_of_faithful dvd_rfl fun g hg hcomm => ?_, hy⟩
  -- an element of the complement which commutes with `y` belongs to `N`, and so it is trivial
  have hy1 : y ≠ 1 := by
    rintro rfl
    exact hq.one_lt.ne (orderOf_one.symm.trans h.orderOf_y)
  have hyN : y ∈ F.N := hy ▸ Subgroup.mem_zpowers y
  refine Subgroup.disjoint_def.1 hC.disjoint (F.mem_ker_of_commute y hyN hy1 g ?_) (hx ▸ hg)
  have h1 := hcomm y (by rw [Nat.div_self hq.pos, pow_one]; exact Subgroup.mem_zpowers y)
  calc g * y = g * (g⁻¹ * y * g) := by rw [h1]
    _ = y * g := by group

/-- The kernel is determined by the group: for `q` prime, two `FrobeniusData Q M q` have the same
kernel. -/
theorem N_eq (F F' : FrobeniusData Q M q) (hq : q.Prime) : F.N = F'.N := by
  have hM := F.pos_of_prime hq
  have key : ∀ F F' : FrobeniusData Q M q, F'.N ≤ F.N := by
    intro F F' g hg
    -- the class of `g` has order dividing both `q` and `M`
    have h1 : q • F.cl g = 0 := by
      have h := pow_card_eq_one' (x := (⟨g, hg⟩ : F'.N))
      rw [F'.natCard_N] at h
      rw [← F.cl_pow, show g ^ q = 1 from congrArg Subtype.val h, F.cl_one]
    have h2 : Nat.Coprime q M := by
      refine (Nat.Prime.coprime_iff_not_dvd hq).2 fun h => ?_
      have h4 := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) (F.dvd_sub_one hM hq)
      have h5 := Nat.le_of_dvd hM h
      have h6 := hq.pos
      omega
    rw [F.mem_N_iff, ← AddMonoid.addOrderOf_eq_one_iff]
    exact Nat.eq_one_of_dvd_coprimes h2 (addOrderOf_dvd_of_nsmul_eq_zero h1)
      (by simpa using addOrderOf_dvd_natCard (F.cl g))
  exact le_antisymm (key F' F) (key F F')

end FrobeniusData

/-- For `q` prime, the groups `Q` with a `FrobeniusData Q M q` are exactly the groups `C_M ⋉ C_q`
with faithful action. -/
theorem nonempty_frobeniusData_iff {Q : Type*} [Group Q] {M q : ℕ} (hq : q.Prime) :
    Nonempty (FrobeniusData Q M q) ↔
      ∃ (x y : Q) (lam : ℤ), IsSplitMetacyclic M q lam x y ∧ orderOf (lam : ZMod q) = M := by
  constructor
  · rintro ⟨F⟩
    obtain ⟨x, y, lam, h, hlam, -⟩ := F.exists_isSplitMetacyclic hq
    exact ⟨x, y, lam, h, hlam⟩
  · rintro ⟨x, y, lam, h, hlam⟩
    exact ⟨h.frobeniusData hq hlam⟩

/-- Two groups of types `(M, q, λ)` and `(M, q, λ')`, where `q` is prime and `λ` and `λ'` have order
`M` modulo `q`, are isomorphic: `λ'` is a power of `λ` modulo `q`, because `𝔽_qˣ` is cyclic. -/
theorem IsSplitMetacyclic.nonempty_mulEquiv_of_prime {G G' : Type*} [Group G] [Group G'] {M q : ℕ}
    {lam lam' : ℤ} {x y : G} {x' y' : G'} (h : IsSplitMetacyclic M q lam x y)
    (h' : IsSplitMetacyclic M q lam' x' y') (hq : q.Prime) (hord : orderOf (lam : ZMod q) = M)
    (hord' : orderOf (lam' : ZMod q) = M) : Nonempty (G ≃* G') := by
  have : Fact q.Prime := ⟨hq⟩
  have hM : 0 < M := h.pos_left
  have : NeZero M := ⟨hM.ne'⟩
  have : Finite G := h.finite
  have hprim : IsPrimitiveRoot (lam : ZMod q) M := hord ▸ IsPrimitiveRoot.orderOf _
  have hprim' : IsPrimitiveRoot (lam' : ZMod q) M := hord' ▸ IsPrimitiveRoot.orderOf _
  -- `λ' = λ ^ j` with `j` coprime to `M`: replace `x` with `x ^ j`
  obtain ⟨j, -, hj⟩ := hprim.eq_pow_of_pow_eq_one hprim'.pow_eq_one
  have hcop : Nat.gcd M j = 1 := ((hprim.pow_iff_coprime hM j).1 (hj ▸ hprim')).symm
  have hxj : orderOf (x ^ j) = M := by rw [orderOf_pow, h.orderOf_x, hcop, Nat.div_one]
  have hz : Subgroup.zpowers (x ^ j) = Subgroup.zpowers x :=
    Subgroup.eq_of_le_of_card_ge
      (Subgroup.zpowers_le.2 (Subgroup.pow_mem _ (Subgroup.mem_zpowers x) j))
      (by rw [Nat.card_zpowers, Nat.card_zpowers, hxj, h.orderOf_x])
  have h2 : IsSplitMetacyclic M q lam' (x ^ j) y :=
    { pos_left := hM
      pos_right := hq.pos
      orderOf_x := hxj
      orderOf_y := h.orderOf_y
      conj_y := by
        have h3 := h.conj_zpow_y j 1
        rw [zpow_one, one_mul] at h3
        rw [h3, h.zpow_y_eq_zpow_iff, ← ZMod.intCast_eq_intCast_iff, Int.cast_pow, hj]
      inf_eq_bot := hz ▸ h.inf_eq_bot
      sup_eq_top := hz ▸ h.sup_eq_top }
  exact ⟨h2.mulEquiv.symm.trans h'.mulEquiv⟩

/-- For `q` prime, the group `Q = C_M ⋉ C_q` with faithful action is determined by `q` and `M` up to
isomorphism. -/
theorem FrobeniusData.nonempty_mulEquiv {Q Q' : Type*} [Group Q] [Group Q'] {M q : ℕ}
    (F : FrobeniusData Q M q) (F' : FrobeniusData Q' M q) (hq : q.Prime) : Nonempty (Q ≃* Q') := by
  obtain ⟨x, y, lam, h, hord, -⟩ := F.exists_isSplitMetacyclic hq
  obtain ⟨x', y', lam', h', hord', -⟩ := F'.exists_isSplitMetacyclic hq
  exact h.nonempty_mulEquiv_of_prime h' hq hord hord'

end Davenport

/-
Copyright (c) 2026 Mattia Brescia. Released under the Apache 2.0 license (see the file LICENSE).
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Frobenius.Class
public import Davenport.Invariants.MinimalProductOne
import Davenport.Frobenius.Structure
import Davenport.Sequences.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Minimal product-one sequences over Frobenius groups

After `cor:eta`, arXiv:2612.37532v1 observes that the invariants `f(G)`, `e(G)` and `𝖽(G) + 1` are
distinct for `G = Hol(C_p)`, where `p ≥ 5` is prime. The paper takes the inequality
`e(Hol(C_p)) ≥ p + 1` from Babu, Bera, Ghosh and Sury. Here it is proved by means of an explicit
sequence, which exists over every group `C_M ⋉ C_q` with `M ≥ 3`.

Let `x` be an element of order `M` whose class generates `Q/N`, and let `1 ≠ y ∈ N`. The sequence is

  `x^[M-1] · xy · xy⁻¹ · x⁻¹w`,

for a suitable `w ∈ N`: the inverse of a product of `x^[M-2] · xy · xy⁻¹`, different from `1`, from
`x y x⁻¹` and from `x y⁻¹ x⁻¹`.

## Main statements

* `Davenport.FrobeniusData.add_two_le_eInv` : `e(C_M ⋉ C_q) ≥ M + 2` if `q` is prime and `M ≥ 3`.
-/

@[expose] public section

namespace Davenport

namespace FrobeniusData

variable {Q : Type*} [Group Q] {M q : ℕ} (F : FrobeniusData Q M q)

include F in
/-- The sequence `x^[M-2] · xy · xy⁻¹` has length `M` and all its terms have the same class, but its
products are different from `1`: otherwise `y` would commute with a power `x^i ∉ N`. -/
theorem not_isProductOne_of_two {x y : Q} (hx : F.cl x = 1) (hxM : x ^ M = 1)
    (hy : y ∈ F.N) (hy1 : y ≠ 1) (hM : 2 ≤ M) :
    ¬ IsProductOne ((x * y) ::ₘ (x * y⁻¹) ::ₘ Multiset.replicate (M - 2) x) := by
  rw [isProductOne_cons_iff, mem_prodSet_cons]
  rintro ⟨l₁, l₂, h, h1⟩
  rw [← Multiset.coe_replicate, Multiset.coe_eq_coe, List.perm_replicate,
    List.append_eq_replicate_iff] at h
  obtain ⟨hlen, h2, h3⟩ := h
  rw [h2, h3, List.prod_replicate, List.prod_replicate, eq_inv_iff_mul_eq_one] at h1
  set i := l₁.length
  set j := l₂.length
  have h9 : x ^ (j + 1) = (x ^ (i + 1))⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← pow_add, show j + 1 + (i + 1) = M by omega, hxM]
  -- `y` commutes with `x ^ (i + 1)`
  have h8 : x ^ (i + 1) * y⁻¹ * (x ^ (i + 1))⁻¹ * y = 1 := by
    rw [← h1, ← h9, pow_succ x i, pow_succ x j]
    group
  have h9 : x ^ (i + 1) ∈ F.N := F.mem_ker_of_commute y hy hy1 _ (by
    have h10 : x ^ (i + 1) * y⁻¹ * (x ^ (i + 1))⁻¹ = y⁻¹ := eq_inv_of_mul_eq_one_left h8
    rw [mul_inv_eq_iff_eq_mul] at h10
    exact (Commute.inv_right_iff (a := x ^ (i + 1)) (b := y)).1 h10)
  rw [F.mem_N_iff, F.cl_pow, hx, nsmul_one, ZMod.natCast_eq_zero_iff] at h9
  have := Nat.le_of_dvd (by omega) h9
  omega

/-- The sequence `x^[M-1] · xy · xy⁻¹ · x⁻¹w`, where `y, w ∈ N ∖ {1}` and `w` is different from the
inverses of `(xy)x⁻¹` and `(xy⁻¹)x⁻¹`, has no proper product-one subsequences. Those whose classes
have sum zero have two terms, or are obtained by omitting `x⁻¹w` and one of the other terms. -/
theorem not_isProductOne_of_lt {x y w : Q} (hM : 2 ≤ M) (hx : F.cl x = 1) (hxM : x ^ M = 1)
    (hy : y ∈ F.N) (hy1 : y ≠ 1) (hw : w ∈ F.N) (hw1 : w ≠ 1) (h2 : x * y * x⁻¹ * w ≠ 1)
    (h3 : x * y⁻¹ * x⁻¹ * w ≠ 1) {T : Multiset Q}
    (hT : T < Multiset.replicate (M - 1) x + {x * y, x * y⁻¹, x⁻¹ * w}) : ¬ IsProductOne T := by
  intro h1
  have hy0 := F.mem_N_iff.1 hy
  have hw0 := F.mem_N_iff.1 hw
  obtain ⟨U, hU, V, hV, rfl⟩ := exists_eq_add_of_le_add hT.le
  obtain ⟨a, ha, rfl⟩ := Multiset.le_replicate_iff.1 hU
  -- `a + k ∈ {0, M}`, where `k` is the sum of the classes of the terms of `V`
  have key : ∀ k : ℕ, (V.map F.cl).sum = k → a + k < 2 * M → a + k = 0 ∨ a + k = M := by
    intro k hk hk2
    have h := F.cl_prod_eq h1.2
    rw [F.cl_one, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
      Multiset.sum_replicate, hx, nsmul_one, hk, ← Nat.cast_add, eq_comm,
      ZMod.natCast_eq_zero_iff] at h
    obtain ⟨c, hc⟩ := h
    have : c < 2 := by
      by_contra! hc2
      have := Nat.mul_le_mul_left M hc2
      omega
    interval_cases c <;> omega
  -- one term different from `x`
  have hone : ∀ z ∈ F.N, z ≠ 1 → ¬ IsProductOne (Multiset.replicate (M - 1) x + {x * z}) := by
    intro z hz hz1 h
    rw [add_comm, Multiset.singleton_add, isProductOne_cons_iff, prodSet_replicate,
      Set.mem_singleton_iff, inv_eq_iff_mul_eq_one, mul_eq_one_comm, ← mul_assoc, ← pow_succ,
      Nat.sub_add_cancel (by omega), hxM, one_mul] at h
    exact hz1 h
  have h1' : ((M - 1 : ℕ) : ZMod M) = -1 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
  rw [← Multiset.mem_powerset] at hV
  simp only [Multiset.insert_eq_cons, Multiset.powerset_cons, Multiset.powerset_zero,
    ← Multiset.cons_zero, Multiset.map_add, Multiset.map_cons, Multiset.map_zero,
    Multiset.mem_add, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hV
  rcases hV with ((rfl | rfl) | rfl | rfl) | (rfl | rfl) | rfl | rfl
  · obtain rfl : a = 0 := by have := key 0 (by simp) (by omega); omega
    exact h1.1 rfl
  · obtain rfl : a = 1 := by have := key (M - 1) (by simp [hx, hw0, h1']) (by omega); omega
    refine hw1 ?_
    rwa [Multiset.replicate_one, Multiset.cons_zero, Multiset.singleton_add,
      ← Multiset.insert_eq_cons, isProductOne_pair, mul_inv_cancel_left] at h1
  · obtain rfl : a = M - 1 := by have := key 1 (by simp [hx, hy0]) (by omega); omega
    exact hone _ (inv_mem hy) (inv_ne_one.2 hy1) h1
  · obtain rfl : a = 0 := by have := key 0 (by simp [hx, hy0, hw0]) (by omega); omega
    rw [Multiset.replicate_zero, zero_add, Multiset.cons_zero, ← Multiset.insert_eq_cons,
      isProductOne_pair, ← mul_assoc] at h1
    exact h3 h1
  · obtain rfl : a = M - 1 := by have := key 1 (by simp [hx, hy0]) (by omega); omega
    exact hone _ hy hy1 h1
  · obtain rfl : a = 0 := by have := key 0 (by simp [hx, hy0, hw0]) (by omega); omega
    rw [Multiset.replicate_zero, zero_add, Multiset.cons_zero, ← Multiset.insert_eq_cons,
      isProductOne_pair, ← mul_assoc] at h1
    exact h2 h1
  · obtain rfl : a = M - 2 := by
      have := key 2 (by simp [hx, hy0, one_add_one_eq_two]) (by omega)
      omega
    refine F.not_isProductOne_of_two hx hxM hy hy1 hM ?_
    rwa [Multiset.add_cons, Multiset.add_cons, add_zero] at h1
  · obtain rfl : a = M - 1 := by have := key 1 (by simp [hx, hy0, hw0]) (by omega); omega
    exact hT.ne rfl

include F in
/-- For `q` prime and `M ≥ 3`, there is a product-one sequence of length `M + 2` over `C_M ⋉ C_q`
without proper product-one subsequences. -/
theorem exists_isProductOne_card_eq (hq : q.Prime) (hM : 3 ≤ M) :
    ∃ S : Multiset Q, S.card = M + 2 ∧ IsProductOne S ∧ ∀ T < S, ¬ IsProductOne T := by
  obtain ⟨x, hx, hxo⟩ := F.exists_cl_eq_one
  obtain ⟨y, hy, hy1⟩ := F.exists_mem_N_ne_one hq
  have hxM : x ^ M = 1 := hxo ▸ pow_orderOf_eq_one x
  have hqM : M < q := by
    have h := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) (F.dvd_sub_one (by omega) hq)
    have := hq.pos
    omega
  -- `S = x^[M-1] · xy · xy⁻¹ · x⁻¹w`, where `w⁻¹` is the product of `x^r · xy · xy⁻¹ · x^j`
  have key : ∀ r j : ℕ, r + j + 2 = M → ∀ w : Q,
      w * (x ^ r * (x * y) * (x * y⁻¹) * x ^ j) = 1 → w ≠ 1 → x * y * x⁻¹ * w ≠ 1 →
      x * y⁻¹ * x⁻¹ * w ≠ 1 →
      ∃ S : Multiset Q, S.card = M + 2 ∧ IsProductOne S ∧ ∀ T < S, ¬ IsProductOne T := by
    intro r j hrj w hw hw1 h2 h3
    have hwN : w ∈ F.N := by
      have h := congrArg F.cl hw
      have hy0 := F.mem_N_iff.1 hy
      have h4 : ((r : ZMod M) + 1 + 1 + j) = 0 := by
        have : ((r + j + 2 : ℕ) : ZMod M) = 0 := by rw [hrj, ZMod.natCast_self]
        rw [← this]; push_cast; ring
      simp [hx, hy0] at h
      rw [F.mem_N_iff]
      simpa [h4] using h
    refine ⟨Multiset.replicate (M - 1) x + {x * y, x * y⁻¹, x⁻¹ * w}, ?_, ⟨?_, ?_⟩, fun T hT =>
      F.not_isProductOne_of_lt (by omega) hx hxM hy hy1 hwN hw1 h2 h3 hT⟩
    · simp; omega
    · simp
    · refine ⟨x :: (x⁻¹ * w) :: (List.replicate r x ++ (x * y) :: (x * y⁻¹) :: List.replicate j x),
        ?_, ?_⟩
      · rw [show M - 1 = 1 + (r + j) by omega, Multiset.replicate_add, Multiset.replicate_add]
        simp only [← Multiset.cons_coe, ← Multiset.coe_add, Multiset.coe_replicate,
          Multiset.insert_eq_cons, Multiset.replicate_one, ← Multiset.singleton_add]
        abel
      · rw [← hw]
        simp [mul_assoc]
  have hinv : ∀ i j : ℕ, i + j = M → x ^ j = (x ^ i)⁻¹ := fun i j h => by
    rw [eq_inv_iff_mul_eq_one, ← pow_add, add_comm, h, hxM]
  have hoy : orderOf y = q := by
    have h1 : (⟨y, hy⟩ : F.N) ≠ 1 := fun h => hy1 (congrArg Subtype.val h)
    have : Fact q.Prime := ⟨hq⟩
    rw [← F.natCard_N, ← orderOf_eq_card_of_forall_mem_zpowers
      (fun g => mem_zpowers_of_prime_card F.natCard_N h1), Subgroup.orderOf_mk]
  -- in terms of the conjugation `φ` by `x`, the product is `φ (y φ(y)⁻¹)` for `r = 0`, and
  -- `φ² (y φ(y)⁻¹)` for `r = 1`
  let φ : MulAut Q := MulAut.conj x
  have hφ : ∀ g, x * g * x⁻¹ = φ g := fun g => (MulAut.conj_apply x g).symm
  have hφy : φ y ≠ y := by
    intro h
    have h2 : x * y = y * x := mul_inv_eq_iff_eq_mul.1 ((hφ y).trans h)
    have h3 := F.mem_N_iff.1 (F.mem_ker_of_commute y hy hy1 x h2)
    rw [hx] at h3
    have : Nontrivial (ZMod M) := ZMod.nontrivial_iff.2 (by omega)
    exact one_ne_zero h3
  by_cases h : φ y = y ^ 2
  · have hsmall : ∀ k : ℕ, 0 < k → k < q → y ^ k ≠ 1 := fun k hk hk5 h => by
      have h1 := Nat.le_of_dvd hk (hoy ▸ orderOf_dvd_of_pow_eq_one h)
      omega
    have h4 : q ≠ 4 := by rintro rfl; exact absurd hq (by norm_num)
    have h6 : y ^ 6 ≠ 1 := fun h => by
      have h1 := (hq.dvd_mul (m := 2) (n := 3)).1 (hoy ▸ orderOf_dvd_of_pow_eq_one h)
      rcases h1 with h1 | h1 <;> · have := Nat.le_of_dvd (by norm_num) h1; omega
    refine key 1 (M - 3) (by omega) (y ^ 4) ?_ (hsmall 4 (by omega) (by omega)) ?_ ?_
    · have h1 : φ (φ (y * (φ y)⁻¹)) = (y ^ 4)⁻¹ := by
        rw [h, show y * (y ^ 2)⁻¹ = y⁻¹ by group, map_inv, h, map_inv, map_pow, h, ← pow_mul]
      rw [hinv 3 (M - 3) (by omega), ← inv_inv (y ^ 4), ← h1, inv_mul_eq_one]
      simp [φ, pow_succ, mul_assoc]
    · rw [hφ, h, ← pow_add]
      exact h6
    · rw [hφ, map_inv, h, show (y ^ 2)⁻¹ * y ^ 4 = y ^ 2 by group]
      exact hsmall 2 (by omega) (by omega)
  · refine key 0 (M - 2) (by omega) (φ (y * (φ y)⁻¹))⁻¹ ?_ ?_ ?_ ?_
    · rw [hinv 2 (M - 2) (by omega), inv_mul_eq_one]
      simp [φ, pow_succ, mul_assoc]
    · rw [inv_ne_one, map_ne_one_iff φ φ.injective, Ne, mul_inv_eq_one]
      exact hφy.symm
    · rw [hφ, ← map_inv, ← map_mul, map_ne_one_iff φ φ.injective, mul_inv_rev, inv_inv,
        ← mul_assoc, Ne, mul_inv_eq_one, mul_eq_left]
      rwa [← Ne, map_ne_one_iff φ φ.injective]
    · rw [hφ, ← map_inv, ← map_mul, map_ne_one_iff φ φ.injective, mul_inv_rev, inv_inv,
        Ne, inv_mul_eq_one, eq_mul_inv_iff_mul_eq, ← pow_two]
      exact fun h1 => h h1.symm

include F in
/-- `e(C_M ⋉ C_q) ≥ M + 2` for `q` prime and `M ≥ 3`. -/
theorem add_two_le_eInv (hq : q.Prime) (hM : 3 ≤ M) : M + 2 ≤ eInv Q := by
  have := F.finite (by omega) hq.pos
  obtain ⟨S, hS, h1, hmin⟩ := F.exists_isProductOne_card_eq hq hM
  exact hS ▸ card_le_eInv h1 hmin

end FrobeniusData

end Davenport

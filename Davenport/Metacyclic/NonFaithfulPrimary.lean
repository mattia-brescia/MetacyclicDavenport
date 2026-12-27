/-
Copyright (c) 2026 Mattia Brescia. Released under the Apache 2.0 license (see the file LICENSE).
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Invariants.Defs
public import Davenport.Metacyclic.Coordinate
public import Davenport.Metacyclic.Defs
public import Mathlib.GroupTheory.PGroup
import Davenport.Invariants.Cyclic
import Davenport.Metacyclic.NonFaithful
import Davenport.Metacyclic.Primary
import Davenport.Metacyclic.Quotients
import Davenport.Metacyclic.Reductions
import Davenport.Primary.OrderedDavenport
import Davenport.Transfer.ShortPacking
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Torsor.Defs

/-!
# Actions which are not faithful on a cyclic group of prime power order

This file covers `app:cor:primary-nonfaithful` (Section 9 of arXiv:2612.37532v1). Let
`G = G(m,p^b,λ) = NC`, where `p` is a prime and `b ≥ 1`. Then `𝖽ₖ(G) = kp^b + m - 2` for every
`k ≥ 1` if and only if `m ≤ p^b` and `C_C(N)` is a `p`-group, and in this case
`D_ord(G) = p^b + m - 1`.

The conditions are sufficient by `pp:thm:primary` and `pp:thm:ordinary`. They are necessary by two
lower bounds: `𝖽₂(G) ≥ 2m + p^b - 2`, and `𝖽(G) ≥ qp^b + m/q - 2` for every prime divisor `q ≠ p` of
`|C_C(N)|`.

## Main statements

* `Davenport.IsSplitMetacyclic.mul_add_div_le_smallDavenport_one` : `𝖽(G) ≥ qn + m/q - 2` if the
  prime `q` divides `|C_C(N)|` and does not divide `n`.
* `Davenport.IsSplitMetacyclic.forall_smallDavenport_eq_iff_of_prime_pow` and
  `Davenport.IsSplitMetacyclic.orderedDavenport_eq_of_isPGroup` : `app:cor:primary-nonfaithful` for
  every group of type `(m, p^b, λ)`.
* `Davenport.bass_multiwise_prime_pow_iff` : `app:cor:primary-nonfaithful`.
-/

@[expose] public section

namespace Davenport

namespace IsSplitMetacyclic

variable {G : Type*} [Group G] {m n : ℕ} {lam : ℤ} {x y : G}

/-! ### The lower bound given by a central subgroup of order prime to `n` -/

/-- If the prime `q` divides `|C_C(N)|`, then `q ∣ m` and `x^{m/q}`, an element of order `q`,
centralizes `N`. -/
theorem commute_pow_div_of_dvd_natCard (h : IsSplitMetacyclic m n lam x y) {q : ℕ}
    (hqK : q ∣ Nat.card (Subgroup.zpowers x ⊓ Subgroup.centralizer (Subgroup.zpowers y : Set G) :
      Subgroup G)) : q ∣ m ∧ Commute (x ^ (m / q)) y := by
  rw [h.natCard_zpowers_inf_centralizer] at hqK
  obtain ⟨c, hc⟩ := pow_modEq_one_iff_orderOf_dvd.1 h.pow_modEq_one
  have hd : 0 < orderOf (lam : ZMod n) := Nat.pos_of_mul_pos_right (hc ▸ h.pos_left)
  rw [hc, Nat.mul_div_cancel_left _ hd] at hqK
  obtain ⟨e, rfl⟩ := hqK
  have hq : 0 < q :=
    Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_left (hc ▸ h.pos_left : 0 < _ * (q * e)))
  have hm : m = q * (orderOf (lam : ZMod n) * e) := by rw [hc]; ring
  have hdiv : m / q = orderOf (lam : ZMod n) * e := by
    conv_lhs => rw [hm]
    exact Nat.mul_div_cancel_left _ hq
  refine ⟨⟨_, hm⟩, ?_⟩
  have h1 : x ^ (m / q) ∈
      Subgroup.zpowers x ⊓ Subgroup.centralizer (Subgroup.zpowers y : Set G) := by
    rw [h.zpowers_inf_centralizer, hdiv, pow_mul]
    exact Subgroup.npow_mem_zpowers _ e
  exact (Subgroup.mem_centralizer_iff.1 h1.2 y (Subgroup.mem_zpowers y)).symm

/-- Let `q` be a prime divisor of `|C_C(N)|` not dividing `n`, and let `H` be the subgroup of order
`q` of `C_C(N)`. Then `NH` is a normal cyclic subgroup of order `qn` and `G/NH` is cyclic of order
`m/q`, so that `𝖽(G) ≥ qn + m/q - 2`. -/
theorem mul_add_div_le_smallDavenport_one (h : IsSplitMetacyclic m n lam x y) {q : ℕ}
    (hq : q.Prime)
    (hqK : q ∣ Nat.card (Subgroup.zpowers x ⊓ Subgroup.centralizer (Subgroup.zpowers y : Set G) :
      Subgroup G)) (hqn : ¬ q ∣ n) : q * n + m / q - 2 ≤ smallDavenport 1 G := by
  obtain ⟨hqm, hcomm⟩ := h.commute_pow_div_of_dvd_natCard hqK
  have hdvd : m / q ∣ m := Nat.div_dvd_of_dvd hqm
  have hpos : 0 < m / q := Nat.div_pos (Nat.le_of_dvd h.pos_left hqm) hq.pos
  have := h.finite
  -- `NH = ⟨x^{m/q}, y⟩`, and `x^{m/q}y` has order `qn`
  have := h.normal_coordSubgroup hdvd (one_dvd n) (by simp)
  have hx : orderOf (x ^ (m / q)) = q := by
    rw [orderOf_pow_of_dvd hpos.ne' (h.orderOf_x ▸ hdvd), h.orderOf_x,
      Nat.div_div_self hqm h.pos_left.ne']
  have hxy : orderOf (x ^ (m / q) * y) = q * n := by
    rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime, hx, h.orderOf_y]
    rw [hx, h.orderOf_y]
    exact (Nat.Prime.coprime_iff_not_dvd hq).2 hqn
  have hmem : x ^ (m / q) * y ∈ coordSubgroup x y (m / q) 1 :=
    mul_mem (pow_left_mem_coordSubgroup x y _ 1)
      (by simpa using pow_right_mem_coordSubgroup x y (m / q) 1)
  have h1 := mul_orderOf_sub_one_le_smallDavenport le_rfl
    (⟨x ^ (m / q) * y, hmem⟩ : coordSubgroup x y (m / q) 1)
  rw [Subgroup.orderOf_mk, hxy, one_mul] at h1
  -- the image of `x` generates the quotient
  have h2 := mul_orderOf_sub_one_le_smallDavenport le_rfl
    (QuotientGroup.mk' (coordSubgroup x y (m / q) 1) x)
  rw [(h.quotient_type hdvd (one_dvd n)).orderOf_x, one_mul] at h2
  have h3 := smallDavenport_add_smallDavenport_quotient_le (coordSubgroup x y (m / q) 1) le_rfl
  have : 0 < q * n := Nat.mul_pos hq.pos h.pos_right
  omega

/-! ### The corollary -/

variable {p b : ℕ}

/-- `app:cor:primary-nonfaithful`, the second condition in (2) is necessary: if
`𝖽(G) = p^b + m - 2` and `m ≤ p^b`, then `C_C(N)` is a `p`-group. -/
theorem isPGroup_of_smallDavenport_one_eq (h : IsSplitMetacyclic m (p ^ b) lam x y)
    (hp : p.Prime) (h1 : smallDavenport 1 G = p ^ b + m - 2) (hle : m ≤ p ^ b) :
    IsPGroup p (Subgroup.zpowers x ⊓ Subgroup.centralizer (Subgroup.zpowers y : Set G) :
      Subgroup G) := by
  have := h.finite
  refine IsPGroup.of_card (Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' ?_)
  intro q hq hqK
  by_contra hqp
  have hqn : ¬ q ∣ p ^ b := fun h2 =>
    hqp ((Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow h2))
  have h2 := h.mul_add_div_le_smallDavenport_one hq hqK hqn
  -- `qp^b + m/q ≤ p^b + m` contradicts `m ≤ p^b`
  obtain ⟨m', rfl⟩ := (h.commute_pow_div_of_dvd_natCard hqK).1
  have hm' : 0 < m' := Nat.pos_of_mul_pos_left h.pos_left
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 2 := ⟨q - 2, by have := hq.two_le; omega⟩
  rw [Nat.mul_div_cancel_left _ hq.pos, h1] at h2
  have h3 : (r + 2) * p ^ b = (r + 1) * p ^ b + p ^ b := by ring
  have h4 : (r + 2) * m' = (r + 1) * m' + m' := by ring
  have h5 : (r + 1) * m' < (r + 1) * p ^ b :=
    Nat.mul_lt_mul_of_pos_left (by rw [h4] at hle; nlinarith) (Nat.succ_pos r)
  omega

/-- **`app:cor:primary-nonfaithful`**, for every group `G = NC` of type `(m, p^b, λ)`, where `p` is
a prime and `b ≥ 1`: the formula `𝖽ₖ(G) = kp^b + m - 2` holds for every `k ≥ 1` if and only if
`m ≤ p^b` and `C_C(N)` is a `p`-group. -/
theorem forall_smallDavenport_eq_iff_of_prime_pow (h : IsSplitMetacyclic m (p ^ b) lam x y)
    (hp : p.Prime) (hb : 1 ≤ b) :
    (∀ k : ℕ, 1 ≤ k → smallDavenport k G = k * p ^ b + m - 2) ↔
      m ≤ p ^ b ∧ IsPGroup p (Subgroup.zpowers x ⊓
        Subgroup.centralizer (Subgroup.zpowers y : Set G) : Subgroup G) := by
  constructor
  · intro h1
    have hle := h.le_of_smallDavenport_two_eq (h1 2 one_le_two)
    exact ⟨hle, h.isPGroup_of_smallDavenport_one_eq hp (by simpa using h1 1 le_rfl) hle⟩
  · rintro ⟨hle, hK⟩ k hk
    exact h.smallDavenport_eq_of_isPGroup hp hb hle hK hk

/-- **`app:cor:primary-nonfaithful`**, last assertion, for every group `G = NC` of type
`(m, p^b, λ)`: if `C_C(N)` is a `p`-group, then `D_ord(G) = p^b + m - 1`. The condition `m ≤ p^b` is
not needed here. -/
theorem orderedDavenport_eq_of_isPGroup (h : IsSplitMetacyclic m (p ^ b) lam x y)
    (hp : p.Prime) (hb : 1 ≤ b) (hK : IsPGroup p (Subgroup.zpowers x ⊓
      Subgroup.centralizer (Subgroup.zpowers y : Set G) : Subgroup G)) :
    orderedDavenport G = p ^ b + m - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, rfl⟩ := h.exists_eq_orderOf_mul_pow hp hb hK
  exact h.orderedDavenport_eq_of_primary rfl

end IsSplitMetacyclic

/-- **`app:cor:primary-nonfaithful`**. Let `G = G(m,p^b,λ)`, where `p` is a prime and `b ≥ 1`. The
following conditions are equivalent:

1. `𝖽ₖ(G) = kp^b + m - 2` for every `k ≥ 1`;
2. `m ≤ p^b` and `C_C(N)` is a `p`-group.

Moreover, if these conditions are satisfied, then `D_ord(G) = p^b + m - 1`. -/
theorem bass_multiwise_prime_pow_iff {m p b : ℕ} {lam : ℤ} (hm : 0 < m) (hp : p.Prime)
    (hb : 1 ≤ b) (hlam : lam ^ m ≡ 1 [ZMOD (p ^ b : ℕ)]) :
    ((∀ k : ℕ, 1 ≤ k → smallDavenport k (MetacyclicGroup m (p ^ b) lam) = k * p ^ b + m - 2) ↔
      m ≤ p ^ b ∧ IsPGroup p
        (Subgroup.zpowers (PresentedGroup.of 0 : MetacyclicGroup m (p ^ b) lam) ⊓
          Subgroup.centralizer
            (Subgroup.zpowers (PresentedGroup.of 1 : MetacyclicGroup m (p ^ b) lam)) :
              Subgroup (MetacyclicGroup m (p ^ b) lam))) ∧
    (m ≤ p ^ b ∧ IsPGroup p
        (Subgroup.zpowers (PresentedGroup.of 0 : MetacyclicGroup m (p ^ b) lam) ⊓
          Subgroup.centralizer
            (Subgroup.zpowers (PresentedGroup.of 1 : MetacyclicGroup m (p ^ b) lam)) :
              Subgroup (MetacyclicGroup m (p ^ b) lam)) →
      orderedDavenport (MetacyclicGroup m (p ^ b) lam) = p ^ b + m - 1) :=
  have h := isSplitMetacyclic_metacyclicGroup hm (pow_pos hp.pos b) hlam
  ⟨h.forall_smallDavenport_eq_iff_of_prime_pow hp hb,
    fun hK => h.orderedDavenport_eq_of_isPGroup hp hb hK.2⟩

end Davenport

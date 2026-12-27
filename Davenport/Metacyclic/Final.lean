/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Metacyclic.Coordinate
public import Davenport.Metacyclic.Formula
import Davenport.Frobenius.LocalInput
import Davenport.Frobenius.Reduced
import Davenport.Invariants.Basic
import Davenport.Metacyclic.LowerBound
import Davenport.Metacyclic.Primary
import Davenport.Metacyclic.Quotients
import Davenport.Metacyclic.Reductions
import Davenport.Metacyclic.Transfer
import Davenport.Transfer.LargeCofactor
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-!
# The remaining faithful actions and the main theorem

This file covers Section 8 of arXiv:2612.37532v1: `cl:lem:centralizer`, `cl:lem:large-cofactor` and
`thm:main`, in terms of types.

Let `G = G(m,n,λ)` with faithful action, let `p` be a prime divisor of `n`, and put
`d = ord_p(λ)`, `A = n/p`, `b = m/d`. With the notation of the paper, `U_p = ⟨y^{n/p}⟩`,
`L = ⟨x^d, y⟩` and `W = ⟨x^d, y^p⟩`. The proof of `cl:lem:centralizer` is simplified in two points.

* The groups `L/U_p` and `W` have the same type `(m/d, n/p, λ^d)`. Hence they are isomorphic, and
  the constants of `L/U_p` are given by `tr:lem:normal`, without a further induction.
* The inequality `b < A` is proved by counting: the powers of `λ^d` are `b` distinct units modulo
  `n`, all congruent to `1` modulo `p`; there are `n/p` residues modulo `n` congruent to `1` modulo
  `p`, and one of them is divisible by another prime divisor of `n`.

## Main statements

* `Davenport.div_orderOf_lt_div` : the inequality `b < A` of `cl:lem:centralizer`.
* `Davenport.smallDavenport_quotient_zpowers` : the constants of `L/U_p`, from `cl:lem:centralizer`.
* `Davenport.davenportFormula_of_large_cofactor` : `cl:lem:large-cofactor`.
* `Davenport.davenportFormula_of_faithful` : `thm:main`.
-/

@[expose] public section

namespace Davenport

/-! ### The inequality `b < A` -/

/-- If `n` is not a prime power, every prime divisor `p` of `n` is accompanied by another one. -/
theorem exists_prime_ne_dvd_of_not_isPrimePow {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n)
    (hpp : ¬ IsPrimePow n) : ∃ r : ℕ, r.Prime ∧ r ∣ n ∧ r ≠ p := by
  by_contra! h
  exact hpp (isPrimePow_iff_unique_prime_dvd.2 ⟨p, ⟨hp, hpn⟩, fun r hr => h r hr.1 hr.2⟩)

/-- If `p` is the least prime divisor of `n` and `n` is not a prime power, then `p < n/p`. -/
theorem lt_div_of_not_isPrimePow {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hpn : p ∣ n)
    (hmin : ∀ q : ℕ, q.Prime → q ∣ n → p ≤ q) (hpp : ¬ IsPrimePow n) : p < n / p := by
  obtain ⟨r, hr, hrn, hrp⟩ := exists_prime_ne_dvd_of_not_isPrimePow hp hpn hpp
  have h1 : r ∣ n / p := by
    rw [← Nat.mul_div_cancel' hpn] at hrn
    exact (hr.dvd_mul.1 hrn).resolve_left fun h => hrp ((Nat.prime_dvd_prime_iff_eq hr hp).1 h)
  have h2 : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hpn) hp.pos
  exact (lt_of_le_of_ne (hmin r hr hrn) hrp.symm).trans_le (Nat.le_of_dvd h2 h1)

/-- The residues modulo `n` which are divisible by `p` form a subgroup of order `n/p`. -/
theorem natCard_ker_castHom {n p : ℕ} (hp : 0 < p) (hpn : p ∣ n) :
    Nat.card (ZMod.castHom hpn (ZMod p)).toAddMonoidHom.ker = n / p := by
  have h1 := (ZMod.castHom hpn (ZMod p)).toAddMonoidHom.ker.card_mul_index
  have h2 : (ZMod.castHom hpn (ZMod p)).toAddMonoidHom.range = ⊤ :=
    AddMonoidHom.range_eq_top.2 (ZMod.ringHom_surjective (ZMod.castHom hpn (ZMod p)))
  rw [AddSubgroup.index_ker, h2, AddSubgroup.card_top, Nat.card_zmod, Nat.card_zmod] at h1
  exact (Nat.div_eq_of_eq_mul_left hp h1.symm).symm

/-- The bound `b < A` of `cl:lem:centralizer`: if `n` is not a prime power, `p ∣ n` is prime and
`d = ord_p(λ)`, then `m/d < n/p`. -/
theorem div_orderOf_lt_div {m n p : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hord : orderOf (lam : ZMod n) = m) (hp : p.Prime) (hpn : p ∣ n) (hpp : ¬ IsPrimePow n) :
    m / orderOf (lam : ZMod p) < n / p := by
  obtain ⟨r, hr, hrn, hrp⟩ := exists_prime_ne_dvd_of_not_isPrimePow hp hpn hpp
  have : NeZero n := ⟨hn.ne'⟩
  have : Fact r.Prime := ⟨hr⟩
  set f : ZMod n →+* ZMod p := ZMod.castHom hpn (ZMod p)
  set d := orderOf (lam : ZMod p) with hd
  obtain ⟨b, hb⟩ : d ∣ m := by rw [hd, ← hord]; exact orderOf_dvd_of_dvd hpn
  have hd0 : 0 < d := Nat.pos_of_mul_pos_right (hb ▸ hm)
  -- the `b` residues `λ^{dj} - 1` lie in the kernel of the reduction modulo `p`
  have hmem : ∀ j : ℕ, (lam : ZMod n) ^ (d * j) - 1 ∈ f.toAddMonoidHom.ker := fun j => by
    have h1 : (lam : ZMod p) ^ d = 1 := pow_orderOf_eq_one _
    simp [AddMonoidHom.mem_ker, pow_mul, h1]
  let g : Fin b → f.toAddMonoidHom.ker := fun j => ⟨(lam : ZMod n) ^ (d * j) - 1, hmem j⟩
  have hg : Function.Injective g := by
    intro i j hij
    have h1 : (lam : ZMod n) ^ (d * i) = (lam : ZMod n) ^ (d * j) := by
      simpa [g] using congrArg Subtype.val hij
    have h2 := pow_injOn_Iio_orderOf (x := (lam : ZMod n))
      (by rw [hord, hb]; exact Nat.mul_lt_mul_of_pos_left i.isLt hd0)
      (by rw [hord, hb]; exact Nat.mul_lt_mul_of_pos_left j.isLt hd0) h1
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hd0 h2)
  -- a residue congruent to `1` modulo `p` and to `0` modulo `r` gives an element not of this form
  have hg' : ¬ Function.Surjective g := by
    intro hsurj
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp hr).2 hrp.symm)
    have hz : ((v * r - 1 : ℤ) : ZMod n) ∈ f.toAddMonoidHom.ker := by
      have h1 : v * r - 1 = -(u * p) := by linarith
      rw [AddMonoidHom.mem_ker, h1]
      simp
    obtain ⟨j, hj⟩ := hsurj ⟨_, hz⟩
    have h2 : (lam : ZMod n) ^ (d * j) = ((v * r : ℤ) : ZMod n) := by
      have := congrArg Subtype.val hj
      simpa [g] using this
    have h3 := congrArg (ZMod.castHom hrn (ZMod r)) h2
    rw [map_pow, map_intCast, map_intCast, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
      mul_zero] at h3
    have h4 : (lam : ZMod r) ^ m = 1 := by
      have := pow_modEq_one_iff_orderOf_dvd.2 ((orderOf_dvd_of_dvd (lam := lam) hrn).trans hord.dvd)
      rwa [← ZMod.intCast_eq_intCast_iff, Int.cast_pow, Int.cast_one] at this
    rw [eq_zero_of_pow_eq_zero h3, zero_pow hm.ne'] at h4
    exact zero_ne_one h4
  have h := Fintype.card_lt_of_injective_not_surjective g hg hg'
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, natCard_ker_castHom hp.pos hpn] at h
  rwa [hb, Nat.mul_div_cancel_left _ hd0]

/-! ### The subgroup `U_p` and the quotient `L/U_p` -/

section Centralizer

variable {G : Type*} [Group G]

/-- If `x^t = 1`, then `⟨x^t, y^s⟩ = ⟨y^s⟩`. -/
theorem coordSubgroup_eq_zpowers {x : G} (y : G) {t : ℕ} (s : ℕ) (hx : x ^ t = 1) :
    coordSubgroup x y t s = Subgroup.zpowers (y ^ s) := by
  rw [coordSubgroup, hx, Subgroup.closure_insert_one, Subgroup.zpowers_eq_closure]

/-- Quotients by equal normal subgroups have the same constants. -/
theorem smallDavenport_quotient_congr {A B : Subgroup G} [A.Normal] [B.Normal] (h : A = B)
    (j : ℕ) : smallDavenport j (G ⧸ A) = smallDavenport j (G ⧸ B) :=
  smallDavenport_congr (QuotientGroup.quotientMulEquivOfEq h) j

variable {x y : G} {m n p d : ℕ} {lam : ℤ}

/-- The subgroup `⟨y^s⟩` of `N = ⟨y⟩` is normal in `G`. -/
theorem IsSplitMetacyclic.normal_zpowers_pow (h : IsSplitMetacyclic m n lam x y) {s : ℕ}
    (hs : s ∣ n) : (Subgroup.zpowers (y ^ s)).Normal := by
  have hx : x ^ m = 1 := by rw [← h.orderOf_x, pow_orderOf_eq_one]
  rw [← coordSubgroup_eq_zpowers y s hx]
  exact h.normal_coordSubgroup dvd_rfl hs
    (modEq_one_iff_dvd_sub_one.1 (h.pow_modEq_one.of_dvd (Int.natCast_dvd_natCast.2 hs)))

/-- The quotient of `L = ⟨x^d, y⟩` by `⟨y^s⟩` has type `(m/d, s, λ^d)`. -/
theorem IsSplitMetacyclic.smallDavenport_quotient_zpowers_eq (h : IsSplitMetacyclic m n lam x y)
    {s : ℕ} (hd : d ∣ m) (hs : s ∣ n) [(Subgroup.zpowers (y ^ s)).Normal] (j : ℕ) :
    smallDavenport j
        (coordSubgroup x y d 1 ⧸ (Subgroup.zpowers (y ^ s)).subgroupOf (coordSubgroup x y d 1)) =
      smallDavenport j (MetacyclicGroup (m / d) s (lam ^ d)) := by
  have hL := h.coordSubgroup_type hd (one_dvd n)
  rw [Nat.div_one] at hL
  set x' : coordSubgroup x y d 1 := ⟨x ^ d, pow_left_mem_coordSubgroup x y d 1⟩
  set y' : coordSubgroup x y d 1 := ⟨y ^ 1, pow_right_mem_coordSubgroup x y d 1⟩ with hy'
  have hx' : x' ^ (m / d) = 1 := by rw [← hL.orderOf_x, pow_orderOf_eq_one]
  have hZ : (Subgroup.zpowers (y ^ s)).subgroupOf (coordSubgroup x y d 1) =
      coordSubgroup x' y' (m / d) s := by
    rw [coordSubgroup_eq_zpowers y' s hx']
    ext g
    simp [Subgroup.mem_subgroupOf, Subgroup.mem_zpowers_iff, Subtype.ext_iff, hy']
  have : (coordSubgroup x' y' (m / d) s).Normal := hZ ▸ inferInstance
  rw [smallDavenport_quotient_congr hZ, (hL.quotient_type dvd_rfl hs).smallDavenport_eq]

/-- `cl:lem:centralizer`, third formula: `𝖽ⱼ(L/U_p) = jA + b - 2`, where `U_p = ⟨y^{n/p}⟩`,
`L = ⟨x^d, y⟩`, `d = ord_p(λ)`, `A = n/p` and `b = m/d`. Indeed, `L/U_p` has the same type as
`W = ⟨x^d, y^p⟩`. -/
theorem smallDavenport_quotient_zpowers (h : IsSplitMetacyclic m n lam x y)
    (hord : orderOf (lam : ZMod n) = m) (hind : InductiveHypothesis m n) (hp : p.Prime)
    (hpn : p ∣ n) (hdp : orderOf (lam : ZMod p) = d)
    [(Subgroup.zpowers (y ^ (n / p))).Normal] {j : ℕ} (hj : 1 ≤ j) :
    smallDavenport j (coordSubgroup x y d 1 ⧸
        (Subgroup.zpowers (y ^ (n / p))).subgroupOf (coordSubgroup x y d 1)) =
      j * (n / p) + m / d - 2 := by
  have hdm : d ∣ m := by rw [← hdp, ← hord]; exact orderOf_dvd_of_dvd hpn
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdm h.pos_left
  rw [h.smallDavenport_quotient_zpowers_eq hdm (Nat.div_dvd_of_dvd hpn)]
  exact davenportFormula_coordSubgroup h.pos_left h.pos_right hord hind hdm hpn
    (hp.one_lt.trans_le (Nat.le_mul_of_pos_left p hd0))
    (modEq_one_iff_dvd_sub_one.1 (pow_modEq_one_of_orderOf_eq hdp)) j hj

end Centralizer

/-! ### Large cofactor -/

/-- `cl:lem:large-cofactor`. -/
theorem davenportFormula_of_large_cofactor {m n p : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hord : orderOf (lam : ZMod n) = m) (hind : InductiveHypothesis m n) (hp : p.Prime)
    (hpn : p ∣ n) (hmin : ∀ q : ℕ, q.Prime → q ∣ n → p ≤ q) (hpp : ¬ IsPrimePow n)
    (hd : 2 ≤ orderOf (lam : ZMod p)) (hpd : 4 * orderOf (lam : ZMod p) + 1 ≤ p) :
    DavenportFormula m n lam := by
  intro k hk
  have h := isSplitMetacyclic_metacyclicGroup hm hn (pow_modEq_one_of_orderOf_eq hord)
  have := h.finite
  have hbA := div_orderOf_lt_div hm hn hord hp hpn hpp
  have hdm : orderOf (lam : ZMod p) ∣ m := (orderOf_dvd_of_dvd hpn).trans hord.dvd
  have hZL := h.centralizer_zpowers_pow hpn
  obtain ⟨d, hdp⟩ : ∃ d, orderOf (lam : ZMod p) = d := ⟨_, rfl⟩
  rw [hdp] at hd hpd hbA hdm hZL
  have hd0 : 0 < d := by omega
  have hW : (p : ℤ) ∣ lam ^ d - 1 := modEq_one_iff_dvd_sub_one.1 (pow_modEq_one_of_orderOf_eq hdp)
  have hL : ((1 : ℕ) : ℤ) ∣ lam ^ d - 1 := by simp
  have := h.normal_coordSubgroup hdm hpn hW
  have := h.normal_coordSubgroup hdm (one_dvd n) hL
  have := h.normal_zpowers_pow (Nat.div_dvd_of_dvd hpn)
  obtain ⟨F, hF⟩ := h.exists_frobeniusData_quotient hp hpn hdp
  refine le_antisymm ?_ (h.le_smallDavenport hk)
  have hZ : Nat.card (Subgroup.zpowers ((PresentedGroup.of 1 : MetacyclicGroup m n lam) ^
      (n / p))) = p := by
    rw [Nat.card_zpowers, orderOf_pow_of_dvd (Nat.div_pos (Nat.le_of_dvd hn hpn) hp.pos).ne'
      (by rw [h.orderOf_y]; exact Nat.div_dvd_of_dvd hpn), h.orderOf_y,
      Nat.div_div_self hpn hn.ne']
  have h1 := smallDavenport_le_of_large_cofactor _ _ _ hp hd hpd
    (Nat.div_pos (Nat.le_of_dvd hm hdm) hd0) hbA (lt_div_of_not_isPrimePow hn hp hpn hmin hpp) hZ
    hZL F hF
    (by rw [smallDavenport_coordSubgroup h hord hind hdm hpn
      (hp.one_lt.trans_le (Nat.le_mul_of_pos_left p hd0)) hW le_rfl, one_mul])
    (fun j hj => by rw [smallDavenport_coordSubgroup h hord hind hdm (one_dvd n) (by omega) hL hj,
      Nat.div_one, Nat.mul_div_cancel' hpn])
    (fun j hj => (smallDavenport_quotient_zpowers h hord hind hp hpn hdp hj).le) hk
  rwa [Nat.mul_div_cancel' hpn, Nat.mul_div_cancel' hdm] at h1

/-! ### The main theorem -/

/-- The case of `thm:main` in which `n` is a power of a prime. -/
theorem davenportFormula_of_isPrimePow {m n : ℕ} {lam : ℤ} (hm : 0 < m)
    (hord : orderOf (lam : ZMod n) = m) (hpp : IsPrimePow n) : DavenportFormula m n lam := by
  obtain ⟨p, e, hp, he, rfl⟩ := (isPrimePow_nat_iff n).1 hpp
  obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  obtain ⟨r, hr⟩ : ∃ r, orderOf (lam : ZMod p) = r := ⟨_, rfl⟩
  have hlam := pow_modEq_one_of_orderOf_eq hord
  have hpe : p ∣ p ^ (e + 1) := dvd_pow_self p e.succ_ne_zero
  have hrm : r ∣ m := by rw [← hr, ← hord]; exact orderOf_dvd_of_dvd hpe
  -- the kernel of the reduction modulo `p` is a `p`-group
  have h1 : m ∣ r * p ^ e := by
    have h2 := dvd_sub_pow_of_dvd_sub (p := p) (a := lam ^ r) (b := 1)
      (modEq_one_iff_dvd_sub_one.1 (pow_modEq_one_of_orderOf_eq hr)) e
    rw [one_pow, ← pow_mul, ← Nat.cast_pow, ← modEq_one_iff_dvd_sub_one,
      pow_modEq_one_iff_orderOf_dvd, hord] at h2
    exact h2
  obtain ⟨c, rfl⟩ := hrm
  have hr0 : 0 < r := Nat.pos_of_mul_pos_right hm
  obtain ⟨a, ha, rfl⟩ := (Nat.dvd_prime_pow hp).1 (Nat.dvd_of_mul_dvd_mul_left hr0 h1)
  have hrp : r ≤ p := by
    have h2 := orderOf_dvd_prime_sub_one hp hm.ne' (hlam.of_dvd (Int.natCast_dvd_natCast.2 hpe))
    rw [hr] at h2
    exact (Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) h2).trans (Nat.sub_le p 1)
  refine davenportFormula_of_primary hp (Nat.le_add_left 1 e) hr0 hlam hr ?_
  rw [pow_succ']
  exact Nat.mul_le_mul hrp (Nat.pow_le_pow_right hp.pos ha)

/-- The case `d = ord_p(λ) = 1`, `p ∤ m` of `thm:main`: the action on `N/U_p` is faithful. -/
theorem orderOf_div_eq_of_modEq_one {m n p : ℕ} {lam : ℤ} (hord : orderOf (lam : ZMod n) = m)
    (hp : p.Prime) (hpn : p ∣ n) (hpm : ¬ p ∣ m) (hlam : lam ≡ 1 [ZMOD p]) :
    orderOf (lam : ZMod (n / p)) = m := by
  have h1 : orderOf (lam : ZMod (n / p)) ∣ m :=
    (orderOf_dvd_of_dvd (Nat.div_dvd_of_dvd hpn)).trans hord.dvd
  refine Nat.dvd_antisymm h1 ?_
  have h2 := mul_dvd_pow_sub_one
    (modEq_one_iff_dvd_sub_one.1 (pow_modEq_one_of_orderOf_eq (lam := lam) (n := n / p) rfl))
    ((modEq_one_iff_dvd_sub_one.1 hlam).trans (sub_one_dvd_pow_sub_one lam _))
  rw [Nat.div_mul_cancel hpn, ← pow_mul, ← modEq_one_iff_dvd_sub_one,
    pow_modEq_one_iff_orderOf_dvd, hord] at h2
  exact (((Nat.Prime.coprime_iff_not_dvd hp).2 hpm).symm).dvd_of_dvd_mul_right h2

/-- The case `d = ord_p(λ) = 1`, `p ∤ m` of `thm:main`. -/
theorem davenportFormula_of_not_dvd_of_modEq_one {m n p : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hord : orderOf (lam : ZMod n) = m) (hind : InductiveHypothesis m n) (hp : p.Prime)
    (hpn : p ∣ n) (hpm : ¬ p ∣ m) (hlam : lam ≡ 1 [ZMOD p]) : DavenportFormula m n lam := by
  have hlam' := pow_modEq_one_of_orderOf_eq hord
  have hdvd : n / p ∣ n := Nat.div_dvd_of_dvd hpn
  refine davenportFormula_of_normal (t := m) (s := n / p) hm hn hlam' dvd_rfl hdvd
    (modEq_one_iff_dvd_sub_one.1 (hlam'.of_dvd (Int.natCast_dvd_natCast.2 hdvd))) (Or.inr rfl) ?_
    (hind m (n / p) lam hm hdvd
      (Nat.mul_lt_mul_of_pos_left (Nat.div_lt_self hn hp.one_lt) hm)
      (orderOf_div_eq_of_modEq_one hord hp hpn hpm hlam))
  rw [Nat.div_self hm, Nat.div_div_self hpn hn.ne']
  exact (davenportFormula_one hp.pos (hlam'.of_dvd (Int.natCast_dvd_natCast.2 hpn))).1

/-- The conditions of `tr:prop:local-input` hold for `c = (p-1)/d ≤ 3`, if `b < A` and `p < A`. -/
theorem local_input_conditions {d c p A b : ℕ} (hp : p.Prime) (hpc : p = d * c + 1) (hd : 2 ≤ d)
    (hc0 : 1 ≤ c) (hc : c ≤ 3) (hbA : b < A) (hpA : p < A) :
    (d = 2 ∨ (d = 3 ∧ p = 7 ∧ b ≤ A)) ∨ (c = 1 ∧ 4 ≤ d ∧ d ≤ A + 2) ∨
      (4 ≤ d ∧ (c = 2 ∨ c = 3) ∧ b ≤ A + 1 ∧
        0 ≤ ((A : ℤ) - b - d + 2) * p + b * (d + 1) - 2) := by
  obtain rfl | rfl | hd4 : d = 2 ∨ d = 3 ∨ 4 ≤ d := by omega
  · exact Or.inl (Or.inl rfl)
  · -- `p = 3c + 1` is prime only for `c = 2`
    refine Or.inl (Or.inr ⟨rfl, ?_, hbA.le⟩)
    obtain rfl | rfl | rfl : c = 1 ∨ c = 2 ∨ c = 3 := by omega
    · subst hpc; exact absurd hp (by norm_num)
    · exact hpc
    · subst hpc; exact absurd hp (by norm_num)
  · obtain rfl | hc2 : c = 1 ∨ 2 ≤ c := by omega
    · exact Or.inr (Or.inl ⟨rfl, hd4, by omega⟩)
    · refine Or.inr (Or.inr ⟨hd4, by omega, by omega, ?_⟩)
      have h1 : (d : ℤ) + 1 ≤ p := by
        have : d * 1 ≤ d * c := Nat.mul_le_mul_left d hc0
        omega
      have h2 : (b : ℤ) + 1 ≤ A := by omega
      have h3 : (p : ℤ) + 1 ≤ A := by omega
      have h4 : (0 : ℤ) ≤ d := by omega
      have h5 : (2 : ℤ) ≤ p := by have := hp.two_le; omega
      nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h1),
        mul_nonneg (sub_nonneg.2 h3) (by linarith : (0 : ℤ) ≤ d + 1)]

/-- The case `d = ord_p(λ) ≥ 2` of `thm:main`, where `p` is the least prime divisor of `n`. -/
theorem davenportFormula_of_two_le_orderOf {m n p : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hord : orderOf (lam : ZMod n) = m) (hind : InductiveHypothesis m n) (hp : p.Prime)
    (hpn : p ∣ n) (hmin : ∀ q : ℕ, q.Prime → q ∣ n → p ≤ q) (hpp : ¬ IsPrimePow n)
    (hd : 2 ≤ orderOf (lam : ZMod p)) : DavenportFormula m n lam := by
  obtain ⟨c, hc⟩ := orderOf_dvd_prime_sub_one hp hm.ne'
    ((pow_modEq_one_of_orderOf_eq hord).of_dvd (Int.natCast_dvd_natCast.2 hpn))
  have hp2 := hp.two_le
  have hc0 : 1 ≤ c := by
    rw [Nat.one_le_iff_ne_zero]
    rintro rfl
    omega
  rcases le_or_gt 4 c with hc4 | hc4
  · -- `c ≥ 4`
    refine davenportFormula_of_large_cofactor hm hn hord hind hp hpn hmin hpp hd ?_
    have := Nat.mul_le_mul_left (orderOf (lam : ZMod p)) hc4
    omega
  · -- `c ≤ 3`: the local alternative holds in the Frobenius quotient
    have hbA := div_orderOf_lt_div hm hn hord hp hpn hpp
    have hpA := lt_div_of_not_isPrimePow hn hp hpn hmin hpp
    have hdm : orderOf (lam : ZMod p) ∣ m := (orderOf_dvd_of_dvd hpn).trans hord.dvd
    obtain ⟨d, hdp⟩ : ∃ d, orderOf (lam : ZMod p) = d := ⟨_, rfl⟩
    rw [hdp] at hd hc hbA hdm
    refine davenportFormula_of_LA hm hn hord hind hp hpn hdp hd fun Q _ F k hk => ?_
    have hA : n / p ≤ k * (n / p) := Nat.le_mul_of_pos_left _ hk
    have hpc : p = d * c + 1 := by omega
    exact FrobeniusData.LAs.LA F (F.local_input hd hp hpc (by omega)
      (Nat.div_pos (Nat.le_of_dvd hm hdm) (by omega))
      (local_input_conditions hp hpc hd hc0 (by omega) (hbA.trans_le hA) (hpA.trans_le hA)))

/-- The inductive step of `thm:main`. -/
theorem davenportFormula_of_inductiveHypothesis {m n : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hord : orderOf (lam : ZMod n) = m) (hind : InductiveHypothesis m n) :
    DavenportFormula m n lam := by
  rcases eq_or_ne m 1 with rfl | hm1
  · -- `G` is cyclic
    exact (davenportFormula_one hn (by simpa using pow_modEq_one_of_orderOf_eq hord)).1
  by_cases hpp : IsPrimePow n
  · exact davenportFormula_of_isPrimePow hm hord hpp
  have hn1 : n ≠ 1 := by
    rintro rfl
    exact hm1 (hord.symm.trans (orderOf_eq_one_iff.2 (Subsingleton.elim _ _)))
  -- `p` is the least prime divisor of `n`
  have hp : n.minFac.Prime := Nat.minFac_prime hn1
  have hpn : n.minFac ∣ n := Nat.minFac_dvd n
  have hmin : ∀ q : ℕ, q.Prime → q ∣ n → n.minFac ≤ q := fun q hq hqn =>
    Nat.minFac_le_of_dvd hq.two_le hqn
  rcases Nat.lt_or_ge (orderOf (lam : ZMod n.minFac)) 2 with hd | hd
  · have hd0 : orderOf (lam : ZMod n.minFac) ≠ 0 := fun h0 => hm.ne' <| by
      have := (orderOf_dvd_of_dvd (lam := lam) hpn)
      rwa [h0, zero_dvd_iff, hord] at this
    have hlam : lam ≡ 1 [ZMOD n.minFac] := by
      simpa using pow_modEq_one_of_orderOf_eq (show orderOf (lam : ZMod n.minFac) = 1 by omega)
    by_cases hpm : n.minFac ∣ m
    · exact davenportFormula_of_dvd_of_modEq_one hm hn hord hind hp hpn hpm hlam
    · exact davenportFormula_of_not_dvd_of_modEq_one hm hn hord hind hp hpn hpm hlam
  · exact davenportFormula_of_two_le_orderOf hm hn hord hind hp hpn hmin hpp hd

/-- `thm:main`, in terms of types. -/
theorem davenportFormula_of_faithful {m n : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hord : orderOf (lam : ZMod n) = m) : DavenportFormula m n lam := by
  induction hN : m * n using Nat.strong_induction_on generalizing m n lam with
  | _ N ih =>
  subst hN
  exact davenportFormula_of_inductiveHypothesis hm hn hord
    fun m' n' lam' hm' hn' hlt hord' =>
      ih (m' * n') hlt hm' (Nat.pos_of_dvd_of_pos hn' hn) hord' rfl

end Davenport

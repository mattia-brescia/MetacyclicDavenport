/-
Copyright (c) 2026 Mattia Brescia. Released under the Apache 2.0 license (see the file LICENSE).
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Metacyclic.Formula
import Davenport.Invariants.Basic
import Davenport.Invariants.Cyclic
import Davenport.Metacyclic.LowerBound
import Davenport.Metacyclic.Quotients
import Davenport.Primary.ElementaryAbelian
import Davenport.Sequences.Basic
import Davenport.Transfer.ShortPacking
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Nilpotent

/-!
# Reductions for split metacyclic groups

This file covers `pre:lem:ranktwo` and `pre:lem:divisible` (Section 2.6) and `tr:lem:normal` and
part (1) of `tr:prop:transfer` (Section 3) of arXiv:2612.37532v1. Everything is stated in terms of
types: `Davenport.DavenportFormula m n lam` is the equality `𝖽ₖ(G(m,n,λ)) = kn + m - 2`, `k ≥ 1`.
For `0 < m`, `0 < n` and `λ^m ≡ 1 (mod n)`, the action is faithful if and only if
`orderOf (λ : ZMod n) = m`.

The coordinate subgroup `⟨x^t, y^s⟩` of a group of type `(m, n, λ)` has type `(m/t, n/s, λ^t)`; it
is normal if and only if `s ∣ λ^t - 1`, and then the quotient has type `(t, s, λ)`. Hence all the
arguments of the paper about these subgroups become statements about congruences, which are
collected in the first section.

## Main statements

* `Davenport.davenportFormula_of_normal` : the use of `lem:inductive-short-packing`, part (3), for a
  normal coordinate subgroup.
* `Davenport.smallDavenport_rank_two` and `Davenport.sLE_rank_two` : `pre:lem:ranktwo`;
  `Davenport.davenportFormula_prime_prime` is the same for the type `(p, p, λ)` with `λ ≡ 1`.
* `Davenport.davenportFormula_of_dvd` : `pre:lem:divisible`.
* `Davenport.davenportFormula_coordSubgroup` : `tr:lem:normal`.
* `Davenport.davenportFormula_of_dvd_of_modEq_one` : `tr:prop:transfer`, part (1).
-/

@[expose] public section

namespace Davenport

/-! ### Powers of `λ` modulo `n` -/

theorem modEq_one_iff_dvd_sub_one {n a : ℤ} : a ≡ 1 [ZMOD n] ↔ n ∣ a - 1 := by
  rw [Int.modEq_comm, Int.modEq_iff_dvd]

/-- `λ^k ≡ 1 (mod n)` if and only if `k` is a multiple of the order of `λ` modulo `n`. -/
theorem pow_modEq_one_iff_orderOf_dvd {n k : ℕ} {lam : ℤ} :
    lam ^ k ≡ 1 [ZMOD n] ↔ orderOf (lam : ZMod n) ∣ k := by
  rw [orderOf_dvd_iff_pow_eq_one, ← ZMod.intCast_eq_intCast_iff, Int.cast_pow, Int.cast_one]

/-- If `λ` has order `m` modulo `n`, then `λ^m ≡ 1 (mod n)`. -/
theorem pow_modEq_one_of_orderOf_eq {m n : ℕ} {lam : ℤ} (h : orderOf (lam : ZMod n) = m) :
    lam ^ m ≡ 1 [ZMOD n] :=
  pow_modEq_one_iff_orderOf_dvd.2 h.dvd

/-- The order of `λ` modulo a divisor `r` of `n` divides the order of `λ` modulo `n`. -/
theorem orderOf_dvd_of_dvd {n r : ℕ} {lam : ℤ} (hr : r ∣ n) :
    orderOf (lam : ZMod r) ∣ orderOf (lam : ZMod n) :=
  pow_modEq_one_iff_orderOf_dvd.1
    ((pow_modEq_one_of_orderOf_eq rfl).of_dvd (Int.natCast_dvd_natCast.2 hr))

/-- If `λ` is invertible modulo the prime `p`, its order modulo `p` divides `p - 1`. -/
theorem orderOf_dvd_prime_sub_one {p m : ℕ} {lam : ℤ} (hp : p.Prime) (hm : m ≠ 0)
    (h : lam ^ m ≡ 1 [ZMOD p]) : orderOf (lam : ZMod p) ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  refine ZMod.orderOf_dvd_card_sub_one fun h0 => ?_
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_pow, h0, zero_pow hm, Int.cast_one] at h
  exact zero_ne_one h

/-- If `μ ≡ 1` modulo `s` and modulo `h`, then `μ^h ≡ 1` modulo `sh`. -/
theorem mul_dvd_pow_sub_one {s h : ℕ} {mu : ℤ} (hs : (s : ℤ) ∣ mu - 1) (hh : (h : ℤ) ∣ mu - 1) :
    ((s * h : ℕ) : ℤ) ∣ mu ^ h - 1 := by
  have h1 := dvd_geom_sum₂_self (x := mu) (y := 1) (n := h) hh
  have h2 := geom_sum₂_mul mu 1 h
  rw [one_pow] at h2
  rw [← h2, mul_comm (∑ i ∈ _, _), Nat.cast_mul]
  exact mul_dvd_mul hs h1

/-- If `μ ≡ 1` modulo `s` and modulo `r`, then `μ^{gcd(s,r)} ≡ 1` modulo `sr`. This is the
arithmetic content of the embedding of `C_B(A)` into `Hom(N/A, A) ≃ C_{gcd(s,r)}` in the proof of
`tr:lem:normal`. -/
theorem mul_dvd_pow_gcd_sub_one {s r : ℕ} {mu : ℤ} (hs : (s : ℤ) ∣ mu - 1)
    (hr : (r : ℤ) ∣ mu - 1) : ((s * r : ℕ) : ℤ) ∣ mu ^ Nat.gcd s r - 1 := by
  have h := mul_dvd_pow_sub_one (s := Nat.lcm s r) (h := Nat.gcd s r) (mu := mu)
    (by rw [Int.natCast_dvd] at hs hr ⊢; exact Nat.lcm_dvd hs hr)
    ((Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left s r)).trans hs)
  rwa [mul_comm (Nat.lcm s r), Nat.gcd_mul_lcm] at h

/-- Let `h` be a divisor of `n` which is coprime to `m = ord_n(λ)`, with `λ ≡ 1 (mod h)`. Then
`λ` has order `m` modulo `n / h` too, i.e. `C` acts faithfully on `N ^ h`. -/
theorem orderOf_div_eq_of_coprime {m n h : ℕ} {lam : ℤ} (hh : h ∣ n)
    (hord : orderOf (lam : ZMod n) = m) (hmh : Nat.Coprime m h) (hlam : lam ≡ 1 [ZMOD h]) :
    orderOf (lam : ZMod (n / h)) = m := by
  refine Nat.dvd_antisymm (hord ▸ orderOf_dvd_of_dvd (Nat.div_dvd_of_dvd hh)) ?_
  set d := orderOf (lam : ZMod (n / h)) with hd
  have h1 : ((n / h : ℕ) : ℤ) ∣ lam ^ d - 1 :=
    modEq_one_iff_dvd_sub_one.1 (pow_modEq_one_of_orderOf_eq rfl)
  have h2 : (h : ℤ) ∣ lam ^ d - 1 := modEq_one_iff_dvd_sub_one.1 (by simpa using hlam.pow d)
  have h3 := mul_dvd_pow_sub_one h1 h2
  rw [Nat.div_mul_cancel hh, ← pow_mul] at h3
  have h4 : m ∣ d * h :=
    hord ▸ pow_modEq_one_iff_orderOf_dvd.1 (modEq_one_iff_dvd_sub_one.2 h3)
  exact hmh.dvd_of_dvd_mul_right h4

/-- If `p` is the least prime divisor of `m` and `λ^m ≡ 1 (mod p)`, then `λ ≡ 1 (mod p)`, since
`m` and `p - 1` are coprime. -/
theorem modEq_one_of_pow_modEq_one_minFac {m : ℕ} {lam : ℤ} (hm0 : m ≠ 0) (hm1 : m ≠ 1)
    (h : lam ^ m ≡ 1 [ZMOD m.minFac]) : lam ≡ 1 [ZMOD m.minFac] := by
  have hp : m.minFac.Prime := Nat.minFac_prime hm1
  have h1 : orderOf (lam : ZMod m.minFac) ∣ m := pow_modEq_one_iff_orderOf_dvd.1 h
  have h2 : orderOf (lam : ZMod m.minFac) ∣ m.minFac - 1 := orderOf_dvd_prime_sub_one hp hm0 h
  have h3 : orderOf (lam : ZMod m.minFac) = 1 := by
    by_contra hne
    have h4 := Nat.minFac_le_of_dvd (Nat.minFac_prime hne).two_le
      ((Nat.minFac_dvd _).trans h1)
    have h5 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) ((Nat.minFac_dvd _).trans h2)
    have := hp.pos
    omega
  simpa using pow_modEq_one_iff_orderOf_dvd.2 h3.dvd

/-! ### Reduction to a normal coordinate subgroup -/

/-- The arithmetic of `davenportFormula_of_normal`: the bounds for `⟨x^t, y^s⟩` and for the quotient
add up to the bound for the group. -/
private theorem formula_add_le {k t s m' n' : ℕ} (hk : 1 ≤ k) (hm' : 1 ≤ m') (hn' : 1 ≤ n')
    (hle : s ≤ t ∨ m' = 1) :
    (k * n' + m' - 2 + 1) * s + t - 2 ≤ k * (s * n') + t * m' - 2 := by
  obtain ⟨a, rfl⟩ : ∃ a, m' = a + 1 := ⟨m' - 1, by omega⟩
  have h1 : 1 ≤ k * n' := Nat.mul_pos hk hn'
  have h2 : k * n' + (a + 1) - 2 + 1 = k * n' + a := by omega
  have h3 : a * s ≤ a * t := by
    rcases hle with h | h
    · exact Nat.mul_le_mul_left a h
    · simp [show a = 0 by omega]
  have h4 : (k * n' + a) * s + t = k * (s * n') + a * s + t := by ring
  have h5 : k * (s * n') + t * (a + 1) = k * (s * n') + a * t + t := by ring
  rw [h2, h4, h5]
  omega

/-- Reduction to a normal coordinate subgroup `H = ⟨x^t, y^s⟩` and to the quotient `G/H`, by
`lem:inductive-short-packing`(3). The hypothesis `s ≤ t ∨ t = m` makes the bounds add up. -/
theorem davenportFormula_of_normal {m n t s : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hlam : lam ^ m ≡ 1 [ZMOD n]) (ht : t ∣ m) (hs : s ∣ n) (hts : (s : ℤ) ∣ lam ^ t - 1)
    (hle : s ≤ t ∨ t = m) (hH : DavenportFormula (m / t) (n / s) (lam ^ t))
    (hQ : DavenportFormula t s lam) : DavenportFormula m n lam := by
  intro k hk
  have h := isSplitMetacyclic_metacyclicGroup hm hn hlam
  have := h.finite
  have := h.normal_coordSubgroup ht hs hts
  have hH' := ((h.coordSubgroup_type ht hs).smallDavenport_eq k).trans (hH k hk)
  have hQ' := fun j hj => ((h.quotient_type ht hs).smallDavenport_eq j).trans (hQ j hj)
  refine le_antisymm ?_ (h.le_smallDavenport hk)
  refine (smallDavenport_le_smallDavenport_quotient
    (coordSubgroup (PresentedGroup.of 0) (PresentedGroup.of 1) t s) k).trans ?_
  rw [hQ' _ (Nat.le_add_left 1 _), hH']
  obtain ⟨m', rfl⟩ := ht
  obtain ⟨n', rfl⟩ := hs
  have ht0 : 0 < t := Nat.pos_of_mul_pos_right hm
  have hs0 : 0 < s := Nat.pos_of_mul_pos_right hn
  rw [Nat.mul_div_cancel_left _ ht0, Nat.mul_div_cancel_left _ hs0]
  refine formula_add_le hk (Nat.pos_of_mul_pos_left hm) (Nat.pos_of_mul_pos_left hn)
    (hle.imp id fun h => ?_)
  exact Nat.eq_of_mul_eq_mul_left ht0 (by rw [mul_one]; exact h.symm)

/-! ### Abelian groups of rank two -/

/-- A group of type `(p, p, λ)` with `λ ≡ 1 (mod p)` is isomorphic to `C_p²`. -/
theorem nonempty_mulEquiv_of_modEq_one {p : ℕ} (hp : p.Prime) {lam : ℤ}
    (hlam : lam ≡ 1 [ZMOD p]) :
    Nonempty (MetacyclicGroup p p lam ≃* Multiplicative (ZMod p × ZMod p)) := by
  have hlam' : (lam : ZMod p) = 1 := by
    rw [← Int.cast_one, ZMod.intCast_eq_intCast_iff]; exact hlam
  let v : Fin 2 → Multiplicative (ZMod p × ZMod p) :=
    ![Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, 1)]
  have hv : ∀ r ∈ metacyclicRels p p lam, FreeGroup.lift v r = 1 := by
    intro r hr
    rcases hr with rfl | rfl | rfl
    · simp [v, ← ofAdd_nsmul]
    · simp [v, ← ofAdd_nsmul]
    · simp [v, ← ofAdd_zsmul, hlam']
  have h := isSplitMetacyclic_metacyclicGroup hp.pos hp.pos (hlam.pow p |>.trans (by simp))
  have := h.finite
  have : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨MulEquiv.ofBijective (PresentedGroup.toGroup hv)
    (Function.Surjective.bijective_of_nat_card_le ?_ ?_)⟩
  · intro g
    refine ⟨PresentedGroup.of 0 ^ g.toAdd.1.val * PresentedGroup.of 1 ^ g.toAdd.2.val, ?_⟩
    rw [map_mul, map_pow, map_pow, PresentedGroup.toGroup.of, PresentedGroup.toGroup.of]
    apply Multiplicative.toAdd.injective
    ext <;> simp [v]
  · rw [h.natCard_eq, Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]

/-- `pre:lem:ranktwo`, first formula: `𝖽ⱼ(C_p²) = jp + p - 2`. -/
theorem smallDavenport_rank_two {p : ℕ} (hp : p.Prime) {j : ℕ} (hj : 1 ≤ j) :
    smallDavenport j (Multiplicative (ZMod p × ZMod p)) = j * p + p - 2 := by
  have : Fact p.Prime := ⟨hp⟩
  apply le_antisymm
  · refine smallDavenport_le_of_forall fun S hS => ?_
    have h := hasDisjoint_zero_sum_rank_two (p := p) hj (S.map Multiplicative.toAdd)
      (by rw [Multiset.card_map]; have := hp.two_le; omega)
    rw [hasDisjoint_map_iff] at h
    exact h.mono fun T _ hT => isProductOne_iff_map_toAdd.2 hT
  · obtain ⟨e⟩ := nonempty_mulEquiv_of_modEq_one hp (Int.ModEq.refl 1)
    have h := isSplitMetacyclic_metacyclicGroup (lam := 1) hp.pos hp.pos (by simp)
    have := h.finite
    rw [← smallDavenport_congr e]
    exact h.le_smallDavenport hj

/-- `pre:lem:ranktwo`, second formula: `𝗌_{≤p}(C_p²) = 3p - 2`. -/
theorem sLE_rank_two {p : ℕ} (hp : p.Prime) :
    sLE p (Multiplicative (ZMod p × ZMod p)) = (3 * p - 2 : ℕ) := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 := hp.two_le
  apply le_antisymm
  · rw [sLE_le_natCast_iff]
    intro S hS
    obtain ⟨T, hT, h0, h1, hc⟩ := exists_short_zero_sum_rank_two (S.map Multiplicative.toAdd)
      (by rwa [Multiset.card_map])
    obtain ⟨U, hU, rfl⟩ := exists_le_map_eq _ hT
    exact ⟨U, hU, isProductOne_iff_map_toAdd.2 ⟨h0, h1⟩, by rwa [Multiset.card_map] at hc⟩
  · set S : Multiset (ZMod p × ZMod p) := Multiset.replicate (p - 1) (1, 0) +
      Multiset.replicate (p - 1) (0, 1) + Multiset.replicate (p - 1) (1, 1) with hS
    have h := natCast_lt_sLE_of_forall (ℓ := p) (S := S.map Multiplicative.ofAdd) (by
      rintro ⟨T, hT, h1, h3⟩
      rw [isProductOne_iff_map_toAdd] at h1
      have h4 := lt_card_of_sum_eq_zero_rank_two
        (by simpa [Multiset.map_map] using Multiset.map_le_map (f := Multiplicative.toAdd) hT)
        h1.1 h1.2
      rw [Multiset.card_map] at h4
      omega)
    have hc : (S.map Multiplicative.ofAdd).card = 3 * p - 3 := by
      simp only [hS, Multiset.card_map, Multiset.card_add, Multiset.card_replicate]
      omega
    rw [hc] at h
    rw [show 3 * p - 2 = 3 * p - 3 + 1 by omega]
    exact Order.add_one_le_of_lt h

/-- `pre:lem:ranktwo` for the type `(p, p, λ)` with trivial action. -/
theorem davenportFormula_prime_prime {p : ℕ} (hp : p.Prime) {lam : ℤ} (hlam : lam ≡ 1 [ZMOD p]) :
    DavenportFormula p p lam ∧ sLE p (MetacyclicGroup p p lam) = (3 * p - 2 : ℕ) := by
  obtain ⟨e⟩ := nonempty_mulEquiv_of_modEq_one hp hlam
  exact ⟨fun k hk => (smallDavenport_congr e k).trans (smallDavenport_rank_two hp hk),
    (sLE_congr e p).trans (sLE_rank_two hp)⟩

/-! ### The case `m ∣ n` -/

/-- A group of type `(1, n, λ)` is cyclic of order `n`. -/
theorem davenportFormula_one {n : ℕ} {lam : ℤ} (hn : 0 < n) (hlam : lam ≡ 1 [ZMOD n]) :
    DavenportFormula 1 n lam ∧ sLE n (MetacyclicGroup 1 n lam) ≤ n := by
  have h := isSplitMetacyclic_metacyclicGroup (lam := lam) one_pos hn (by rwa [pow_one])
  have := h.finite
  have hc : Nat.card (MetacyclicGroup 1 n lam) = n := by rw [h.natCard_eq, one_mul]
  have : IsCyclic (MetacyclicGroup 1 n lam) :=
    isCyclic_of_orderOf_eq_card _ (h.orderOf_y.trans hc.symm)
  constructor
  · intro k hk
    rw [smallDavenport_of_isCyclic hk, hc]
    omega
  · have h1 := sLE_natCard_of_isCyclic (G := MetacyclicGroup 1 n lam)
    rw [hc] at h1
    exact h1.le

/-- The inductive step of `pre:lem:divisible` for `𝗌_{≤n}`: if `λ ≡ 1 (mod p)`, the bounds for the
type `(m, n, λ^p)` and for `C_p²` give the bound for the type `(pm, pn, λ)`. -/
theorem sLE_metacyclicGroup_le_of_modEq_one {p m n : ℕ} {lam : ℤ} (hp : p.Prime) (hm : 0 < m)
    (hn : 0 < n) (hlam : lam ^ (p * m) ≡ 1 [ZMOD (p * n : ℕ)]) (hl : lam ≡ 1 [ZMOD p])
    (h : sLE n (MetacyclicGroup m n (lam ^ p)) ≤ (n + 2 * m - 2 : ℕ)) :
    sLE (p * n) (MetacyclicGroup (p * m) (p * n) lam) ≤ (p * n + 2 * (p * m) - 2 : ℕ) := by
  have hG := isSplitMetacyclic_metacyclicGroup (Nat.mul_pos hp.pos hm) (Nat.mul_pos hp.pos hn) hlam
  have hpm : p ∣ p * m := Nat.dvd_mul_right p m
  have hpn : p ∣ p * n := Nat.dvd_mul_right p n
  have := hG.finite
  have := hG.normal_coordSubgroup hpm hpn ((hl.pow p).symm.dvd.trans (by simp))
  have hH := (hG.coordSubgroup_type hpm hpn).sLE_eq n
  rw [Nat.mul_div_cancel_left _ hp.pos, Nat.mul_div_cancel_left _ hp.pos] at hH
  have hQ := ((hG.quotient_type hpm hpn).sLE_eq p).trans_le
    (davenportFormula_prime_prime hp hl).2.le
  refine (sLE_mul_le (coordSubgroup (PresentedGroup.of 0) (PresentedGroup.of 1) p p)
    hp.one_le).trans ?_
  rw [hH]
  calc (p : ℕ∞) * (sLE n (MetacyclicGroup m n (lam ^ p)) - 1) + _
      ≤ (p : ℕ∞) * (((n + 2 * m - 2 : ℕ) : ℕ∞) - 1) + (3 * p - 2 : ℕ) := by gcongr
    _ = ((p * (n + 2 * m - 2 - 1) + (3 * p - 2) : ℕ) : ℕ∞) := by push_cast; rfl
    _ ≤ ((p * n + 2 * (p * m) - 2 : ℕ) : ℕ∞) := by
      rw [Nat.cast_le]
      obtain ⟨a, ha⟩ : ∃ a, n + 2 * m = a + 3 := ⟨n + 2 * m - 3, by omega⟩
      have h1 : p * n + 2 * (p * m) = p * a + 3 * p := by
        calc p * n + 2 * (p * m) = p * (n + 2 * m) := by ring
          _ = p * a + 3 * p := by rw [ha]; ring
      have h2 : n + 2 * m - 2 - 1 = a := by omega
      have := hp.two_le
      rw [h1, h2]
      omega

/-- `pre:lem:divisible`. -/
theorem davenportFormula_of_dvd {m n : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hlam : lam ^ m ≡ 1 [ZMOD n]) (hmn : m ∣ n) :
    DavenportFormula m n lam ∧ sLE n (MetacyclicGroup m n lam) ≤ (n + 2 * m - 2 : ℕ) := by
  induction m using Nat.strong_induction_on generalizing n lam with
  | _ m ih =>
  rcases eq_or_ne m 1 with rfl | hm1
  · have h1 := davenportFormula_one (lam := lam) hn (by rwa [pow_one] at hlam)
    exact ⟨h1.1, h1.2.trans (by rw [Nat.cast_le]; omega)⟩
  -- `p` is the least prime divisor of `m`; it does not divide the order of an automorphism of `C_p`
  obtain ⟨p, hp, hpm, hl⟩ : ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ lam ≡ 1 [ZMOD p] :=
    ⟨m.minFac, Nat.minFac_prime hm1, Nat.minFac_dvd m,
      modEq_one_of_pow_modEq_one_minFac hm.ne' hm1
        (hlam.of_dvd (Int.natCast_dvd_natCast.2 ((Nat.minFac_dvd m).trans hmn)))⟩
  obtain ⟨n', rfl⟩ := hpm.trans hmn
  obtain ⟨m', rfl⟩ := hpm
  have hm' : 0 < m' := Nat.pos_of_mul_pos_left hm
  have hn' : 0 < n' := Nat.pos_of_mul_pos_left hn
  obtain ⟨h1, h2⟩ := ih m' (lt_mul_of_one_lt_left hm' hp.one_lt) (lam := lam ^ p) hm' hn'
    (by rw [← pow_mul]; exact hlam.of_dvd (Int.natCast_dvd_natCast.2 (Nat.dvd_mul_left n' p)))
    (Nat.dvd_of_mul_dvd_mul_left hp.pos hmn)
  refine ⟨davenportFormula_of_normal (t := p) (s := p) hm hn hlam (Nat.dvd_mul_right p m')
    (Nat.dvd_mul_right p n') ((hl.pow p).symm.dvd.trans (by simp)) (Or.inl le_rfl) ?_
    (davenportFormula_prime_prime hp hl).1,
    sLE_metacyclicGroup_le_of_modEq_one hp hm' hn' hlam hl h2⟩
  rwa [Nat.mul_div_cancel_left _ hp.pos, Nat.mul_div_cancel_left _ hp.pos]

/-! ### Normal coordinate subgroups of groups with faithful action -/

/-- The arithmetic step of `tr:lem:normal`. Let `λ` have order `t d h` modulo `sr`, and suppose that
`λ^t ≡ 1 (mod s)` and `λ^{td} ≡ 1 (mod r)`. Then `h` divides `gcd(s, r)`. If `d` is the order of
`λ^t` modulo `r`, then `h` is the order of the kernel of the action of `⟨x^t⟩` on `⟨y^s⟩`. -/
theorem dvd_gcd_of_orderOf_eq {t d h s r : ℕ} {lam : ℤ} (htd : 0 < t * d)
    (hord : orderOf (lam : ZMod (s * r)) = t * d * h) (hts : (s : ℤ) ∣ lam ^ t - 1)
    (hd : (r : ℤ) ∣ (lam ^ t) ^ d - 1) : h ∣ Nat.gcd s r := by
  have h1 := mul_dvd_pow_gcd_sub_one (hts.trans (sub_one_dvd_pow_sub_one _ d)) hd
  rw [← pow_mul, ← pow_mul, ← mul_assoc, ← modEq_one_iff_dvd_sub_one,
    pow_modEq_one_iff_orderOf_dvd, hord] at h1
  exact Nat.dvd_of_mul_dvd_mul_left htd h1

/-- `tr:lem:normal`, by induction on the order of `⟨x^t⟩`. -/
private theorem davenportFormula_coordSubgroup_aux {m n : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hord : orderOf (lam : ZMod n) = m) (hind : InductiveHypothesis m n) (m' : ℕ) :
    ∀ t s n' : ℕ, t * m' = m → s * n' = n → 1 < t * s → (s : ℤ) ∣ lam ^ t - 1 →
      DavenportFormula m' n' (lam ^ t) := by
  induction m' using Nat.strong_induction_on with
  | _ m' ih =>
  intro t s n' htm hsn hproper hts
  subst htm hsn
  have ht : 0 < t := Nat.pos_of_mul_pos_right hm
  have hm' : 0 < m' := Nat.pos_of_mul_pos_left hm
  have hs : 0 < s := Nat.pos_of_mul_pos_right hn
  have hn' : 0 < n' := Nat.pos_of_mul_pos_left hn
  have hlam : (lam ^ t) ^ m' ≡ 1 [ZMOD n'] := by
    rw [← pow_mul]
    exact (pow_modEq_one_of_orderOf_eq hord).of_dvd
      (Int.natCast_dvd_natCast.2 (Nat.dvd_mul_left _ _))
  -- `d` is the order of `λ^t` modulo `n'`, and `h = m'/d` is the order of the kernel of the action
  obtain ⟨h, hh⟩ := pow_modEq_one_iff_orderOf_dvd.1 hlam
  set d := orderOf ((lam ^ t : ℤ) : ZMod n') with hd
  rcases eq_or_ne h 1 with rfl | hh1
  · -- the action of `⟨x^t⟩` on `⟨y^s⟩` is faithful
    rw [mul_one] at hh
    refine hind m' n' (lam ^ t) hm' (Nat.dvd_mul_left _ _) ?_ hh.symm
    calc m' * n' < (t * s) * (m' * n') := lt_mul_of_one_lt_left (Nat.mul_pos hm' hn') hproper
      _ = t * m' * (s * n') := by ring
  · subst hh
    have hd0 : 0 < d := Nat.pos_of_mul_pos_right hm'
    have hh0 : 0 < h := Nat.pos_of_mul_pos_left hm'
    have hdvd : h ∣ Nat.gcd s n' := by
      refine dvd_gcd_of_orderOf_eq (d := d) (Nat.mul_pos ht hd0) (by rw [hord, mul_assoc]) hts ?_
      exact modEq_one_iff_dvd_sub_one.1 (pow_modEq_one_of_orderOf_eq hd.symm)
    have hhs : h ∣ s := hdvd.trans (Nat.gcd_dvd_left _ _)
    obtain ⟨r, rfl⟩ := hdvd.trans (Nat.gcd_dvd_right _ _)
    have hhlam : (h : ℤ) ∣ lam ^ t - 1 := (Int.natCast_dvd_natCast.2 hhs).trans hts
    -- the characteristic subgroup `⟨x^{th}, y^{sh}⟩` and the quotient of type `(h, h, λ^t)`
    have h1 := ih d (lt_mul_of_one_lt_right hd0 (by omega)) (t * h) (s * h) r (by ring) (by ring)
      (by nlinarith [Nat.mul_pos hh0 hh0]) (by rw [pow_mul]; exact mul_dvd_pow_sub_one hts hhlam)
    refine davenportFormula_of_normal (t := h) (s := h) hm' hn' hlam (Nat.dvd_mul_left _ _)
      (Nat.dvd_mul_right _ _) (hhlam.trans (sub_one_dvd_pow_sub_one _ h)) (Or.inl le_rfl) ?_ ?_
    · rwa [Nat.mul_div_cancel _ hh0, Nat.mul_div_cancel_left _ hh0, ← pow_mul]
    · exact (davenportFormula_of_dvd hh0 hh0 ((modEq_one_iff_dvd_sub_one.2
        (hhlam.trans (sub_one_dvd_pow_sub_one _ h)))) dvd_rfl).1

/-- `tr:lem:normal`. -/
theorem davenportFormula_coordSubgroup {m n t s : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hord : orderOf (lam : ZMod n) = m) (hind : InductiveHypothesis m n) (ht : t ∣ m) (hs : s ∣ n)
    (hproper : 1 < t * s) (hts : (s : ℤ) ∣ lam ^ t - 1) :
    DavenportFormula (m / t) (n / s) (lam ^ t) :=
  davenportFormula_coordSubgroup_aux hm hn hord hind (m / t) t s (n / s) (Nat.mul_div_cancel' ht)
    (Nat.mul_div_cancel' hs) hproper hts

/-- `tr:prop:transfer`, part (1). -/
theorem davenportFormula_of_dvd_of_modEq_one {m n p : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hord : orderOf (lam : ZMod n) = m) (hind : InductiveHypothesis m n) (hp : p.Prime)
    (hpn : p ∣ n) (hpm : p ∣ m) (hlam : lam ≡ 1 [ZMOD p]) : DavenportFormula m n lam := by
  have h1 : (p : ℤ) ∣ lam ^ p - 1 :=
    (modEq_one_iff_dvd_sub_one.1 hlam).trans (sub_one_dvd_pow_sub_one _ p)
  exact davenportFormula_of_normal hm hn (pow_modEq_one_of_orderOf_eq hord) hpm hpn h1
    (Or.inl le_rfl)
    (davenportFormula_coordSubgroup hm hn hord hind hpm hpn
      (Nat.one_lt_mul_iff.2 ⟨hp.pos, hp.pos, Or.inl hp.one_lt⟩) h1)
    (davenportFormula_prime_prime hp hlam).1

end Davenport

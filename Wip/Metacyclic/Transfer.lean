/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Frobenius.Defs
public import Davenport.Metacyclic.LowerBound
public import Davenport.Metacyclic.Quotients
public import Davenport.Transfer.LocalAlternative
public import Davenport.Transfer.Colours
public import Davenport.Transfer.LargeCofactor
public import Davenport.Metacyclic.Reductions
public import Mathlib

/-!
# Transfer through a Frobenius quotient

This file covers part (2) of `tr:prop:transfer` (Section 3 of arXiv:2612.37532v1). Let
`G = G(m,n,λ)`, let `p` be a prime divisor of `n` and put `d = ord_p(λ)`. The subgroups
`W = ⟨x^d, y^p⟩` and `L = ⟨x^d, y⟩` are normal in `G`, and `G/W` is a Frobenius group `C_d ⋉ C_p`
with kernel `L/W`. By `tr:lem:normal` the constants of `W` and `L` are known, so that
`loc:int:transfer` reduces the formula for `G` to the local alternative in `G/W`.

## Main statements

* `Davenport.smallDavenport_coordSubgroup` : `tr:lem:normal` for the subgroups of a group of given
  type.
* `Davenport.davenportFormula_of_LA` : `tr:prop:transfer`, part (2).
-/

@[expose] public section

namespace Davenport

/-- `tr:lem:normal`, for the coordinate subgroups of a group `G` of type `(m, n, λ)`:
`𝖽ₖ(⟨x^t, y^s⟩) = k n/s + m/t - 2`. -/
theorem smallDavenport_coordSubgroup {G : Type*} [Group G] {x y : G} {m n t s : ℕ} {lam : ℤ}
    (h : IsSplitMetacyclic m n lam x y) (hord : orderOf (lam : ZMod n) = m)
    (hind : InductiveHypothesis m n) (ht : t ∣ m) (hs : s ∣ n) (hproper : 1 < t * s)
    (hts : (s : ℤ) ∣ lam ^ t - 1) {k : ℕ} (hk : 1 ≤ k) :
    smallDavenport k (coordSubgroup x y t s) = k * (n / s) + m / t - 2 :=
  ((h.coordSubgroup_type ht hs).smallDavenport_eq k).trans
    (davenportFormula_coordSubgroup h.pos_left h.pos_right hord hind ht hs hproper hts k hk)

/-- `tr:prop:transfer`, part (2). Let `p` be a prime divisor of `n` and suppose that
`d = ord_p(λ) ≥ 2`. If `LA(kn/p, m/d)` holds in the Frobenius groups `C_d ⋉ C_p` for every `k ≥ 1`,
then `𝖽ₖ(G(m,n,λ)) = kn + m - 2` for every `k ≥ 1`. -/
theorem davenportFormula_of_LA {m n p d : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hord : orderOf (lam : ZMod n) = m) (hind : InductiveHypothesis m n) (hp : p.Prime)
    (hpn : p ∣ n) (hdp : orderOf (lam : ZMod p) = d) (hd : 2 ≤ d)
    (hLA : ∀ (Q : Type) [Group Q] (F : FrobeniusData Q d p) (k : ℕ), 1 ≤ k →
      F.LA (k * (n / p)) (m / d)) : DavenportFormula m n lam := by
  intro k hk
  have h := isSplitMetacyclic_metacyclicGroup hm hn (pow_modEq_one_of_orderOf_eq hord)
  have := h.finite
  have hdm : d ∣ m := by rw [← hdp, ← hord]; exact orderOf_dvd_of_dvd hpn
  have hW : (p : ℤ) ∣ lam ^ d - 1 := modEq_one_iff_dvd_sub_one.1 (pow_modEq_one_of_orderOf_eq hdp)
  have hL : ((1 : ℕ) : ℤ) ∣ lam ^ d - 1 := by simp
  have := h.normal_coordSubgroup hdm hpn hW
  have := h.normal_coordSubgroup hdm (one_dvd n) hL
  have hd0 : 0 < d := by omega
  obtain ⟨F, hF⟩ := h.exists_frobeniusData_quotient hp hpn hdp
  refine le_antisymm ?_ (h.le_smallDavenport hk)
  have hnp : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hpn) hp.pos
  have hkn : k * (n / p) * p = k * n := by rw [mul_assoc, Nat.div_mul_cancel hpn]
  have h1 := smallDavenport_le_of_LA _ _ F hF (A := k * (n / p)) (b := m / d) (k := k)
    (Nat.mul_pos hk hnp) (Nat.div_pos (Nat.le_of_dvd hm hdm) hd0) hk hd0 hp.pos (hLA _ F k hk)
    (smallDavenport_coordSubgroup h hord hind hdm hpn (Nat.one_lt_mul_iff.2
      ⟨hd0, hp.pos, Or.inl (by omega)⟩) hW hk).le
    (by rw [smallDavenport_coordSubgroup h hord hind hdm (one_dvd n) (by omega) hL hk, hkn,
      Nat.div_one])
  rwa [hkn, Nat.div_mul_cancel hdm] at h1

end Davenport

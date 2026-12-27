/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Metacyclic.Formula
public import Mathlib

/-!
# Skeleton: reductions for split metacyclic groups (Sections 2.6, 3, 7 and 8)

**Provisional**, see `Skeleton/Frobenius.lean`. Everything is stated in terms of types. For
`0 < m`, `0 < n` and `λ^m ≡ 1 (mod n)`, the faithfulness of the action is `orderOf (λ : ZMod n) = m`.
-/

@[expose] public section

namespace Davenport

/-- Reduction to a normal coordinate subgroup `H = ⟨x^t, y^s⟩` and to the quotient `G/H`, by
`lem:inductive-short-packing`(3). The hypothesis `s ≤ t ∨ t = m` makes the bounds add up. -/
theorem davenportFormula_of_normal {m n t s : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hlam : lam ^ m ≡ 1 [ZMOD n]) (ht : t ∣ m) (hs : s ∣ n) (hts : (s : ℤ) ∣ lam ^ t - 1)
    (hle : s ≤ t ∨ t = m) (hH : DavenportFormula (m / t) (n / s) (lam ^ t))
    (hQ : DavenportFormula t s lam) : DavenportFormula m n lam := sorry

/-- `pre:lem:ranktwo` for the type `(p, p, λ)` with trivial action. -/
theorem davenportFormula_prime_prime {p : ℕ} (hp : p.Prime) {lam : ℤ} (hlam : lam ≡ 1 [ZMOD p]) :
    DavenportFormula p p lam ∧ sLE p (MetacyclicGroup p p lam) ≤ (3 * p - 2 : ℕ) := sorry

/-- `pre:lem:divisible`. -/
theorem davenportFormula_of_dvd {m n : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hlam : lam ^ m ≡ 1 [ZMOD n]) (hmn : m ∣ n) :
    DavenportFormula m n lam ∧ sLE n (MetacyclicGroup m n lam) ≤ (n + 2 * m - 2 : ℕ) := sorry

/-- `tr:lem:normal`. -/
theorem davenportFormula_coordSubgroup {m n t s : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hord : orderOf (lam : ZMod n) = m) (hind : InductiveHypothesis m n) (ht : t ∣ m) (hs : s ∣ n)
    (hproper : 1 < t * s) (hts : (s : ℤ) ∣ lam ^ t - 1) :
    DavenportFormula (m / t) (n / s) (lam ^ t) := sorry

/-- `tr:prop:transfer`, part (1). -/
theorem davenportFormula_of_dvd_of_modEq_one {m n p : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hord : orderOf (lam : ZMod n) = m) (hind : InductiveHypothesis m n) (hp : p.Prime)
    (hpn : p ∣ n) (hpm : p ∣ m) (hlam : lam ≡ 1 [ZMOD p]) : DavenportFormula m n lam := sorry

/-- The bound `b < A` of `cl:lem:centralizer`: if `n` is not a prime power, `p ∣ n` is prime and
`d = ord_p(λ)`, then `m/d < n/p`. -/
theorem div_orderOf_lt_div {m n p : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hord : orderOf (lam : ZMod n) = m) (hp : p.Prime) (hpn : p ∣ n) (hpp : ¬ IsPrimePow n) :
    m / orderOf (lam : ZMod p) < n / p := sorry

/-- `pp:thm:primary`: the type `(rp^a, p^e, λ)` with `ord_p(λ) = r` and `rp^a ≤ p^e`. -/
theorem davenportFormula_of_primary {p a e r : ℕ} {lam : ℤ} (hp : p.Prime) (he : 1 ≤ e)
    (hlam : lam ^ (r * p ^ a) ≡ 1 [ZMOD (p ^ e : ℕ)]) (hr : orderOf (lam : ZMod p) = r)
    (hle : r * p ^ a ≤ p ^ e) : DavenportFormula (r * p ^ a) (p ^ e) lam := sorry

/-- `cl:lem:large-cofactor`. -/
theorem davenportFormula_of_large_cofactor {m n p : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hord : orderOf (lam : ZMod n) = m) (hind : InductiveHypothesis m n) (hp : p.Prime)
    (hpn : p ∣ n) (hmin : ∀ q : ℕ, q.Prime → q ∣ n → p ≤ q) (hpp : ¬ IsPrimePow n)
    (hd : 2 ≤ orderOf (lam : ZMod p)) (hpd : 4 * orderOf (lam : ZMod p) + 1 ≤ p) :
    DavenportFormula m n lam := sorry

/-- `thm:main`, in terms of types. -/
theorem davenportFormula_of_faithful {m n : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hord : orderOf (lam : ZMod n) = m) : DavenportFormula m n lam := sorry

end Davenport

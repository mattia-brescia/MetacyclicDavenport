/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Metacyclic.Formula
public import Mathlib

/-!
# Skeleton: the last steps (Section 8)

**Provisional**, see `AGENTS.md`, section "Skeletons". Everything is stated in terms of types. For
`0 < m`, `0 < n` and `λ^m ≡ 1 (mod n)`, the faithfulness of the action is `orderOf (λ : ZMod n) = m`.
-/

@[expose] public section

namespace Davenport

/-- The bound `b < A` of `cl:lem:centralizer`: if `n` is not a prime power, `p ∣ n` is prime and
`d = ord_p(λ)`, then `m/d < n/p`. -/
theorem div_orderOf_lt_div {m n p : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hord : orderOf (lam : ZMod n) = m) (hp : p.Prime) (hpn : p ∣ n) (hpp : ¬ IsPrimePow n) :
    m / orderOf (lam : ZMod p) < n / p := sorry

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

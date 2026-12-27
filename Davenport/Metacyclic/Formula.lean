/-
Copyright (c) 2026 Mattia Brescia. Released under the Apache 2.0 license (see the file LICENSE).
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Invariants.Defs
public import Davenport.Metacyclic.Defs

/-!
# The formula for the multiwise Davenport constants, by type

The proof of the main theorem is an induction on the order of `G(m,n,λ)`. Since the group is
determined by the *type* `(m, n, λ)`, the induction is written in terms of the parameters only.

## Main definitions

* `Davenport.DavenportFormula m n lam` : the equalities `𝖽ₖ(G(m,n,λ)) = kn + m - 2`, `k ≥ 1`.
* `Davenport.InductiveHypothesis m n` : `eq:inductive-hypothesis`, the formula for all the types
  `(m', n', λ')` with faithful action, `n' ∣ n` and `m'n' < mn`.
-/

@[expose] public section

namespace Davenport

/-- The formula `𝖽ₖ(G(m,n,λ)) = kn + m - 2` for every `k ≥ 1`. -/
def DavenportFormula (m n : ℕ) (lam : ℤ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → smallDavenport k (MetacyclicGroup m n lam) = k * n + m - 2

/-- `eq:inductive-hypothesis`: the formula holds for every type `(m', n', λ')` with faithful action,
`n' ∣ n` and `m'n' < mn`. -/
def InductiveHypothesis (m n : ℕ) : Prop :=
  ∀ (m' n' : ℕ) (lam' : ℤ), 0 < m' → n' ∣ n → m' * n' < m * n →
    orderOf (lam' : ZMod n') = m' → DavenportFormula m' n' lam'

end Davenport

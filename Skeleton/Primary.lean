/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Metacyclic.Formula
public import Mathlib

/-!
# Skeleton: normal subgroups of prime power order (Section 7)

**Provisional**, see `AGENTS.md`, section "Skeletons". Everything is stated in terms of types. For
`0 < m`, `0 < n` and `λ^m ≡ 1 (mod n)`, the faithfulness of the action is `orderOf (λ : ZMod n) = m`.
-/

@[expose] public section

namespace Davenport

/-- `pp:thm:primary`: the type `(rp^a, p^e, λ)` with `ord_p(λ) = r` and `rp^a ≤ p^e`. -/
theorem davenportFormula_of_primary {p a e r : ℕ} {lam : ℤ} (hp : p.Prime) (he : 1 ≤ e) (hr0 : 0 < r)
    (hlam : lam ^ (r * p ^ a) ≡ 1 [ZMOD (p ^ e : ℕ)]) (hr : orderOf (lam : ZMod p) = r)
    (hle : r * p ^ a ≤ p ^ e) : DavenportFormula (r * p ^ a) (p ^ e) lam := sorry

end Davenport

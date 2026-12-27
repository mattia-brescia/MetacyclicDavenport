/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Frobenius.Reduced
public import Davenport.Transfer.KernelReduction
public import Mathlib

/-!
# Skeleton: the local alternative for cofactors two and three (Section 6.2)

**Provisional**: statements with `sorry`, see `AGENTS.md`, section "Skeletons".
-/

@[expose] public section

namespace Davenport

namespace FrobeniusData

variable {Q : Type*} [Group Q] {M q : ℕ} (F : FrobeniusData Q M q)

/-- `loc:thm:main`. -/
theorem LAs_of_cofactor_two_or_three (hM : 4 ≤ M) (hq : q.Prime) {c A b : ℕ} (hc : c = 2 ∨ c = 3)
    (hqM : q = M * c + 1) (hA : 1 ≤ A) (hb : 1 ≤ b) (hAb : b ≤ A + 1)
    (hcost : 0 ≤ ((A : ℤ) - b - M + 2) * q + b * (M + 1) - 2) : F.LAs A b := sorry

end FrobeniusData

end Davenport

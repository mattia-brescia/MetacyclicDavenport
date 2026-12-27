/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Frobenius.Reduced
public import Davenport.Transfer.KernelReduction
public import Mathlib

/-!
# Skeleton: the local alternative, summary (Section 6)

**Provisional**: statements with `sorry`, see `AGENTS.md`, section "Skeletons".
-/

@[expose] public section

namespace Davenport

namespace FrobeniusData

variable {Q : Type*} [Group Q] {M q : ℕ} (F : FrobeniusData Q M q)

/-- `tr:prop:local-input`. -/
theorem local_input (F : FrobeniusData Q M q) (hM : 2 ≤ M) (hq : q.Prime) {c A b : ℕ}
    (hqM : q = M * c + 1) (hA : 1 ≤ A) (hb : 1 ≤ b)
    (h : (M = 2 ∨ (M = 3 ∧ q = 7 ∧ b ≤ A)) ∨ (c = 1 ∧ 4 ≤ M ∧ M ≤ A + 2) ∨
      (4 ≤ M ∧ (c = 2 ∨ c = 3) ∧ b ≤ A + 1 ∧
        0 ≤ ((A : ℤ) - b - M + 2) * q + b * (M + 1) - 2)) : F.LAs A b := sorry

end FrobeniusData

end Davenport

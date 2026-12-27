/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Frobenius.Reduced
public import Davenport.Transfer.KernelReduction
public import Mathlib

/-!
# Skeleton: short product-one subsequences (Section 5)

**Provisional**: statements with `sorry`, see `AGENTS.md`, section "Skeletons".
-/

@[expose] public section

namespace Davenport

namespace FrobeniusData

variable {Q : Type*} [Group Q] {M q : ℕ} (F : FrobeniusData Q M q)

/-! ### Section 5: short product-one subsequences -/

/-- `thm:prime-kernel-short-extraction-general`: `𝗌_{≤q}(Q) ≤ q + M - 1`. -/
theorem sLE_le (F : FrobeniusData Q M q) (hM : 0 < M) (hq : q.Prime) :
    sLE q Q ≤ (q + M - 1 : ℕ) := sorry

/-- `thm:prime-kernel-short-extraction-general`, second assertion. -/
theorem hasDisjoint_short (F : FrobeniusData Q M q) (hM : 0 < M) (hq : q.Prime) {k : ℕ}
    {S : Multiset Q} (hS : k * q + M - 1 ≤ S.card) :
    HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ q) k S :=
  hasDisjoint_short_of_sLE_le_add hM (F.sLE_le hM hq) hS

end FrobeniusData

end Davenport

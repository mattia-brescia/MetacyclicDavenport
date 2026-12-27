/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Frobenius.Reduced
public import Davenport.Transfer.KernelReduction
public import Mathlib

/-!
# Skeleton: reductions for the local alternative (Section 6.1)

**Provisional**: statements with `sorry`, see `AGENTS.md`, section "Skeletons".
-/

@[expose] public section

namespace Davenport

namespace FrobeniusData

variable {Q : Type*} [Group Q] {M q : ℕ} (F : FrobeniusData Q M q)

/-! ### Section 6: the local alternative -/

/-- `loc:lem:moves`, part (1): disjoint short product-one subsequences with total saving at least
`(b-1)(q-M)` can be completed to `A + b - 1` of them. -/
theorem hasDisjoint_short_of_saving (F : FrobeniusData Q M q) (hM : 2 ≤ M) (hq : q.Prime)
    {A b : ℕ} (hA : 1 ≤ A) (hb : 1 ≤ b) {S : Multiset Q} (hS : S.card = A * q + b * M - 1) {P : Multiset (Multiset Q)}
    (hPS : P.sum ≤ S) (hP : ∀ T ∈ P, IsProductOne T ∧ T.card ≤ q) (hPcard : P.card ≤ A + b - 1)
    (hsav : (b - 1) * (q - M) ≤ (P.map fun T => q - T.card).sum) :
    HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ q) (A + b - 1) S := sorry

/-- `loc:lem:moves`, part (2). -/
theorem LAs_one (hM : 2 ≤ M) (hq : q.Prime) {A : ℕ} (hA : 1 ≤ A) : F.LAs A 1 := sorry

/-- `loc:lem:moves`, parts (3) and (4): in proving `LA_s(A,b)` by induction on `b` it is enough to
consider reduced sequences. -/
theorem LAs_of_forall_isReduced (hM : 2 ≤ M) (hq : q.Prime) {A b : ℕ} (hA : 1 ≤ A) (hb : 2 ≤ b)
    (hind : F.LAs A (b - 1)) (h : ∀ S, F.IsReduced A b S →
      HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ q) (A + b - 1) S) : F.LAs A b := sorry

end FrobeniusData

end Davenport

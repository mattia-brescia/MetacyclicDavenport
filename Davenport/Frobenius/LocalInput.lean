/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Frobenius.Reduced
public import Davenport.Frobenius.LocalCore
public import Davenport.Frobenius.CofactorOne
public import Davenport.Frobenius.Dihedral
public import Davenport.Frobenius.Three
public import Mathlib

/-!
# The cases of the local alternative used in the main theorem

This file covers `tr:prop:local-input`, which collects `loc:thm:dihedral`, `loc:thm:three`,
`loc:cor:cofactor-one` and `loc:thm:main`.

In the paper `d` is the order of the complement and `q = dc + 1`; here `d` is written `M`. The
conditions are listed in the order of the paper: `M = 2`, or `(M,q) = (3,7)` and `A ≥ b`; `c = 1`,
`M ≥ 4` and `A ≥ M - 2`; `M ≥ 4`, `c ∈ {2,3}`, `A ≥ b - 1` and
`(A - b - M + 2)q + b(M + 1) - 2 ≥ 0`, an inequality between integers.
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
        0 ≤ ((A : ℤ) - b - M + 2) * q + b * (M + 1) - 2)) : F.LAs A b := by
  rcases h with (h | ⟨h3, h7, hbA⟩) | ⟨hc, hM4, hMA⟩ | ⟨hM4, hc, hbA, hcost⟩
  · subst h
    exact F.LAs_of_two hq hA hb
  · subst h3 h7
    exact F.LAs_of_three hb hbA
  · subst hc
    exact F.LAs_of_cofactor_one hM4 hq (by rw [hqM, Nat.mul_one]) hMA hb
  · exact F.LAs_of_cofactor_two_or_three hM4 hq hc hqM hA hb hbA hcost

end FrobeniusData

end Davenport

/-
Copyright (c) 2026 Mattia Brescia. Released under the Apache 2.0 license (see the file LICENSE).
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.PresentedGroup

/-!
# Split metacyclic groups

For positive integers `m, n` and an integer `λ` with `λ ^ m ≡ 1 (mod n)`, the paper writes
`G(m,n,λ) = C_m ⋉_λ C_n = ⟨x, y ∣ x^m = y^n = 1, y^x = y^λ⟩`, where `y^x = x⁻¹yx`.

We use two descriptions.

* `Davenport.MetacyclicGroup m n lam` is the group given by this presentation, literally.
* `Davenport.IsSplitMetacyclic m n lam x y` says that the elements `x, y` of a group `G` exhibit
  `G` as the internal semidirect product of the normal subgroup `⟨y⟩` of order `n` and of the
  subgroup `⟨x⟩` of order `m`, with `x⁻¹yx = y^λ`. It is inherited by the coordinate subgroups
  `⟨x^t, y^s⟩` and by the corresponding quotients, and it is the form used in all the inductions.

The convention is the one of the paper: conjugation acts on the right, `y^x = x⁻¹yx`. Mathlib's
`SemidirectProduct N C φ` uses `φ c a = c a c⁻¹`, so that `φ x` is the *inverse* of the automorphism
`y ↦ y^λ`.

The action of `⟨x⟩` on `⟨y⟩` is faithful exactly when `orderOf (lam : ZMod n) = m`. This is weaker
than faithfulness modulo every prime divisor of `n`, and it does not require `m` and `n` to be
coprime.
-/

@[expose] public section

namespace Davenport

/-- The relations `x^m = 1`, `y^n = 1`, `x⁻¹yx = y^λ` on the free generators `x = of 0`,
`y = of 1`. -/
def metacyclicRels (m n : ℕ) (lam : ℤ) : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.of 0 ^ m, FreeGroup.of 1 ^ n,
    (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1 ^ lam)⁻¹}

/-- The group `G(m,n,λ) = ⟨x, y ∣ x^m = y^n = 1, x⁻¹yx = y^λ⟩`. When `0 < m`, `0 < n` and
`λ^m ≡ 1 (mod n)` it is the split metacyclic group `C_m ⋉_λ C_n`, of order `m * n`. -/
abbrev MetacyclicGroup (m n : ℕ) (lam : ℤ) : Type :=
  PresentedGroup (metacyclicRels m n lam)

/-- The elements `x, y` exhibit the group `G` as the split metacyclic group `G(m,n,λ)`: `x` has
order `m > 0`, `y` has order `n > 0`, `x⁻¹yx = y^λ`, and `G = ⟨y⟩⟨x⟩` with `⟨y⟩ ∩ ⟨x⟩ = 1`. -/
structure IsSplitMetacyclic {G : Type*} [Group G] (m n : ℕ) (lam : ℤ) (x y : G) : Prop where
  pos_left : 0 < m
  pos_right : 0 < n
  orderOf_x : orderOf x = m
  orderOf_y : orderOf y = n
  conj_y : x⁻¹ * y * x = y ^ lam
  inf_eq_bot : Subgroup.zpowers y ⊓ Subgroup.zpowers x = ⊥
  sup_eq_top : Subgroup.zpowers y ⊔ Subgroup.zpowers x = ⊤

end Davenport

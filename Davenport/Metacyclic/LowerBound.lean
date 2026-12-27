/-
Copyright (c) 2026 Mattia Brescia. Released under the Apache 2.0 license (see the file LICENSE).
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Metacyclic.Presentation
import Davenport.Invariants.Basic
import Davenport.Invariants.Cyclic
import Davenport.Transfer.ShortPacking
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# The lower bound for the Davenport constants of split metacyclic groups

This file proves `eq:intro-lower`: `𝖽ₖ(G(m,n,λ)) ≥ kn + m - 2` for every `k ≥ 1`, regardless of the
action. The paper considers the sequence `x^{[m-1]} y^{[kn-1]}`. Here the bound is a case of the
inequality `𝖽ₖ(N) + 𝖽(G/N) ≤ 𝖽ₖ(G)`, which holds for every normal subgroup `N` of a finite group
`G`: for `N = ⟨y⟩`, the groups `N` and `G/N` are cyclic of order `n` and `m`, respectively.
-/

@[expose] public section

namespace Davenport

namespace IsSplitMetacyclic

variable {G : Type*} [Group G] {m n : ℕ} {lam : ℤ} {x y : G}

/-- `eq:intro-lower`: `𝖽ₖ(G(m,n,λ)) ≥ kn + m - 2`, regardless of the action. -/
theorem le_smallDavenport (h : IsSplitMetacyclic m n lam x y) {k : ℕ} (hk : 1 ≤ k) :
    k * n + m - 2 ≤ smallDavenport k G := by
  have := h.finite
  have : NeZero m := ⟨h.pos_left.ne'⟩
  -- `𝖽ₖ(N) = kn - 1`
  have hN : smallDavenport k h.cls.ker = k * n - 1 := by
    have : IsCyclic h.cls.ker := h.ker_cls ▸ inferInstance
    rw [smallDavenport_of_isCyclic hk, h.ker_cls, Nat.card_zpowers, h.orderOf_y]
  -- `𝖽(G/N) = m - 1`
  have hC : smallDavenport 1 (G ⧸ h.cls.ker) = m - 1 := by
    rw [smallDavenport_congr (QuotientGroup.quotientKerEquivOfSurjective _ h.cls_surjective),
      smallDavenport_of_isCyclic le_rfl, one_mul, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod]
  have h1 := smallDavenport_add_smallDavenport_quotient_le h.cls.ker hk
  have h2 : 0 < k * n := Nat.mul_pos hk h.pos_right
  have h3 := h.pos_left
  omega

end IsSplitMetacyclic

end Davenport

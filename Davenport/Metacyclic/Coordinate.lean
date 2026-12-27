/-
Copyright (c) 2026 Mattia Brescia. Released under the Apache 2.0 license (see the file LICENSE).
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# Coordinate subgroups

In the paper the subgroups of `G = NC` of the form `AB`, with `A ≤ N` and `B ≤ C`, are written
`⟨x^t, y^s⟩`. This file defines them.
-/

@[expose] public section

namespace Davenport

variable {G : Type*} [Group G]

/-- The coordinate subgroup `⟨x^t, y^s⟩`. -/
def coordSubgroup (x y : G) (t s : ℕ) : Subgroup G := Subgroup.closure {x ^ t, y ^ s}

theorem pow_left_mem_coordSubgroup (x y : G) (t s : ℕ) : x ^ t ∈ coordSubgroup x y t s :=
  Subgroup.subset_closure (by simp)

theorem pow_right_mem_coordSubgroup (x y : G) (t s : ℕ) : y ^ s ∈ coordSubgroup x y t s :=
  Subgroup.subset_closure (by simp)

end Davenport

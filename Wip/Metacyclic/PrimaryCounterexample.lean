/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Invariants.Basic
public import Davenport.Metacyclic.Formula
public import Mathlib

/-!
# The statement of `Skeleton/Primary.lean` is false for `r = 0`

This file is not meant for `Davenport/`. It documents why `davenportFormula_of_primary`, as stated
in `Skeleton/Primary.lean`, cannot be proved; it can be deleted when that statement is corrected.

The hypotheses of the skeleton do not exclude `r = 0`, i.e. `p ∣ λ`, since `orderOf (λ : ZMod p)` is
`0` when `λ` is not a unit. Then `m = r p^a = 0`, the relations `x^0 = 1` and `x⁻¹yx = y^λ` give
`y = 1`, and `G(0, p^e, λ) = ⟨x⟩` is infinite cyclic. The supremum which defines `𝖽ₖ` is then taken
over an unbounded set of natural numbers, and its value is `0` instead of `kp^e - 2`. The smallest
case is `p = 3`, `a = 0`, `e = 1`, `r = 0`, `λ = 0`, `k = 1`.
-/

@[expose] public section

namespace Davenport

/-- If some homomorphism `f : G → ℤ` is not trivial, then `𝖽ₖ(G)`, the supremum in `ℕ` of an
unbounded set, is `0` for every `k ≥ 1`. -/
theorem smallDavenport_eq_zero_of_hom {G : Type*} [Group G] (f : G →* Multiplicative ℤ) {x : G}
    (hx : f x ≠ 1) {k : ℕ} (hk : 1 ≤ k) : smallDavenport k G = 0 := by
  refine Nat.sSup_of_not_bddAbove fun ⟨N, hN⟩ => ?_
  -- the sequence `x^{[N+1]}` has no product-one subsequence
  have h : N + 1 ≤ N := hN ⟨Multiset.replicate (N + 1) x, Multiset.card_replicate _ _, fun h => ?_⟩
  · omega
  obtain ⟨T, hT, hT0, hT1⟩ := hasDisjoint_one.1 (h.mono_num hk)
  obtain ⟨j, -, rfl⟩ := Multiset.le_replicate_iff.1 hT
  rw [prodSet_replicate, Set.mem_singleton_iff] at hT1
  have h1 := congrArg Multiplicative.toAdd (congrArg f hT1)
  rw [map_one, map_pow, toAdd_pow, toAdd_one, nsmul_eq_mul, zero_eq_mul] at h1
  rcases h1 with h1 | h1
  · exact hT0 (by rw [Nat.cast_eq_zero.1 h1, Multiset.replicate_zero])
  · exact hx (toAdd_eq_zero.1 h1)

/-- `𝖽(G(0,3,0)) = 0`, while the formula would give `1`. -/
theorem not_davenportFormula_zero : ¬ DavenportFormula 0 3 0 := by
  intro h
  let f : MetacyclicGroup 0 3 0 →* Multiplicative ℤ :=
    PresentedGroup.toGroup (f := ![Multiplicative.ofAdd 1, 1]) (by
      intro r hr
      rcases hr with rfl | rfl | rfl <;> simp)
  have h1 : f (PresentedGroup.of 0) ≠ 1 := by
    simp only [f, PresentedGroup.toGroup.of]
    decide
  have h2 := h 1 le_rfl
  rw [smallDavenport_eq_zero_of_hom f h1 le_rfl] at h2
  omega

/-- The negation of the statement of `Skeleton/Primary.lean`. -/
theorem not_forall_davenportFormula_of_primary :
    ¬ ∀ {p a e r : ℕ} {lam : ℤ} (_ : p.Prime) (_ : 1 ≤ e)
      (_ : lam ^ (r * p ^ a) ≡ 1 [ZMOD (p ^ e : ℕ)]) (_ : orderOf (lam : ZMod p) = r)
      (_ : r * p ^ a ≤ p ^ e), DavenportFormula (r * p ^ a) (p ^ e) lam := fun h => by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h0 := h (p := 3) (a := 0) (e := 1) (r := 0) (lam := 0) Nat.prime_three le_rfl (by simp)
    (by simp) (by simp)
  exact not_davenportFormula_zero (by simpa using h0)

end Davenport

/-
Copyright (c) 2026 Mattia Brescia. Released under the Apache 2.0 license (see the file LICENSE).
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Invariants.Defs
import Davenport.Invariants.Basic
import Davenport.Sequences.Basic

/-!
# The longest minimal product-one sequences

A product-one sequence is *minimal* here if no proper non-empty subsequence is product-one. The
largest length of such a sequence is the invariant `e(G)` of Babu, Bera, Ghosh and Sury, which is
considered in Section 9 of arXiv:2612.37532v1, after `cor:eta`. It is not the large Davenport
constant, which is the largest length of a product-one sequence that cannot be *divided* into two
product-one sequences.

## Main statements

* `Davenport.isGreatest_eInv` : if `G` is finite, the maximum exists.
* `Davenport.fInv_le_eInv`, `Davenport.eInv_le` : `f(G) ≤ e(G) ≤ 𝖽(G) + 1`.
* `Davenport.eInv_lt_of_fInv_lt` : if `f(G) < 𝖽(G) + 1`, then `e(G) < 𝖽(G) + 1`.
-/

@[expose] public section

namespace Davenport

/-- The invariant `e(G)`: the largest length of a product-one sequence over `G` which contains no
proper non-empty product-one subsequence. -/
noncomputable def eInv (G : Type*) [Monoid G] : ℕ :=
  sSup {n : ℕ | ∃ S : Multiset G, S.card = n ∧ IsProductOne S ∧ ∀ T < S, ¬ IsProductOne T}

variable {G : Type*} [Group G] [Finite G]

/-- A sequence without proper product-one subsequences has length at most `𝖽(G) + 1`. -/
theorem card_le_of_forall_lt_not_isProductOne {S : Multiset G}
    (hS : ∀ T < S, ¬ IsProductOne T) : S.card ≤ smallDavenport 1 G + 1 := by
  rcases S.empty_or_exists_mem with rfl | ⟨g, hg⟩
  · simp
  · obtain ⟨U, rfl⟩ := Multiset.exists_cons_of_mem hg
    rw [Multiset.card_cons]
    refine Nat.succ_le_succ (card_le_smallDavenport fun h => ?_)
    obtain ⟨T, hT, hT1⟩ := hasDisjoint_one.1 h
    exact hS T (hT.trans_lt (Multiset.lt_cons_self U g)) hT1

/-- For a finite group `G`, `e(G)` is a maximum. -/
theorem isGreatest_eInv (G : Type*) [Group G] [Finite G] :
    IsGreatest {n : ℕ | ∃ S : Multiset G, S.card = n ∧ IsProductOne S ∧
      ∀ T < S, ¬ IsProductOne T} (eInv G) := by
  have hbdd : BddAbove {n : ℕ | ∃ S : Multiset G, S.card = n ∧ IsProductOne S ∧
      ∀ T < S, ¬ IsProductOne T} :=
    ⟨smallDavenport 1 G + 1, by
      rintro _ ⟨S, rfl, -, hS⟩
      exact card_le_of_forall_lt_not_isProductOne hS⟩
  refine ⟨Nat.sSup_mem ⟨1, {1}, rfl, ⟨by simp, by simp⟩, fun T hT hT1 => ?_⟩ hbdd,
    fun n hn => le_csSup hbdd hn⟩
  exact hT1.1 (Multiset.card_eq_zero.1 (by simpa using Multiset.card_lt_card hT))

/-- The length of a minimal product-one sequence is at most `e(G)`. -/
theorem card_le_eInv {S : Multiset G} (h1 : IsProductOne S) (hS : ∀ T < S, ¬ IsProductOne T) :
    S.card ≤ eInv G :=
  (isGreatest_eInv G).2 ⟨S, rfl, h1, hS⟩

/-- `f(G) ≤ e(G)`. -/
theorem fInv_le_eInv (G : Type*) [Group G] [Finite G] : fInv G ≤ eInv G := by
  refine Nat.sInf_le ⟨?_, fun S hS => ?_⟩
  · obtain ⟨S, hS, h1, -⟩ := (isGreatest_eInv G).1
    exact hS ▸ h1.card_pos
  · obtain ⟨T, hTS, hT⟩ := exists_isProductOne_of_smallDavenport_lt (S := S) (by omega)
    obtain ⟨U, hU, hmin⟩ := (wellFounded_lt (α := Multiset G)).has_min
      {T | T ≤ S ∧ IsProductOne T} ⟨T, hTS, hT⟩
    exact ⟨U, hU.1, hU.2,
      card_le_eInv hU.2 fun T hT hT1 => hmin T ⟨hT.le.trans hU.1, hT1⟩ hT⟩

/-- `e(G) ≤ 𝖽(G) + 1`. -/
theorem eInv_le (G : Type*) [Group G] [Finite G] : eInv G ≤ smallDavenport 1 G + 1 := by
  obtain ⟨S, hS, -, h⟩ := (isGreatest_eInv G).1
  exact hS ▸ card_le_of_forall_lt_not_isProductOne h

/-- If `f(G) < 𝖽(G) + 1`, then `e(G) < 𝖽(G) + 1`: a minimal product-one sequence of length
`𝖽(G) + 1` would contain a product-one subsequence of length at most `f(G)`. -/
theorem eInv_lt_of_fInv_lt (h : fInv G < smallDavenport 1 G + 1) :
    eInv G < smallDavenport 1 G + 1 := by
  refine (eInv_le G).lt_of_ne fun he => ?_
  obtain ⟨S, hS, -, hmin⟩ := (isGreatest_eInv G).1
  obtain ⟨T, hTS, hT, hcard⟩ := exists_isProductOne_card_le_fInv (S := S) (by omega)
  refine hmin T (hTS.lt_of_ne ?_) hT
  rintro rfl
  omega

end Davenport

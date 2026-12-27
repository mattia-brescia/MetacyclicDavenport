/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Frobenius.Reduced
public import Davenport.Frobenius.ShortExtraction
public import Davenport.Sequences.CyclicPermutations
public import Davenport.Frobenius.Structure
public import Davenport.Frobenius.Insertion
public import Davenport.Frobenius.Cosets
public import Davenport.Frobenius.HeavyClass
public import Davenport.Frobenius.Moves
public import Mathlib

/-!
# The local alternative for `q = M + 1`

This file covers `loc:cor:cofactor-one`: if `q = M + 1` is prime, `M ≥ 4` and `A ≥ M - 2`, then
`LA_s(A,b)` holds for every `b ≥ 1`. As in the paper, one shows that for `b ≥ 2` there are no
reduced sequences (`loc:def:reduced`), by means of `thm:prime-kernel-short-extraction-general`,
`loc:lem:fixed-points` and `loc:pre:completion`.

The first section contains elementary remarks on the `N`-blocks consisting of external terms, which
are used also for `loc:thm:three`.

## Main statements

* `Davenport.FrobeniusData.not_isReduced_of_cofactor_one` : there are no reduced sequences.
* `Davenport.FrobeniusData.LAs_of_cofactor_one` : `loc:cor:cofactor-one`.
-/

@[expose] public section

namespace Davenport

namespace FrobeniusData

variable {Q : Type*} [Group Q] {M q : ℕ} (F : FrobeniusData Q M q)

/-! ### Blocks of external terms -/

/-- An `N`-block consisting of external terms has at least two terms. -/
theorem two_le_card_of_isBlock {B : Multiset Q} (hB : IsBlock F.N B) (hE : ∀ g ∈ B, g ∉ F.N) :
    2 ≤ B.card := by
  by_contra! hlt
  obtain ⟨g, rfl⟩ := Multiset.card_eq_one.1 (le_antisymm (Nat.lt_succ_iff.1 hlt) hB.card_pos)
  exact hE g (Multiset.mem_singleton_self g) (F.isBlock_N_singleton.1 hB)

/-- If `T + U` and `T` are `N`-blocks and `U` is not empty, then `U` is an `N`-block. -/
theorem isBlock_of_isBlock_add {T U : Multiset Q} (h : IsBlock F.N (T + U)) (hT : IsBlock F.N T)
    (hU : U ≠ 0) : IsBlock F.N U := by
  rw [isBlock_N_iff] at h hT ⊢
  refine ⟨hU, ?_⟩
  have h1 := h.2
  rwa [Multiset.map_add, Multiset.sum_add, hT.2, zero_add] at h1

/-- The normal terms of a `u`-short-free sequence, `u ≥ 1`, are different from `1`. -/
theorem mem_N_and_ne_one_of_mem_normal {u : ℕ} (hu : 1 ≤ u) {S : Multiset Q}
    (hS : IsShortFree u S) : ∀ r ∈ F.normal S, r ∈ F.N ∧ r ≠ 1 := by
  intro r hr
  refine ⟨(F.mem_normal.1 hr).2, ?_⟩
  rintro rfl
  exact hS ⟨{1}, Multiset.singleton_le.2 (F.mem_normal.1 hr).1, ⟨by simp, by simp⟩, by simpa⟩

/-! ### The case `q = M + 1` -/

/-- An `N`-block of length `M + 1`, where `M` is even, contains an `N`-block of length at most
`M/2`. -/
theorem exists_isBlock_card_le_half (hM : 0 < M) (hM2 : Even M) {B : Multiset Q}
    (hB : IsBlock F.N B) (hcard : B.card = M + 1) : ∃ T ≤ B, IsBlock F.N T ∧ T.card ≤ M / 2 := by
  obtain ⟨m, rfl⟩ := hM2
  obtain ⟨T, hTB, hT, hTM⟩ := hasDisjoint_one.1
    (F.hasDisjoint_isBlock_of_mul_le hM (k := 1) (S := B) (by omega))
  obtain ⟨U, rfl⟩ := Multiset.le_iff_exists_add.1 hTB
  rw [Multiset.card_add] at hcard
  have hU : IsBlock F.N U :=
    F.isBlock_of_isBlock_add hB hT (Multiset.card_pos.1 (by omega))
  rcases le_total T.card U.card with h | h
  · exact ⟨T, hTB, hT, by omega⟩
  · exact ⟨U, Multiset.le_add_left U T, hU, by omega⟩

/-- The main step of `loc:cor:cofactor-one`: if `q = M + 1`, `M ≥ 4`, `A ≥ M - 2` and `b ≥ 2`, there
are no reduced sequences for `(A,b)`. A product-one subsequence of `E` of length at most `q` would
have length `M + 1`; it would then contain a minimal `N`-block of length `ℓ`, `2 ≤ ℓ ≤ M/2`, which
could be completed by at most `M/2` normal terms. -/
theorem not_isReduced_of_cofactor_one (F : FrobeniusData Q M q) (hM : 4 ≤ M) (hq : q.Prime)
    (hqM : q = M + 1) {A b : ℕ} (hA : M ≤ A + 2) (hb : 2 ≤ b) {S : Multiset Q} :
    ¬ F.IsReduced A b S := by
  intro hS
  have hM2 : Even M := by
    have h := hq.even_sub_one (by omega)
    rwa [hqM, Nat.add_sub_cancel] at h
  have hbM : 2 * M ≤ b * M := Nat.mul_le_mul_right M hb
  -- there are at least `M/2` normal terms
  have hR : M / 2 ≤ (F.normal S).card := by
    have h1 := F.card_external_le (by omega) hq hS.isShortFree
    have h2 := F.card_external_add_card_normal S
    have h3 := hS.card_eq
    have h4 : q * (M - 1) ≤ A * q + q := by
      rw [← Nat.succ_mul, Nat.mul_comm]
      exact Nat.mul_le_mul_right q (by omega)
    omega
  -- `E` contains a product-one subsequence of length `M + 1`
  obtain ⟨B, hBE, hB, hBq⟩ := hasDisjoint_one.1 (F.hasDisjoint_short (by omega) hq (k := 1)
    (S := F.external S) (by have := hS.lt_card_external; omega))
  have hBcard : B.card = M + 1 := by
    by_contra hne
    exact hS.isShortFree ⟨B, hBE.trans (F.external_le S), hB, by omega⟩
  -- it contains a minimal `N`-block of length at most `M/2`
  obtain ⟨T, hTB, hT, hTcard⟩ :=
    F.exists_isBlock_card_le_half (by omega) hM2 (hB.isBlock F.N) hBcard
  obtain ⟨T', hT'T, hT'⟩ := hT.exists_isMinimalBlock_le
  have hT'E : T' ≤ F.external S := hT'T.trans (hTB.trans hBE)
  have hT'2 := F.two_le_card_of_isBlock hT'.1 fun g hg =>
    (F.mem_external.1 (Multiset.mem_of_le hT'E hg)).2
  -- which can be completed
  obtain ⟨U, hUR, hUcard, hU⟩ := F.exists_completion hq hT' (c' := M / 2) (by
      have h1 := Nat.mul_le_mul_left (M / 2) hT'2
      obtain ⟨m, rfl⟩ := hM2
      omega)
    (F.mem_N_and_ne_one_of_mem_normal (by omega) hS.isShortFree) hR
  refine hS.isShortFree ⟨T' + U, ?_, hU, ?_⟩
  · calc T' + U ≤ F.external S + F.normal S := add_le_add hT'E hUR
      _ = S := F.external_add_normal S
  · have h1 := Multiset.card_le_card hT'T
    rw [Multiset.card_add]
    omega

/-- `loc:cor:cofactor-one`: if `q = M + 1` is prime, `M ≥ 4` and `A ≥ M - 2`, then `LA_s(A,b)` holds
for every `b ≥ 1`. -/
theorem LAs_of_cofactor_one (F : FrobeniusData Q M q) (hM : 4 ≤ M) (hq : q.Prime)
    (hqM : q = M + 1) {A b : ℕ} (hA : M ≤ A + 2) (hb : 1 ≤ b) : F.LAs A b := by
  induction b, hb using Nat.le_induction with
  | base => exact F.LAs_one (by omega) hq (by omega)
  | succ b hb ih =>
    exact F.LAs_of_forall_isReduced (by omega) hq (by omega) (by omega) ih fun S hS =>
      absurd hS (F.not_isReduced_of_cofactor_one hM hq hqM hA (by omega))

end FrobeniusData

end Davenport

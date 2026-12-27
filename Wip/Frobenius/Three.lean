/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Frobenius.Reduced
public import Skeleton.FrobeniusTools
public import Wip.Frobenius.Moves
public import Mathlib

/-!
# The local alternative for complements of order three

This file covers `loc:thm:three`: if `(M,q) = (3,7)`, then `LA_s(A,b)` holds whenever `A ≥ b ≥ 1`.

## Main statements

* `Davenport.FrobeniusData.hasDisjoint_completion` : `loc:pre:completion` for several disjoint
  minimal `N`-blocks.
* `Davenport.FrobeniusData.hasDisjoint_short_of_hasDisjoint` : `loc:lem:moves`, part (1), for
  product-one subsequences whose lengths have a common bound.
* `Davenport.FrobeniusData.hasDisjoint_pairs_triples` : minimal `N`-blocks of length two and three.
* `Davenport.FrobeniusData.LAs_of_three` : `loc:thm:three`.
-/

@[expose] public section

namespace Davenport

/-! ### Pairs and subsequences of given length -/

section Families

variable {α : Type*}

/-- Two sequences of the same length can be paired term by term. -/
theorem hasDisjoint_pairs {X Y : Multiset α} (h : X.card = Y.card) :
    HasDisjoint (fun T => ∃ x ∈ X, ∃ y ∈ Y, T = {x, y}) X.card (X + Y) := by
  induction X using Multiset.induction_on generalizing Y with
  | empty => exact hasDisjoint_zero
  | cons x X ih =>
    rw [Multiset.card_cons] at h ⊢
    obtain ⟨y, Y, rfl, hY⟩ := Multiset.card_eq_succ_iff.1 h.symm
    refine hasDisjoint_succ.2 ⟨{x, y}, X + Y, ?_, ⟨x, Multiset.mem_cons_self x X, y,
      Multiset.mem_cons_self y Y, rfl⟩, (ih hY.symm).mono ?_⟩
    · rw [Multiset.insert_eq_cons, ← Multiset.singleton_add x, ← Multiset.singleton_add x X,
        ← Multiset.singleton_add y Y]
      abel
    · rintro T - ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, Multiset.mem_cons_of_mem ha, b, Multiset.mem_cons_of_mem hb, rfl⟩

/-- A sequence of length at least `kn` contains `k` disjoint subsequences of length `n`. -/
theorem hasDisjoint_card_eq {k n : ℕ} {X : Multiset α} (h : k * n ≤ X.card) :
    HasDisjoint (fun T => T.card = n) k X := by
  induction k generalizing X with
  | zero => exact hasDisjoint_zero
  | succ k ih =>
    rw [Nat.succ_mul] at h
    obtain ⟨T, hTX, hT⟩ := exists_le_card_eq (S := X) (n := n) (by omega)
    obtain ⟨U, rfl⟩ := Multiset.le_iff_exists_add.1 hTX
    rw [Multiset.card_add] at h
    exact hasDisjoint_succ.2 ⟨T, U, rfl, hT, ih (by omega)⟩

end Families

namespace FrobeniusData

/-! ### Completion of several blocks -/

section Completion

variable {Q : Type*} [Group Q] {M q : ℕ} (F : FrobeniusData Q M q)

/-- `loc:pre:completion` for several blocks. Let `E` contain `k` disjoint minimal `N`-blocks `B`,
each of which can be completed by means of at most `c_B ≤ C` normal terms to a product-one sequence
of length at most `L`. If `R` consists of at least `kC` elements of `N`, different from `1`, then
`E · R` contains `k` disjoint product-one subsequences of length at most `L`. -/
theorem hasDisjoint_completion (hq : q.Prime) {C L k : ℕ} {E R : Multiset Q}
    (hE : HasDisjoint (fun B => IsMinimalBlock F.N B ∧
      ∃ c ≤ C, q - 1 ≤ c * B.card ∧ B.card + c ≤ L) k E)
    (hR : ∀ r ∈ R, r ∈ F.N ∧ r ≠ 1) (hcard : k * C ≤ R.card) :
    HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ L) k (E + R) := by
  induction k generalizing E R with
  | zero => exact hasDisjoint_zero
  | succ k ih =>
    obtain ⟨B, E, rfl, ⟨hB, c, hcC, hc, hcL⟩, hE⟩ := hasDisjoint_succ.1 hE
    rw [Nat.succ_mul] at hcard
    obtain ⟨U, hUR, hUc, hU⟩ := F.exists_completion hq hB hc hR (by omega)
    obtain ⟨R, rfl⟩ := Multiset.le_iff_exists_add.1 hUR
    rw [Multiset.card_add] at hcard
    refine hasDisjoint_succ.2 ⟨B + U, E + R, by abel, ⟨hU, ?_⟩,
      ih hE (fun r hr => hR r (Multiset.mem_add.2 (Or.inr hr))) (by omega)⟩
    rw [Multiset.card_add]
    omega

/-- `loc:lem:moves`, part (1), for `k` disjoint product-one subsequences of length at most `L`. -/
theorem hasDisjoint_short_of_hasDisjoint (F : FrobeniusData Q M q) (hM : 2 ≤ M) (hq : q.Prime)
    {A b L k : ℕ} (hA : 1 ≤ A) (hb : 1 ≤ b) {S : Multiset Q} (hS : S.card = A * q + b * M - 1)
    (hL : L ≤ q) (hk : k ≤ A + b - 1) (hsav : (b - 1) * (q - M) ≤ k * (q - L))
    (h : HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ L) k S) :
    HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ q) (A + b - 1) S := by
  obtain ⟨P, rfl, hP, hPS⟩ := h
  refine F.hasDisjoint_short_of_saving hM hq hA hb hS hPS
    (fun T hT => ⟨(hP T hT).1, (hP T hT).2.trans hL⟩) hk (hsav.trans ?_)
  have h1 := Multiset.card_nsmul_le_sum (s := P.map fun T => q - T.card) (a := q - L) (by
    intro x hx
    obtain ⟨T, hT, rfl⟩ := Multiset.mem_map.1 hx
    exact Nat.sub_le_sub_left (hP T hT).2 q)
  rwa [Multiset.card_map, smul_eq_mul] at h1

/-- An `N`-block consisting of external terms has at least two terms. -/
theorem two_le_card_of_isBlock {B : Multiset Q} (hB : IsBlock F.N B) (hE : ∀ g ∈ B, g ∉ F.N) :
    2 ≤ B.card := by
  by_contra! hlt
  obtain ⟨g, rfl⟩ := Multiset.card_eq_one.1 (le_antisymm (Nat.lt_succ_iff.1 hlt) hB.card_pos)
  exact hE g (Multiset.mem_singleton_self g) (F.isBlock_N_singleton.1 hB)

/-- If an `N`-block `T + U` contains the `N`-block `T` properly, then `U` is an `N`-block. -/
theorem isBlock_of_isBlock_add {T U : Multiset Q} (h : IsBlock F.N (T + U)) (hT : IsBlock F.N T)
    (hU : U ≠ 0) : IsBlock F.N U := by
  rw [isBlock_N_iff] at h hT ⊢
  refine ⟨hU, ?_⟩
  have h1 := h.2
  rwa [Multiset.map_add, Multiset.sum_add, hT.2, zero_add] at h1

/-- An `N`-block consisting of at most three external terms is minimal. -/
theorem isMinimalBlock_of_card_le_three {B : Multiset Q} (hB : IsBlock F.N B)
    (hE : ∀ g ∈ B, g ∉ F.N) (h3 : B.card ≤ 3) : IsMinimalBlock F.N B := by
  refine ⟨hB, fun T hTB hT => ?_⟩
  obtain ⟨U, rfl⟩ := Multiset.le_iff_exists_add.1 hTB.le
  have hU : IsBlock F.N U := F.isBlock_of_isBlock_add hB hT fun h => by simp [h] at hTB
  have h1 := F.two_le_card_of_isBlock hT fun g hg => hE g (Multiset.mem_add.2 (Or.inl hg))
  have h2 := F.two_le_card_of_isBlock hU fun g hg => hE g (Multiset.mem_add.2 (Or.inr hg))
  rw [Multiset.card_add] at h3
  omega

end Completion

/-! ### The case `(M,q) = (3,7)` -/

variable {Q : Type*} [Group Q] {q : ℕ} (F : FrobeniusData Q 3 q)

/-- For `M = 3` the external terms belong to the two opposite classes `u` and `-u`. -/
theorem filter_cl_add_filter_cl_neg {u : ZMod 3} (hu : u ≠ 0) (S : Multiset Q) :
    (S.filter fun g => F.cl g = u) + (S.filter fun g => F.cl g = -u) = F.external S := by
  classical
  have h1 : ∀ u i : ZMod 3, u ≠ 0 → ((i ≠ 0 ∧ i = u) ↔ i = u) ∧ ((i ≠ 0 ∧ i ≠ u) ↔ i = -u) := by
    decide
  rw [← Multiset.filter_add_not (fun g => F.cl g = u) (F.external S), external,
    Multiset.filter_filter, Multiset.filter_filter]
  congr 1
  · refine Multiset.filter_congr fun g _ => ?_
    rw [and_comm, F.mem_N_iff]
    exact (h1 u (F.cl g) hu).1.symm
  · refine Multiset.filter_congr fun g _ => ?_
    rw [and_comm, F.mem_N_iff]
    exact (h1 u (F.cl g) hu).2.symm

/-- For `M = 3`, two terms of opposite non-zero classes form a minimal `N`-block. -/
theorem isMinimalBlock_pair {u : ZMod 3} (hu : u ≠ 0) {x y : Q} (hx : F.cl x = u)
    (hy : F.cl y = -u) : IsMinimalBlock F.N ({x, y} : Multiset Q) := by
  refine F.isMinimalBlock_of_card_le_three (F.isBlock_N_iff.2 ⟨by simp, by simp [hx, hy]⟩) ?_
    (by simp)
  intro g hg
  rw [F.mem_N_iff]
  rcases Multiset.mem_cons.1 hg with rfl | hg
  · rwa [hx]
  · rw [Multiset.mem_singleton.1 hg, hy]
    exact neg_ne_zero.2 hu

/-- For `M = 3`, three terms of the same non-zero class form a minimal `N`-block. -/
theorem isMinimalBlock_triple {u : ZMod 3} (hu : u ≠ 0) {T : Multiset Q}
    (hT : ∀ g ∈ T, F.cl g = u) (hcard : T.card = 3) : IsMinimalBlock F.N T := by
  have h3 : ∀ u : ZMod 3, 3 • u = 0 := by decide
  refine F.isMinimalBlock_of_card_le_three (F.isBlock_N_iff.2 ⟨?_, ?_⟩) ?_ hcard.le
  · rintro rfl
    simp at hcard
  · rw [Multiset.map_congr rfl hT, Multiset.map_const', Multiset.sum_replicate, hcard, h3]
  · intro g hg
    rwa [F.mem_N_iff, hT g hg]

/-- Let `X` and `Y` consist of terms of the opposite non-zero classes `u` and `-u`, with
`|Y| ≤ |X|`. Forming first `|Y|` pairs and then triples of the remaining terms of `X`, one obtains
`|Y| + ⌊(|X| - |Y|)/3⌋` disjoint minimal `N`-blocks of length two or three. -/
theorem hasDisjoint_pairs_triples {u : ZMod 3} (hu : u ≠ 0) {X Y : Multiset Q}
    (hX : ∀ g ∈ X, F.cl g = u) (hY : ∀ g ∈ Y, F.cl g = -u) (hYX : Y.card ≤ X.card) :
    HasDisjoint (fun B => IsMinimalBlock F.N B ∧ (B.card = 2 ∨ B.card = 3))
      (Y.card + (X.card - Y.card) / 3) (X + Y) := by
  obtain ⟨X₁, hX₁, hcard⟩ := exists_le_card_eq hYX
  obtain ⟨X₂, rfl⟩ := Multiset.le_iff_exists_add.1 hX₁
  have h1 : HasDisjoint (fun B => IsMinimalBlock F.N B ∧ (B.card = 2 ∨ B.card = 3)) Y.card
      (X₁ + Y) := by
    rw [← hcard]
    refine (hasDisjoint_pairs hcard).mono ?_
    rintro T - ⟨x, hx, y, hy, rfl⟩
    exact ⟨F.isMinimalBlock_pair hu (hX x (Multiset.mem_add.2 (Or.inl hx))) (hY y hy),
      Or.inl rfl⟩
  have h2 : HasDisjoint (fun B => IsMinimalBlock F.N B ∧ (B.card = 2 ∨ B.card = 3))
      (X₂.card / 3) X₂ :=
    (hasDisjoint_card_eq (Nat.div_mul_le_self _ 3)).mono fun T hT h3 =>
      ⟨F.isMinimalBlock_triple hu
        (fun g hg => hX g (Multiset.mem_add.2 (Or.inr (Multiset.mem_of_le hT hg)))) h3, Or.inr h3⟩
  have h3 := h1.add h2
  rwa [Multiset.card_add, hcard, Nat.add_sub_cancel_left, add_right_comm]

end FrobeniusData

/-- The proof of `loc:thm:three` for a reduced sequence `S`, where `u` is a non-zero class which
contains at least half of the external terms of `S`. -/
theorem FrobeniusData.hasDisjoint_short_of_three {Q : Type*} [Group Q] (F : FrobeniusData Q 3 7)
    {A b : ℕ} (hb : 2 ≤ b) (hAb : b ≤ A) {S : Multiset Q} (hS : F.IsReduced A b S) {u : ZMod 3}
    (hu : u ≠ 0)
    (h : (S.filter fun g => F.cl g = -u).card ≤ (S.filter fun g => F.cl g = u).card) :
    HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ 7) (A + b - 1) S := by
  have hq : Nat.Prime 7 := by norm_num
  have hu3 : addOrderOf u = 3 := by
    have h3 : ∀ u : ZMod 3, 3 • u = 0 := by decide
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact addOrderOf_eq_prime (h3 u) hu
  have hX : ∀ g ∈ S.filter fun g => F.cl g = u, F.cl g = u := fun g hg =>
    (Multiset.mem_filter.1 hg).2
  have hY : ∀ g ∈ S.filter fun g => F.cl g = -u, F.cl g = -u := fun g hg =>
    (Multiset.mem_filter.1 hg).2
  have h1 := F.card_filter_cl_eq_le (by norm_num) hq hS.isShortFree hu3
  have h2 := F.filter_cl_add_filter_cl_neg hu S
  have h3 := F.card_external_le (by norm_num) hq hS.isShortFree
  have h4 := hS.lt_card_external
  have h5 := F.card_external_add_card_normal S
  have h6 := hS.card_eq
  have hR : ∀ r ∈ F.normal S, r ∈ F.N ∧ r ≠ 1 := by
    intro r hr
    refine ⟨(F.mem_normal.1 hr).2, ?_⟩
    rintro rfl
    exact hS.isShortFree ⟨{1}, Multiset.singleton_le.2 (F.mem_normal.1 hr).1, by simp [IsProductOne],
      by simp⟩
  set X := S.filter fun g => F.cl g = u
  set Y := S.filter fun g => F.cl g = -u
  rw [← h2, Multiset.card_add] at h3 h4 h5
  -- it is enough to find `2b - 2` disjoint product-one subsequences of length at most five
  suffices h7 : HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ 5) (2 * (b - 1)) S from
    F.hasDisjoint_short_of_hasDisjoint (by norm_num) hq (by omega) (by omega) h6
      (by norm_num) (by omega) (by omega) h7
  rcases Nat.lt_or_ge (F.normal S).card (6 * (b - 1)) with h7 | h7
  · -- `b = 2` and `|E| = 14`: two triples
    have h8 : HasDisjoint (fun B => IsMinimalBlock F.N B ∧
        ∃ c ≤ 2, 7 - 1 ≤ c * B.card ∧ B.card + c ≤ 5) (2 * (b - 1)) X :=
      (hasDisjoint_card_eq (n := 3) (by omega)).mono fun T hT hT3 =>
        ⟨F.isMinimalBlock_triple hu (fun g hg => hX g (Multiset.mem_of_le hT hg)) hT3, 2, le_rfl,
          by omega, by omega⟩
    have h9 := F.hasDisjoint_completion hq (h8.mono_seq (Multiset.le_add_right X Y)) hR (by omega)
    rwa [h2, F.external_add_normal] at h9
  · -- `2b - 2` pairs and triples
    have h8 : HasDisjoint (fun B => IsMinimalBlock F.N B ∧
        ∃ c ≤ 3, 7 - 1 ≤ c * B.card ∧ B.card + c ≤ 5) (2 * (b - 1)) (X + Y) := by
      refine ((F.hasDisjoint_pairs_triples hu hX hY h).mono fun T _ hT => ⟨hT.1, ?_⟩).mono_num
        (by omega)
      rcases hT.2 with hT | hT
      · exact ⟨3, le_rfl, by omega, by omega⟩
      · exact ⟨2, by norm_num, by omega, by omega⟩
    have h9 := F.hasDisjoint_completion hq h8 hR (by omega)
    rwa [h2, F.external_add_normal] at h9

/-- `loc:thm:three`: if `(M,q) = (3,7)`, then `LA_s(A,b)` holds whenever `A ≥ b ≥ 1`. -/
theorem FrobeniusData.LAs_of_three {Q : Type*} [Group Q] (F : FrobeniusData Q 3 7) {A b : ℕ}
    (hb : 1 ≤ b) (hAb : b ≤ A) : F.LAs A b := by
  have hq : Nat.Prime 7 := by norm_num
  induction b, hb using Nat.le_induction with
  | base => exact F.LAs_one (by norm_num) hq hAb
  | succ b hb ih =>
    refine F.LAs_of_forall_isReduced (by norm_num) hq (by omega) (by omega) (ih (by omega))
      fun S hS => ?_
    rcases le_total (S.filter fun g => F.cl g = -1).card (S.filter fun g => F.cl g = 1).card
      with h | h
    · exact F.hasDisjoint_short_of_three (by omega) hAb hS (by decide) h
    · refine F.hasDisjoint_short_of_three (by omega) hAb hS (u := -1) (by decide) ?_
      rwa [neg_neg]

end Davenport

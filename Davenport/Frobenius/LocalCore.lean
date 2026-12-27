/-
Copyright (c) 2026 Mattia Brescia. Released under the Apache 2.0 license (see the file LICENSE).
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Frobenius.Class
public import Davenport.Frobenius.CoreSaving
public import Davenport.Frobenius.Reduced
import Davenport.Additive.ErdosGinzburgZiv
import Davenport.Frobenius.CoreBlocks
import Davenport.Frobenius.CoreClass
import Davenport.Frobenius.CorePairs
import Davenport.Frobenius.Cosets
import Davenport.Frobenius.Insertion
import Davenport.Frobenius.Moves
import Davenport.Sequences.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# The local alternative for cofactors two and three

Let `q = Mc + 1` with `M ≥ 4` and `c ∈ {2, 3}`. This file completes the proof of `loc:prop:core` and
deduces `loc:thm:main` from it.

Let `S = E · R` be reduced for `(A, b)`, with `|R| ≥ (b-1)(q-1)`. The external terms contain `b - 1`
disjoint `N`-blocks of length `M`, and at least `M + 1` terms are left: they form the sequence `U`.
By `LocalCore.reducesToOneClass` it is enough to consider `h` blocks whose terms have all the same
class, and then `h ≤ c` by `loc:lem:multiplicity`. By `LocalCore.hasSaving_of_class` these blocks
can be completed by means of `s = ∑_{i=1}^h (c + 1 - i)` normal terms, with total saving at least
`h(q-M) - s`. The loss `s` is balanced by completing blocks contained in `U`.

## Main statements

* `Davenport.FrobeniusData.LocalCore.hasSaving_compensation_one`,
  `Davenport.FrobeniusData.LocalCore.hasSaving_compensation_two` : the savings obtained from `U`,
  used for `h = 1` and for `h ≥ 2` respectively.
* `Davenport.FrobeniusData.LocalCore.hasSaving_of_class_add` : the last `h ≤ c` blocks.
* `Davenport.FrobeniusData.hasDisjoint_short_of_isReduced` : `loc:prop:core`.
* `Davenport.FrobeniusData.LAs_of_cofactor_two_or_three` : `loc:thm:main`.
-/

@[expose] public section

namespace Davenport

namespace FrobeniusData.LocalCore

variable {Q : Type*} [Group Q] {M q : ℕ} (F : FrobeniusData Q M q)

/-! ### Compensation of the loss -/

/-- `loc:prop:core`, compensation for `h = 1`. A sequence `U` of at least `M` external terms
contains a minimal `N`-block; this block can be completed by means of `(q-1)/2 ≤ q - 1 - c` normal
terms, with saving at least `(q-1)/2 - 1 ≥ c`. -/
theorem hasSaving_compensation_one (hM : 4 ≤ M) (hq : q.Prime) {c : ℕ} (hc : c = 2 ∨ c = 3)
    (hqM : q = M * c + 1) {U R : Multiset Q} (hU : ∀ g ∈ U, g ∉ F.N) (hUc : M ≤ U.card)
    (hR : ∀ r ∈ R, r ∈ F.N ∧ r ≠ 1) (hRc : q - 1 ≤ R.card + c) : HasSaving q 1 c (U + R) := by
  obtain ⟨v, hqv, hMv⟩ := exists_eq_two_mul_add_one hq hc hqM
  obtain ⟨V, hVU, hV, -⟩ := exists_isBlock_N_le F (by omega) hUc
  obtain ⟨B, hBV, hB⟩ := hV.exists_isMinimalBlock_le
  have hBc := card_mem_Icc_of_isMinimalBlock F (by omega) hU (hBV.trans hVU) hB
  -- `v - 1 ≥ c`, since `Mc = 2v` and `M ≥ 4`
  have hcv : c + 1 ≤ v := by rcases hc with rfl | rfl <;> omega
  exact (hasSaving_of_isMinimalBlock hq hqv hB hBc.1 (by omega) hR (by omega)).mono le_rfl
    (by omega) (add_le_add_left (hBV.trans hVU) R)

/-- If `W` contains no `N`-block and `|W| = M - 1`, all the terms of `W` have the same class, which
generates `C_M`: by adjoining a term whose class is the opposite of the class of `W` we obtain a
minimal `N`-block of length `M`. -/
theorem exists_forall_cl_eq_of_forall_not_isBlock (hM : 2 ≤ M) {W : Multiset Q}
    (hW : ∀ B ≤ W, ¬ IsBlock F.N B) (hWc : W.card + 1 = M) :
    ∃ u, addOrderOf u = M ∧ ∀ g ∈ W, F.cl g = u := by
  obtain ⟨g, hg⟩ := F.cl_surjective (-(W.map F.cl).sum)
  have hgW : IsBlock F.N (g ::ₘ W) := F.isBlock_N_iff.2 ⟨by simp, by simp [hg]⟩
  have hmin : IsMinimalBlock F.N (g ::ₘ W) := by
    by_contra h
    -- one of two disjoint blocks contained in `g · W` is contained in `W`
    obtain ⟨B₁, B₂, hle, hB₁, hB₂⟩ := exists_two_isMinimalBlock F hgW h
    by_cases hgB : g ∈ B₁
    · obtain ⟨B₁, rfl⟩ := Multiset.exists_cons_of_mem hgB
      rw [Multiset.cons_add, Multiset.cons_le_cons_iff] at hle
      exact hW B₂ ((Multiset.le_add_left B₂ B₁).trans hle) hB₂.1
    · exact hW B₁ ((Multiset.le_cons_of_notMem hgB).1 ((Multiset.le_add_right B₁ B₂).trans hle))
        hB₁.1
  obtain ⟨u, hu, hall⟩ := exists_forall_cl_eq F hM hmin (by simpa using hWc)
  exact ⟨u, hu, fun x hx => hall x (Multiset.mem_cons_of_mem hx)⟩

/-- A sequence of at least `M + 1` external terms, with `M ≥ 4`, contains an `N`-block of length at
least three.

Let `B` be an `N`-block contained in the sequence; we may assume that `|B| = 2`. Choose `M - 1` of
the other terms. If they contain an `N`-block, its union with `B` has length at least three.
Otherwise they have all the same generating class `u`, and the terms of `B` have classes `ju` and
`-ju` with `1 ≤ j ≤ M - 1`: we obtain `N`-blocks of length `M - j + 1` and `j + 1`. -/
theorem exists_isBlock_three_le (hM : 4 ≤ M) {U : Multiset Q} (hU : ∀ g ∈ U, g ∉ F.N)
    (hUc : M + 1 ≤ U.card) : ∃ B ≤ U, IsBlock F.N B ∧ 3 ≤ B.card := by
  obtain ⟨B, hBU, hB, -⟩ := exists_isBlock_N_le F (by omega) (by omega : M ≤ U.card)
  have hBc := two_le_card_of_isBlock F hB fun g hg => hU g (Multiset.mem_of_le hBU hg)
  by_cases hB3 : 3 ≤ B.card
  · exact ⟨B, hBU, hB, hB3⟩
  obtain ⟨W', rfl⟩ := Multiset.le_iff_exists_add.1 hBU
  rw [Multiset.card_add] at hUc
  obtain ⟨W, hWW', hWc⟩ := exists_le_card_eq (S := W') (n := M - 1) (by omega)
  by_cases hWb : ∃ V ≤ W, IsBlock F.N V
  · -- the union of two disjoint blocks
    obtain ⟨V, hVW, hV⟩ := hWb
    refine ⟨B + V, add_le_add_right (hVW.trans hWW') B, ?_, ?_⟩
    · rw [isBlock_N_iff] at hB hV ⊢
      refine ⟨fun h => hB.1 (add_eq_zero.1 h).1, ?_⟩
      rw [Multiset.map_add, Multiset.sum_add, hB.2, hV.2, add_zero]
    · have := hV.card_pos
      rw [Multiset.card_add]
      omega
  push Not at hWb
  obtain ⟨u, hu, hWu⟩ := exists_forall_cl_eq_of_forall_not_isBlock F (by omega) hWb (by omega)
  have hMu : M • u = 0 := by simpa only [hu] using addOrderOf_nsmul_eq_zero u
  obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.1 (by omega : B.card = 2)
  have hxy : F.cl x + F.cl y = 0 := by simpa using (F.isBlock_N_iff.1 hB).2
  obtain ⟨j, hjM, hj⟩ := exists_nsmul_eq_of_addOrderOf_eq (by omega) hu (F.cl x)
  have hj0 : j ≠ 0 := by
    rintro rfl
    refine hU x (by simp) (F.mem_N_iff.2 ?_)
    rw [← hj, zero_nsmul]
  -- a term `z` of class `-ku` and `k` terms of `W` form a block
  have key : ∀ z ∈ ({x, y} : Multiset Q), ∀ k, 2 ≤ k → k < M → F.cl z + k • u = 0 →
      ∃ B ≤ {x, y} + W', IsBlock F.N B ∧ 3 ≤ B.card := by
    intro z hz k hk hkM hzk
    obtain ⟨V, hVW, hVc⟩ := exists_le_card_eq (S := W) (n := k) (by omega)
    refine ⟨{z} + V, add_le_add (Multiset.singleton_le.2 hz) (hVW.trans hWW'),
      F.isBlock_N_iff.2 ⟨by simp, ?_⟩, by rw [Multiset.card_add, Multiset.card_singleton]; omega⟩
    rw [Multiset.map_add, Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton,
      sum_map_cl_eq F fun g hg => hWu g (Multiset.mem_of_le hVW hg), hVc, hzk]
  by_cases hj2 : 2 ≤ j
  · exact key y (by simp) j hj2 hjM (by rw [hj, add_comm, hxy])
  · refine key x (by simp) (M - j) (by omega) (by omega) ?_
    rw [← hj, ← add_nsmul, Nat.add_sub_cancel' hjM.le, hMu]

/-- `loc:prop:core`, compensation for `h ≥ 2`. A sequence `U` of at least `M + 1` external terms
contains a minimal `N`-block of length at least three or two disjoint minimal `N`-blocks: this
follows from `exists_isBlock_three_le`, because a non-minimal `N`-block contains two disjoint
minimal ones. These blocks can be completed by means of `q - 1` normal terms, with total saving at
least `q - M - c`. -/
theorem hasSaving_compensation_two (hM : 4 ≤ M) (hq : q.Prime) {c : ℕ} (hc : c = 2 ∨ c = 3)
    (hqM : q = M * c + 1) {U R : Multiset Q} (hU : ∀ g ∈ U, g ∉ F.N) (hUc : M + 1 ≤ U.card)
    (hR : ∀ r ∈ R, r ∈ F.N ∧ r ≠ 1) (hRc : q - 1 ≤ R.card) :
    HasSaving q 2 (q - (c + M)) (U + R) := by
  obtain ⟨v, hqv, hMv⟩ := exists_eq_two_mul_add_one hq hc hqM
  obtain ⟨B, hBU, hB, hB3⟩ := exists_isBlock_three_le F hM hU hUc
  refine HasSaving.mono ?_ le_rfl le_rfl (add_le_add_left hBU R)
  by_cases hBm : IsMinimalBlock F.N B
  · have h1 : c + M ≤ q := by
      rw [hqM, mul_comm]
      exact add_le_mul_add_one (by omega) (by omega)
    exact (hasSaving_of_isMinimalBlock hq (by rw [hqM, mul_comm]) hBm (by omega : c ≤ B.card)
      (F.card_le_of_isMinimalBlock (by omega) hBm) hR (by omega)).mono (by omega) le_rfl le_rfl
  · exact (hasSaving_of_not_isMinimalBlock (by omega) hq hqv hMv hB
      (fun g hg => hU g (Multiset.mem_of_le hBU hg)) hBm hR hRc).mono le_rfl (by omega) le_rfl

/-! ### The last blocks -/

/-- `loc:prop:core`, the last `h ≤ c` blocks. Let `T` consist of `hM` terms of the same generating
class, let `U` consist of at least `M + 1` external terms and let `R` consist of at least `h(q-1)`
non-identity normal terms. If `T` is `M`-short-free, then `T · U · R` contains at most `2h` disjoint
short product-one subsequences with total saving at least `h(q-M)`. -/
theorem hasSaving_of_class_add (hM : 4 ≤ M) (hq : q.Prime) {c : ℕ} (hc : c = 2 ∨ c = 3)
    (hqM : q = M * c + 1) {u : ZMod M} (hu : addOrderOf u = M) {h : ℕ} (hhc : h ≤ c)
    {T U R : Multiset Q} (hT : IsShortFree M T) (hTu : ∀ g ∈ T, F.cl g = u) (hTc : T.card = h * M)
    (hU : ∀ g ∈ U, g ∉ F.N) (hUc : M + 1 ≤ U.card) (hR : ∀ r ∈ R, r ∈ F.N ∧ r ≠ 1)
    (hRc : h * (q - 1) ≤ R.card) : HasSaving q (2 * h) (h * (q - M)) (T + U + R) := by
  have hcq : c + M ≤ q := by
    rw [hqM, mul_comm]
    exact add_le_mul_add_one (by omega) (by omega)
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · simp
  -- `s` normal terms are used for the blocks contained in `T`, the others for the compensation
  have hs := sum_saving_add_sum_loss (h := h) hcq
  obtain ⟨R₁, R₂, rfl, hR₁⟩ := exists_add_eq_card_eq (S := R) (n := ∑ i ∈ Finset.range h, (c - i))
    (by
      have h1 := sum_loss_le hM hc hqM hhc
      have h2 : 1 * (q - 1) ≤ h * (q - 1) := Nat.mul_le_mul_right _ hh
      omega)
  have h1 := hasSaving_of_class F (by omega) hq hqM hu hhc hT hTu hTc
    (fun r hr => hR r (Multiset.mem_add.2 (Or.inl hr))) hR₁.ge
  have hR₂ : ∀ r ∈ R₂, r ∈ F.N ∧ r ≠ 1 := fun r hr => hR r (Multiset.mem_add.2 (Or.inr hr))
  rw [Multiset.card_add, hR₁] at hRc
  have e : T + R₁ + (U + R₂) = T + U + (R₁ + R₂) := by abel
  rcases Nat.lt_or_ge h 2 with hh2 | hh2
  · obtain rfl : h = 1 := by omega
    have hs1 : ∑ i ∈ Finset.range 1, (c - i) = c := by simp
    have h2 := hasSaving_compensation_one F hM hq hc hqM hU (by omega) hR₂ (by omega)
    exact (h1.add h2).mono le_rfl (by omega) e.le
  · have h2 := hasSaving_compensation_two F hM hq hc hqM hU hUc hR₂ (by
      have := sum_loss_add_le hM hc hqM hhc hh2
      omega)
    have h3 := sum_loss_le hM hc hqM hhc
    exact (h1.add h2).mono (by omega) (by omega) e.le

/-- By `thm:EGZ`, a sequence of more than `bM` terms, where `b ≥ 1`, is the concatenation of `b - 1`
`N`-blocks of length `M` and of a sequence `U` of at least `M + 1` terms. -/
theorem exists_blocks_add_eq (hM : 0 < M) {b : ℕ} (hb : 1 ≤ b) {E : Multiset Q}
    (hE : b * M < E.card) : ∃ (P : Multiset (Multiset Q)) (U : Multiset Q), P.sum + U = E ∧
      P.card = b - 1 ∧ (∀ B ∈ P, IsBlock F.N B ∧ B.card = M) ∧ M + 1 ≤ U.card := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hb
  obtain ⟨P, hPc, hP, hPE⟩ := hasDisjoint_map_iff.1 (hasDisjoint_zeroSum_of_card (s := b) hM
    (E.map F.cl) (by rw [Multiset.card_map]; omega))
  have hP' : ∀ B ∈ P, B.card = M := fun B hB => by simpa using (hP B hB).1
  obtain ⟨U, rfl⟩ := Multiset.le_iff_exists_add.1 hPE
  refine ⟨P, U, rfl, by simpa using hPc, fun B hB => ⟨F.isBlock_N_iff.2 ⟨?_, (hP B hB).2⟩,
    hP' B hB⟩, ?_⟩
  · rintro rfl
    have := hP' 0 hB
    rw [Multiset.card_zero] at this
    omega
  · rw [Multiset.card_add, card_sum_of_forall_card_eq hP', hPc, add_mul] at hE
    omega

end FrobeniusData.LocalCore

namespace FrobeniusData

open LocalCore

variable {Q : Type*} [Group Q] {M q : ℕ} (F : FrobeniusData Q M q)

/-! ### The local alternative -/

/-- `loc:prop:core`. Let `M ≥ 4`, `q = Mc + 1` with `c ∈ {2, 3}`, `b ≥ 2` and `A ≥ b - 1`. If `S` is
reduced for `(A, b)` and contains at least `(b-1)(q-1)` normal terms, then `S` contains `A + b - 1`
pairwise disjoint product-one subsequences of length at most `q`.

The proof is the one of the paper, except that minimal blocks are completed with a simpler choice of
the number of normal terms (see `LocalCore.hasSaving_of_isMinimalBlock`) and that the lengths of the
two minimal factors of a non-minimal block are not taken into account. -/
theorem hasDisjoint_short_of_isReduced (hM : 4 ≤ M) (hq : q.Prime) {c A b : ℕ}
    (hc : c = 2 ∨ c = 3) (hqM : q = M * c + 1) (hb : 2 ≤ b) (hAb : b ≤ A + 1) {S : Multiset Q}
    (hS : F.IsReduced A b S) (hR : (b - 1) * (q - 1) ≤ (F.normal S).card) :
    HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ q) (A + b - 1) S := by
  classical
  -- the normal terms are different from `1`
  have hR1 : ∀ r ∈ F.normal S, r ∈ F.N ∧ r ≠ 1 := by
    intro r hr
    refine ⟨(F.mem_normal.1 hr).2, ?_⟩
    rintro rfl
    exact hS.isShortFree ⟨{1}, Multiset.singleton_le.2 (F.mem_normal.1 hr).1, ⟨by simp, by simp⟩,
      by simp; omega⟩
  -- the external terms: `b - 1` blocks of length `M` and the sequence `U`
  obtain ⟨P, U, hPU, hPc, hP, hUc⟩ := exists_blocks_add_eq F (by omega) (by omega)
    hS.lt_card_external
  have hE : ∀ g ∈ P.sum + U, g ∉ F.N := fun g hg => (F.mem_external.1 (hPU ▸ hg)).2
  have hPE : ∀ B ∈ P, ∀ g ∈ B, g ∉ F.N := fun B hB g hg =>
    hE g (Multiset.mem_add.2 (Or.inl (Multiset.mem_of_le (Multiset.le_sum_of_mem hB) hg)))
  -- non-minimal blocks and pairs of blocks of distinct classes
  obtain ⟨P₀, P₁, R₀, R₁, rfl, hR₀₁, hR₀, ⟨u, hu, hP₀u⟩, h₁⟩ :=
    reducesToOneClass (F := F) hM hq hc hqM (fun B hB => ⟨(hP B hB).1, (hP B hB).2, hPE B hB⟩) hR1
      (by rwa [hPc])
  -- the remaining blocks consist of `hM` terms of class `u`, and `h ≤ c`
  have hTc := card_sum_of_forall_card_eq fun B hB => (hP B (Multiset.mem_add.2 (Or.inl hB))).2
  have hTu : ∀ g ∈ P₀.sum, F.cl g = u := by
    intro g hg
    obtain ⟨B, hB, hgB⟩ := Multiset.mem_join.1 hg
    exact hP₀u B hB g hgB
  have hSeq : (P₁.sum + R₁) + (P₀.sum + U + R₀) = S := by
    rw [← F.external_add_normal S, ← hPU, ← hR₀₁, Multiset.sum_add]
    abel
  have hTS : P₀.sum ≤ S := by
    rw [← hSeq, add_assoc P₀.sum]
    exact (Multiset.le_add_right _ _).trans (Multiset.le_add_left _ _)
  have hhc : P₀.card ≤ c := by
    have h2 := F.card_filter_cl_eq_le (by omega) hq hS.isShortFree hu
    have h3 := Multiset.card_le_card (Multiset.le_filter.2 ⟨hTS, hTu⟩)
    have h4 : P₀.card * M < (c + 1) * M := by
      rw [add_mul, one_mul, mul_comm c M]
      omega
    exact Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_right h4)
  have h₀ := hasSaving_of_class_add F hM hq hc hqM hu hhc
    (fun ⟨W, hW, hW'⟩ => hS.isShortFree ⟨W, hW.trans hTS, hW'⟩) hTu hTc
    (fun g hg => hE g (Multiset.mem_add.2 (Or.inr hg))) hUc
    (fun r hr => hR1 r (hR₀₁ ▸ Multiset.mem_add.2 (Or.inl hr))) hR₀
  -- conclusion
  rw [Multiset.card_add] at hPc
  obtain ⟨P', hP'S, hP', hP'c, hsav⟩ := h₁.add h₀
  rw [← add_mul, show P₁.card + P₀.card = b - 1 by omega] at hsav
  exact F.hasDisjoint_short_of_saving (by omega) hq (by omega) (by omega) hS.card_eq
    (hP'S.trans hSeq.le) hP' (by omega) hsav

/-- `loc:thm:main`. -/
theorem LAs_of_cofactor_two_or_three (hM : 4 ≤ M) (hq : q.Prime) {c A b : ℕ} (hc : c = 2 ∨ c = 3)
    (hqM : q = M * c + 1) (hA : 1 ≤ A) (hb : 1 ≤ b) (hAb : b ≤ A + 1)
    (hcost : 0 ≤ ((A : ℤ) - b - M + 2) * q + b * (M + 1) - 2) : F.LAs A b := by
  induction b, hb using Nat.le_induction with
  | base => exact F.LAs_one (by omega) hq hA
  | succ b hb ih =>
    have hMq : (M : ℤ) + 1 ≤ q := by
      rw [hqM]
      push_cast
      rcases hc with rfl | rfl <;> omega
    push_cast at hcost
    refine F.LAs_of_forall_isReduced (by omega) hq hA (by omega) (ih (by omega) (by linarith))
      fun S hS => F.hasDisjoint_short_of_isReduced hM hq hc hqM (by omega) hAb hS ?_
    -- the number of normal terms
    have h1 := F.card_external_le (by omega) hq hS.isShortFree
    have h2 := F.card_external_add_card_normal S
    have h3 := hS.card_eq
    have h4 : 1 ≤ A * q + (b + 1) * M := by nlinarith
    rw [Nat.add_sub_cancel]
    zify [show 1 ≤ M by omega, hq.one_le, h4] at h1 h2 h3 ⊢
    linarith

end FrobeniusData

end Davenport

/-
Copyright (c) 2026 Mattia Brescia. Released under the Apache 2.0 license (see the file LICENSE).
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Additive.InsertionConfiguration
public import Davenport.Frobenius.Class
public import Davenport.Invariants.Defs
import Davenport.Additive.ErdosGinzburgZiv
import Davenport.Additive.PhaseLemma
import Davenport.Additive.PhaseThreeFactors
import Davenport.Frobenius.Concentration
import Davenport.Frobenius.Insertion
import Davenport.Frobenius.Structure
import Davenport.Invariants.Basic
import Davenport.Invariants.Cyclic
import Davenport.Sequences.Basic
import Davenport.Sequences.CyclicPermutations
import Davenport.Transfer.KernelReduction
import Davenport.Transfer.ShortPacking
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Data.Fintype.Lattice
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Short product-one subsequences over a Frobenius group

This file proves `thm:prime-kernel-short-extraction-general` of the paper (Section 5): if `q` is
prime, `M ∣ q - 1` and `Q = C_M ⋉ C_q` with faithful action, then `𝗌_{≤q}(Q) ≤ q + M - 1`; hence
every sequence over `Q` of length at least `kq + M - 1` contains `k` disjoint product-one
subsequences of length at most `q`, and `𝖽ₖ(Q) = kq + M - 2`.

## The proof

The steps are those of Section 5.3 (`sec:proofs-prime-kernel`). Write `q = cM + 1`, and let `S` be a
`q`-short-free sequence of length `q + M - 1`, with `M ≥ 2`.

* *Concentration.* By `prop:concentration` all but at most `t - 2` of the classes of the terms of
  `S` belong to a coset `C₀ = z + J` with `0 ∉ C₀`, where `t = [C_M : J]`. The predicate
  `Davenport.IsConcentrated M c J z T₀` collects what is used about the sequence `T₀` of these
  classes; the arguments which follow are purely additive, until the case `Q ≃ Hol(C₅)`.
* *Configurations of weight at least `jM` and length at most `jM`*, with `j ≤ c`, can be extended to
  configurations of weight at least `cM = q - 1` and length at most `cM`
  (`Davenport.IsConcentrated.exists_extension`). The latter give a product-one subsequence of `S` of
  length less than `q`. In particular, by `thm:phase-lemma`, every zero-sum subsequence of `T₀` of
  length `M` is homogeneous or contains at least `M - 2` times an element of order `M`
  (`Davenport.IsConcentrated.exists_count_of_sum_eq_zero`).
* *The case `M ≥ 6`*: `Davenport.IsConcentrated.exists_insertionConfiguration_of_six_le`.
* *The case `M = 4`, `c ≥ 2`*: `Davenport.IsConcentrated.exists_insertionConfiguration_of_eq_four`.
* *The case `M = 4`, `q = 5`*, that is `Q ≃ Hol(C₅)`. Two disjoint pairs of terms of opposite
  generating classes have the same product
  (`Davenport.FrobeniusData.mul_eq_mul_of_isShortFree_five`), and this is impossible
  (`Davenport.FrobeniusData.not_isShortFree_five`). The computation is made with the exponents of
  the powers of a non-identity element of `N`, which are elements of `𝔽₅`.

There are three small differences with the text of the paper. If `M` is prime, a subgroup `J` as
above does not exist, but this case is not considered separately: since `M = |J| [C_M : J]` with
both factors at least `2`, one has `M = 4` or `M ≥ 6`. In the extension of a configuration the case
`j = c` is not distinguished. If `M = 4`, instead of replacing `x` with its inverse, the argument is
written for the class `u ∈ {1, 3}` which occurs most often.

## Main statements

* `Davenport.FrobeniusData.sLE_le` : `𝗌_{≤q}(Q) ≤ q + M - 1`.
* `Davenport.FrobeniusData.hasDisjoint_short` : `k` disjoint product-one subsequences of length at
  most `q`.
* `Davenport.FrobeniusData.smallDavenport_eq` : `𝖽ₖ(Q) = kq + M - 2`.
* `Davenport.FrobeniusData.exists_isProductOne_le_of_maximal_block` : the direct argument for
  `𝖽(Q) = q + M - 2` of the remark `metamn`.
-/

@[expose] public section

open scoped Pointwise

namespace Davenport

/-! ### Enlarging an insertion configuration -/

section Configurations

variable {Γ : Type*} [AddCommGroup Γ]

/-- The contribution of one block to the weight. -/
theorem insertionWeight_cons [DecidableEq Γ] (Z w : List Γ) (W : List (List Γ)) :
    insertionWeight Z (w :: W) =
      (partialSums Z - partialSums w).card + insertionWeight Z W := by
  rw [insertionWeight, List.map_cons, List.sum_cons, insertionWeight]

omit [AddCommGroup Γ] in
/-- The contribution of one block to the length. -/
theorem insertionLength_cons (Z w : List Γ) (W : List (List Γ)) :
    insertionLength Z (w :: W) = w.length + insertionLength Z W := by
  rw [insertionLength, List.map_cons, List.sum_cons, insertionLength, add_left_comm]

omit [AddCommGroup Γ] in
/-- The length of the configuration `(Z; W₁, …, W_ℓ)` is the number of the terms which it uses. -/
theorem card_eq_insertionLength (Z : List Γ) (W : List (List Γ)) :
    ((Z : Multiset Γ) + (W.map fun w : List Γ => (w : Multiset Γ)).sum).card =
      insertionLength Z W := by
  rw [Multiset.card_add, Multiset.coe_card, insertionLength]
  congr 1
  induction W with
  | nil => rfl
  | cons w W ih => simp [ih]

/-- Let `(Z; W₁, …, W_ℓ)` be an insertion configuration in `V` and let `U` be a zero-sum sequence.
Adding to the configuration the factors of a factorization of `U` into minimal zero-sum sequences
gives an insertion configuration in `V · U`, whose length increases by `|U|` and whose weight
increases by at least `|U|`: since `0 ∈ 𝒫(Z)`, one has `|𝒫(Z) - 𝒫(W)| ≥ |𝒫(W)| = |W|` if `W` is
minimal. -/
theorem IsInsertionConfiguration.exists_add_zeroSum [DecidableEq Γ] {V U : Multiset Γ}
    {Z : List Γ} {W : List (List Γ)} (h : IsInsertionConfiguration V Z W) (hU : U.sum = 0) :
    ∃ W', IsInsertionConfiguration (V + U) Z W' ∧
      insertionWeight Z W + U.card ≤ insertionWeight Z W' ∧
      insertionLength Z W' = insertionLength Z W + U.card := by
  obtain ⟨F, hF, rfl⟩ := exists_minimalZeroSum_factorization hU
  clear hU
  induction F using Multiset.induction_on with
  | empty => exact ⟨W, by simpa using h, by simp, by simp⟩
  | cons T F ih =>
    obtain ⟨W', hW', hw, hl⟩ := ih fun R hR => hF R (Multiset.mem_cons_of_mem hR)
    have hT := hF T (Multiset.mem_cons_self T F)
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hW'
    refine ⟨T.toList :: W', ⟨h₁, h₂, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro w hw
      rcases List.mem_cons.1 hw with rfl | hw
      · simpa using hT.ne_zero
      · exact h₃ w hw
    · intro w hw
      rcases List.mem_cons.1 hw with rfl | hw
      · simpa using hT.sum_eq_zero
      · exact h₄ w hw
    · rw [List.map_cons, List.sum_cons, Multiset.coe_toList, Multiset.sum_cons, add_left_comm,
        add_left_comm V]
      exact add_le_add_right h₅ T
    · have h₆ : T.card ≤ (partialSums Z - partialSums T.toList).card := by
        rw [← hT.card_partialSums (Multiset.coe_toList T)]
        exact Finset.card_le_card_sub_left (partialSums_nonempty Z)
      rw [insertionWeight_cons, Multiset.sum_cons, Multiset.card_add]
      omega
    · rw [insertionLength_cons, Multiset.sum_cons, Multiset.card_add, Multiset.length_toList]
      omega

end Configurations

/-! ### Sequences concentrated in one coset -/

/-- If `a ≠ b` occur respectively at least `i` and `j` times in `T`, then `a^[i] b^[j]` is a
subsequence of `T`. -/
theorem replicate_add_replicate_le {α : Type*} [DecidableEq α] {T : Multiset α} {a b : α}
    (hab : a ≠ b) {i j : ℕ} (hi : i ≤ T.count a) (hj : j ≤ T.count b) :
    Multiset.replicate i a + Multiset.replicate j b ≤ T := by
  rw [Multiset.le_iff_count]
  intro g
  rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
  split_ifs with h₁ h₂ h₂
  · exact absurd (h₁.trans h₂.symm) hab
  · rwa [add_zero, ← h₁]
  · rwa [zero_add, ← h₂]
  · exact Nat.zero_le _

/-- The properties of the sequence `T₀` of the terms of `T` in the coset `C₀ = z + J`, where `T`,
`J` and `C₀` are as in `prop:concentration` and `q = cM + 1`: see
`Davenport.FrobeniusData.exists_isConcentrated`. -/
structure IsConcentrated (M c : ℕ) (J : AddSubgroup (ZMod M)) (z : ZMod M)
    (T₀ : Multiset (ZMod M)) : Prop where
  /-- `J` is not trivial. -/
  ne_bot : J ≠ ⊥
  /-- `J` is a proper subgroup. -/
  ne_top : J ≠ ⊤
  /-- The coset `C₀ = z + J` does not contain `0`. -/
  notMem : z ∉ J
  /-- The terms of `T₀` belong to `C₀`. -/
  sub_mem : ∀ g ∈ T₀, g - z ∈ J
  /-- `|T₀| ≥ (c + 1)M - t + 2`, where `t = [C_M : J]`. -/
  le_card : (c + 1) * M + 2 ≤ T₀.card + J.index
  /-- Every multiplicity in `T₀` is at most `q = cM + 1`. -/
  count_le : ∀ g, T₀.count g ≤ c * M + 1

namespace IsConcentrated

variable {M c : ℕ} {J : AddSubgroup (ZMod M)} {z : ZMod M} {T₀ : Multiset (ZMod M)}

/-- The terms of `T₀` are different from `0`. -/
theorem zero_notMem (h : IsConcentrated M c J z T₀) : (0 : ZMod M) ∉ T₀ := fun h0 =>
  h.notMem (neg_mem_iff.1 (by simpa using h.sub_mem 0 h0))

/-- Put `h = |J|` and `t = [C_M : J]`: then `M = ht` with `h, t ≥ 2`. -/
theorem card_index (h : IsConcentrated M c J z T₀) (hM : 0 < M) :
    2 ≤ Nat.card J ∧ 2 ≤ J.index ∧ Nat.card J * J.index = M := by
  have : NeZero M := ⟨hM.ne'⟩
  exact ⟨J.one_lt_card_iff_ne_bot.2 h.ne_bot, J.one_lt_index_of_ne_top h.ne_top,
    by rw [J.card_mul_index, Nat.card_zmod]⟩

/-- The general step of the proof of `thm:prime-kernel-short-extraction-general`: if, for some
`j ≤ c`, there is an insertion configuration in `T₀` of weight at least `jM` and length at most
`jM`, then there is one of weight at least `cM` and length at most `cM`. It is obtained by adding
the minimal factors of a zero-sum subsequence of length `(c - j)M` of the remaining terms, which
exists by `thm:EGZ`. -/
theorem exists_extension (h : IsConcentrated M c J z T₀) (hM : 0 < M) {j : ℕ} (hjc : j ≤ c)
    {Z : List (ZMod M)} {W : List (List (ZMod M))} (hconf : IsInsertionConfiguration T₀ Z W)
    (hw : j * M ≤ insertionWeight Z W) (hl : insertionLength Z W ≤ j * M) :
    ∃ Z' W', IsInsertionConfiguration T₀ Z' W' ∧ c * M ≤ insertionWeight Z' W' ∧
      insertionLength Z' W' ≤ c * M := by
  obtain ⟨hh, ht, hht⟩ := h.card_index hM
  obtain ⟨h₁, h₂, h₃, h₄, hle⟩ := hconf
  obtain ⟨R, hR⟩ := Multiset.le_iff_exists_add.1 hle
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hjc
  have hRc : k * M + Nat.card J - 1 ≤ R.card := by
    have h₅ := h.le_card
    have h₆ : T₀.card = insertionLength Z W + R.card := by
      rw [← card_eq_insertionLength, ← Multiset.card_add, ← hR]
    have h₇ : (j + k + 1) * M = j * M + k * M + M := by ring
    have h₈ : Nat.card J + J.index ≤ M + 1 := by nlinarith
    omega
  obtain ⟨U, hUR, hUc, hU0⟩ := exists_zeroSum_of_sub_mem hM J rfl z k R
    (fun g hg => h.sub_mem g (hR ▸ Multiset.mem_add.2 (Or.inr hg))) hRc
  obtain ⟨W', hW', hw', hl'⟩ :=
    IsInsertionConfiguration.exists_add_zeroSum ⟨h₁, h₂, h₃, h₄, le_rfl⟩ hU0
  obtain ⟨h₁', h₂', h₃', h₄', hle'⟩ := hW'
  have h₉ : (j + k) * M = j * M + k * M := by ring
  exact ⟨Z, W', ⟨h₁', h₂', h₃', h₄', hle'.trans (hR ▸ add_le_add_right hUR _)⟩, by omega, by omega⟩

/-- The consequence of `thm:phase-lemma` in the proof of
`thm:prime-kernel-short-extraction-general`: if there is no insertion configuration in `T₀` of
weight at least `cM` and length at most `cM`, then every zero-sum subsequence `V` of `T₀` of length
`M` is homogeneous or contains at least `M - 2` times an element of order `M`. -/
theorem exists_count_of_sum_eq_zero (h : IsConcentrated M c J z T₀) (hM : 2 ≤ M) (hc : 1 ≤ c)
    (hno : ¬ ∃ Z W, IsInsertionConfiguration T₀ Z W ∧ c * M ≤ insertionWeight Z W ∧
      insertionLength Z W ≤ c * M) {V : Multiset (ZMod M)} (hV : V ≤ T₀) (hVc : V.card = M)
    (hV0 : V.sum = 0) :
    ∃ g, M ≤ V.count g + 2 ∧ (V.count g = M ∨ addOrderOf g = M) := by
  have h₁ : ¬ ∃ Z W, IsInsertionConfiguration V Z W ∧ M ≤ insertionWeight Z W := by
    rintro ⟨Z, W, hconf, hw⟩
    exact hno (h.exists_extension (by omega) hc
      ⟨hconf.head_ne_nil, hconf.head_sum, hconf.ne_nil, hconf.sum_eq_zero, hconf.le.trans hV⟩
      (by rwa [one_mul]) (by rw [one_mul]; exact hconf.length_le.trans hVc.le))
  rcases (phase_lemma hM V (fun h0 => h.zero_notMem (Multiset.mem_of_le hV h0)) hV0 hVc).1 h₁
    with ⟨b, hb⟩ | ⟨g, w₁, w₂, hg, -, -, hgw⟩
  · have h₂ : V.count b = M := by rw [hb, Multiset.count_replicate_self]
    exact ⟨b, by omega, Or.inl h₂⟩
  · have h₂ : M - 2 ≤ V.count g := by
      rw [hgw, Multiset.count_add, Multiset.count_replicate_self]
      exact Nat.le_add_right _ _
    exact ⟨g, by omega, Or.inr hg⟩

/-! #### The case `M ≥ 6` -/

/-- If `M ≥ 6` and there is no insertion configuration in `T₀` of weight at least `cM` and length at
most `cM`, then two distinct elements occur at least `M - 2` times in `T₀`. Indeed, let `a` have
maximal multiplicity in `T₀` and reduce this multiplicity to `M - 3` if necessary: the sequence `R`
obtained in this way is long enough to contain a zero-sum subsequence of length `M`, and some
`b ≠ a` occurs at least `M - 2` times in it. -/
theorem exists_two_count_le (h : IsConcentrated M c J z T₀) (hM : 6 ≤ M) (hc : 1 ≤ c)
    (hno : ¬ ∃ Z W, IsInsertionConfiguration T₀ Z W ∧ c * M ≤ insertionWeight Z W ∧
      insertionLength Z W ≤ c * M) :
    ∃ a b, a ≠ b ∧ M ≤ T₀.count a + 2 ∧ M ≤ T₀.count b + 2 := by
  have : NeZero M := ⟨by omega⟩
  obtain ⟨hh, ht, hht⟩ := h.card_index (by omega)
  obtain ⟨a, ha⟩ := Finite.exists_max fun g => T₀.count g
  set R := T₀ - Multiset.replicate (T₀.count a - (M - 3)) a with hR
  have hRT : R ≤ T₀ := tsub_le_self
  have hRa : R.count a ≤ M - 3 := by
    rw [hR, Multiset.count_sub, Multiset.count_replicate_self]
    omega
  have hRc : 1 * M + Nat.card J - 1 ≤ R.card := by
    have h₁ : R.card = T₀.card - (T₀.count a - (M - 3)) := by
      rw [hR, Multiset.card_sub (Multiset.le_count_iff_replicate_le.1 (Nat.sub_le _ _)),
        Multiset.card_replicate]
    have h₂ := h.le_card
    have h₃ := h.count_le a
    have h₄ : Nat.card J + J.index + 1 ≤ M := by
      rcases Nat.lt_or_ge (Nat.card J) 3 with h₅ | h₅
      · have h₆ : Nat.card J = 2 := by omega
        rw [h₆] at hht ⊢
        omega
      · nlinarith
    have h₅ : (c + 1) * M = c * M + M := by ring
    have h₆ : M ≤ c * M := Nat.le_mul_of_pos_left M hc
    omega
  obtain ⟨V, hVR, hVc, hV0⟩ := exists_zeroSum_of_sub_mem (by omega) J rfl z 1 R
    (fun g hg => h.sub_mem g (Multiset.mem_of_le hRT hg)) hRc
  rw [one_mul] at hVc
  obtain ⟨b, hb, -⟩ := h.exists_count_of_sum_eq_zero (by omega) hc hno (hVR.trans hRT) hVc hV0
  have h₁ := Multiset.count_le_of_le b (hVR.trans hRT)
  have h₂ := ha b
  refine ⟨a, b, ?_, by omega, by omega⟩
  rintro rfl
  have h₃ := Multiset.count_le_of_le a hVR
  omega

/-- If `a ≠ b` occur at least `M - 2` times in `T₀` and `j(b - a) = 0`, with `2 ≤ j ≤ M - 2`, then
`V = a^[M-j] b^[j]` is a zero-sum subsequence of `T₀` of length `M`. By `thm:phase-lemma`, `j = 2`
and `a` has order `M`, or `j = M - 2` and `b` has order `M`. -/
theorem eq_two_or_eq_of_nsmul_eq_zero (h : IsConcentrated M c J z T₀) (hc : 1 ≤ c)
    (hno : ¬ ∃ Z W, IsInsertionConfiguration T₀ Z W ∧ c * M ≤ insertionWeight Z W ∧
      insertionLength Z W ≤ c * M) {a b : ZMod M} (hab : a ≠ b) (ha : M ≤ T₀.count a + 2)
    (hb : M ≤ T₀.count b + 2) {j : ℕ} (hj : j • (b - a) = 0) (h2 : 2 ≤ j) (hjM : j + 2 ≤ M) :
    j = 2 ∧ addOrderOf a = M ∨ j + 2 = M ∧ addOrderOf b = M := by
  set V := Multiset.replicate (M - j) a + Multiset.replicate j b with hV
  have hcount : ∀ g, V.count g = (if a = g then M - j else 0) + if b = g then j else 0 := by
    intro g
    rw [hV, Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
  have hVT : V ≤ T₀ := replicate_add_replicate_le hab (by omega) (by omega)
  have hVc : V.card = M := by
    rw [hV, Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate]
    omega
  have hV0 : V.sum = 0 := by
    rw [hV, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate]
    rw [nsmul_sub, sub_eq_zero] at hj
    rw [hj, ← add_nsmul, Nat.sub_add_cancel (by omega), nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  obtain ⟨g, hg, hg'⟩ := h.exists_count_of_sum_eq_zero (by omega) hc hno hVT hVc hV0
  rw [hcount] at hg hg'
  split_ifs at hg hg' with h₁ h₂ h₂
  · exact absurd (h₁.trans h₂.symm) hab
  · subst h₁
    exact Or.inl ⟨by omega, hg'.resolve_left (by omega)⟩
  · subst h₂
    exact Or.inr ⟨by omega, hg'.resolve_left (by omega)⟩
  · omega

/-- The case `M ≥ 6` of the proof of `thm:prime-kernel-short-extraction-general`. -/
theorem exists_insertionConfiguration_of_six_le (h : IsConcentrated M c J z T₀) (hM : 6 ≤ M)
    (hc : 1 ≤ c) :
    ∃ Z W, IsInsertionConfiguration T₀ Z W ∧ c * M ≤ insertionWeight Z W ∧
      insertionLength Z W ≤ c * M := by
  by_contra hno
  obtain ⟨hh, ht, hht⟩ := h.card_index (by omega)
  obtain ⟨a, b, hab, ha, hb⟩ := h.exists_two_count_le hM hc hno
  have hmem : ∀ g, M ≤ T₀.count g + 2 → g ∈ T₀ := fun g hg => Multiset.count_pos.1 (by omega)
  -- `b - a` belongs to `J`
  have hJ : ∀ k : ℕ, (Nat.card J * k) • (b - a) = 0 := by
    intro k
    have h₁ : b - a ∈ J := by
      simpa using J.sub_mem (h.sub_mem b (hmem b hb)) (h.sub_mem a (hmem a ha))
    exact addOrderOf_dvd_iff_nsmul_eq_zero.1 ((J.addOrderOf_dvd_natCard h₁).mul_right k)
  have key := fun j => h.eq_two_or_eq_of_nsmul_eq_zero hc hno hab ha hb (j := j)
  rcases Nat.lt_or_ge (Nat.card J) 3 with h₁ | h₁
  · have h₂ : Nat.card J = 2 := by omega
    rw [h₂] at hht hJ
    rcases Nat.lt_or_ge M 7 with h₃ | h₃
    · -- the case `(M, h) = (6, 2)`: both `a` and `b` generate `C₆`, and `b - a` has order `2`
      obtain rfl : M = 6 := by omega
      have hgen : ∀ g : ZMod 6, addOrderOf g = 6 → g = 1 ∨ g = 5 := by
        intro g hg
        have h₄ : ∀ n : ℕ, ¬ 6 ∣ n → n • g ≠ 0 := fun n hn h₅ =>
          hn (hg ▸ addOrderOf_dvd_of_nsmul_eq_zero h₅)
        have h₅ : ∀ g : ZMod 6, 2 • g ≠ 0 → 3 • g ≠ 0 → g = 1 ∨ g = 5 := by decide
        exact h₅ g (h₄ 2 (by decide)) (h₄ 3 (by decide))
      have h₄ := hgen a (by simpa using key 2 (hJ 1) le_rfl (by omega))
      have h₅ := hgen b (by simpa using key 4 (hJ 2) (by omega) (by omega))
      have h₆ : 2 • (b - a) = 0 := hJ 1
      rcases h₄ with rfl | rfl <;> rcases h₅ with rfl | rfl
      · exact hab rfl
      · exact absurd h₆ (by decide)
      · exact absurd h₆ (by decide)
      · exact hab rfl
    · rcases key 4 (hJ 2) (by omega) (by omega) with h₄ | h₄ <;> omega
  · have h₂ : 2 * Nat.card J ≤ M := by nlinarith
    rcases key (Nat.card J) (by simpa using hJ 1) (by omega) (by omega) with h₄ | h₄ <;> omega

/-! #### The case `M = 4` -/

section Four

variable {J : AddSubgroup (ZMod 4)} {z : ZMod 4} {T₀ : Multiset (ZMod 4)}

/-- If `M = 4`, then `J = {0, 2}` and all the terms of `T₀` belong to `C₀ = {1, 3}`. -/
theorem eq_one_or_eq_three (h : IsConcentrated 4 c J z T₀) :
    J.index = 2 ∧ ∀ g ∈ T₀, g = 1 ∨ g = 3 := by
  obtain ⟨hh, ht, hht⟩ := h.card_index (by omega)
  have h₁ : Nat.card J = 2 := le_antisymm (by nlinarith) hh
  rw [h₁] at hht
  refine ⟨by omega, fun g hg => ?_⟩
  have hJ : ∀ x ∈ J, x = 0 ∨ x = 2 := by
    intro x hx
    have h₂ : 2 • x = 0 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.1 (h₁ ▸ J.addOrderOf_dvd_natCard hx)
    have h₃ : ∀ x : ZMod 4, 2 • x = 0 → x = 0 ∨ x = 2 := by decide
    exact h₃ x h₂
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact h.notMem J.zero_mem
  have hz2 : z ≠ 2 := by
    rintro rfl
    obtain ⟨x, hx, hx0⟩ := J.bot_or_exists_ne_zero.resolve_left h.ne_bot
    exact h.notMem ((hJ x hx).resolve_left hx0 ▸ hx)
  have h₃ : ∀ g z : ZMod 4, z ≠ 0 → z ≠ 2 → (g - z = 0 ∨ g - z = 2) → g = 1 ∨ g = 3 := by decide
  exact h₃ g z hz0 hz2 (hJ _ (h.sub_mem g hg))

/-- If `M = 4`, then some `u ∈ {1, 3}` occurs at least `2c + 2` times in `T₀`, and `-u` occurs at
least three times. (In the paper `u = 1`, after possibly replacing the generator of `C_M` with its
inverse.) -/
theorem exists_le_count (h : IsConcentrated 4 c J z T₀) :
    ∃ u : ZMod 4, (u = 1 ∨ u = 3) ∧ 2 * c + 2 ≤ T₀.count u ∧ 3 ≤ T₀.count (-u) := by
  obtain ⟨hidx, hT⟩ := h.eq_one_or_eq_three
  have h₁ : T₀.card ≤ T₀.count 1 + T₀.count 3 := by
    have h₂ : T₀ ≤ Multiset.replicate (T₀.count 1) 1 + Multiset.replicate (T₀.count 3) 3 := by
      rw [Multiset.le_iff_count]
      intro g
      by_cases hg : g ∈ T₀
      · rcases hT g hg with rfl | rfl
        · rw [Multiset.count_add, Multiset.count_replicate_self]
          exact Nat.le_add_right _ _
        · rw [Multiset.count_add, Multiset.count_replicate_self]
          exact Nat.le_add_left _ _
      · rw [Multiset.count_eq_zero_of_notMem hg]
        exact Nat.zero_le _
    simpa using Multiset.card_le_card h₂
  have h₂ := h.le_card
  have h₃ := h.count_le 1
  have h₄ := h.count_le 3
  rcases le_total (T₀.count 3) (T₀.count 1) with h₅ | h₅
  · exact ⟨1, Or.inl rfl, by omega, by rw [show (-1 : ZMod 4) = 3 by decide]; omega⟩
  · exact ⟨3, Or.inr rfl, by omega, by rw [show (-3 : ZMod 4) = 1 by decide]; omega⟩

/-- The case `M = 4`, `c ≥ 2` of the proof of `thm:prime-kernel-short-extraction-general`: the
configuration `(u^[4]; u(-u), u(-u))` has weight and length equal to `8`. -/
theorem exists_insertionConfiguration_of_eq_four (h : IsConcentrated 4 c J z T₀) (hc : 2 ≤ c) :
    ∃ Z W, IsInsertionConfiguration T₀ Z W ∧ c * 4 ≤ insertionWeight Z W ∧
      insertionLength Z W ≤ c * 4 := by
  obtain ⟨u, hu, h₁, h₂⟩ := h.exists_le_count
  have hle : Multiset.replicate 6 u + Multiset.replicate 2 (-u) ≤ T₀ :=
    replicate_add_replicate_le (by rcases hu with rfl | rfl <;> decide) (by omega) (by omega)
  have hconf : IsInsertionConfiguration T₀ [u, u, u, u] [[u, -u], [u, -u]] := by
    refine ⟨by simp, ?_, by simp, by simp, le_trans ?_ hle⟩
    · rcases hu with rfl | rfl <;> decide
    · rcases hu with rfl | rfl <;> decide
  exact h.exists_extension (by omega) hc hconf (by rcases hu with rfl | rfl <;> decide)
    (by simp [insertionLength])

end Four

end IsConcentrated

/-! ### The group `Hol(C₅)` -/

namespace FrobeniusData

section Conjugation

variable {Q : Type*} [Group Q] {M q : ℕ} (F : FrobeniusData Q M q)

/-- Let `1 ≠ p ∈ N`. Since `|N| = q` is prime, every element of `N` is a power of `p`, and the
exponent is determined modulo `q`. -/
theorem exists_pow_eq_of_mem_N (hq : q.Prime) {p : Q} (hp : p ∈ F.N) (hp1 : p ≠ 1) :
    (∀ x ∈ F.N, ∃ n : ℕ, p ^ n = x) ∧ ∀ a b : ℕ, p ^ a = p ^ b ↔ (a : ZMod q) = b := by
  have : Fact q.Prime := ⟨hq⟩
  constructor
  · intro x hx
    obtain ⟨n, hn⟩ := mem_powers_of_prime_card F.card_ker (g := ⟨p, hp⟩) (g' := ⟨x, hx⟩)
      fun h => hp1 (congrArg Subtype.val h)
    exact ⟨n, congrArg Subtype.val hn⟩
  · intro a b
    have hord : orderOf p = q := by
      have h₁ := F.N.orderOf_dvd_natCard hp
      rw [F.card_ker] at h₁
      exact ((Nat.dvd_prime hq).1 h₁).resolve_left (mt orderOf_eq_one_iff.1 hp1)
    rw [pow_eq_pow_iff_modEq, hord, ZMod.natCast_eq_natCast_iff]

/-- Let `1 ≠ p ∈ N` and let `u` be a class with `2u ≠ 0`. The conjugation by the elements of class
`u` multiplies the exponents of the powers of `p` by some `k ∈ 𝔽_q`, which depends only on `u`.
Moreover `k² ≠ 1`, because the squares of the elements of class `u` are not in `N`, so that they do
not centralize `p`. -/
theorem exists_conj_pow_eq (hq : q.Prime) {p : Q} (hp : p ∈ F.N) (hp1 : p ≠ 1) {u : ZMod M}
    (hu : u + u ≠ 0) :
    ∃ k : ℕ, (k * k : ZMod q) ≠ 1 ∧
      ∀ g : Q, F.cl g = u → ∀ n : ℕ, g⁻¹ * p ^ n * g = p ^ (k * n) := by
  obtain ⟨hpow, hpp⟩ := F.exists_pow_eq_of_mem_N hq hp hp1
  obtain ⟨g, hg⟩ := F.cl_surjective u
  obtain ⟨k, hk⟩ := hpow (g⁻¹ * p * g) (F.mem_N_iff.2 (by simp [F.mem_N_iff.1 hp]))
  have hconj : ∀ n : ℕ, g⁻¹ * p ^ n * g = p ^ (k * n) := by
    intro n
    have h₁ := conj_pow (i := n) (a := g⁻¹) (b := p)
    rw [inv_inv, ← hk, ← pow_mul] at h₁
    exact h₁.symm
  refine ⟨k, fun h => ?_, fun g' hg' n => ?_⟩
  · have h₁ : p ^ (k * k) = p := by
      conv_rhs => rw [← pow_one p]
      exact (hpp _ _).2 (by exact_mod_cast h)
    have h₂ : g⁻¹ * (g⁻¹ * p * g) * g = p := by rw [← hk, hconj, h₁]
    have h₃ : Commute (g * g) p := by
      have h₄ : g * g * (g⁻¹ * (g⁻¹ * p * g) * g) = p * (g * g) := by group
      rwa [h₂] at h₄
    have h₄ := F.mem_N_iff.1 (F.mem_ker_of_commute p hp hp1 _ h₃)
    rw [F.cl_mul, hg] at h₄
    exact hu h₄
  · -- `g' = p^m g` for some `m`
    obtain ⟨m, hm⟩ := hpow (g' * g⁻¹)
      (F.mem_N_iff.2 (by rw [F.cl_mul, F.cl_inv, hg, hg', add_neg_cancel]))
    have h₁ : g' = p ^ m * g := by rw [hm, inv_mul_cancel_right]
    calc g'⁻¹ * p ^ n * g' = g⁻¹ * ((p ^ m)⁻¹ * (p ^ n * p ^ m)) * g := by
          rw [h₁, mul_inv_rev]; simp only [mul_assoc]
      _ = g⁻¹ * p ^ n * g := by rw [← pow_add, add_comm n m, pow_add, inv_mul_cancel_left]
      _ = p ^ (k * n) := hconj n

end Conjugation

section Five

variable {Q : Type*} [Group Q]

/-- The first step of the proof for `Q ≃ Hol(C₅)`, that is `M = 4` and `q = 5`: in a `5`-short-free
sequence, any two disjoint pairs `(g, z)` and `(g', z')` of terms of classes `(u, -u)`, where `u`
generates `C₄`, have the same product `gz = g'z'`.

Put `p = gz`, let `g'z' = p^i` and let `k ∈ 𝔽₅` be the multiplier by which the elements of class `u`
act on `N`, so that `k ≠ 0` and `k² ≠ 1`. Then `zg = p^k` and `z'g' = p^{ki}`, and the products
`gzg'z' = p^{1+i}`, `gzz'g' = p^{1+ki}` and `zgg'z' = p^{k+i}` are different from `1`. This implies
`i = 1`. -/
theorem mul_eq_mul_of_isShortFree_five (F : FrobeniusData Q 4 5) {S : Multiset Q}
    (hS : IsShortFree 5 S) {u : ZMod 4} (hu : u = 1 ∨ u = 3) {g z g' z' : Q}
    (hle : (([g, z, g', z'] : List Q) : Multiset Q) ≤ S) (hg : F.cl g = u) (hz : F.cl z = -u)
    (hg' : F.cl g' = u) (hz' : F.cl z' = -u) : g * z = g' * z' := by
  have hq : Nat.Prime 5 := by decide
  have hne : ∀ l : List Q, l ≠ [] → l.Subperm [g, z, g', z'] → l.prod ≠ 1 := fun l hl0 hl h1 =>
    hS ⟨l, (Multiset.coe_le.2 hl).trans hle, isProductOne_coe_of_prod_eq_one hl0 h1, by
      rw [Multiset.coe_card]; exact hl.length_le.trans (by simp)⟩
  have hp : g * z ∈ F.N := F.mem_N_iff.2 (by rw [F.cl_mul, hg, hz, add_neg_cancel])
  have hp1 : g * z ≠ 1 := by
    simpa using hne [g, z] (by simp) (List.sublist_append_left [g, z] [g', z']).subperm
  obtain ⟨hpow, hpp⟩ := F.exists_pow_eq_of_mem_N hq hp hp1
  obtain ⟨k, hk, hconj⟩ := F.exists_conj_pow_eq hq hp hp1 (u := u)
    (by rcases hu with rfl | rfl <;> decide)
  obtain ⟨i, hi⟩ := hpow (g' * z') (F.mem_N_iff.2 (by rw [F.cl_mul, hg', hz', add_neg_cancel]))
  have hzg : z * g = (g * z) ^ k := by
    have h₁ := hconj g hg 1
    rw [pow_one, mul_one] at h₁
    rw [← h₁]
    group
  have hzg' : z' * g' = (g * z) ^ (k * i) := by
    rw [← hconj g' hg' i, hi]
    group
  -- the exponents of the products which are different from `1`
  have hexp : ∀ l : List Q, l ≠ [] → l.Subperm [g, z, g', z'] → ∀ n : ℕ, l.prod = (g * z) ^ n →
      (n : ZMod 5) ≠ 0 := fun l hl0 hl n hn h => hne l hl0 hl <| by
    rw [hn, ← pow_zero (g * z), hpp]
    exact_mod_cast h
  have h₁ := hexp [z, g] (by simp) ((List.Perm.swap g z []).subperm.trans
    (List.sublist_append_left [g, z] [g', z']).subperm) k (by simpa using hzg)
  have h₂ := hexp [g', z'] (by simp) (List.sublist_append_right [g, z] [g', z']).subperm i
    (by simpa using hi.symm)
  have h₃ := hexp [g, z, g', z'] (by simp) (List.Subperm.refl _) (1 + i)
    (by rw [pow_add, pow_one, hi]; simp [mul_assoc])
  have h₄ := hexp [g, z, z', g'] (by simp) (((List.Perm.swap g' z' []).cons z).cons g).subperm
    (1 + k * i) (by rw [pow_add, pow_one, ← hzg']; simp [mul_assoc])
  have h₅ := hexp [z, g, g', z'] (by simp) (List.Perm.swap g z [g', z']).subperm (k + i)
    (by rw [pow_add, ← hzg, hi]; simp [mul_assoc])
  push_cast at h₃ h₄ h₅
  have h₆ : ∀ k i : ZMod 5, k ≠ 0 → k * k ≠ 1 → i ≠ 0 → 1 + i ≠ 0 → 1 + k * i ≠ 0 → k + i ≠ 0 →
      i = 1 := by decide
  have h₇ : (g * z) ^ i = (g * z) ^ 1 := (hpp _ _).2 (by
    rw [Nat.cast_one]; exact h₆ k i h₁ hk h₂ h₃ h₄ h₅)
  rw [← hi, h₇, pow_one]

/-- The case `Q ≃ Hol(C₅)` of the proof of `thm:prime-kernel-short-extraction-general`: if `u`
generates `C₄`, a `5`-short-free sequence over `Q` cannot contain four terms of class `u` and two
terms of class `-u`. Indeed, if `g, g', g''` are among the terms of class `u` and `x, y` are the
terms of class `-u`, then `gx = g''y = g'x`, so that `g = g'`. Hence the four terms of class `u` are
equal to the same element, which has order `4`. -/
theorem not_isShortFree_five (F : FrobeniusData Q 4 5) {S : Multiset Q} {u : ZMod 4}
    (hu : u = 1 ∨ u = 3) (h₁ : 4 ≤ (S.map F.cl).count u) (h₂ : 2 ≤ (S.map F.cl).count (-u)) :
    ¬ IsShortFree 5 S := by
  intro hS
  rw [Multiset.count_map] at h₁ h₂
  obtain ⟨A, hA, hAc⟩ := exists_le_card_eq h₁
  obtain ⟨B, hB, hBc⟩ := exists_le_card_eq h₂
  have hAu : ∀ g ∈ A, F.cl g = u := fun g hg =>
    (Multiset.mem_filter.1 (Multiset.mem_of_le hA hg)).2.symm
  have hBu : ∀ g ∈ B, F.cl g = -u := fun g hg =>
    (Multiset.mem_filter.1 (Multiset.mem_of_le hB hg)).2.symm
  have hu0 : u ≠ -u := by rcases hu with rfl | rfl <;> decide
  -- `A` and `B` are disjoint subsequences of `S`
  have hAB : A + B ≤ S := by
    rw [← Multiset.filter_add_not (fun g => u = F.cl g) S]
    exact add_le_add hA (Multiset.le_filter.2 ⟨hB.trans (Multiset.filter_le _ _),
      fun g hg h => hu0 (h.trans (hBu g hg))⟩)
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : Q, A = ([a, b, c, d] : List Q) := by
    obtain ⟨l, rfl⟩ : ∃ l : List Q, (l : Multiset Q) = A := ⟨A.toList, Multiset.coe_toList A⟩
    obtain ⟨a, b, c, d, rfl⟩ := List.length_eq_four.1 hAc
    exact ⟨a, b, c, d, rfl⟩
  obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.1 hBc
  have hx : F.cl x = -u := hBu x (by simp)
  have hy : F.cl y = -u := hBu y (by simp)
  -- two terms of class `u` are equal, as soon as there is a third one
  have key : ∀ g g' g'' : Q, (([g, g', g''] : List Q) : Multiset Q) ≤ ([a, b, c, d] : List Q) →
      g = g' := by
    intro g g' g'' hle
    have hcl : ∀ w ∈ [g, g', g''], F.cl w = u := fun w hw => hAu w (Multiset.mem_of_le hle hw)
    have hpair : ∀ w, w ∈ [g, g'] → w * x = g'' * y := by
      intro w hw
      have h₃ : [w, g''].Sublist [g, g', g''] :=
        (List.singleton_sublist.2 hw).append (List.Sublist.refl [g''])
      have h₄ : (([w, x, g'', y] : List Q) : Multiset Q) = ([w, g''] : List Q) + {x, y} :=
        Multiset.coe_eq_coe.2 ((List.Perm.swap g'' x [y]).cons w)
      refine F.mul_eq_mul_of_isShortFree_five hS hu ?_ (hcl w (h₃.subset (by simp))) hx
        (hcl g'' (by simp)) hy
      rw [h₄]
      exact (add_le_add_left ((Multiset.coe_le.2 h₃.subperm).trans hle) _).trans hAB
    exact mul_right_cancel ((hpair g (by simp)).trans (hpair g' (by simp)).symm)
  have hab : a = b := key a b c
    (Multiset.coe_le.2 (List.sublist_append_left [a, b, c] [d]).subperm)
  have hac : a = c := key a c b (Multiset.coe_le.2
    (((List.Perm.swap b c []).cons a).subperm.trans
      (List.sublist_append_left [a, b, c] [d]).subperm))
  have had : a = d := key a d b (Multiset.coe_le.2
    (((List.Perm.swap b d []).cons a).subperm.trans
      (((List.sublist_cons_self c [d]).cons_cons b).cons_cons a).subperm))
  subst hab hac had
  have ha : F.cl a = u := hAu a (by simp)
  have ha4 : a ^ 4 = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, F.orderOf_eq_addOrderOf_cl, ha,
      addOrderOf_dvd_iff_nsmul_eq_zero]
    · rcases hu with rfl | rfl <;> decide
    · rw [F.mem_N_iff, ha]
      rcases hu with rfl | rfl <;> decide
  exact hS ⟨_, (Multiset.le_add_right _ _).trans hAB, isProductOne_coe_of_prod_eq_one
    (l := [a, a, a, a]) (by simp) (by simpa [pow_succ, mul_assoc] using ha4), by simp⟩

end Five

/-! ### The proof of the theorem -/

variable {Q : Type*} [Group Q] {M q : ℕ} (F : FrobeniusData Q M q)

/-- Let `S` be a `q`-short-free sequence over `Q` of length `q + M - 1`, where `q = cM + 1` and
`M ≥ 2`, let `T` be the sequence of the classes of its terms, and let `J` and `C₀` be as in
`prop:concentration`. Then the subsequence `T₀` of the terms of `T` in `C₀` satisfies
`|T₀| ≥ (c+1)M - t + 2`, where `t = [C_M : J]`, and all its multiplicities are at most `q`. -/
theorem exists_isConcentrated (hM : 2 ≤ M) (hq : q.Prime) {c : ℕ} (hqc : q = c * M + 1)
    {S : Multiset Q} (hS : IsShortFree q S) (hcard : S.card = q + M - 1) :
    ∃ (J : AddSubgroup (ZMod M)) (z : ZMod M), ∃ T₀ ≤ S.map F.cl, IsConcentrated M c J z T₀ := by
  classical
  obtain ⟨-, hmult, hconc⟩ := F.concentration (by omega) hq hS hcard
  obtain ⟨J, hbot, htop, z, hz, hout⟩ := hconc hM
  refine ⟨J, z, (S.map F.cl).filter fun g => g - z ∈ J, Multiset.filter_le _ _, hbot, htop, hz,
    fun g hg => (Multiset.mem_filter.1 hg).2, ?_, fun g => ?_⟩
  · have h₁ := congrArg Multiset.card (Multiset.filter_add_not (fun g => g - z ∈ J) (S.map F.cl))
    rw [Multiset.card_add, Multiset.card_map, hcard] at h₁
    have h₂ : (c + 1) * M = c * M + M := by ring
    omega
  · exact (Multiset.count_le_of_le g (Multiset.filter_le _ _)).trans (hqc ▸ hmult g)

/-- The main step of the proof of `thm:prime-kernel-short-extraction-general`: if `M ≥ 2`, there is
no `q`-short-free sequence over `Q` of length `q + M - 1`. -/
theorem not_isShortFree_of_card_eq (F : FrobeniusData Q M q) (hM : 2 ≤ M) (hq : q.Prime)
    {S : Multiset Q} (hcard : S.card = q + M - 1) : ¬ IsShortFree q S := by
  intro hS
  obtain ⟨c, hc⟩ := F.dvd_sub_one (by omega) hq
  have hq2 := hq.two_le
  have hqc : q = c * M + 1 := by rw [mul_comm]; omega
  have hc1 : 1 ≤ c := Nat.pos_of_ne_zero fun h => by rw [h] at hqc; omega
  obtain ⟨J, z, T₀, hT₀S, hT₀⟩ := F.exists_isConcentrated hM hq hqc hS hcard
  -- an insertion configuration in `T₀` of weight at least `cM = q - 1` and length at most `cM`
  -- gives a product-one subsequence of `S` of length less than `q`
  have hno : ¬ ∃ Z W, IsInsertionConfiguration T₀ Z W ∧ c * M ≤ insertionWeight Z W ∧
      insertionLength Z W ≤ c * M := by
    rintro ⟨Z, W, hconf, hw, hl⟩
    obtain ⟨T, hTS, hT, hTc⟩ := F.exists_isProductOne_of_insertionConfiguration hq
      ⟨hconf.head_ne_nil, hconf.head_sum, hconf.ne_nil, hconf.sum_eq_zero, hconf.le.trans hT₀S⟩
      (by omega)
    exact hS ⟨T, hTS, hT, by omega⟩
  -- `M` is composite, so that `M = 4` or `M ≥ 6`
  obtain ⟨hh, ht, hht⟩ := hT₀.card_index (by omega)
  rcases Nat.lt_or_ge M 6 with hM6 | hM6
  · have h₁ : Nat.card J = 2 := le_antisymm (by nlinarith) hh
    have h₂ : J.index = 2 := le_antisymm (by nlinarith) ht
    rw [h₁, h₂] at hht
    subst hht
    rcases Nat.lt_or_ge c 2 with hc2 | hc2
    · obtain rfl : c = 1 := by omega
      obtain rfl : q = 5 := hqc
      obtain ⟨u, hu, h₃, h₄⟩ := hT₀.exists_le_count
      have h₅ := Multiset.count_le_of_le u hT₀S
      have h₆ := Multiset.count_le_of_le (-u) hT₀S
      exact F.not_isShortFree_five hu (by omega) (by omega) hS
    · exact hno (hT₀.exists_insertionConfiguration_of_eq_four hc2)
  · exact hno (hT₀.exists_insertionConfiguration_of_six_le hM6 hc1)

/-- `thm:prime-kernel-short-extraction-general`: `𝗌_{≤q}(Q) ≤ q + M - 1`. -/
theorem sLE_le (F : FrobeniusData Q M q) (hM : 0 < M) (hq : q.Prime) :
    sLE q Q ≤ (q + M - 1 : ℕ) := by
  refine sLE_le_of_forall fun S hcard => ?_
  rcases Nat.lt_or_ge M 2 with hM2 | hM2
  · obtain rfl : M = 1 := by omega
    have := F.finite hM hq.pos
    have hQ : Nat.card Q = q := by rw [F.natCard_eq, one_mul]
    rw [← hQ]
    exact exists_isProductOne_le_of_card_le (by omega)
  · exact not_not.1 (F.not_isShortFree_of_card_eq hM2 hq hcard)

/-- `thm:prime-kernel-short-extraction-general`, second assertion. -/
theorem hasDisjoint_short (F : FrobeniusData Q M q) (hM : 0 < M) (hq : q.Prime) {k : ℕ}
    {S : Multiset Q} (hS : k * q + M - 1 ≤ S.card) :
    HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ q) k S :=
  hasDisjoint_short_of_sLE_le_add hM (F.sLE_le hM hq) hS

/-- `thm:prime-kernel-short-extraction-general`, third assertion: `𝖽ₖ(Q) = kq + M - 2`. -/
theorem smallDavenport_eq (F : FrobeniusData Q M q) (hM : 0 < M) (hq : q.Prime) {k : ℕ}
    (hk : 1 ≤ k) : smallDavenport k Q = k * q + M - 2 := by
  refine le_antisymm (smallDavenport_le_of_sLE_le_add hM hq.pos hk (F.sLE_le hM hq)) ?_
  have := F.finite hM hq.pos
  have := F.isCyclic_N hq
  have : NeZero M := ⟨hM.ne'⟩
  have h₁ := smallDavenport_add_smallDavenport_quotient_le F.N hk
  rw [smallDavenport_congr (QuotientGroup.quotientKerEquivOfSurjective F.cls F.cls_surjective),
    smallDavenport_of_isCyclic hk, smallDavenport_of_isCyclic le_rfl, F.card_ker,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at h₁
  have h₂ : 0 < k * q := Nat.mul_pos hk hq.pos
  omega

/-- The argument of the remark `metamn`: if `W` is a maximal `N`-block of a sequence `S` of length
`q + M - 1`, then `|SW⁻¹| ≤ M - 1`, so that `|W| ≥ q`, and `W` contains a product-one
subsequence. -/
theorem exists_isProductOne_le_of_maximal_block (F : FrobeniusData Q M q) (hM : 0 < M)
    (hq : q.Prime) {S W : Multiset Q} (hS : S.card = q + M - 1) (hW : W ≤ S) (hWN : IsBlock F.N W)
    (hmax : ∀ W' ≤ S, IsBlock F.N W' → W ≤ W' → W' = W) :
    S.card - W.card ≤ M - 1 ∧ q ≤ W.card ∧ ∃ T ≤ W, IsProductOne T := by
  have : Finite Q := F.finite hM hq.pos
  have : NeZero M := ⟨hM.ne'⟩
  have := F.isMulCommutative_N hq
  obtain ⟨R, rfl⟩ := Multiset.le_iff_exists_add.1 hW
  have hR : R.card ≤ M - 1 := by
    by_contra! hlt
    have h₁ : smallDavenport 1 (Multiplicative (ZMod M)) < (R.map F.cls).card := by
      rw [smallDavenport_of_isCyclic le_rfl, Multiset.card_map,
        Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
      omega
    obtain ⟨T, hT, hT₁⟩ := exists_isProductOne_of_smallDavenport_lt h₁
    obtain ⟨U, hU, rfl⟩ := exists_le_map_eq F.cls hT
    have hUb : IsBlock F.N U := (isBlock_ker_iff_isProductOne_map F.cls).2 hT₁
    have hWU : IsBlock F.N (W + U) := by
      rw [F.isBlock_N_iff] at hWN hUb ⊢
      refine ⟨fun h => hWN.1 (add_eq_zero.1 h).1, ?_⟩
      rw [Multiset.map_add, Multiset.sum_add, hWN.2, hUb.2, add_zero]
    have h₂ := hmax (W + U) (by gcongr) hWU (Multiset.le_add_right _ _)
    exact hUb.1 (by simpa using h₂)
  rw [Multiset.card_add] at hS ⊢
  have hWq : q ≤ W.card := by omega
  exact ⟨by omega, hWq, exists_isProductOne_le_of_isBlock F.commutator_le_N F.mem_ker_of_commute
    hWN (by rwa [F.natCard_N])⟩

end FrobeniusData

end Davenport

/-
Copyright (c) 2026 Mattia Brescia. Released under the Apache 2.0 license (see the file LICENSE).
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Frobenius.Reduced
import Davenport.Frobenius.ShortExtraction
import Davenport.Invariants.Basic
import Davenport.Sequences.Basic
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Tactic.Group

/-!
# Reductions for the local alternative

This file covers Section 6.1 of the paper: `loc:lem:moves` and the reduction to the sequences of
`loc:def:reduced`. It uses `thm:prime-kernel-short-extraction-general` (Theorem 5.1).

## Main statements

* `Davenport.FrobeniusData.hasDisjoint_short_of_saving` : `loc:lem:moves`, part (1).
* `Davenport.FrobeniusData.LAs_one` : `loc:lem:moves`, part (2).
* `Davenport.FrobeniusData.hasDisjoint_isBlock_N` : the family of disjoint `N`-blocks used in
  `loc:lem:moves`, part (4), and in `loc:thm:dihedral`.
* `Davenport.FrobeniusData.LAs_of_forall_isReduced` : the reduction to reduced sequences, from
  `loc:lem:moves`, parts (3) and (4).
-/

@[expose] public section

namespace Davenport

namespace FrobeniusData

variable {Q : Type*} [Group Q] {M q : ℕ} (F : FrobeniusData Q M q)

/-! ### The number of classes is less than `q` -/

/-- `M < q`: the conjugates of an element `h ≠ 1` of `N` by representatives of the `M` classes are
pairwise distinct elements of `N`, different from `1`. -/
theorem lt_of_prime (F : FrobeniusData Q M q) (hM : 0 < M) (hq : q.Prime) : M < q := by
  have : NeZero M := ⟨hM.ne'⟩
  have hcard : Nat.card F.N = q := F.card_ker
  have : Finite F.N := Nat.finite_of_card_ne_zero (by rw [hcard]; exact hq.ne_zero)
  have : Nontrivial F.N := Finite.one_lt_card_iff_nontrivial.1 (by rw [hcard]; exact hq.one_lt)
  obtain ⟨h, hh⟩ := exists_ne (1 : F.N)
  obtain ⟨s, hs⟩ := F.cl_surjective.hasRightInverse
  have hf : Function.Injective fun i : Option (ZMod M) =>
      i.elim (1 : F.N) fun i => MulAut.conjNormal (s i) h := by
    rintro (_ | i) (_ | j) hij
    · rfl
    · exact absurd ((MulEquiv.map_eq_one_iff _).1 hij.symm) hh
    · exact absurd ((MulEquiv.map_eq_one_iff _).1 hij) hh
    · have h1 : s i * (h : Q) * (s i)⁻¹ = s j * (h : Q) * (s j)⁻¹ := by
        have := congrArg Subtype.val hij
        simpa only [Option.elim_some, MulAut.conjNormal_apply] using this
      have h2 : Commute ((s j)⁻¹ * s i) (h : Q) := by
        have h3 : s i * (h : Q) = s j * (h : Q) * (s j)⁻¹ * s i := by rw [← h1]; group
        rw [Commute, SemiconjBy, mul_assoc, h3]
        group
      have h4 := F.mem_ker_of_commute h h.property (fun h0 => hh (Subtype.ext h0)) _ h2
      have h5 : F.cl ((s j)⁻¹ * s i) = 0 := F.mem_N_iff.1 h4
      rw [F.cl_mul, F.cl_inv, hs i, hs j, neg_add_eq_zero] at h5
      rw [h5]
  have h1 := Nat.card_le_card_of_injective _ hf
  rw [Nat.card_eq_fintype_card, Fintype.card_option, ZMod.card, hcard] at h1
  omega

/-! ### Families of `N`-blocks -/

/-- Every sequence of length at least `kM` contains `k` pairwise disjoint `N`-blocks of length at
most `M`, because the quotient `Q/N` has order `M`. -/
theorem hasDisjoint_isBlock_of_mul_le (hM : 0 < M) {k : ℕ} {S : Multiset Q}
    (hS : k * M ≤ S.card) : HasDisjoint (fun B => IsBlock F.N B ∧ B.card ≤ M) k S := by
  have : NeZero M := ⟨hM.ne'⟩
  have hcard : Nat.card (Multiplicative (ZMod M)) = M := by simp
  have h := hasDisjoint_isProductOne_of_mul_card_le (G := Multiplicative (ZMod M)) (k := k)
    (S := S.map F.cls) (by rwa [hcard, Multiset.card_map])
  rw [hasDisjoint_map_iff] at h
  refine h.mono fun T _ hT => ⟨(isBlock_ker_iff_isProductOne_map F.cls).2 hT.1, ?_⟩
  simpa only [hcard, Multiset.card_map] using hT.2

/-- The terms of `N` are `N`-blocks of length one. -/
theorem hasDisjoint_isBlock_normal (S : Multiset Q) :
    HasDisjoint (IsBlock F.N) (F.normal S).card (F.normal S) := by
  refine ⟨(F.normal S).map fun g => {g}, Multiset.card_map _ _, ?_, ?_⟩
  · intro T hT
    obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.1 hT
    exact F.isBlock_N_singleton.2 (F.mem_normal.1 hg).2
  · rw [Multiset.sum_map_singleton]

/-- A sequence `S = E · R` contains `|R| + ⌊|E|/M⌋` pairwise disjoint `N`-blocks: the single terms
of `R` and the blocks extracted from `E` in `Q/N`. -/
theorem hasDisjoint_isBlock_N (hM : 0 < M) (S : Multiset Q) :
    HasDisjoint (IsBlock F.N) ((F.normal S).card + (F.external S).card / M) S := by
  have h1 := (F.hasDisjoint_isBlock_of_mul_le hM (S := F.external S)
    (Nat.div_mul_le_self _ M)).mono fun _ _ hT => hT.1
  have h2 := (F.hasDisjoint_isBlock_normal S).add h1
  rwa [add_comm (F.normal S), F.external_add_normal S] at h2

/-! ### `loc:lem:moves` -/

omit [Group Q] in
/-- If the members of the family `P` have length at most `q`, their total length and their total
saving add up to `|P|q`. -/
theorem card_sum_add_saving {P : Multiset (Multiset Q)} (hP : ∀ T ∈ P, T.card ≤ q) :
    P.sum.card + (P.map fun T => q - T.card).sum = P.card * q := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons T P ih =>
    have h1 := ih fun U hU => hP U (Multiset.mem_cons_of_mem hU)
    have h2 := hP T (Multiset.mem_cons_self T P)
    rw [Multiset.sum_cons, Multiset.card_add, Multiset.map_cons, Multiset.sum_cons,
      Multiset.card_cons, Nat.succ_mul]
    omega

set_option linter.unusedVariables false in
/-- `loc:lem:moves`, part (1): disjoint short product-one subsequences with total saving at least
`(b-1)(q-M)` can be completed to `A + b - 1` of them. -/
theorem hasDisjoint_short_of_saving (F : FrobeniusData Q M q) (hM : 2 ≤ M) (hq : q.Prime)
    {A b : ℕ} (hA : 1 ≤ A) (hb : 1 ≤ b) {S : Multiset Q} (hS : S.card = A * q + b * M - 1)
    {P : Multiset (Multiset Q)}
    (hPS : P.sum ≤ S) (hP : ∀ T ∈ P, IsProductOne T ∧ T.card ≤ q) (hPcard : P.card ≤ A + b - 1)
    (hsav : (b - 1) * (q - M) ≤ (P.map fun T => q - T.card).sum) :
    HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ q) (A + b - 1) S := by
  obtain ⟨U, rfl⟩ := Multiset.le_iff_exists_add.1 hPS
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hPcard
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hb
  have h1 := card_sum_add_saving fun T hT => (hP T hT).2
  have h2 : k * q + M - 1 ≤ U.card := by
    have h3 : b * q ≤ b * (q - M) + b * M := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left b (by omega)
    have h4 : (A + b) * q = P.card * q + k * q := by
      rw [← Nat.add_mul]
      congr 1
    have h5 : (A + b) * q = A * q + b * q := Nat.add_mul _ _ _
    have h6 : (b + 1) * M = b * M + M := Nat.succ_mul _ _
    rw [Multiset.card_add] at hS
    rw [Nat.add_sub_cancel] at hsav
    omega
  rw [hk]
  exact HasDisjoint.add ⟨P, rfl, hP, le_rfl⟩ (F.hasDisjoint_short (by omega) hq h2)

/-- `loc:lem:moves`, part (2). -/
theorem LAs_one (hM : 2 ≤ M) (hq : q.Prime) {A : ℕ} (hA : 1 ≤ A) : F.LAs A 1 := fun S hS =>
  Or.inl (F.hasDisjoint_short_of_saving hM hq hA le_rfl hS (P := 0) (by simp) (by simp) (by simp)
    (by simp))

/-- `loc:lem:moves`, part (3): if `LA_s(A,b-1)` holds and `S` contains a product-one subsequence of
length at most `M`, then `S` satisfies one of the two conditions of `LA_s(A,b)`. -/
theorem LAs_of_not_isShortFree (hM : 2 ≤ M) (hq : q.Prime) {A b : ℕ} (hA : 1 ≤ A) (hb : 2 ≤ b)
    (hind : F.LAs A (b - 1)) {S : Multiset Q} (hS : S.card = A * q + b * M - 1)
    (hfree : ¬ IsShortFree M S) :
    HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ q) (A + b - 1) S ∨
      HasDisjoint (IsBlock F.N) (A * q + b - 1) S := by
  obtain ⟨Z, hZS, hZ, hZM⟩ := not_not.1 hfree
  obtain ⟨U, rfl⟩ := Multiset.le_iff_exists_add.1 hZS
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' (one_le_two.trans hb)
  have hMq := F.lt_of_prime (by omega) hq
  have h1 : (b + 1) * M = b * M + M := Nat.succ_mul _ _
  rw [Nat.add_sub_cancel] at hind
  obtain ⟨V, hVU, hV⟩ := exists_le_card_eq (S := U) (n := A * q + b * M - 1) (by
    rw [Multiset.card_add] at hS
    omega)
  have h2 : 1 ≤ A * q := Nat.mul_pos hA hq.pos
  refine (hind V hV).imp (fun h => ?_) fun h => ?_
  · have h3 := (hasDisjoint_one.2 ⟨Z, le_rfl, hZ, hZM.trans hMq.le⟩ :
      HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ q) 1 Z).add (h.mono_seq hVU)
    exact h3.mono_num (by omega)
  · have h3 := (hasDisjoint_one.2 ⟨Z, le_rfl, hZ.isBlock F.N⟩ :
      HasDisjoint (IsBlock F.N) 1 Z).add (h.mono_seq hVU)
    exact h3.mono_num (by omega)

/-- `loc:lem:moves`, part (4): if at most `bM` terms of `S` lie outside `N`, then `S` contains
`Aq + b - 1` pairwise disjoint `N`-blocks. -/
theorem hasDisjoint_isBlock_of_card_external_le (hM : 2 ≤ M) {A b : ℕ} (hb : 1 ≤ b)
    {S : Multiset Q} (hS : S.card = A * q + b * M - 1) (he : (F.external S).card ≤ b * M) :
    HasDisjoint (IsBlock F.N) (A * q + b - 1) S := by
  refine (F.hasDisjoint_isBlock_N (by omega) S).mono_num ?_
  have h1 := F.card_external_add_card_normal S
  have h2 : (F.external S).card ≤ (F.external S).card / M + b * (M - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (one_le_two.trans hM)
    rw [Nat.add_sub_cancel]
    set e := (F.external S).card
    have h3 := Nat.div_add_mod e (m + 1)
    have h4 : e % (m + 1) < m + 1 := Nat.mod_lt e (Nat.succ_pos m)
    have h5 : e / (m + 1) ≤ b := Nat.div_le_of_le_mul (by rwa [Nat.mul_comm])
    rcases h5.lt_or_eq with h6 | h6
    · have h7 : (e / (m + 1) + 1) * m ≤ b * m := Nat.mul_le_mul_right m h6
      have h8 : (m + 1) * (e / (m + 1)) = e / (m + 1) * m + e / (m + 1) := by ring
      have h9 : (e / (m + 1) + 1) * m = e / (m + 1) * m + m := Nat.succ_mul _ _
      omega
    · rw [h6]
      have h7 : b * (m + 1) = b + b * m := by ring
      omega
  have h3 : b * M = b * (M - 1) + b := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (one_le_two.trans hM)
    rw [Nat.add_sub_cancel, Nat.mul_add_one]
  have h4 : 1 ≤ b * M := Nat.mul_pos hb (by omega)
  omega

/-- `loc:lem:moves`, parts (3) and (4): in proving `LA_s(A,b)` by induction on `b` it is enough to
consider reduced sequences. -/
theorem LAs_of_forall_isReduced (hM : 2 ≤ M) (hq : q.Prime) {A b : ℕ} (hA : 1 ≤ A) (hb : 2 ≤ b)
    (hind : F.LAs A (b - 1)) (h : ∀ S, F.IsReduced A b S →
      HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ q) (A + b - 1) S) : F.LAs A b := by
  intro S hS
  by_cases hfree : IsShortFree M S
  · rcases le_or_gt (F.external S).card (b * M) with he | he
    · exact Or.inr (F.hasDisjoint_isBlock_of_card_external_le hM (by omega) hS he)
    · exact Or.inl (h S ⟨hS, hfree, he⟩)
  · exact F.LAs_of_not_isShortFree hM hq hA hb hind hS hfree

end FrobeniusData

end Davenport

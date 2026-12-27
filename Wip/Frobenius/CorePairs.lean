/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Wip.Frobenius.CoreBlocks
public import Mathlib

/-!
# Completion of `N`-blocks of length `M`: non-minimal blocks and pairs of blocks

Let `q = Mc + 1` with `M ≥ 4` and `c ∈ {2, 3}`, and consider disjoint `N`-blocks of length `M`
consisting of external terms, together with sufficiently many normal terms. This file contains the
first part of the proof of `loc:prop:core`. Starting with `j` blocks (`j = 1` or `2`), one obtains at
most `2j` disjoint short product-one subsequences, by means of at most `j(q-1)` normal terms and with
total saving at least `j(q-M)`, in the following cases:

* `Davenport.FrobeniusData.LocalCore.hasSaving_of_not_isMinimalBlock` : a non-minimal block;
* `Davenport.FrobeniusData.LocalCore.hasSaving_of_opposite` : two minimal blocks of opposite classes;
* `Davenport.FrobeniusData.LocalCore.hasSaving_of_not_opposite` : two minimal blocks of distinct classes which
  are not opposite.

These cases are applied as long as possible in `Davenport.FrobeniusData.LocalCore.reducesToOneClass`: what
remains is a family of blocks whose terms have all the same generating class.
-/

@[expose] public section

namespace Davenport

/-- From two sequences of length at least `n` one can form `n` disjoint pairs, each consisting of a
term of the first sequence and of a term of the second one. -/
theorem exists_disjoint_pairs {α : Type*} {T₁ T₂ : Multiset α} {n : ℕ} (h₁ : n ≤ T₁.card)
    (h₂ : n ≤ T₂.card) : ∃ P : Multiset (Multiset α), P.card = n ∧ P.sum ≤ T₁ + T₂ ∧
      ∀ B ∈ P, ∃ g ∈ T₁, ∃ g' ∈ T₂, B = {g, g'} := by
  induction n generalizing T₁ T₂ with
  | zero => exact ⟨0, by simp, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨g, hg⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < T₁.card)
    obtain ⟨g', hg'⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < T₂.card)
    obtain ⟨T₁, rfl⟩ := Multiset.exists_cons_of_mem hg
    obtain ⟨T₂, rfl⟩ := Multiset.exists_cons_of_mem hg'
    rw [Multiset.card_cons] at h₁ h₂
    obtain ⟨P, hPc, hPs, hP⟩ := ih (T₁ := T₁) (T₂ := T₂) (by omega) (by omega)
    refine ⟨{g, g'} ::ₘ P, by rw [Multiset.card_cons, hPc], ?_, ?_⟩
    · have h : g ::ₘ T₁ + g' ::ₘ T₂ = {g, g'} + (T₁ + T₂) := by
        simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
        abel
      rw [Multiset.sum_cons, h]
      exact add_le_add_right hPs _
    · intro B hB
      rcases Multiset.mem_cons.1 hB with rfl | hB
      · exact ⟨g, hg, g', hg', rfl⟩
      · obtain ⟨x, hx, y, hy, rfl⟩ := hP B hB
        exact ⟨x, Multiset.mem_cons_of_mem hx, y, Multiset.mem_cons_of_mem hy, rfl⟩

namespace FrobeniusData.LocalCore

variable {Q : Type*} [Group Q] {M q : ℕ} {F : FrobeniusData Q M q}

/-- A minimal `N`-block contained in a sequence of external terms has length between `2` and `M`. -/
theorem card_mem_Icc_of_isMinimalBlock (hM : 0 < M) {S B : Multiset Q} (hS : ∀ g ∈ S, g ∉ F.N)
    (hBS : B ≤ S) (hB : IsMinimalBlock F.N B) : 2 ≤ B.card ∧ B.card ≤ M :=
  ⟨two_le_card_of_isBlock F hB.1 fun g hg => hS g (Multiset.mem_of_le hBS hg),
    card_le_of_isMinimalBlock F hM hB⟩

/-! ### Non-minimal blocks -/

/-- `loc:prop:core`, non-minimal blocks: two minimal factors of a non-minimal `N`-block of length `M`
can be completed by means of `q - 1` normal terms, with saving at least `q - M`. Here
`v = (q - 1)/2`. -/
theorem hasSaving_of_not_isMinimalBlock (hM : 3 ≤ M) (hq : q.Prime) {v : ℕ} (hqv : q = 2 * v + 1)
    (hMv : M ≤ v) {B R : Multiset Q} (hB : IsBlock F.N B) (hBE : ∀ g ∈ B, g ∉ F.N)
    (hBm : ¬ IsMinimalBlock F.N B) (hR : ∀ r ∈ R, r ∈ F.N ∧ r ≠ 1) (hcard : q - 1 ≤ R.card) :
    HasSaving q 2 (q - M) (B + R) := by
  obtain ⟨B₁, B₂, hle, hB₁, hB₂⟩ := exists_two_isMinimalBlock F hB hBm
  have h₁ := card_mem_Icc_of_isMinimalBlock (by omega) hBE
    ((Multiset.le_add_right B₁ B₂).trans hle) hB₁
  have h₂ := card_mem_Icc_of_isMinimalBlock (by omega) hBE
    ((Multiset.le_add_left B₂ B₁).trans hle) hB₂
  have hP : ∀ B' ∈ ({B₁, B₂} : Multiset (Multiset Q)),
      IsMinimalBlock F.N B' ∧ 2 ≤ B'.card ∧ B'.card ≤ v := by
    intro B' hB'
    rcases Multiset.mem_cons.1 hB' with rfl | hB'
    · exact ⟨hB₁, h₁.1, h₁.2.trans hMv⟩
    · rw [Multiset.mem_singleton.1 hB']
      exact ⟨hB₂, h₂.1, h₂.2.trans hMv⟩
  have hPc : ({B₁, B₂} : Multiset (Multiset Q)).card = 2 := by simp
  have h := hasSaving_sum_of_isMinimalBlock hq hqv hP hR (by rw [hPc]; omega)
  rw [hPc] at h
  refine h.mono le_rfl (by omega) ?_
  simpa using add_le_add_left hle R

/-! ### Two minimal blocks of opposite classes -/

/-- `loc:prop:core`, two blocks of opposite classes: from four terms of class `u ≠ 0` and four terms
of class `-u` we obtain four minimal `N`-blocks of length two, which can be completed by means of
`2(q-1)` normal terms, with total saving at least `2(q-M)`. Here `v = (q - 1)/2`. -/
theorem hasSaving_of_opposite (hM : 3 ≤ M) (hq : q.Prime) {v : ℕ} (hqv : q = 2 * v + 1)
    (hv : 2 ≤ v) {B₁ B₂ R : Multiset Q} {u₁ u₂ : ZMod M} (hu₁ : u₁ ≠ 0) (hu : u₁ + u₂ = 0)
    (hB₁ : ∀ g ∈ B₁, F.cl g = u₁) (hB₂ : ∀ g ∈ B₂, F.cl g = u₂) (hc₁ : 4 ≤ B₁.card)
    (hc₂ : 4 ≤ B₂.card) (hR : ∀ r ∈ R, r ∈ F.N ∧ r ≠ 1) (hcard : 2 * (q - 1) ≤ R.card) :
    HasSaving q 4 (2 * (q - M)) (B₁ + B₂ + R) := by
  have hu₂ : u₂ ≠ 0 := by
    rintro rfl
    exact hu₁ (by simpa using hu)
  obtain ⟨P, hPc, hPs, hP⟩ := exists_disjoint_pairs hc₁ hc₂
  have hP' : ∀ B ∈ P, IsMinimalBlock F.N B ∧ 2 ≤ B.card ∧ B.card ≤ v := by
    intro B hB
    obtain ⟨g, hg, g', hg', rfl⟩ := hP B hB
    refine ⟨isMinimalBlock_pair F ?_ ?_ ?_, by simp, by simpa using hv⟩
    · rwa [F.mem_N_iff, hB₁ g hg]
    · rwa [F.mem_N_iff, hB₂ g' hg']
    · rw [hB₁ g hg, hB₂ g' hg', hu]
  have h := hasSaving_sum_of_isMinimalBlock hq hqv hP' hR (by rw [hPc]; omega)
  rw [hPc] at h
  exact h.mono le_rfl (by omega) (add_le_add_left hPs R)

/-! ### Two minimal blocks of distinct classes which are not opposite -/

/-- A block whose terms have class `u₁` or `u₂` has length at least three, if `u₁` and `u₂` have
order at least three and are not opposite. -/
theorem three_le_card_of_isBlock {B : Multiset Q} {u₁ u₂ : ZMod M} (h₁ : u₁ + u₁ ≠ 0)
    (h₂ : u₂ + u₂ ≠ 0) (h₁₂ : u₁ + u₂ ≠ 0) (hB : IsBlock F.N B)
    (hcl : ∀ g ∈ B, F.cl g = u₁ ∨ F.cl g = u₂) : 3 ≤ B.card := by
  have hu₁ : u₁ ≠ 0 := by rintro rfl; simp at h₁
  have hu₂ : u₂ ≠ 0 := by rintro rfl; simp at h₂
  have h2 := two_le_card_of_isBlock F hB fun g hg => by
    rw [F.mem_N_iff]
    rcases hcl g hg with h | h <;> rw [h] <;> assumption
  by_contra! hlt
  obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.1 (by omega : B.card = 2)
  have hs : F.cl x + F.cl y = 0 := by simpa using (F.isBlock_N_iff.1 hB).2
  have h₂₁ : u₂ + u₁ ≠ 0 := by rwa [add_comm]
  rcases hcl x (by simp) with hx | hx <;> rcases hcl y (by simp) with hy | hy <;>
    rw [hx, hy] at hs <;> contradiction

/-- If `u₁` and `u₂` are distinct generators of `C_M`, with `M ≥ 4` and `u₁ + u₂ ≠ 0`, then `M ≥ 5`
and `u₂ = ku₁` with `2 ≤ k ≤ M - 2`. -/
theorem exists_nsmul_eq_of_not_opposite (hM : 4 ≤ M) {u₁ u₂ : ZMod M} (hu₁ : addOrderOf u₁ = M)
    (hu₂ : addOrderOf u₂ = M) (hne : u₁ ≠ u₂) (hopp : u₁ + u₂ ≠ 0) :
    5 ≤ M ∧ ∃ k, 2 ≤ k ∧ k + 2 ≤ M ∧ k • u₁ = u₂ := by
  have hMu : M • u₁ = 0 := by simpa only [hu₁] using addOrderOf_nsmul_eq_zero u₁
  obtain ⟨k, hkM, hk⟩ := exists_nsmul_eq_of_addOrderOf_eq (by omega) hu₁ u₂
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [← hk, zero_nsmul, addOrderOf_zero] at hu₂
    omega
  have hk1 : k ≠ 1 := by
    rintro rfl
    exact hne (by rw [← hk, one_nsmul])
  have hkM1 : k + 1 ≠ M := by
    intro h
    refine hopp ?_
    rw [← hk, add_comm, ← succ_nsmul, h, hMu]
  refine ⟨?_, k, by omega, by omega, hk⟩
  by_contra! hlt
  have hk2 : k = 2 := by omega
  have := addOrderOf_le_of_nsmul_eq_zero (x := u₂) (n := 2) (by omega) (by
    rw [← hk, hk2, ← mul_nsmul, show 2 * 2 = M by omega, hMu])
  omega

/-- `loc:prop:core`, two blocks of distinct classes which are not opposite. Let `B₁` and `B₂` consist
of `M` terms of the generating classes `u₁` and `u₂`, with `u₂ ≠ ±u₁`. Then `B₁ · B₂` contains three
disjoint minimal `N`-blocks. If `u₂ = ku₁`, with `2 ≤ k ≤ M - 2`, one of them is contained in the
block consisting of `M - k` terms of `B₁` and of one term of `B₂`; the remaining terms form a block of
length greater than `M`, which is therefore not minimal. -/
theorem exists_three_isMinimalBlock (hM : 4 ≤ M) {B₁ B₂ : Multiset Q} {u₁ u₂ : ZMod M}
    (hu₁ : addOrderOf u₁ = M) (hu₂ : addOrderOf u₂ = M) (hne : u₁ ≠ u₂) (hopp : u₁ + u₂ ≠ 0)
    (hB₁ : ∀ g ∈ B₁, F.cl g = u₁) (hB₂ : ∀ g ∈ B₂, F.cl g = u₂) (hc₁ : B₁.card = M)
    (hc₂ : B₂.card = M) : ∃ P : Multiset (Multiset Q), P.card = 3 ∧ P.sum ≤ B₁ + B₂ ∧
      ∀ B ∈ P, IsMinimalBlock F.N B := by
  have hMu₁ : M • u₁ = 0 := by simpa only [hu₁] using addOrderOf_nsmul_eq_zero u₁
  have hMu₂ : M • u₂ = 0 := by simpa only [hu₂] using addOrderOf_nsmul_eq_zero u₂
  obtain ⟨-, k, hk2, hkM, hk⟩ := exists_nsmul_eq_of_not_opposite hM hu₁ hu₂ hne hopp
  -- the block `V = T · g` consisting of `M - k` terms of `B₁` and of one term of `B₂`
  obtain ⟨T, T', hT, hTc⟩ := exists_add_eq_card_eq (S := B₁) (n := M - k) (by omega)
  obtain ⟨g, hg⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < B₂.card)
  obtain ⟨T'', hT''⟩ := Multiset.exists_cons_of_mem hg
  have hsum : B₁ + B₂ = (T + {g}) + (T' + T'') := by
    rw [← hT, hT'', ← Multiset.singleton_add]
    abel
  have hV : IsBlock F.N (T + {g}) := by
    refine F.isBlock_N_iff.2 ⟨by simp, ?_⟩
    rw [Multiset.map_add, Multiset.sum_add, sum_map_cl_eq F fun x hx => hB₁ x (by
      rw [← hT]; exact Multiset.mem_add.2 (Or.inl hx)), hTc, Multiset.map_singleton,
      Multiset.sum_singleton, hB₂ g hg, ← hk, ← add_nsmul, Nat.sub_add_cancel (by omega), hMu₁]
  -- the remaining terms form a block of length greater than `M`
  have hWc : M < (T' + T'').card := by
    have h1 := congrArg Multiset.card hsum
    simp only [Multiset.card_add, Multiset.card_singleton] at h1 ⊢
    omega
  have hBB : IsBlock F.N (B₁ + B₂) := by
    refine F.isBlock_N_iff.2 ⟨fun h => ?_, ?_⟩
    · rw [add_eq_zero] at h
      rw [h.1, Multiset.card_zero] at hc₁
      omega
    · have e₁ := sum_map_cl_eq F hB₁
      have e₂ := sum_map_cl_eq F hB₂
      rw [hc₁, hMu₁] at e₁
      rw [hc₂, hMu₂] at e₂
      rw [Multiset.map_add, Multiset.sum_add, e₁, e₂, add_zero]
  have hW : IsBlock F.N (T' + T'') := by
    rw [hsum] at hBB
    refine isBlock_of_add F hBB hV fun h => ?_
    rw [h, Multiset.card_zero] at hWc
    omega
  obtain ⟨V₁, hV₁, hV₁m⟩ := hV.exists_isMinimalBlock_le
  obtain ⟨V₂, V₃, hV₂₃, hV₂m, hV₃m⟩ := exists_two_isMinimalBlock F hW fun h =>
    absurd (card_le_of_isMinimalBlock F (by omega) h) (not_le.2 hWc)
  refine ⟨{V₁, V₂, V₃}, by simp, ?_, ?_⟩
  · rw [hsum]
    simpa using add_le_add hV₁ hV₂₃
  · intro B hB
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hB
    rcases hB with rfl | rfl | rfl <;> assumption

/-- `loc:prop:core`, two blocks of distinct classes which are not opposite: the three minimal blocks
of `exists_three_isMinimalBlock` can be completed by means of `2(q-1)` normal terms, with total
saving at least `3(q - M - c) ≥ 2(q - M)`. -/
theorem hasSaving_of_not_opposite (hM : 4 ≤ M) (hq : q.Prime) {c : ℕ} (hc : c = 2 ∨ c = 3)
    (hqM : q = M * c + 1) {B₁ B₂ R : Multiset Q} {u₁ u₂ : ZMod M} (hu₁ : addOrderOf u₁ = M)
    (hu₂ : addOrderOf u₂ = M) (hne : u₁ ≠ u₂) (hopp : u₁ + u₂ ≠ 0)
    (hB₁ : ∀ g ∈ B₁, F.cl g = u₁) (hB₂ : ∀ g ∈ B₂, F.cl g = u₂) (hc₁ : B₁.card = M)
    (hc₂ : B₂.card = M) (hR : ∀ r ∈ R, r ∈ F.N ∧ r ≠ 1) (hcard : 2 * (q - 1) ≤ R.card) :
    HasSaving q 3 (2 * (q - M)) (B₁ + B₂ + R) := by
  obtain ⟨hM5, -⟩ := exists_nsmul_eq_of_not_opposite hM hu₁ hu₂ hne hopp
  obtain ⟨P, hPc, hPs, hP⟩ :=
    exists_three_isMinimalBlock (F := F) hM hu₁ hu₂ hne hopp hB₁ hB₂ hc₁ hc₂
  have hd : ∀ {u : ZMod M}, addOrderOf u = M → u + u ≠ 0 := fun {u} hu h => by
    have := addOrderOf_le_of_nsmul_eq_zero (x := u) (n := 2) (by omega) (by rwa [two_nsmul])
    omega
  have hP' : ∀ B ∈ P, IsMinimalBlock F.N B ∧ c ≤ B.card ∧ B.card ≤ M := by
    intro B hB
    have h3 := three_le_card_of_isBlock (hd hu₁) (hd hu₂) hopp (hP B hB).1 fun g hg =>
      (Multiset.mem_add.1 (Multiset.mem_of_le ((Multiset.le_sum_of_mem hB).trans hPs) hg)).imp
        (hB₁ g) (hB₂ g)
    exact ⟨hP B hB, by omega, card_le_of_isMinimalBlock F (by omega) (hP B hB)⟩
  have h := hasSaving_sum_of_isMinimalBlock hq (a := c) (b := M) (by rw [hqM, mul_comm]) hP' hR
    (by rw [hPc]; rcases hc with rfl | rfl <;> omega)
  rw [hPc] at h
  exact h.mono le_rfl (by rcases hc with rfl | rfl <;> omega) (add_le_add_left hPs R)

/-! ### Reduction to blocks of one class -/

variable (F) in
/-- The outcome of the first part of the proof of `loc:prop:core`, for a family `P` of `N`-blocks of
length `M` and for a sequence `R` of normal terms: a family `P₀ ≤ P` of blocks whose terms have all
the same generating class `u`, together with at least `|P₀|(q-1)` normal terms, is left untouched,
while the union of the other blocks, whose family is `P₁`, and of the other normal terms contains at
most `2|P₁|` disjoint short product-one subsequences with total saving at least `|P₁|(q-M)`. -/
def ReducesToOneClass (P : Multiset (Multiset Q)) (R : Multiset Q) : Prop :=
  ∃ P₀ P₁ R₀ R₁, P₀ + P₁ = P ∧ R₀ + R₁ = R ∧ P₀.card * (q - 1) ≤ R₀.card ∧
    (∃ u, addOrderOf u = M ∧ ∀ B ∈ P₀, ∀ g ∈ B, F.cl g = u) ∧
    HasSaving q (2 * P₁.card) (P₁.card * (q - M)) (P₁.sum + R₁)

/-- If the blocks of `P'` can be used as in `ReducesToOneClass`, it is enough to consider the other
ones. -/
theorem ReducesToOneClass.of_hasSaving {P' P'' : Multiset (Multiset Q)} {R : Multiset Q}
    (hR : ∀ r ∈ R, r ∈ F.N ∧ r ≠ 1) (hcard : (P' + P'').card * (q - 1) ≤ R.card)
    (h' : ∀ R' : Multiset Q, (∀ r ∈ R', r ∈ F.N ∧ r ≠ 1) → P'.card * (q - 1) ≤ R'.card →
      HasSaving q (2 * P'.card) (P'.card * (q - M)) (P'.sum + R'))
    (h'' : ∀ R'' : Multiset Q, (∀ r ∈ R'', r ∈ F.N ∧ r ≠ 1) → P''.card * (q - 1) ≤ R''.card →
      ReducesToOneClass F P'' R'') : ReducesToOneClass F (P' + P'') R := by
  rw [Multiset.card_add, add_mul] at hcard
  obtain ⟨R', R'', rfl, hR'⟩ := exists_add_eq_card_eq (S := R) (n := P'.card * (q - 1)) (by omega)
  rw [Multiset.card_add] at hcard
  obtain ⟨P₀, P₁, R₀, R₁, rfl, rfl, hc₀, hu, hs⟩ :=
    h'' R'' (fun r hr => hR r (Multiset.mem_add.2 (Or.inr hr))) (by omega)
  refine ⟨P₀, P' + P₁, R₀, R' + R₁, by abel, by abel, hc₀, hu, ?_⟩
  refine ((h' R' (fun r hr => hR r (Multiset.mem_add.2 (Or.inl hr))) hR'.ge).add hs).mono
    (le_of_eq ?_) (le_of_eq ?_) (le_of_eq ?_)
  · rw [Multiset.card_add, mul_add]
  · rw [Multiset.card_add, add_mul]
  · rw [Multiset.sum_add]
    abel

/-- `loc:prop:core`, reduction to blocks of one class. Let `P` be a family of `N`-blocks of length `M`
consisting of external terms, and let `R` be a sequence of at least `|P|(q-1)` non-identity normal
terms. As long as `P` contains a non-minimal block or two minimal blocks of distinct classes, we
complete some of their factors. -/
theorem reducesToOneClass (hM : 4 ≤ M) (hq : q.Prime) {c : ℕ} (hc : c = 2 ∨ c = 3)
    (hqM : q = M * c + 1) {P : Multiset (Multiset Q)}
    (hP : ∀ B ∈ P, IsBlock F.N B ∧ B.card = M ∧ ∀ g ∈ B, g ∉ F.N) {R : Multiset Q}
    (hR : ∀ r ∈ R, r ∈ F.N ∧ r ≠ 1) (hcard : P.card * (q - 1) ≤ R.card) :
    ReducesToOneClass F P R := by
  -- `v = (q - 1) / 2`
  obtain ⟨v, hqv, hMv⟩ : ∃ v, q = 2 * v + 1 ∧ M ≤ v := by
    refine ⟨(q - 1) / 2, ?_⟩
    have hodd := hq.eq_two_or_odd
    rcases hc with rfl | rfl <;> omega
  induction P using Multiset.strongInductionOn generalizing R with | ih P ih =>
  by_cases h1 : ∃ B ∈ P, ¬ IsMinimalBlock F.N B
  · -- a non-minimal block
    obtain ⟨B, hBP, hBm⟩ := h1
    have hB := hP B hBP
    obtain ⟨P', rfl⟩ := Multiset.exists_cons_of_mem hBP
    have hP' := fun R'' => ih P' (Multiset.lt_cons_self P' B)
      (fun B' hB' => hP B' (Multiset.mem_cons_of_mem hB')) (R := R'')
    rw [← Multiset.singleton_add] at hcard ⊢
    refine ReducesToOneClass.of_hasSaving hR hcard (fun R' hR' hc' => ?_) hP'
    simpa using hasSaving_of_not_isMinimalBlock (by omega) hq hqv hMv hB.1 hB.2.2 hBm hR'
      (by simpa using hc')
  push Not at h1
  have hcl : ∀ B ∈ P, ∃ u, addOrderOf u = M ∧ ∀ g ∈ B, F.cl g = u := fun B hB =>
    exists_forall_cl_eq F (by omega) (h1 B hB) (hP B hB).2.1
  by_cases h2 : ∃ u, addOrderOf u = M ∧ ∀ B ∈ P, ∀ g ∈ B, F.cl g = u
  · -- all the blocks have the same class
    exact ⟨P, 0, R, 0, by simp, by simp, hcard, h2, by simp⟩
  -- two minimal blocks of distinct classes
  have hP0 : P ≠ 0 := by
    rintro rfl
    exact h2 ⟨1, ZMod.addOrderOf_one M, by simp⟩
  obtain ⟨B₁, hB₁⟩ := Multiset.exists_mem_of_ne_zero hP0
  obtain ⟨u₁, hu₁, hBu₁⟩ := hcl B₁ hB₁
  obtain ⟨B₂, hB₂, g, hg, hgu⟩ : ∃ B₂ ∈ P, ∃ g ∈ B₂, F.cl g ≠ u₁ := by
    by_contra! h3
    exact h2 ⟨u₁, hu₁, h3⟩
  obtain ⟨u₂, hu₂, hBu₂⟩ := hcl B₂ hB₂
  have hne : u₁ ≠ u₂ := fun h => hgu (by rw [h, hBu₂ g hg])
  have hc₁ := (hP B₁ hB₁).2.1
  have hc₂ := (hP B₂ hB₂).2.1
  obtain ⟨P', rfl⟩ := Multiset.exists_cons_of_mem hB₁
  obtain ⟨P'', rfl⟩ := Multiset.exists_cons_of_mem ((Multiset.mem_cons.1 hB₂).resolve_left (by
    rintro rfl
    exact hgu (hBu₁ g hg)))
  have hP' := fun R'' => ih P'' ((Multiset.lt_cons_self P'' B₂).trans (Multiset.lt_cons_self _ B₁))
    (fun B' hB' => hP B' (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hB'))) (R := R'')
  have e : B₁ ::ₘ B₂ ::ₘ P'' = {B₁, B₂} + P'' := by simp
  rw [e] at hcard ⊢
  refine ReducesToOneClass.of_hasSaving hR hcard (fun R' hR' hc' => ?_) hP'
  have h2c : ({B₁, B₂} : Multiset (Multiset Q)).card = 2 := by simp
  have h2s : ({B₁, B₂} : Multiset (Multiset Q)).sum = B₁ + B₂ := by simp
  rw [h2c] at hc'
  rw [h2c, h2s]
  by_cases hopp : u₁ + u₂ = 0
  · exact hasSaving_of_opposite (by omega) hq hqv (by omega) (fun h => hne (by
      rw [h, zero_add] at hopp
      rw [h, hopp])) hopp hBu₁ hBu₂ (by omega) (by omega) hR' hc'
  · exact (hasSaving_of_not_opposite hM hq hc hqM hu₁ hu₂ hne hopp hBu₁ hBu₂ hc₁ hc₂ hR' hc').mono
      (by omega) le_rfl le_rfl

end FrobeniusData.LocalCore

end Davenport

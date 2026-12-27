/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Frobenius.Reduced
public import Davenport.Invariants.Basic
public import Davenport.Sequences.CyclicPermutations
public import Davenport.Frobenius.Structure
public import Davenport.Frobenius.Insertion
public import Davenport.Frobenius.Cosets
public import Davenport.Frobenius.HeavyClass
public import Davenport.Frobenius.CoreSaving
public import Mathlib

/-!
# Minimal blocks of external terms

Let `F : FrobeniusData Q M q`. The classes of the terms of an `N`-block form a zero-sum sequence
over `C_M`. This file contains the consequences of this fact which are used in Section 6.2 of the
paper: the bounds for the length of a minimal `N`-block, the description of those of length `M`
(`lem:prefix-sets`, parts (1) and (3)), and the completion of disjoint minimal blocks by means of
normal terms (`loc:pre:completion`), in terms of the total saving.

The auxiliary statements for `loc:prop:core` are in the namespace
`Davenport.FrobeniusData.LocalCore`.

## Main statements

* `exists_isBlock_N_le` : a sequence of length `M` contains an `N`-block.
* `card_le_of_isMinimalBlock` : a minimal `N`-block has length at most `M`.
* `exists_forall_cl_eq` : in a minimal `N`-block of length `M` all the terms have the same class,
  and this class generates `C_M`.
* `hasSaving_sum_of_isMinimalBlock` : completion of disjoint minimal blocks.
-/

@[expose] public section

namespace Davenport

namespace FrobeniusData.LocalCore

variable {Q : Type*} [Group Q] {M q : ℕ} (F : FrobeniusData Q M q)

/-! ### Zero-sum sequences over `C_M` and `N`-blocks -/

/-- A sequence of length at least `M` over `Q` contains an `N`-block of length at most `M`. -/
theorem exists_isBlock_N_le (hM : 0 < M) {T : Multiset Q} (hT : M ≤ T.card) :
    ∃ B ≤ T, IsBlock F.N B ∧ B.card ≤ M := by
  have : NeZero M := ⟨hM.ne'⟩
  have hc : Nat.card (Multiplicative (ZMod M)) = M := Nat.card_zmod M
  obtain ⟨U, hUT, hU, hUc⟩ := exists_isProductOne_le_of_card_le (S := T.map F.cls)
    (by rw [Multiset.card_map]; exact hc.symm ▸ hT)
  obtain ⟨B, hBT, rfl⟩ := exists_le_map_eq F.cls hUT
  rw [Multiset.card_map] at hUc
  exact ⟨B, hBT, (isBlock_ker_iff_isProductOne_map F.cls).2 hU, hUc.trans hc.le⟩

/-- The class of a sequence whose terms have all the same class `u`. -/
theorem sum_map_cl_eq {B : Multiset Q} {u : ZMod M} (hB : ∀ g ∈ B, F.cl g = u) :
    (B.map F.cl).sum = B.card • u := by
  rw [Multiset.map_congr rfl hB, Multiset.map_const', Multiset.sum_replicate]

/-- A minimal `N`-block has length at most `M`. -/
theorem card_le_of_isMinimalBlock (hM : 0 < M) {B : Multiset Q} (hB : IsMinimalBlock F.N B) :
    B.card ≤ M := by
  by_contra! hlt
  obtain ⟨T, hTB, hT, hTc⟩ := exists_isBlock_N_le F hM hlt.le
  exact hB.2 T (lt_of_le_of_ne hTB fun h => by rw [h] at hTc; omega) hT

/-- An `N`-block consisting of external terms has length at least `2`. -/
theorem two_le_card_of_isBlock {B : Multiset Q} (hB : IsBlock F.N B) (hBE : ∀ g ∈ B, g ∉ F.N) :
    2 ≤ B.card := by
  have h0 := hB.card_pos
  by_contra! hlt
  obtain ⟨g, rfl⟩ := Multiset.card_eq_one.1 (by omega : B.card = 1)
  exact hBE g (by simp) (F.isBlock_N_singleton.1 hB)

/-- A minimal `N`-block contained in a sequence of external terms has length between `2` and `M`. -/
theorem card_mem_Icc_of_isMinimalBlock (hM : 0 < M) {S B : Multiset Q} (hS : ∀ g ∈ S, g ∉ F.N)
    (hBS : B ≤ S) (hB : IsMinimalBlock F.N B) : 2 ≤ B.card ∧ B.card ≤ M :=
  ⟨two_le_card_of_isBlock F hB.1 fun g hg => hS g (Multiset.mem_of_le hBS hg),
    card_le_of_isMinimalBlock F hM hB⟩

/-- If the `N`-block `B` is the concatenation of `T` and `U`, and `T` is an `N`-block, then `U` is
empty or an `N`-block. -/
theorem isBlock_of_add {T U : Multiset Q} (h : IsBlock F.N (T + U)) (hT : IsBlock F.N T)
    (hU : U ≠ 0) : IsBlock F.N U := by
  rw [isBlock_N_iff] at h hT ⊢
  refine ⟨hU, ?_⟩
  have := h.2
  rwa [Multiset.map_add, Multiset.sum_add, hT.2, zero_add] at this

/-- An `N`-block which is not minimal contains two disjoint minimal `N`-blocks. -/
theorem exists_two_isMinimalBlock {B : Multiset Q} (hB : IsBlock F.N B)
    (h : ¬ IsMinimalBlock F.N B) :
    ∃ B₁ B₂, B₁ + B₂ ≤ B ∧ IsMinimalBlock F.N B₁ ∧ IsMinimalBlock F.N B₂ := by
  have h1 : ∃ T < B, IsBlock F.N T := by
    by_contra! h2
    exact h ⟨hB, h2⟩
  obtain ⟨T, hTB, hT⟩ := h1
  obtain ⟨U, rfl⟩ := Multiset.le_iff_exists_add.1 hTB.le
  have hU : U ≠ 0 := by
    rintro rfl
    simp at hTB
  obtain ⟨B₁, hB₁T, hB₁⟩ := hT.exists_isMinimalBlock_le
  obtain ⟨B₂, hB₂U, hB₂⟩ := (isBlock_of_add F hB hT hU).exists_isMinimalBlock_le
  exact ⟨B₁, B₂, add_le_add hB₁T hB₂U, hB₁, hB₂⟩

/-- Two external terms of opposite classes form a minimal `N`-block. -/
theorem isMinimalBlock_pair {g g' : Q} (hg : g ∉ F.N) (hg' : g' ∉ F.N)
    (h : F.cl g + F.cl g' = 0) : IsMinimalBlock F.N {g, g'} := by
  have hE : ∀ x ∈ ({g, g'} : Multiset Q), x ∉ F.N := by
    intro x hx
    rcases Multiset.mem_cons.1 hx with rfl | hx
    · exact hg
    · rw [Multiset.mem_singleton.1 hx]
      exact hg'
  by_contra hm
  obtain ⟨B₁, B₂, hle, hB₁, hB₂⟩ :=
    exists_two_isMinimalBlock F (F.isBlock_N_iff.2 ⟨by simp, by simpa using h⟩) hm
  have h1 := two_le_card_of_isBlock F hB₁.1 fun x hx =>
    hE x (Multiset.mem_of_le hle (Multiset.mem_add.2 (Or.inl hx)))
  have h2 := hB₂.1.card_pos
  have h3 := Multiset.card_le_card hle
  rw [Multiset.card_add, Multiset.card_pair] at h3
  omega

/-! ### Minimal blocks of length `M` -/

/-- If `u` generates `C_M`, every element of `C_M` is `k • u` for some `k < M`. -/
theorem exists_nsmul_eq_of_addOrderOf_eq (hM : 0 < M) {u : ZMod M}
    (hu : addOrderOf u = M) (x : ZMod M) : ∃ k < M, k • u = x := by
  have : NeZero M := ⟨hM.ne'⟩
  have h1 : Function.Injective fun k : Fin M => (k : ℕ) • u := by
    intro i j hij
    have := (nsmul_injOn_Iio_addOrderOf (x := u)) (by simp [hu] : (i : ℕ) ∈ _)
      (by simp [hu] : (j : ℕ) ∈ _) hij
    exact Fin.ext this
  have h2 := (Fintype.bijective_iff_injective_and_card _).2 ⟨h1, by simp⟩
  obtain ⟨k, hk⟩ := h2.2 x
  exact ⟨k, k.isLt, hk⟩

/-- `lem:prefix-sets`, part (1): the classes of the products of the proper initial segments of an
ordering of a minimal `N`-block are pairwise distinct. -/
theorem cl_prod_take_injective {l : List Q} (hB : IsMinimalBlock F.N (l : Multiset Q)) :
    Function.Injective fun i : Fin l.length => F.cl (l.take i).prod := by
  intro i j hij
  by_contra hne
  wlog hlt : i < j generalizing i j
  · exact this hij.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  have hlt' : (i : ℕ) < j := hlt
  have hj := j.isLt
  -- the segment `W` between the two initial segments has class `0`
  set W := (l.drop i).take (j - i) with hW
  have hWlen : W.length = j - i := by
    rw [hW, List.length_take, List.length_drop]
    omega
  have h1 : l.take j = l.take i ++ W := by
    have h2 : (j : ℕ) = i + (j - i) := by omega
    conv_lhs => rw [h2, List.take_add]
  have h3 : F.cl (l.take i).prod = F.cl (l.take j).prod := hij
  rw [h1, List.prod_append, cl_mul, left_eq_add, F.cl_list_prod] at h3
  refine hB.2 W ?_ (F.isBlock_N_iff.2 ⟨?_, by simpa using h3⟩)
  · refine lt_of_le_of_ne (Multiset.coe_le.2
      ((List.take_sublist _ _).trans (List.drop_sublist _ _)).subperm) fun h => ?_
    have := congrArg Multiset.card h
    rw [Multiset.coe_card, Multiset.coe_card] at this
    omega
  · rw [Ne, Multiset.coe_eq_zero, ← List.length_eq_zero_iff]
    omega

/-- Let `x · y · V` be an ordering of a minimal `N`-block of length `M`. Then `x` and `y` have the
same class. Indeed the classes of the products of the proper initial segments are all the elements
of `C_M`, by `cl_prod_take_injective`, so that one of them is the class of `y`. If the
corresponding segment contains `y`, its other terms form a proper `N`-block. -/
theorem cl_eq_cl_of_isMinimalBlock (hM : 2 ≤ M) {x y : Q} {V : List Q}
    (hB : IsMinimalBlock F.N ((x :: y :: V : List Q) : Multiset Q)) (hV : V.length + 2 = M) :
    F.cl x = F.cl y := by
  have : NeZero M := ⟨by omega⟩
  have hinj := cl_prod_take_injective F hB
  set l : List Q := x :: y :: V with hl
  have hlen : l.length = M := by simp [hl]; omega
  -- a non-empty proper subsequence does not have class `0`
  have hseg : ∀ T : Multiset Q, T < (l : Multiset Q) → T ≠ 0 → (T.map F.cl).sum ≠ 0 :=
    fun T hT h0 h => hB.2 T hT (F.isBlock_N_iff.2 ⟨h0, h⟩)
  obtain ⟨⟨i, hiM⟩, hi⟩ := ((Fintype.bijective_iff_injective_and_card _).2
    ⟨hinj, by rw [Fintype.card_fin, ZMod.card, hlen]⟩).2 (F.cl y)
  replace hi : F.cl (l.take i).prod = F.cl y := hi
  rcases i with _ | _ | i
  · refine absurd ?_ (hseg {y} ?_ (by simp))
    · simpa using hi.symm
    · refine lt_of_le_of_ne (Multiset.singleton_le.2 (by simp [hl])) fun h => ?_
      have := congrArg Multiset.card h
      rw [Multiset.coe_card, Multiset.card_singleton] at this
      omega
  · simpa [hl] using hi
  · exfalso
    refine hseg (x :: V.take i : List Q) ?_ (by simp) ?_
    · refine lt_of_le_of_ne (Multiset.coe_le.2 ?_) fun h => ?_
      · exact (((List.take_sublist i V).trans (List.sublist_cons_self y V)).cons_cons x).subperm
      · have := congrArg Multiset.card h
        rw [Multiset.coe_card, Multiset.coe_card, List.length_cons, List.length_take] at this
        omega
    · simp only [hl, List.take_succ_cons, List.prod_cons, cl_mul] at hi
      rw [add_left_comm, add_eq_left, F.cl_list_prod] at hi
      simpa using hi

/-- `lem:prefix-sets`, part (3), for `N`-blocks of maximal length: all the terms of a minimal
`N`-block of length `M` have the same class, and this class generates `C_M`. -/
theorem exists_forall_cl_eq (hM : 2 ≤ M) {B : Multiset Q} (hB : IsMinimalBlock F.N B)
    (hBc : B.card = M) : ∃ u, addOrderOf u = M ∧ ∀ g ∈ B, F.cl g = u := by
  obtain ⟨g, hg⟩ := Multiset.exists_mem_of_ne_zero hB.1.1
  have hall : ∀ g' ∈ B, F.cl g' = F.cl g := by
    intro g' hg'
    by_cases hgg : g' = g
    · rw [hgg]
    obtain ⟨T, rfl⟩ := Multiset.exists_cons_of_mem hg'
    obtain ⟨V, rfl⟩ := Multiset.exists_cons_of_mem
      ((Multiset.mem_cons.1 hg).resolve_left (Ne.symm hgg))
    induction V using Quotient.inductionOn with | h V =>
    exact cl_eq_cl_of_isMinimalBlock F hM hB (by simpa using hBc)
  refine ⟨F.cl g, ?_, hall⟩
  have hsum : ∀ T ≤ B, (T.map F.cl).sum = T.card • F.cl g := fun T hT =>
    sum_map_cl_eq F fun x hx => hall x (Multiset.mem_of_le hT hx)
  have hMu : M • F.cl g = 0 := by
    have h1 := (F.isBlock_N_iff.1 hB.1).2
    rwa [hsum B le_rfl, hBc] at h1
  have hle : addOrderOf (F.cl g) ≤ M := addOrderOf_le_of_nsmul_eq_zero (by omega) hMu
  refine le_antisymm hle ?_
  by_contra! hlt
  have hpos : 0 < addOrderOf (F.cl g) :=
    addOrderOf_pos_iff.2 (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨M, by omega, hMu⟩)
  obtain ⟨T, hTB, hT⟩ := exists_le_card_eq (S := B) (n := addOrderOf (F.cl g)) (by omega)
  refine hB.2 T (lt_of_le_of_ne hTB fun h => by rw [h] at hT; omega) (F.isBlock_N_iff.2 ⟨?_, ?_⟩)
  · rintro rfl
    simp at hT
    omega
  · rw [hsum T hTB, hT, addOrderOf_nsmul_eq_zero]

/-! ### Completion of disjoint minimal blocks -/

variable {F}

/-- `loc:pre:completion` in terms of savings. Let `q = ab + 1` and let `B` be a minimal `N`-block of
length `ℓ` with `a ≤ ℓ ≤ b`. Any `a + b - ℓ` non-identity normal terms allow us to complete `B`,
with saving at least `q - (a + b)`.

The paper uses `⌈(q-1)/ℓ⌉` normal terms, and deduces that the length of the completed block is at
most `(q-1)/2 + 2`, or at most `M + c` if `ℓ ≥ 3`. The simpler choice of `a + b - ℓ` terms, with
`(a, b) = (2, (q-1)/2)` or `(a, b) = (c, M)`, gives directly the same bounds. -/
theorem hasSaving_of_isMinimalBlock (hq : q.Prime) {a b : ℕ} (hqab : q = a * b + 1)
    {B R : Multiset Q} (hB : IsMinimalBlock F.N B) (ha : a ≤ B.card) (hb : B.card ≤ b)
    (hR : ∀ r ∈ R, r ∈ F.N ∧ r ≠ 1) (hcard : a + b ≤ R.card + B.card) :
    HasSaving q 1 (q - (a + b)) (B + R) := by
  obtain ⟨U, hUR, hU, hBU⟩ := F.exists_completion hq hB (c' := a + b - B.card)
    (by rw [hqab, Nat.add_sub_cancel]; exact mul_le_add_sub_mul ha hb) hR (by omega)
  refine hBU.hasSaving (add_le_add_right hUR B) ?_
  have hab : a + b ≤ q := by
    have h2 := hq.two_le
    have ha0 : a ≠ 0 := by rintro rfl; simp at hqab; omega
    have hb0 : b ≠ 0 := by rintro rfl; simp at hqab; omega
    exact hqab ▸ add_le_mul_add_one (Nat.one_le_iff_ne_zero.2 ha0) (Nat.one_le_iff_ne_zero.2 hb0)
  rw [Multiset.card_add]
  omega

/-- Let `q = ab + 1`. Any `k` disjoint minimal `N`-blocks with lengths between `a` and `b` can be
completed by means of `kb` non-identity normal terms, with total saving at least
`k(q - (a + b))`. -/
theorem hasSaving_sum_of_isMinimalBlock (hq : q.Prime) {a b : ℕ} (hqab : q = a * b + 1)
    {P : Multiset (Multiset Q)} (hP : ∀ B ∈ P, IsMinimalBlock F.N B ∧ a ≤ B.card ∧ B.card ≤ b)
    {R : Multiset Q} (hR : ∀ r ∈ R, r ∈ F.N ∧ r ≠ 1) (hcard : P.card * b ≤ R.card) :
    HasSaving q P.card (P.card * (q - (a + b))) (P.sum + R) := by
  induction P using Multiset.induction_on generalizing R with
  | empty => simp
  | cons B P ih =>
    rw [Multiset.card_cons, add_mul, one_mul] at hcard
    obtain ⟨R₁, R₂, rfl, hR₁⟩ := exists_add_eq_card_eq (S := R) (n := b) (by omega)
    rw [Multiset.card_add] at hcard
    have h1 := hP B (Multiset.mem_cons_self B P)
    have h2 := hasSaving_of_isMinimalBlock hq hqab h1.1 h1.2.1 h1.2.2
      (fun r hr => hR r (Multiset.mem_add.2 (Or.inl hr))) (by omega)
    have h3 := ih (fun B' hB' => hP B' (Multiset.mem_cons_of_mem hB'))
      (fun r hr => hR r (Multiset.mem_add.2 (Or.inr hr))) (by omega)
    refine (h2.add h3).mono ?_ ?_ (le_of_eq ?_)
    · rw [Multiset.card_cons, add_comm]
    · rw [Multiset.card_cons, add_mul, one_mul, add_comm]
    · rw [Multiset.sum_cons]
      abel

end FrobeniusData.LocalCore

end Davenport

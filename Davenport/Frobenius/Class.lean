/-
Copyright (c) 2026 Mattia Brescia. Released under the Apache 2.0 license (see the file LICENSE).
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Frobenius.Defs
import Davenport.Sequences.Basic

/-!
# Classes modulo the Frobenius kernel, written additively

For `F : FrobeniusData Q M q` the *class* of `g : Q` is an element of the cyclic group `Q/N`, which
the paper writes additively as `C_M = ℤ/Mℤ`. Here `F.cl g : ZMod M` is this class, and the class of
a sequence is the sum of the classes of its terms.

## Main statements

* `Davenport.FrobeniusData.cl_prod_eq` : the class of every product of a sequence.
* `Davenport.FrobeniusData.isBlock_N_iff` : `N`-blocks are the non-empty sequences of class `0`.
* `Davenport.FrobeniusData.isMinimalBlock_N_iff` : minimal `N`-blocks in terms of classes.
* `Davenport.FrobeniusData.isMinimalBlock_of_card_le_three` : an `N`-block of at most three terms,
  all outside `N`, is minimal.
-/

@[expose] public section

namespace Davenport

namespace FrobeniusData

variable {Q : Type*} [Group Q] {M q : ℕ} (F : FrobeniusData Q M q)

/-- The class of an element of `Q`, as an element of `ℤ/Mℤ`. -/
def cl (g : Q) : ZMod M := (F.cls g).toAdd

@[simp] theorem cl_one : F.cl 1 = 0 := by simp [cl]

@[simp] theorem cl_mul (g h : Q) : F.cl (g * h) = F.cl g + F.cl h := by simp [cl]

@[simp] theorem cl_inv (g : Q) : F.cl g⁻¹ = -F.cl g := by simp [cl]

@[simp] theorem cl_pow (g : Q) (k : ℕ) : F.cl (g ^ k) = k • F.cl g := by simp [cl]

@[simp] theorem cl_zpow (g : Q) (k : ℤ) : F.cl (g ^ k) = k • F.cl g := by simp [cl]

theorem cl_surjective : Function.Surjective F.cl := fun i => by
  obtain ⟨g, hg⟩ := F.cls_surjective (Multiplicative.ofAdd i)
  exact ⟨g, by rw [cl, hg, toAdd_ofAdd]⟩

theorem mem_N_iff {g : Q} : g ∈ F.N ↔ F.cl g = 0 := by
  rw [MonoidHom.mem_ker, cl, toAdd_eq_zero]

theorem cl_list_prod (l : List Q) : F.cl l.prod = (l.map F.cl).sum := by
  induction l with
  | nil => simp
  | cons g l ih => rw [List.prod_cons, cl_mul, ih, List.map_cons, List.sum_cons]

/-- Every product of `S` has class equal to the sum of the classes of the terms of `S`. -/
theorem cl_prod_eq {S : Multiset Q} {g : Q} (hg : g ∈ prodSet S) : F.cl g = (S.map F.cl).sum := by
  obtain ⟨l, rfl, rfl⟩ := hg
  rw [cl_list_prod, Multiset.map_coe, Multiset.sum_coe]

/-- The `N`-blocks are the non-empty sequences of class `0`. -/
theorem isBlock_N_iff {B : Multiset Q} : IsBlock F.N B ↔ B ≠ 0 ∧ (B.map F.cl).sum = 0 := by
  constructor
  · rintro ⟨h0, a, ha, haN⟩
    exact ⟨h0, by rw [← F.cl_prod_eq ha, F.mem_N_iff.1 haN]⟩
  · rintro ⟨h0, h⟩
    obtain ⟨a, ha⟩ := prodSet_nonempty B
    exact ⟨h0, a, ha, F.mem_N_iff.2 (by rw [F.cl_prod_eq ha, h])⟩

/-- All the products of an `N`-block belong to `N`. -/
theorem prodSet_subset_N {B : Multiset Q} (hB : IsBlock F.N B) : prodSet B ⊆ F.N := fun _ hg =>
  F.mem_N_iff.2 (by rw [F.cl_prod_eq hg, (F.isBlock_N_iff.1 hB).2])

/-- Minimal `N`-blocks in terms of classes. -/
theorem isMinimalBlock_N_iff {B : Multiset Q} :
    IsMinimalBlock F.N B ↔ (B ≠ 0 ∧ (B.map F.cl).sum = 0) ∧
      ∀ T < B, T ≠ 0 → (T.map F.cl).sum ≠ 0 := by
  simp only [IsMinimalBlock, isBlock_N_iff, not_and, ne_eq]

theorem isBlock_N_singleton {g : Q} : IsBlock F.N {g} ↔ g ∈ F.N := by
  rw [isBlock_N_iff, mem_N_iff]
  simp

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

/-- Two external terms of opposite classes form a minimal `N`-block. -/
theorem isMinimalBlock_pair {g g' : Q} (hg : g ∉ F.N) (hg' : g' ∉ F.N)
    (h : F.cl g + F.cl g' = 0) : IsMinimalBlock F.N {g, g'} := by
  refine F.isMinimalBlock_of_card_le_three (F.isBlock_N_iff.2 ⟨by simp, by simpa using h⟩)
    (fun x hx => ?_) (by simp)
  rcases Multiset.mem_cons.1 hx with rfl | hx
  · exact hg
  · rwa [Multiset.mem_singleton.1 hx]

end FrobeniusData

end Davenport

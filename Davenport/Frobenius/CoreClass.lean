/-
Copyright (c) 2026 Mattia Brescia. Released under the Apache 2.0 license (see the file LICENSE).
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Frobenius.Class
public import Davenport.Frobenius.CoreSaving
public import Davenport.Sequences.PartialProducts
public import Mathlib.Data.Multiset.Fintype
import Davenport.Additive.CauchyDavenport
import Davenport.Frobenius.CoreBlocks
import Davenport.Frobenius.Cosets
import Davenport.Frobenius.Structure
import Davenport.Transfer.BlockInsertion
import Mathlib.Algebra.Group.Pointwise.Finset.BigOperators
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.Torsor.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
# Completion of `N`-blocks of length `M` of one class

Let `q = Mc + 1` and let `T` be an `M`-short-free sequence of `hM` terms having the same generating
class, where `h ≤ c`. This file contains the second part of the proof of `loc:prop:core`: one can
successively extract from `T` and complete `h` blocks of length `M`, by means of `c + 1 - i` normal
terms when `iM` terms of `T` are left.

If `|T| = iM`, the products of the subsequences of length `M` of `T` are at least `iM` elements of
`N ∖ {1}` (`loc:lem:multiplicity`). On the other hand, by the Cauchy–Davenport theorem and
`lem:block-insertion`, the insertion of `t` normal terms in a block of length `M` of a generating
class multiplies its product by an arbitrary element of a subset of `N`, which depends only on the
normal terms and has at least `min {q, tM + 1}` elements. If `q ≤ (i + t)M`, one of the products of
the first kind is the inverse of an element of this subset.

## Main statements

* `exists_completion_of_class` : completion of one block.
* `hasSaving_of_class` : completion of `h` blocks.
-/

@[expose] public section

open scoped Pointwise IsMulCommutative

namespace Davenport

namespace FrobeniusData.LocalCore

variable {Q : Type*} [Group Q] {M q : ℕ} (F : FrobeniusData Q M q)

/-! ### Conjugation on the kernel -/

/-- An element `w ≠ 1` of `N` has at least `M` conjugates in `Q`: elements of `Q` of different
classes give different conjugates, since the centralizer of `w` is contained in `N`. -/
theorem le_ncard_range_conjNormal (hM : 0 < M) (hq : 0 < q) {w : F.N} (hw : w ≠ 1) :
    M ≤ (Set.range fun g : Q => (MulAut.conjNormal g w : F.N)).ncard := by
  have : NeZero M := ⟨hM.ne'⟩
  have : Finite F.N := Nat.finite_of_card_ne_zero (by rw [F.card_ker]; omega)
  choose s hs using F.cl_surjective
  have hinj : Function.Injective fun i : ZMod M => (MulAut.conjNormal (s i) w : F.N) := by
    intro i j hij
    have h1 : s i * w * (s i)⁻¹ = s j * w * (s j)⁻¹ := by
      have := congrArg Subtype.val hij
      simpa only [MulAut.conjNormal_apply] using this
    have h2 : Commute ((s j)⁻¹ * s i) (w : Q) := by
      rw [commute_iff_eq]
      calc (s j)⁻¹ * s i * w = (s j)⁻¹ * (s i * w * (s i)⁻¹) * s i := by group
        _ = w * ((s j)⁻¹ * s i) := by rw [h1]; group
    have h3 := F.mem_N_iff.1 (F.mem_ker_of_commute w w.property (by simpa using hw) _ h2)
    rw [cl_mul, cl_inv, hs, hs, neg_add_eq_zero] at h3
    exact h3.symm
  calc M = (Set.range fun i : ZMod M => (MulAut.conjNormal (s i) w : F.N)).ncard := by
        rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_zmod]
    _ ≤ _ := Set.ncard_le_ncard (by rintro _ ⟨i, rfl⟩; exact ⟨s i, rfl⟩) (Set.toFinite _)

/-- If `w ≠ 1` belongs to `N`, the set `{1} ∪ w^Q` has more than `M` elements. -/
theorem lt_ncard_insert_range_conjNormal (hM : 0 < M) (hq : 0 < q) {w : F.N} (hw : w ≠ 1) :
    M < (insert 1 (Set.range fun g : Q => (MulAut.conjNormal g w : F.N))).ncard := by
  have : Finite F.N := Nat.finite_of_card_ne_zero (by rw [F.card_ker]; omega)
  have h1 : (1 : F.N) ∉ Set.range fun g : Q => (MulAut.conjNormal g w : F.N) := by
    rintro ⟨g, hg⟩
    exact hw ((MulEquiv.map_eq_one_iff _).1 hg)
  rw [Set.ncard_insert_of_notMem h1 (Set.toFinite _)]
  exact Nat.lt_succ_of_le (le_ncard_range_conjNormal F hM hq hw)

/-- Elements of the same class induce the same automorphism of `N`. -/
theorem conjNormal_eq_of_cl_eq (hq : q.Prime) {g g' : Q} (h : F.cl g = F.cl g') :
    (MulAut.conjNormal g : MulAut F.N) = MulAut.conjNormal g' := by
  have := F.isMulCommutative_N hq
  have h1 : g * g'⁻¹ ∈ F.N := by rw [F.mem_N_iff, cl_mul, cl_inv, h, add_neg_cancel]
  have h2 := conjNormal_eq_one_of_mem h1
  rwa [map_mul, map_inv, mul_inv_eq_one] at h2

/-- The proper partial products of an ordered sequence of `M` terms of the same generating class
represent all the classes. -/
theorem exists_prefix_cl_eq (hM : 0 < M) {Z : List Q} {u : ZMod M} (hu : addOrderOf u = M)
    (hZu : ∀ g ∈ Z, F.cl g = u) (hZ : Z.length = M) (x : ZMod M) :
    ∃ p, p <+: Z.dropLast ∧ F.cl p.prod = x := by
  obtain ⟨k, hkM, rfl⟩ := exists_nsmul_eq_of_addOrderOf_eq hM hu x
  refine ⟨Z.take k, ?_, ?_⟩
  · rw [List.dropLast_eq_take]
    exact List.take_prefix_take_left (by omega)
  · have h := sum_map_cl_eq F (B := (Z.take k : Multiset Q)) (u := u) fun g hg =>
      hZu g (List.mem_of_mem_take (by simpa using hg))
    rw [F.cl_list_prod, ← Multiset.sum_coe, ← Multiset.map_coe, h, Multiset.coe_card,
      List.length_take, hZ, min_eq_left hkM.le]

/-- Let `Z` be an ordered sequence of `M` terms of the same generating class. Then `Ω(Z)` contains
all the automorphisms of `N` induced by `Q`, so that a normal term, regarded as a block `r` of
length one with product `w`, contributes all its conjugates when it is inserted in `Z`. -/
theorem range_conjNormal_subset (hM : 0 < M) (hq : q.Prime) {Z : List Q} {u : ZMod M}
    (hu : addOrderOf u = M) (hZu : ∀ g ∈ Z, F.cl g = u) (hZ : Z.length = M) (w : F.N) (r : Q) :
    (Set.range fun g : Q => (MulAut.conjNormal g w : F.N)) ⊆
      (fun φ : MulAut F.N => φ w) '' ((Omega F.N Z)⁻¹ * Omega F.N [r]) := by
  rintro _ ⟨g, rfl⟩
  obtain ⟨p, hp, hpg⟩ := exists_prefix_cl_eq F hM hu hZu hZ (F.cl g)
  refine ⟨MulAut.conjNormal (p.prod * ([] : List Q).prod⁻¹),
    mem_inv_Omega_mul_Omega.2 ⟨p, [], hp, by simp, rfl⟩, ?_⟩
  simp only [List.prod_nil, inv_one, mul_one]
  rw [conjNormal_eq_of_cl_eq F hq hpg]

/-! ### Completion of one block -/

/-- In a finite group, if `|X| + |D| > |G|`, then `X` contains the inverse of an element of `D`. -/
theorem exists_mem_inv_mem_of_card_lt {G : Type*} [Group G] [Fintype G] {X D : Finset G}
    (h : Fintype.card G < X.card + D.card) : ∃ β ∈ X, β⁻¹ ∈ D := by
  classical
  by_contra! hXD
  have hdisj : Disjoint X⁻¹ D := by
    rw [Finset.disjoint_left]
    intro n hn
    rw [Finset.mem_inv'] at hn
    simpa using hXD _ hn
  have h1 := Finset.card_le_univ (X⁻¹ ∪ D)
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_inv] at h1
  omega

/-- Let `Z` be an ordered sequence of `M` terms of the same generating class, with product `β ∈ N`,
and let the terms of `R` be the elements `w x` of `N`. If the inverse of `β` belongs to the product
of the sets `{1} ∪ (w x)^Q`, then `Z · V` is product-one for some subsequence `V` of `R`. This is
`lem:block-insertion`, part (1), for the insertion of blocks of length one in `Z`. -/
theorem exists_isProductOne_of_inv_mem [DecidableEq Q] [IsMulCommutative F.N] (hM : 0 < M)
    (hq : q.Prime) {Z : List Q} {u : ZMod M} (hu : addOrderOf u = M) (hZu : ∀ g ∈ Z, F.cl g = u)
    (hZ : Z.length = M) {β : F.N} (hZβ : Z.prod = β) {R : Multiset Q} (w : R → F.N)
    (hw : ∀ x : R, (w x : Q) = x)
    (hβ : β⁻¹ ∈ ∏ x : R, insert 1 (Set.range fun g : Q => (MulAut.conjNormal g (w x) : F.N))) :
    ∃ V ≤ R, IsProductOne ((Z : Multiset Q) + V) := by
  have h1 : (1 : F.N) ∈ {β} * ∏ x : R, insert 1 ((fun φ : MulAut F.N => φ (w x)) ''
      ((Omega F.N Z)⁻¹ * Omega F.N [(x : Q)])) :=
    Set.mem_mul.2 ⟨β, rfl, β⁻¹, Set.finsetProd_subset_finsetProd _ _ _ (fun x _ =>
      Set.insert_subset_insert (range_conjNormal_subset F hM hq hu hZu hZ (w x) x)) hβ,
      mul_inv_cancel β⟩
  obtain ⟨I, -, hI⟩ := block_insertion_subset Finset.univ (W := fun x : R => [(x : Q)]) (w := w)
    hZβ (fun x _ => by simp [hw]) h1
  refine ⟨∑ x ∈ I, {(x : Q)}, ?_, fun h => ?_, by simpa using hI⟩
  · calc ∑ x ∈ I, ({(x : Q)} : Multiset Q) ≤ ∑ x : R, {(x : Q)} :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = ((Finset.univ.val.map fun x : R => (x : Q)).map fun g => ({g} : Multiset Q)).sum := by
          rw [Multiset.map_map]; rfl
      _ = R := by rw [Multiset.map_univ_coe, Multiset.sum_map_singleton]
  · have h2 : Z = [] := by simpa using (add_eq_zero.1 h).1
    rw [h2, List.length_nil] at hZ
    omega

/-- `loc:prop:core`, completion of a block of a given class. Let `T` be an `M`-short-free sequence
of `iM` terms of the same generating class, `i ≥ 1`, and let `R` be a sequence of `t` non-identity
normal terms, with `q ≤ (i + t)M`. Then there are a subsequence `B` of `T` of length `M` and a
subsequence `V` of `R` such that `B · V` is product-one. -/
theorem exists_completion_of_class (hM : 2 ≤ M) (hq : q.Prime) {T R : Multiset Q}
    (hT : IsShortFree M T) {u : ZMod M} (hu : addOrderOf u = M) (hTu : ∀ g ∈ T, F.cl g = u) {i : ℕ}
    (hi : 1 ≤ i) (hTc : T.card = i * M) (hR : ∀ r ∈ R, r ∈ F.N ∧ r ≠ 1)
    (hit : q ≤ (i + R.card) * M) : ∃ B ≤ T, ∃ V ≤ R, B.card = M ∧ IsProductOne (B + V) := by
  classical
  have : IsMulCommutative F.N := F.isMulCommutative_N hq
  have : Finite F.N := Nat.finite_of_card_ne_zero (by rw [F.card_ker]; exact hq.ne_zero)
  have := Fintype.ofFinite F.N
  -- the set `X` of the products of the subsequences of `T` of length `M`
  obtain ⟨hXN, -, -, hXc⟩ := F.multiplicity_products hM hq hT hu hTu hTc rfl
  set X : Set Q := {z | ∃ B ≤ T, B.card = M ∧ z ∈ prodSet B}
  have hX : i * M ≤ ((Subtype.val : F.N → Q) ⁻¹' X).toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card']
    exact hXc.trans (Set.ncard_preimage_of_injective_subset_range Subtype.val_injective
      fun x hx => ⟨⟨x, hXN hx⟩, rfl⟩).ge
  -- the product `D` of the sets `A x = {1} ∪ x^Q`, where `x` is a term of `R`
  let w : R → F.N := fun x => ⟨x, (hR x Multiset.coe_mem).1⟩
  let A : R → Finset F.N := fun x =>
    (insert 1 (Set.range fun g : Q => (MulAut.conjNormal g (w x) : F.N))).toFinset
  have hA : ∀ x, M ≤ (A x).card - 1 := fun x => by
    have := lt_ncard_insert_range_conjNormal F (by omega) hq.pos (w := w x) fun h =>
      (hR x Multiset.coe_mem).2 (congrArg Subtype.val h)
    rw [Set.ncard_eq_toFinset_card'] at this
    exact Nat.le_sub_one_of_lt this
  have hD : min q (R.card * M + 1) ≤ (∏ x, A x).card := by
    have h1 := min_card_le_card_prod (by rwa [F.card_ker]) Finset.univ A fun x _ =>
      ⟨1, by simp [A]⟩
    refine le_trans (min_le_min F.card_ker.ge ?_) h1
    have h2 := Finset.card_nsmul_le_sum Finset.univ (fun x => (A x).card - 1) M fun x _ => hA x
    rw [Finset.card_univ, Multiset.card_coe, smul_eq_mul] at h2
    omega
  -- an element `β` of `X` whose inverse belongs to `D`
  obtain ⟨β, hβX, hβD⟩ := exists_mem_inv_mem_of_card_lt (G := F.N)
    (X := ((Subtype.val : F.N → Q) ⁻¹' X).toFinset) (D := ∏ x, A x) (by
      rw [← Nat.card_eq_fintype_card, F.card_ker]
      have h2 : 1 * M ≤ i * M := Nat.mul_le_mul_right M hi
      rw [add_mul] at hit
      omega)
  obtain ⟨B, hBT, hBc, Z, rfl, hZβ⟩ : (β : Q) ∈ X := by simpa using hβX
  obtain ⟨V, hVR, hV⟩ := exists_isProductOne_of_inv_mem F (by omega) hq hu
    (fun g hg => hTu g (Multiset.mem_of_le hBT (by simpa using hg))) (by simpa using hBc) hZβ w
    (fun _ => rfl) (by
      rw [← Finset.mem_coe, Finset.coe_prod] at hβD
      simpa only [A, Set.coe_toFinset] using hβD)
  exact ⟨Z, hBT, V, hVR, hBc, hV⟩

/-! ### Completion of the blocks of one class -/

/-- `loc:prop:core`, completion of the blocks of one class. Let `q = Mc + 1` and let `T` be an
`M`-short-free sequence of `hM` terms of the same generating class, with `h ≤ c`. Then `h` disjoint
subsequences of `T` of length `M` can be completed successively: when `(i + 1)M` terms of `T` are
left, we use at most `c - i` normal terms, and the saving is at least `q - M - (c - i)`. -/
theorem hasSaving_of_class (hM : 2 ≤ M) (hq : q.Prime) {c : ℕ} (hqM : q = M * c + 1)
    {u : ZMod M} (hu : addOrderOf u = M) {h : ℕ} (hhc : h ≤ c) {T R : Multiset Q}
    (hT : IsShortFree M T) (hTu : ∀ g ∈ T, F.cl g = u) (hTc : T.card = h * M)
    (hR : ∀ r ∈ R, r ∈ F.N ∧ r ≠ 1) (hRc : ∑ i ∈ Finset.range h, (c - i) ≤ R.card) :
    HasSaving q h (∑ i ∈ Finset.range h, (q - M - (c - i))) (T + R) := by
  induction h generalizing T R with
  | zero => simp
  | succ h ih =>
    rw [Finset.sum_range_succ] at hRc ⊢
    obtain ⟨R₁, R₂, rfl, hR₁⟩ := exists_add_eq_card_eq (S := R) (n := c - h) (by omega)
    rw [Multiset.card_add] at hRc
    -- a block `B` of length `M` and a subsequence `V` of `R₁` such that `B · V` is product-one
    obtain ⟨B, hBT, V, hVR, hBc, hBV⟩ := exists_completion_of_class F hM hq hT hu hTu
      (Nat.succ_pos h) hTc (fun r hr => hR r (Multiset.mem_add.2 (Or.inl hr))) (by
        rw [hR₁, show h + 1 + (c - h) = c + 1 by omega, hqM, add_mul, mul_comm]
        omega)
    have h1 : HasSaving q 1 (q - M - (c - h)) (B + R₁) := by
      refine hBV.hasSaving (add_le_add_right hVR B) ?_
      have h2 := Multiset.card_le_card hVR
      have h3 : M + c ≤ q := hqM ▸ add_le_mul_add_one (by omega) (by omega)
      rw [Multiset.card_add]
      omega
    -- the remaining terms of `T`
    obtain ⟨T', rfl⟩ := Multiset.le_iff_exists_add.1 hBT
    rw [Multiset.card_add, add_mul, one_mul] at hTc
    have h2 := ih (by omega) (T := T') (R := R₂)
      (fun ⟨W, hW, hW'⟩ => hT ⟨W, hW.trans (Multiset.le_add_left T' B), hW'⟩)
      (fun g hg => hTu g (Multiset.mem_add.2 (Or.inr hg))) (by omega)
      (fun r hr => hR r (Multiset.mem_add.2 (Or.inr hr))) (by omega)
    refine (h2.add h1).mono le_rfl le_rfl (le_of_eq ?_)
    abel

end FrobeniusData.LocalCore

end Davenport

/-
Copyright (c) 2026 Mattia Brescia. Released under the Apache 2.0 license (see the file LICENSE).
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Frobenius.Class
import Davenport.Invariants.Basic
import Davenport.Frobenius.Cosets
import Davenport.Frobenius.Structure
import Davenport.Sequences.Basic
import Davenport.Sequences.CyclicPermutations
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
# More than `q` terms in the same coset of the Frobenius kernel

This file covers `prop:general-identity-free-heavy-class` (Section 4.2 of the paper): `q + 1` terms
of a sequence over `Q = C_M ⋉ C_q` which lie in the same coset of the kernel `N` contain a
product-one subsequence of length at most `q`.

Let `W` consist of `q + 1` terms of class `a`, let `r = ord(a)` and `q = ru + 1`, and suppose that
`W` has no such subsequence. For `a = 0` this is impossible because `|N| = q`; for `a ≠ 0` every
element occurs less than `r` times in `W`. The proof follows the paper.

* If `r = 2`, the terms of `W` are distinct, but the class `a` has only `q` elements.
* If `r ≥ 3` and `W` has at most two distinct terms, then `u = 1` and `r` is even, and a square
  `V²` with `|V| = r/2` is product-one
  (`Davenport.FrobeniusData.exists_isProductOne_of_toFinset_card_le`).
* If `r ≥ 3` and `W` has at least three distinct terms, then `W` contains three distinct terms
  `w₁, w₂, w₃` and, among the others, two distinct terms (`Davenport.exists_three_add_two`). A
  sequence `X` of `r - 1` of the other terms, not all equal, has at least `r - 1` products
  (`Davenport.FrobeniusData.min_le_ncard_prodSet`), so that the products of `X w₁`, `X w₂` and
  `X w₃` are at least `r + 1` elements of `N`. The remaining terms are divided into minimal
  `N`-blocks of length `r`, each of which has at least `r` products, and the Cauchy–Davenport
  theorem gives all the elements of `N` (`Davenport.FrobeniusData.exists_isProductOne_of_blocks`).

## Main statement

* `Davenport.FrobeniusData.exists_short_of_forall_cl_eq` : `prop:general-identity-free-heavy-class`.
-/

@[expose] public section

open scoped Pointwise

namespace Davenport

/-! ### Choice of terms in a sequence -/

section Choice

variable {α : Type*} [DecidableEq α]

/-- A sequence `W` with `s` distinct terms contains a square `V²` with `|W| ≤ 2|V| + s`. -/
theorem exists_add_self_le (W : Multiset α) :
    ∃ V, V + V ≤ W ∧ W.card ≤ 2 * V.card + W.toFinset.card := by
  induction W using Multiset.strongInductionOn with | ih W ih =>
  by_cases h : W.Nodup
  · refine ⟨0, by simp, ?_⟩
    rw [Multiset.toFinset_card_of_nodup h]
    simp
  · rw [Multiset.nodup_iff_le] at h
    push Not at h
    obtain ⟨x, hx⟩ := h
    obtain ⟨W', rfl⟩ := Multiset.le_iff_exists_add.1 hx
    obtain ⟨V, hV, hVcard⟩ := ih W' (by
      refine lt_of_le_of_ne (Multiset.le_add_left _ _) fun h0 => ?_
      have := congrArg Multiset.card h0
      simp only [Multiset.card_add, Multiset.card_cons, Multiset.card_zero] at this
      omega)
    refine ⟨{x} + V, ?_, ?_⟩
    · calc {x} + V + ({x} + V) = {x} + {x} + (V + V) := by abel
        _ ≤ {x} + {x} + W' := add_le_add_right hV _
        _ = x ::ₘ x ::ₘ 0 + W' := rfl
    · have h1 : W'.toFinset.card ≤ (x ::ₘ x ::ₘ 0 + W').toFinset.card :=
        Finset.card_le_card (Multiset.toFinset_subset.2
          (Multiset.subset_of_le (Multiset.le_add_left _ _)))
      simp only [Multiset.card_add, Multiset.card_cons, Multiset.card_zero,
        Multiset.card_singleton] at h1 ⊢
      omega

/-- Let `r ≥ 3` and let `W` be a sequence of at least `r + 2` terms, with at least three distinct
terms and in which every element occurs less than `r` times. Then `W` contains three distinct terms
and, disjoint from them, two distinct terms. -/
theorem exists_three_add_two {W : Multiset α} {r : ℕ} (hr : 3 ≤ r) (hcount : ∀ g, W.count g < r)
    (hcard : r + 2 ≤ W.card) (hs : 3 ≤ W.toFinset.card) :
    ∃ (A : Finset α) (x y : α), A.card = 3 ∧ x ≠ y ∧ A.val + {x, y} ≤ W := by
  obtain ⟨A, hAW, hA⟩ := Finset.exists_subset_card_eq hs
  have hAW' : A.val ≤ W :=
    Finset.val_le_iff_val_subset.2 fun g hg => Multiset.mem_toFinset.1 (hAW hg)
  obtain ⟨W', rfl⟩ := Multiset.le_iff_exists_add.1 hAW'
  rw [Multiset.card_add, Finset.card_val, hA] at hcard
  by_cases h : ∃ x ∈ W', ∃ y ∈ W', x ≠ y
  · obtain ⟨x, hx, y, hy, hxy⟩ := h
    refine ⟨A, x, y, hA, hxy, add_le_add_right ?_ _⟩
    refine (Multiset.le_iff_subset (by simpa using hxy)).2 fun g hg => ?_
    rcases Multiset.mem_cons.1 hg with rfl | hg
    · exact hx
    · rwa [Multiset.mem_singleton.1 hg]
  · -- the other terms are all equal to `w`, which is not in `A`: exchange it with an element of `A`
    push Not at h
    obtain ⟨w, hw⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < W'.card)
    have hW' : W' = Multiset.replicate W'.card w :=
      Multiset.eq_replicate_card.2 fun g hg => h g hg w hw
    have hwA : w ∉ A := by
      intro hwA
      have h1 := hcount w
      rw [Multiset.count_add, Multiset.count_eq_one_of_mem A.nodup hwA, hW',
        Multiset.count_replicate_self] at h1
      omega
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (by omega : 0 < A.card)
    have hwA' : w ∉ A.erase v := fun h1 => hwA (Finset.mem_of_mem_erase h1)
    refine ⟨insert w (A.erase v), v, w, ?_, ne_of_mem_of_not_mem hv hwA, ?_⟩
    · rw [Finset.card_insert_of_notMem hwA', Finset.card_erase_of_mem hv]
      omega
    · have h2 : (insert w (A.erase v)).val + {v, w} = A.val + Multiset.replicate 2 w := by
        rw [Finset.insert_val_of_notMem hwA', Finset.erase_val, ← Multiset.cons_erase hv]
        change {w} + _ + ({v} + {w}) = {v} + (A.val.erase v) + ({w} + {w})
        simp only [Multiset.erase_cons_head]
        abel
      rw [h2, hW']
      exact add_le_add_right (Multiset.replicate_le_replicate _ |>.2 (by omega)) _

end Choice

namespace FrobeniusData

variable {Q : Type*} [Group Q] {M q : ℕ} (F : FrobeniusData Q M q)

/-! ### Products of terms of the same non-zero class -/

/-- An element of `Q` commuting with a power `g^k ∉ N` commutes with `g`: the centralizers of `g`
and of `g^k` coincide. -/
theorem commute_of_commute_pow {g p : Q} {k : ℕ} (hk : g ^ k ∉ F.N) (h : Commute (g ^ k) p) :
    Commute g p := by
  by_contra hcomm
  refine hk (F.mem_ker_of_commute (g * p * g⁻¹ * p⁻¹) (F.mem_N_iff.2 ?_) ?_ _ ?_)
  · simp only [cl_mul, cl_inv]
    abel
  · intro h1
    exact hcomm (mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 h1))
  · have hg : Commute (g ^ k) g := (Commute.refl g).pow_left k
    exact ((hg.mul_right h).mul_right hg.inv_right).mul_right h.inv_right

/-- Let `P` be a set of at least two elements of the same class, invariant under conjugation by an
element `g ∉ N` with class of order `r`. Then `|P| ≥ r`: some element of `P` does not commute with
`g`, and its conjugates under `⟨g⟩` are `r` elements of `P`. -/
theorem addOrderOf_le_ncard_of_forall_conj_mem {P : Set Q} {b : ZMod M} (hPfin : P.Finite)
    (hP : ∀ p ∈ P, F.cl p = b) (hP2 : 2 ≤ P.ncard) {g : Q} (hg : g ∉ F.N)
    (hconj : ∀ p ∈ P, g * p * g⁻¹ ∈ P) : addOrderOf (F.cl g) ≤ P.ncard := by
  classical
  obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := (Set.one_lt_ncard hPfin).1 hP2
  obtain ⟨p, hp, hcomm⟩ : ∃ p ∈ P, ¬ Commute g p := by
    by_contra h
    push Not at h
    refine hg (F.mem_ker_of_commute (p₁⁻¹ * p₂) (F.cl_eq_iff.1 (by rw [hP p₁ hp₁, hP p₂ hp₂])) ?_ g
      ((h p₁ hp₁).inv_right.mul_right (h p₂ hp₂)))
    rwa [ne_eq, inv_mul_eq_one]
  have hmem : ∀ j : ℕ, g ^ j * p * (g ^ j)⁻¹ ∈ P := by
    intro j
    induction j with
    | zero => simpa using hp
    | succ j ih =>
      have h1 : g ^ (j + 1) * p * (g ^ (j + 1))⁻¹ = g * (g ^ j * p * (g ^ j)⁻¹) * g⁻¹ := by
        rw [pow_succ']
        group
      rw [h1]
      exact hconj _ ih
  have hinj : Set.InjOn (fun j : ℕ => g ^ j * p * (g ^ j)⁻¹)
      (Finset.range (addOrderOf (F.cl g))) := by
    intro i hi j hj hij
    wlog hlt : i ≤ j generalizing i j
    · exact (this hj hi hij.symm (not_le.1 hlt).le).symm
    by_contra hne'
    have hj' := Finset.mem_range.1 (Finset.mem_coe.1 hj)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hlt
    refine hcomm (F.commute_of_commute_pow (k := k) ?_ ?_)
    · rw [mem_N_iff, cl_pow]
      intro h0
      have := Nat.le_of_dvd (by omega) (addOrderOf_dvd_of_nsmul_eq_zero h0)
      omega
    · have h1 : g ^ i * p * (g ^ i)⁻¹ = g ^ (i + k) * p * (g ^ (i + k))⁻¹ := hij
      have h2 : p = g ^ k * p * (g ^ k)⁻¹ := by
        calc p = (g ^ i)⁻¹ * (g ^ i * p * (g ^ i)⁻¹) * g ^ i := by group
          _ = (g ^ i)⁻¹ * (g ^ (i + k) * p * (g ^ (i + k))⁻¹) * g ^ i := by rw [h1]
          _ = g ^ k * p * (g ^ k)⁻¹ := by rw [pow_add]; group
      exact (mul_inv_eq_iff_eq_mul.1 h2.symm)
  calc addOrderOf (F.cl g)
      = ((Finset.range (addOrderOf (F.cl g))).image fun j => g ^ j * p * (g ^ j)⁻¹).card := by
        rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    _ ≤ P.ncard := by
        rw [← Set.ncard_coe_finset]
        refine Set.ncard_le_ncard ?_ hPfin
        rintro _ hx
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
        exact hmem j

/-- Let `X` be a sequence of terms of the same non-zero class `a` with at least two products, and
let `g` be an element of class `a`. Then `|π(X g)| ≥ min {|π(X)| + 1, ord(a)}`: if `P = π(X)` has
less than `ord(a)` elements, the subsets `gP` and `Pg` of `π(X g)` are different. -/
theorem min_le_ncard_prodSet_cons {a : ZMod M} (ha : a ≠ 0) {X : Multiset Q}
    (hX : ∀ h ∈ X, F.cl h = a) {g : Q} (hg : F.cl g = a) (h2 : 2 ≤ (prodSet X).ncard) :
    min ((prodSet X).ncard + 1) (addOrderOf a) ≤ (prodSet (g ::ₘ X)).ncard := by
  have hgN : g ∉ F.N := by rwa [mem_N_iff, hg]
  have hfin : (prodSet X).Finite := finite_prodSet X
  have hleft : (fun p => g * p) '' prodSet X ⊆ prodSet (g ::ₘ X) := by
    rintro _ ⟨p, hp, rfl⟩
    rw [← Multiset.singleton_add]
    exact mul_mem_prodSet_add (by simp) hp
  have hright : (fun p => p * g) '' prodSet X ⊆ prodSet (g ::ₘ X) := by
    rintro _ ⟨p, hp, rfl⟩
    rw [← Multiset.singleton_add, add_comm]
    exact mul_mem_prodSet_add hp (by simp)
  have hcard : ((fun p => p * g) '' prodSet X).ncard = (prodSet X).ncard :=
    Set.ncard_image_of_injective _ (mul_left_injective g)
  by_cases hr : addOrderOf a ≤ (prodSet X).ncard
  · exact (min_le_right _ _).trans
      (hr.trans (hcard ▸ Set.ncard_le_ncard hright (finite_prodSet _)))
  · have hne : ¬ (fun p => g * p) '' prodSet X ⊆ (fun p => p * g) '' prodSet X := by
      intro hsub
      refine hr (hg ▸ F.addOrderOf_le_ncard_of_forall_conj_mem hfin
        (fun p hp => F.cl_eq_of_mem_prodSet hX hp) h2 hgN fun p hp => ?_)
      obtain ⟨p', hp', h1⟩ := hsub ⟨p, hp, rfl⟩
      have h3 : g * p * g⁻¹ = p' := mul_inv_eq_iff_eq_mul.2 h1.symm
      rwa [h3]
    obtain ⟨z, hz, hz'⟩ := Set.not_subset.1 hne
    have h3 : (insert z ((fun p => p * g) '' prodSet X)).ncard ≤ (prodSet (g ::ₘ X)).ncard :=
      Set.ncard_le_ncard (Set.insert_subset (hleft hz) hright) (finite_prodSet _)
    rw [Set.ncard_insert_of_notMem hz' (hfin.image _), hcard] at h3
    exact (min_le_left _ _).trans h3

/-- Let `X` be a sequence of terms of the same non-zero class `a`, not all equal. Then
`|π(X)| ≥ min {|X|, ord(a)}`. -/
theorem min_le_ncard_prodSet {a : ZMod M} (ha : a ≠ 0) {x y : Q} (hxy : x ≠ y) (R : Multiset Q)
    (hX : ∀ g ∈ ({x, y} + R : Multiset Q), F.cl g = a) :
    min (({x, y} + R : Multiset Q).card) (addOrderOf a) ≤ (prodSet ({x, y} + R)).ncard := by
  have h2 : ({x, y} : Multiset Q).card = 2 := rfl
  -- if `r < 2` there is nothing to prove
  rcases Nat.lt_or_ge (addOrderOf a) 2 with hr | hr
  · have := (Set.ncard_pos (finite_prodSet ({x, y} + R))).2 (prodSet_nonempty _)
    omega
  induction R using Multiset.induction_on with
  | empty =>
    have hx : F.cl x = a := hX x (by simp)
    have hy : F.cl y = a := hX y (by simp)
    have hxN : x ∉ F.N := by rwa [mem_N_iff, hx]
    have h1 : ({x * y, y * x} : Set Q) ⊆ prodSet ({x, y} + 0) := by
      rw [add_zero]
      rintro _ (rfl | rfl)
      · exact ⟨[x, y], rfl, by simp⟩
      · exact ⟨[y, x], Quotient.sound (List.Perm.swap x y []), by simp⟩
    have h3 := Set.ncard_le_ncard h1 (finite_prodSet _)
    rw [Set.ncard_pair fun h => hxy (F.eq_of_commute_of_cl_eq hxN h (hx.trans hy.symm))] at h3
    rw [add_zero] at h3 ⊢
    rw [h2]
    exact (min_le_left _ _).trans h3
  | cons g R ih =>
    rw [Multiset.add_cons] at hX ⊢
    have hX' : ∀ h ∈ ({x, y} + R : Multiset Q), F.cl h = a := fun h hh =>
      hX h (Multiset.mem_cons_of_mem hh)
    have h3 := ih hX'
    rw [Multiset.card_add, h2] at h3
    have h4 := F.min_le_ncard_prodSet_cons ha hX' (hX g (Multiset.mem_cons_self _ _)) (by omega)
    rw [Multiset.card_cons, Multiset.card_add, h2]
    omega

/-! ### Blocks of terms of the same class -/

/-- A sequence of `ord(a)` terms of class `a` is a minimal `N`-block. -/
theorem isMinimalBlock_of_card_eq {a : ZMod M} (ha : 0 < addOrderOf a) {B : Multiset Q}
    (hB : ∀ g ∈ B, F.cl g = a) (hcard : B.card = addOrderOf a) : IsMinimalBlock F.N B := by
  have hsum : ∀ T ≤ B, (T.map F.cl).sum = T.card • a := fun T hT => by
    rw [Multiset.map_congr rfl fun g hg => hB g (Multiset.mem_of_le hT hg), Multiset.map_const',
      Multiset.sum_replicate]
  refine F.isMinimalBlock_N_iff.2 ⟨⟨?_, ?_⟩, fun T hT hT0 h => ?_⟩
  · rw [← Multiset.card_pos, hcard]
    exact ha
  · rw [hsum B le_rfl, hcard, addOrderOf_nsmul_eq_zero]
  · rw [hsum T hT.le] at h
    have h1 := Nat.le_of_dvd (Multiset.card_pos.2 hT0) (addOrderOf_dvd_of_nsmul_eq_zero h)
    have h2 := Multiset.card_lt_card hT
    omega

/-- Let `A ⊆ N` be a non-empty set of products of non-empty subsequences of `Y` of length at most
`ℓ`, and let `R` be a sequence of `kr` terms of class `a`, where `r = ord(a)`, without product-one
subsequences of length at most `r`. If `|A| + kr ≥ q`, then `Y · R` contains a product-one
subsequence of length at most `ℓ + kr`: the sequence `R` is divided into `k` blocks of length `r`,
each of which has at least `r` products, and the Cauchy–Davenport theorem is applied. -/
theorem exists_isProductOne_of_blocks (hq : q.Prime) {a : ZMod M} (ha : 0 < addOrderOf a) (k : ℕ)
    {A : Set Q} {Y R : Multiset Q} {ℓ : ℕ} (hA0 : A.Nonempty) (hAN : A ⊆ F.N)
    (hA : ∀ z ∈ A, ∃ T ≤ Y, T ≠ 0 ∧ T.card ≤ ℓ ∧ z ∈ prodSet T) (hR : ∀ g ∈ R, F.cl g = a)
    (hRfree : IsShortFree (addOrderOf a) R) (hRcard : R.card = k * addOrderOf a)
    (hcard : q ≤ A.ncard + k * addOrderOf a) :
    ∃ T ≤ Y + R, IsProductOne T ∧ T.card ≤ ℓ + k * addOrderOf a := by
  induction k generalizing A Y R ℓ with
  | zero =>
    have h1 : (1 : Q) ∈ A := by
      by_contra h1
      have := F.ncard_lt_of_subset_N hq.pos hAN h1
      omega
    obtain ⟨T, hTY, hT0, hTℓ, hT⟩ := hA 1 h1
    exact ⟨T, hTY.trans (Multiset.le_add_right _ _), ⟨hT0, hT⟩, by omega⟩
  | succ k ih =>
    rw [Nat.succ_mul] at hRcard hcard
    obtain ⟨B, hBR, hBcard⟩ := exists_le_card_eq (S := R) (n := addOrderOf a) (by omega)
    obtain ⟨R', rfl⟩ := Multiset.le_iff_exists_add.1 hBR
    rw [Multiset.card_add, hBcard] at hRcard
    have hB := F.isMinimalBlock_of_card_eq ha
      (fun g hg => hR g (Multiset.mem_add.2 (Or.inl hg))) hBcard
    have hB1 : (1 : Q) ∉ prodSet B := fun h1 =>
      hRfree ⟨B, Multiset.le_add_right _ _, ⟨hB.1.1, h1⟩, hBcard.le⟩
    have hBπ :=
      card_le_ncard_prodSet_of_isMinimalBlock F.commutator_le_N F.mem_ker_of_commute hB hB1
    have hBN : insert 1 (prodSet B) ⊆ (F.N : Set Q) :=
      Set.insert_subset F.N.one_mem (F.prodSet_subset_N hB.1)
    -- the set of the products obtained by adding the block `B` or not
    have hcard' : min q (A.ncard + addOrderOf a) ≤ (A * insert 1 (prodSet B)).ncard := by
      refine le_trans ?_ (F.min_le_ncard_mul hq (a := 0) (b := 0) hA0 (Set.insert_nonempty _ _)
        (fun z hz => F.mem_N_iff.1 (hAN hz)) fun z hz => F.mem_N_iff.1 (hBN hz))
      rw [Set.ncard_insert_of_notMem hB1 (finite_prodSet B)]
      omega
    obtain ⟨T, hT, hT1, hTcard⟩ := ih (A := A * insert 1 (prodSet B)) (Y := Y + B) (R := R')
      (ℓ := ℓ + addOrderOf a) (hA0.mul (Set.insert_nonempty _ _))
      (by
        rintro _ ⟨z, hz, w, hw, rfl⟩
        exact F.N.mul_mem (hAN hz) (hBN hw))
      (by
        rintro _ ⟨z, hz, w, hw, rfl⟩
        obtain ⟨T, hTY, hT0, hTℓ, hT⟩ := hA z hz
        rcases Set.mem_insert_iff.1 hw with rfl | hw
        · exact ⟨T, hTY.trans (Multiset.le_add_right _ _), hT0, by omega, by simpa using hT⟩
        · refine ⟨T + B, add_le_add_left hTY B, fun h0 => hT0 (add_eq_zero.1 h0).1, ?_,
            mul_mem_prodSet_add hT hw⟩
          rw [Multiset.card_add]
          omega)
      (fun g hg => hR g (Multiset.mem_add.2 (Or.inr hg)))
      (fun ⟨U, hU, h⟩ => hRfree ⟨U, hU.trans (Multiset.le_add_left _ _), h⟩) (by omega) (by omega)
    refine ⟨T, hT.trans (le_of_eq (add_assoc _ _ _)), hT1, hTcard.trans (le_of_eq ?_)⟩
    ring

/-! ### The proposition -/

/-- The case of at most two distinct terms in the proof of `prop:general-identity-free-heavy-class`:
if `a` has order `2h` and `W` consists of at least `2h + 2` terms of class `a`, at most two of which
are distinct, then `W` contains a square `V²` with `|V| = h`. A product of `V` has class `ha`, hence
order `2`, and `V²` is product-one. -/
theorem exists_isProductOne_of_toFinset_card_le [DecidableEq Q] {a : ZMod M} {h : ℕ} (hh : 0 < h)
    (ha : addOrderOf a = 2 * h) {W : Multiset Q} (hW : ∀ g ∈ W, F.cl g = a)
    (hcard : 2 * h + 2 ≤ W.card) (hs : W.toFinset.card ≤ 2) :
    ∃ T ≤ W, IsProductOne T ∧ T.card = 2 * h := by
  obtain ⟨V₀, hV₀, hV₀card⟩ := exists_add_self_le W
  obtain ⟨V, hV, hVcard⟩ := exists_le_card_eq (S := V₀) (n := h) (by omega)
  have hVW : V + V ≤ W := (add_le_add hV hV).trans hV₀
  obtain ⟨v, hv⟩ := prodSet_nonempty V
  have hvcl : F.cl v = h • a := by
    rw [F.cl_eq_of_mem_prodSet (fun g hg => hW g
      (Multiset.mem_of_le ((Multiset.le_add_right V V).trans hVW) hg)) hv, hVcard]
  have hvN : v ∉ F.N := by
    rw [mem_N_iff, hvcl]
    intro h0
    have := Nat.le_of_dvd hh (addOrderOf_dvd_of_nsmul_eq_zero h0)
    omega
  have hv2 : v * v = 1 := by
    by_contra hne
    refine hvN (F.mem_ker_of_commute (v * v) (F.mem_N_iff.2 ?_) hne v
      ((Commute.refl v).mul_right (Commute.refl v)))
    rw [cl_mul, hvcl, ← two_nsmul, ← mul_nsmul', ← ha, addOrderOf_nsmul_eq_zero]
  refine ⟨V + V, hVW, ⟨?_, ?_⟩, ?_⟩
  · rw [← Multiset.card_pos, Multiset.card_add]
    omega
  · rw [← hv2]
    exact mul_mem_prodSet_add hv hv
  · rw [Multiset.card_add, hVcard, two_mul]

/-- The main case in the proof of `prop:general-identity-free-heavy-class`: `W` consists of
`ru + 2 = q + 1` terms of class `a` of order `r ≥ 3`, without product-one subsequences of length at
most `r`, and contains three distinct terms and, disjoint from them, two distinct terms. -/
theorem exists_isProductOne_of_three_add_two (hq : q.Prime) {a : ZMod M} (hr : 3 ≤ addOrderOf a)
    {u : ℕ} (hu : 1 ≤ u) (hqu : q = u * addOrderOf a + 1) {W : Multiset Q}
    (hW : ∀ g ∈ W, F.cl g = a) (hWfree : IsShortFree (addOrderOf a) W) (hcard : W.card = q + 1)
    {A : Finset Q} {x y : Q} (hA : A.card = 3) (hxy : x ≠ y) (hAW : A.val + {x, y} ≤ W) :
    ∃ T ≤ W, IsProductOne T ∧ T.card ≤ q := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [addOrderOf_zero] at hr
    omega
  obtain ⟨u, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
  rw [Nat.succ_mul] at hqu
  -- the terms are divided into `A`, `X = x y R₁` with `|X| = r - 1`, and `R₂` with `|R₂| = r(u-1)`
  obtain ⟨R, rfl⟩ := Multiset.le_iff_exists_add.1 hAW
  have hxyc : ({x, y} : Multiset Q).card = 2 := rfl
  rw [Multiset.card_add, Multiset.card_add, Finset.card_val, hA, hxyc] at hcard
  obtain ⟨R₁, hR₁, hR₁card⟩ := exists_le_card_eq (S := R) (n := addOrderOf a - 3) (by omega)
  obtain ⟨R₂, rfl⟩ := Multiset.le_iff_exists_add.1 hR₁
  rw [Multiset.card_add, hR₁card] at hcard
  have hAcl : ∀ g ∈ (A : Set Q), F.cl g = a := fun g hg => hW g
    (Multiset.mem_add.2 (Or.inl (Multiset.mem_add.2 (Or.inl hg))))
  have hXcl : ∀ g ∈ ({x, y} + R₁ : Multiset Q), F.cl g = a := fun g hg => hW g (by
    rw [Multiset.mem_add] at hg
    simp only [Multiset.mem_add]
    tauto)
  have hXcard : ({x, y} + R₁ : Multiset Q).card = addOrderOf a - 1 := by
    rw [Multiset.card_add, hxyc, hR₁card]
    omega
  have hXπ := F.min_le_ncard_prodSet ha hxy R₁ hXcl
  -- the products of `X w`, for `w ∈ A`, are at least `r + 1` elements of `N`
  have hP := F.min_le_ncard_mul hq (prodSet_nonempty ({x, y} + R₁))
    (Finset.coe_nonempty.2 (Finset.card_pos.1 (by omega : 0 < A.card)))
    (fun z hz => F.cl_eq_of_mem_prodSet hXcl hz) hAcl
  rw [Set.ncard_coe_finset, hA] at hP
  rw [hXcard] at hXπ
  obtain ⟨T, hT, hT1, hTcard⟩ := F.exists_isProductOne_of_blocks hq (by omega) u
    (A := prodSet ({x, y} + R₁) * (A : Set Q)) (Y := {x, y} + R₁ + A.val) (R := R₂)
    (ℓ := addOrderOf a)
    ((prodSet_nonempty _).mul (Finset.coe_nonempty.2 (Finset.card_pos.1 (by omega))))
    (by
      rintro _ ⟨z, hz, w, hw, rfl⟩
      rw [SetLike.mem_coe, mem_N_iff, cl_mul, F.cl_eq_of_mem_prodSet hXcl hz, hAcl w hw, hXcard,
        ← succ_nsmul, Nat.sub_add_cancel (by omega), addOrderOf_nsmul_eq_zero])
    (by
      rintro _ ⟨z, hz, w, hw, rfl⟩
      refine ⟨{x, y} + R₁ + {w}, add_le_add_right (Multiset.singleton_le.2 hw) _, ?_, ?_,
        mul_mem_prodSet_add hz (by simp)⟩
      · rw [← Multiset.card_pos, Multiset.card_add, Multiset.card_singleton]
        omega
      · rw [Multiset.card_add, Multiset.card_singleton, hXcard]
        omega)
    (fun g hg => hW g (Multiset.mem_add.2 (Or.inr (Multiset.mem_add.2 (Or.inr hg)))))
    (fun ⟨U, hU, h⟩ => hWfree ⟨U, (hU.trans (Multiset.le_add_left _ _)).trans
      (Multiset.le_add_left _ _), h⟩) (by omega) (by omega)
  refine ⟨T, hT.trans (le_of_eq ?_), hT1, by omega⟩
  abel

/-- The order `r` of a non-zero class satisfies `r ≥ 2` and `q = ur + 1` for some `u ≥ 1`. -/
theorem exists_eq_mul_addOrderOf_add_one (F : FrobeniusData Q M q) (hM : 0 < M) (hq : q.Prime)
    {a : ZMod M} (ha : a ≠ 0) : 2 ≤ addOrderOf a ∧ ∃ u, 1 ≤ u ∧ q = u * addOrderOf a + 1 := by
  have : NeZero M := ⟨hM.ne'⟩
  have hr0 : 0 < addOrderOf a := addOrderOf_pos a
  have hr1 : addOrderOf a ≠ 1 := fun h => ha (AddMonoid.addOrderOf_eq_one_iff.1 h)
  have hrM : addOrderOf a ∣ M := by
    have := addOrderOf_dvd_natCard a
    rwa [Nat.card_zmod] at this
  have hq1 := hq.one_lt
  obtain ⟨u, hu⟩ := hrM.trans (F.dvd_sub_one hM hq)
  refine ⟨by omega, u, Nat.pos_of_ne_zero ?_, ?_⟩
  · rintro rfl
    omega
  · rw [mul_comm, ← hu]
    omega

/-- `prop:general-identity-free-heavy-class` for a sequence of length `q + 1` and a non-zero
class. -/
theorem exists_short_of_card_eq (hM : 0 < M) (hq : q.Prime) {W : Multiset Q} {a : ZMod M}
    (ha : a ≠ 0) (hW : ∀ g ∈ W, F.cl g = a) (hcard : W.card = q + 1) :
    ∃ T ≤ W, IsProductOne T ∧ T.card ≤ q := by
  classical
  obtain ⟨hr2, u, hu, hqu⟩ := F.exists_eq_mul_addOrderOf_add_one hM hq ha
  have hrle : addOrderOf a ≤ u * addOrderOf a := Nat.le_mul_of_pos_left _ hu
  by_contra hfree
  -- every element occurs less than `r` times
  have hcount : ∀ g, W.count g < addOrderOf a := by
    intro g
    by_contra hlt
    have hg : g ∈ W := Multiset.count_pos.1 (by omega)
    have hgr : orderOf g = addOrderOf a := by
      rw [F.orderOf_eq_addOrderOf_cl (by rwa [mem_N_iff, hW g hg]), hW g hg]
    obtain ⟨T, hT, hT1, hTcard⟩ :=
      exists_isProductOne_le_of_orderOf_le_count (S := W) (g := g) (by omega) (by omega)
    exact hfree ⟨T, hT, hT1, by omega⟩
  have hsupp := card_le_card_toFinset_mul fun g => Nat.le_sub_one_of_lt (hcount g)
  rcases hr2.eq_or_lt with hr | hr
  · -- the case `r = 2`: the terms are distinct, and the class has only `q` elements
    have h1 : W.toFinset.card ≤ q := by
      rw [← F.ncard_setOf_cl_eq a, ← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard (fun g hg => ?_) (F.finite_setOf_cl_eq hq.pos a)
      exact hW g (Multiset.mem_toFinset.1 (Finset.mem_coe.1 hg))
    rw [← hr] at hsupp
    omega
  rcases Nat.lt_or_ge W.toFinset.card 3 with hs | hs
  · -- at most two distinct terms: `q = r + 1` and `r` is even
    have h1 : W.toFinset.card * (addOrderOf a - 1) ≤ 2 * (addOrderOf a - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    obtain rfl : u = 1 := by
      by_contra hne
      have : 2 * addOrderOf a ≤ u * addOrderOf a := Nat.mul_le_mul_right _ (by omega)
      omega
    obtain ⟨m, hm⟩ := (hq.eq_two_or_odd').resolve_left (by omega)
    obtain ⟨T, hT, hT1, hTcard⟩ := F.exists_isProductOne_of_toFinset_card_le (h := m) (by omega)
      (by omega) hW (by omega) (by omega)
    exact hfree ⟨T, hT, hT1, by omega⟩
  · -- at least three distinct terms
    obtain ⟨A, x, y, hA, hxy, hAW⟩ := exists_three_add_two hr hcount (by omega) hs
    exact hfree (F.exists_isProductOne_of_three_add_two hq hr hu hqu hW
      (fun ⟨T, hT, hT1, hTr⟩ => hfree ⟨T, hT, hT1, by omega⟩) hcard hA hxy hAW)

/-- `prop:general-identity-free-heavy-class`: `q + 1` terms in the same coset of `N` contain a
product-one subsequence of length at most `q`. -/
theorem exists_short_of_forall_cl_eq (hM : 0 < M) (hq : q.Prime) {W : Multiset Q} {a : ZMod M}
    (hW : ∀ g ∈ W, F.cl g = a) (hcard : q + 1 ≤ W.card) :
    ∃ T ≤ W, IsProductOne T ∧ T.card ≤ q := by
  rcases eq_or_ne a 0 with rfl | ha
  · -- the terms belong to `N`
    have := F.finite_N hq.pos
    have h := exists_isProductOne_le_of_forall_mem F.N (S := W)
      (fun g hg => F.mem_N_iff.2 (hW g hg)) (by rw [F.natCard_N]; omega)
    rwa [F.natCard_N] at h
  · obtain ⟨W₀, hW₀, hcard₀⟩ := exists_le_card_eq hcard
    obtain ⟨T, hT, h⟩ := F.exists_short_of_card_eq hM hq ha
      (fun g hg => hW g (Multiset.mem_of_le hW₀ hg)) hcard₀
    exact ⟨T, hT.trans hW₀, h⟩

end FrobeniusData

end Davenport

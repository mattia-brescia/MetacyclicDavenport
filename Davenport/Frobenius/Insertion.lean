/-
Copyright (c) 2026 Mattia Brescia. Released under the Apache 2.0 license (see the file LICENSE).
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Additive.InsertionConfiguration
public import Davenport.Frobenius.Class
public import Mathlib.Algebra.Order.Floor.Div
import Davenport.Additive.PhaseThreeFactors
import Davenport.Frobenius.Structure
import Davenport.Sequences.Basic
import Davenport.Sequences.CyclicPermutations
import Davenport.Transfer.BlockInsertion
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.Linarith

/-!
# Insertions in Frobenius groups

This file covers the part of Section 4.1 of the paper (`loc:pre:sec:insertion`) which concerns
sequences over `Q = C_M ⋉ C_q`. An element of `Q` acts on the kernel `N` according to its class;
hence the sets `Ω(V)` of `lem:block-insertion` can be replaced by the sets of the partial sums of
the classes, and insertion configurations in the sequence of the classes of `S` give product-one
subsequences of `S`.

## Main statements

* `Davenport.FrobeniusData.ncard_inv_Omega_mul_Omega` : `eq:insertion-partial-sums`.
* `Davenport.FrobeniusData.card_partialSums_map_cl` : `|𝒫(B)| = |B|` for every ordering of a minimal
  `N`-block `B`.
* `Davenport.FrobeniusData.exists_isProductOne_of_insertionConfiguration` : an insertion
  configuration of weight at least `q - 1` in the classes of `S` gives a product-one subsequence of
  `S`.
* `Davenport.FrobeniusData.exists_completion` and `Davenport.FrobeniusData.card_add_ceilDiv_le` :
  `loc:pre:completion`.
-/

@[expose] public section

open scoped Pointwise

namespace Davenport

/-- Disjoint ordered subsequences of the image of `S` under a map are the images of disjoint ordered
subsequences of `S`. -/
theorem exists_disjoint_lists_map_eq {α β : Type*} (f : α → β) (W : List (List β)) {S : Multiset α}
    (h : (W.map fun w : List β => (w : Multiset β)).sum ≤ S.map f) :
    ∃ V : List (List α), (V.map fun v : List α => (v : Multiset α)).sum ≤ S ∧
      V.map (List.map f) = W := by
  induction W generalizing S with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons w W ih =>
    rw [List.map_cons, List.sum_cons] at h
    obtain ⟨T, hTS, hT⟩ := exists_le_map_eq f ((Multiset.le_add_right _ _).trans h)
    obtain ⟨U, rfl⟩ := Multiset.le_iff_exists_add.1 hTS
    rw [Multiset.map_add, hT] at h
    obtain ⟨V, hV, rfl⟩ := ih (Multiset.le_of_add_le_add_left h)
    obtain ⟨v, rfl, rfl⟩ := exists_list_map_eq f hT.symm
    refine ⟨v :: V, ?_, rfl⟩
    rw [List.map_cons, List.sum_cons]
    exact add_le_add_right hV _

namespace FrobeniusData

variable {Q : Type*} [Group Q] {M q : ℕ} (F : FrobeniusData Q M q)

/-! ### Partial sums of classes -/

/-- The partial sums of the classes of the terms of `l` are the classes of its partial products. -/
theorem mem_partialSums_map_cl {l : List Q} {i : ZMod M} :
    i ∈ partialSums (l.map F.cl) ↔ ∃ p, p <+: l.dropLast ∧ F.cl p.prod = i := by
  rw [partialSums, List.mem_toFinset, List.mem_map, ← List.map_dropLast]
  constructor
  · rintro ⟨p', hp', rfl⟩
    obtain ⟨p, hp, rfl⟩ := List.prefix_map_iff.1 ((List.mem_inits _ _).1 hp')
    exact ⟨p, hp, F.cl_list_prod p⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.map F.cl, (List.mem_inits _ _).2 (hp.map F.cl), (F.cl_list_prod p).symm⟩

/-- `eq:insertion-partial-sums`: `|Ω(W)Ω(Z)⁻¹| = |𝒫(W) - 𝒫(Z)|`. -/
theorem ncard_inv_Omega_mul_Omega (hq : q.Prime) (Z W : List Q) :
    ((Omega F.N Z)⁻¹ * Omega F.N W).ncard =
      (partialSums (Z.map F.cl) - partialSums (W.map F.cl)).card := by
  -- the automorphism induced by the elements of class `i`
  let φ : ZMod M → MulAut F.N := fun i => MulAut.conjNormal (Function.surjInv F.cl_surjective i)
  have hφ : ∀ g : Q, φ (F.cl g) = MulAut.conjNormal g := fun g =>
    (F.conjNormal_eq_iff hq).2 (Function.surjInv_eq F.cl_surjective (F.cl g))
  have hinj : Function.Injective φ := by
    intro i j hij
    have := (F.conjNormal_eq_iff hq).1 hij
    rwa [Function.surjInv_eq F.cl_surjective, Function.surjInv_eq F.cl_surjective] at this
  have himage : (Omega F.N Z)⁻¹ * Omega F.N W =
      φ '' (partialSums (Z.map F.cl) - partialSums (W.map F.cl) : Finset (ZMod M)) := by
    ext ψ
    rw [mem_inv_Omega_mul_Omega, Set.mem_image]
    constructor
    · rintro ⟨p, r, hp, hr, rfl⟩
      refine ⟨F.cl (p.prod * r.prod⁻¹), ?_, hφ _⟩
      rw [Finset.mem_coe, cl_mul, cl_inv, ← sub_eq_add_neg]
      exact Finset.sub_mem_sub (F.mem_partialSums_map_cl.2 ⟨p, hp, rfl⟩)
        (F.mem_partialSums_map_cl.2 ⟨r, hr, rfl⟩)
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.1 (Finset.mem_coe.1 hi)
      obtain ⟨p, hp, rfl⟩ := F.mem_partialSums_map_cl.1 ha
      obtain ⟨r, hr, rfl⟩ := F.mem_partialSums_map_cl.1 hb
      refine ⟨p, r, hp, hr, ?_⟩
      rw [← hφ, cl_mul, cl_inv, ← sub_eq_add_neg]
  rw [himage, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]

/-- `lem:prefix-sets`, part (1), for the classes of the terms of a minimal `N`-block `B`: one has
`|𝒫(B)| = |B|` for every ordering of `B`. -/
theorem card_partialSums_map_cl {l : List Q} (hl : IsMinimalBlock F.N (l : Multiset Q)) :
    (partialSums (l.map F.cl)).card = l.length := by
  have h0 : 0 < l.length := hl.1.card_pos
  refine le_antisymm ?_ ?_
  · refine (List.toFinset_card_le _).trans ?_
    rw [List.length_map, List.length_inits, List.length_dropLast, List.length_map]
    omega
  · have h1 : Set.InjOn (fun i => F.cl (l.take i).prod) (Finset.range l.length) := by
      intro i hi j hj hij
      exact hl.eq_of_inv_mul_mem (Finset.mem_range.1 hi) (Finset.mem_range.1 hj)
        (F.cl_eq_iff.1 hij)
    rw [← Finset.card_range l.length, ← Finset.card_image_of_injOn h1]
    refine Finset.card_le_card fun i hi => ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
    refine F.mem_partialSums_map_cl.2 ⟨l.take j, ?_, rfl⟩
    rw [List.dropLast_eq_take]
    refine List.take_prefix_take_left ?_
    have := Finset.mem_range.1 hj
    omega

/-- A minimal `N`-block has length at most `M`. -/
theorem card_le_of_isMinimalBlock (hM : 0 < M) {B : Multiset Q} (hB : IsMinimalBlock F.N B) :
    B.card ≤ M := by
  have : NeZero M := ⟨hM.ne'⟩
  induction B using Quotient.inductionOn with | h l =>
  exact (F.card_partialSums_map_cl hB).symm.trans_le
    ((Finset.card_le_univ _).trans (ZMod.card M).le)

/-! ### Insertion configurations -/

/-- An ordered sequence whose classes have sum `0` has product in `N`. -/
theorem prod_mem_N {l : List Q} (h : (l.map F.cl).sum = 0) : l.prod ∈ F.N :=
  F.mem_N_iff.2 (by rw [cl_list_prod, h])

/-- An insertion configuration of weight at least `q - 1` in the sequence of the classes of `S`
gives a product-one subsequence of `S`, not longer than the configuration. -/
theorem exists_isProductOne_of_insertionConfiguration (hq : q.Prime) {S : Multiset Q}
    {Z : List (ZMod M)} {W : List (List (ZMod M))}
    (h : IsInsertionConfiguration (S.map F.cl) Z W) (hw : q - 1 ≤ insertionWeight Z W) :
    ∃ T ≤ S, IsProductOne T ∧ T.card ≤ insertionLength Z W := by
  classical
  have := F.isMulCommutative_N hq
  -- lift the configuration to ordered `N`-blocks of `S`
  obtain ⟨L, hLS, hL⟩ := exists_disjoint_lists_map_eq F.cl (Z :: W) (S := S)
    (by simpa [List.map_eq_flatMap] using h.le)
  obtain ⟨Z, W, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 hL
  rw [List.map_cons, List.sum_cons] at hLS
  have hZ : Z ≠ [] := fun h0 => h.head_ne_nil (by rw [h0, List.map_nil])
  have hW : ∀ w ∈ W, w ≠ [] := fun w hw h0 =>
    h.ne_nil _ (List.mem_map_of_mem hw) (by rw [h0, List.map_nil])
  have hWN : ∀ w ∈ W, w.prod ∈ F.N := fun w hw =>
    F.prod_mem_N (h.sum_eq_zero _ (List.mem_map_of_mem hw))
  have hlen : insertionLength (Z.map F.cl) (W.map (List.map F.cl)) =
      Z.length + (W.map List.length).sum := by
    simp [insertionLength, Function.comp_def]
  rw [hlen]
  by_cases h1 : ∃ w ∈ W, w.prod = 1
  · obtain ⟨w, hwW, hw1⟩ := h1
    refine ⟨w, ?_, isProductOne_coe_of_prod_eq_one (hW w hwW) hw1, ?_⟩
    · have h2 : (w : Multiset Q) ≤ (W.map fun v : List Q => (v : Multiset Q)).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem (f := fun v : List Q => (v : Multiset Q)) hwW)
      exact (h2.trans (Multiset.le_add_left _ _)).trans hLS
    · have h2 : w.length ≤ (W.map List.length).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem hwW)
      rw [Multiset.coe_card]
      omega
  · push Not at h1
    have hcard : Nat.card F.N - 1 ≤
        ∑ i : Fin W.length, ((Omega F.N Z)⁻¹ * Omega F.N W[i.val]).ncard := by
      rw [F.natCard_N]
      refine hw.trans (le_of_eq ?_)
      simp only [F.ncard_inv_Omega_mul_Omega hq]
      rw [Fin.sum_univ_fun_getElem W fun w =>
        (partialSums (Z.map F.cl) - partialSums (w.map F.cl)).card, insertionWeight, List.map_map]
      rfl
    obtain ⟨I, -, hI⟩ := exists_isProductOne_of_card_le (by rw [F.natCard_N]; exact hq)
      (Finset.univ : Finset (Fin W.length)) (Z := Z) (W := fun i => W[i.val])
      (u := ⟨Z.prod, F.prod_mem_N h.head_sum⟩)
      (w := fun i => ⟨W[i.val].prod, hWN _ (List.getElem_mem _)⟩) hZ rfl (fun _ _ => rfl)
      (fun i _ h0 => h1 _ (List.getElem_mem i.isLt) (congrArg Subtype.val h0)) hcard
    have hle : (Z : Multiset Q) + ∑ i ∈ I, (W[i.val] : Multiset Q) ≤
        Z + (W.map fun v : List Q => (v : Multiset Q)).sum := by
      rw [← Fin.sum_univ_fun_getElem W fun v : List Q => (v : Multiset Q)]
      exact add_le_add_right (Finset.sum_le_sum_of_subset (Finset.subset_univ I)) _
    refine ⟨_, hle.trans hLS, hI, (Multiset.card_le_card hle).trans (le_of_eq ?_)⟩
    rw [Multiset.card_add, Multiset.coe_card, ← Multiset.cardHom_apply (List.sum _),
      map_list_sum, List.map_map]
    rfl

/-! ### Completion of a minimal block by terms of the kernel -/

/-- `loc:pre:completion`: a minimal `N`-block `B` can be completed to a product-one sequence with at
most `c'` of the terms of a sequence `R'` of at least `c'` non-identity elements of `N`, as soon as
`q - 1 ≤ c'|B|`. -/
theorem exists_completion (hq : q.Prime) {B R' : Multiset Q} (hB : IsMinimalBlock F.N B) {c' : ℕ}
    (hc : q - 1 ≤ c' * B.card) (hR' : ∀ r ∈ R', r ∈ F.N ∧ r ≠ 1) (hcard : c' ≤ R'.card) :
    ∃ U ≤ R', U.card ≤ c' ∧ IsProductOne (B + U) := by
  classical
  have := F.isMulCommutative_N hq
  obtain ⟨R₀, hR₀, rfl⟩ := exists_le_card_eq hcard
  induction B using Quotient.inductionOn with | h l =>
  replace hB : IsMinimalBlock F.N (l : Multiset Q) := hB
  replace hc : q - 1 ≤ R₀.card * l.length := hc
  have hR : ∀ r : R₀, (r : Q) ∈ F.N ∧ (r : Q) ≠ 1 := fun r =>
    hR' r (Multiset.mem_of_le hR₀ Multiset.coe_mem)
  have h0 : ∀ r : Q, partialSums ([r].map F.cl) = {0} := fun r => rfl
  have h1 : Nat.card F.N - 1 ≤
      ∑ r : R₀, ((Omega F.N l)⁻¹ * Omega F.N [(r : Q)]).ncard := by
    simp only [F.ncard_inv_Omega_mul_Omega hq, h0, Finset.sub_singleton, sub_zero,
      Finset.image_id', F.card_partialSums_map_cl hB, Finset.sum_const, Finset.card_univ,
      Multiset.card_coe, smul_eq_mul]
    rwa [F.natCard_N]
  obtain ⟨I, -, hI⟩ := exists_isProductOne_of_card_le (by rw [F.natCard_N]; exact hq)
    (Finset.univ : Finset R₀) (Z := l) (W := fun r => [(r : Q)])
    (u := ⟨l.prod, F.prodSet_subset_N hB.1 (prod_mem_prodSet l)⟩)
    (w := fun r => ⟨(r : Q), (hR r).1⟩) (by simpa using hB.1.1) rfl
    (fun r _ => List.prod_singleton) (fun r _ h2 => (hR r).2 (congrArg Subtype.val h2)) h1
  have hle : ∑ r ∈ I, (([(r : Q)] : List Q) : Multiset Q) ≤ R₀ := by
    refine (Finset.sum_le_sum_of_subset (Finset.subset_univ I)).trans (le_of_eq ?_)
    change (((Finset.univ : Finset R₀).val.map
      ((fun r : Q => ({r} : Multiset Q)) ∘ fun r : R₀ => (r : Q))).sum) = R₀
    rw [← Multiset.map_map, Multiset.map_univ_coe, Multiset.sum_map_singleton]
  exact ⟨_, hle.trans hR₀, Multiset.card_le_card hle, hI⟩

/-- `loc:pre:completion`, last assertion: put `c = (q - 1)/M` and `c_ℓ = ⌈(q - 1)/ℓ⌉`. If `c ≥ 2`,
then `ℓ + c_ℓ ≤ (q - 1)/2 + 2 ≤ q` for the length `ℓ ≥ 2` of every minimal `N`-block. -/
theorem card_add_ceilDiv_le (hq : q.Prime) {c : ℕ} (hqc : q - 1 = M * c) (hc : 2 ≤ c)
    {B : Multiset Q} (hB : IsMinimalBlock F.N B) (h2 : 2 ≤ B.card) :
    B.card + (q - 1) ⌈/⌉ B.card ≤ (q - 1) / 2 + 2 ∧ (q - 1) / 2 + 2 ≤ q := by
  have hq1 := hq.one_lt
  have hM : 0 < M := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hqc; omega
  have hBM := F.card_le_of_isMinimalBlock hM hB
  have h4 : M * 2 ≤ M * c := Nat.mul_le_mul_left M hc
  obtain ⟨v, hv⟩ : ∃ v, q - 1 = 2 * v := by
    rcases hq.eq_two_or_odd' with h | ⟨t, ht⟩
    · omega
    · exact ⟨t, by omega⟩
  rw [show (q - 1) / 2 = v by omega]
  refine ⟨?_, by omega⟩
  -- `(ℓ - 2)((q - 1)/2 - ℓ) ≥ 0`
  have h5 : (q - 1) ⌈/⌉ B.card ≤ v + 2 - B.card := by
    rw [ceilDiv_le_iff_le_smul (by omega), smul_eq_mul, hv]
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le h2
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show B.card ≤ v by omega)
    rw [he, ha, show 2 + a + e + 2 - (2 + a) = e + 2 by omega]
    nlinarith [Nat.zero_le (a * e)]
  omega

end FrobeniusData

end Davenport

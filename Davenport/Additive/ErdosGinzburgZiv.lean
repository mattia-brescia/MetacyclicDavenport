/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Invariants.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

import Mathlib.Combinatorics.Additive.ErdosGinzburgZiv

/-!
# Disjoint zero-sum subsequences of prescribed length over a cyclic group

`thm:EGZ` of the paper: every sequence over `C_h` of length at least `(s + 1)h - 1` contains `s`
pairwise disjoint zero-sum subsequences of length `h`, and `𝗌_{sh}(C_h) = (s + 1)h - 1`. It is
obtained by successive applications of the Erdős–Ginzburg–Ziv theorem, which is in Mathlib.

The last theorem is the form used in Section 5.3 of the paper (`sec:proofs-prime-kernel`), for a
sequence over `C_M` whose terms belong to a coset of a subgroup.

## Main statements

* `Davenport.hasDisjoint_zeroSum_of_card` : the first part of `thm:EGZ`, over `ZMod h`; the version
  for an arbitrary finite cyclic group is `Davenport.hasDisjoint_zeroSum_of_isAddCyclic`.
* `Davenport.sInv_singleton_mul` : the second part of `thm:EGZ`.
* `Davenport.exists_zeroSum_of_sub_mem` : zero-sum subsequences of length `kM` in a coset.
-/

@[expose] public section

namespace Davenport

/-! ### Extraction -/

/-- A subsequence of the image of a sequence is the image of a subsequence. -/
private theorem exists_le_map_eq {α β : Type*} {f : α → β} {S : Multiset α} {U : Multiset β}
    (h : U ≤ S.map f) : ∃ V ≤ S, V.map f = U := by
  have hU : U ∈ (S.map f).powersetCard U.card := Multiset.mem_powersetCard.2 ⟨h, rfl⟩
  rw [Multiset.powersetCard_map, Multiset.mem_map] at hU
  obtain ⟨V, hV, rfl⟩ := hU
  exact ⟨V, (Multiset.mem_powersetCard.1 hV).1, rfl⟩

section Cyclic

variable {A : Type*} [AddCommGroup A] [IsAddCyclic A]

/-- The **Erdős–Ginzburg–Ziv theorem** for a cyclic group of order `h`: every sequence of length at
least `2h - 1` contains a zero-sum subsequence of length `h`. -/
theorem exists_zeroSum_of_isAddCyclic (T : Multiset A) (hT : 2 * Nat.card A - 1 ≤ T.card) :
    ∃ U ≤ T, U.card = Nat.card A ∧ U.sum = 0 := by
  let e : ZMod (Nat.card A) ≃+ A := zmodAddCyclicAddEquiv inferInstance
  obtain ⟨U, hUT, hUc, hU0⟩ :=
    ZMod.erdos_ginzburg_ziv_multiset (T.map e.symm) (by rwa [Multiset.card_map])
  refine ⟨U.map e, ?_, by rw [Multiset.card_map, hUc], ?_⟩
  · simpa [Multiset.map_map] using Multiset.map_le_map (f := e) hUT
  · rw [← map_multiset_sum, hU0, map_zero]

/-- `thm:EGZ`, first part, for an arbitrary finite cyclic group of order `h`: every sequence of
length at least `(s + 1)h - 1` contains `s` pairwise disjoint zero-sum subsequences of length
`h`. -/
theorem hasDisjoint_zeroSum_of_isAddCyclic [Finite A] {s : ℕ} (T : Multiset A)
    (hT : (s + 1) * Nat.card A - 1 ≤ T.card) :
    HasDisjoint (fun U => U.card = Nat.card A ∧ U.sum = 0) s T := by
  classical
  have hh : 0 < Nat.card A := Nat.card_pos
  induction s generalizing T with
  | zero => exact ⟨0, rfl, by simp, by simp⟩
  | succ s ih =>
    have h1 : (s + 1 + 1) * Nat.card A = (s + 1) * Nat.card A + Nat.card A := Nat.succ_mul _ _
    have h2 : (s + 1) * Nat.card A = s * Nat.card A + Nat.card A := Nat.succ_mul _ _
    obtain ⟨U, hUT, hUc, hU0⟩ := exists_zeroSum_of_isAddCyclic T (by omega)
    obtain ⟨F, hFc, hF, hFT⟩ := ih (T - U) (by rw [Multiset.card_sub hUT]; omega)
    refine ⟨U ::ₘ F, by rw [Multiset.card_cons, hFc], ?_, ?_⟩
    · intro V hV
      rcases Multiset.mem_cons.1 hV with rfl | hV
      · exact ⟨hUc, hU0⟩
      · exact hF V hV
    · rw [Multiset.sum_cons]
      exact (add_le_add_right hFT U).trans (add_tsub_cancel_of_le hUT).le

/-- Over a cyclic group of order `h`, every sequence of length at least `(s + 1)h - 1` contains a
zero-sum subsequence of length `sh`. -/
theorem exists_zeroSum_card_eq_mul [Finite A] {s : ℕ} (T : Multiset A)
    (hT : (s + 1) * Nat.card A - 1 ≤ T.card) :
    ∃ U ≤ T, U.card = s * Nat.card A ∧ U.sum = 0 := by
  obtain ⟨F, hFc, hF, hFT⟩ := hasDisjoint_zeroSum_of_isAddCyclic T hT
  refine ⟨F.join, hFT, ?_, ?_⟩
  · rw [Multiset.card_join, Multiset.map_congr rfl fun U hU => (hF U hU).1, Multiset.map_const',
      Multiset.sum_replicate, hFc, smul_eq_mul]
  · rw [Multiset.sum_join, Multiset.map_congr rfl fun U hU => (hF U hU).2, Multiset.map_const',
      Multiset.sum_replicate, smul_zero]

end Cyclic

/-- `thm:EGZ`, first part: every sequence over `C_h` of length at least `(s + 1)h - 1` contains `s`
pairwise disjoint zero-sum subsequences of length `h`. -/
theorem hasDisjoint_zeroSum_of_card {h s : ℕ} (hh : 0 < h) (T : Multiset (ZMod h))
    (hT : (s + 1) * h - 1 ≤ T.card) :
    HasDisjoint (fun U => U.card = h ∧ U.sum = 0) s T := by
  have : NeZero h := ⟨hh.ne'⟩
  simpa only [Nat.card_zmod] using
    hasDisjoint_zeroSum_of_isAddCyclic T (by rwa [Nat.card_zmod] : (s + 1) * _ - 1 ≤ T.card)

/-! ### The constant `𝗌_{sh}(C_h)` -/

/-- Over an additive commutative group written multiplicatively, a sequence is product-one if and
only if it is non-empty and zero-sum. -/
private theorem isProductOne_iff_sum_toAdd {A : Type*} [AddCommGroup A]
    (T : Multiset (Multiplicative A)) :
    IsProductOne T ↔ T ≠ 0 ∧ (T.map Multiplicative.toAdd).sum = 0 := by
  rw [← toAdd_multiset_sum, toAdd_eq_zero]
  refine and_congr_right fun _ => ⟨?_, fun h => ?_⟩
  · rintro ⟨l, rfl, hl⟩
    rwa [Multiset.prod_coe]
  · obtain ⟨l, rfl⟩ := Quot.exists_rep T
    exact ⟨l, rfl, by rwa [Multiset.quot_mk_to_coe', Multiset.prod_coe] at h⟩

/-- The sequence `0^{[sh-1]} 1^{[h-1]}` over `C_h` has no zero-sum subsequence of length `sh`. -/
private theorem sum_ne_zero_of_le_replicate {h s : ℕ} (hs : 1 ≤ s) (hh : 1 ≤ h)
    {U : Multiset (ZMod h)}
    (hU : U ≤ Multiset.replicate (s * h - 1) 0 + Multiset.replicate (h - 1) 1)
    (hUc : U.card = s * h) : U.sum ≠ 0 := by
  intro h0
  have hsh : 0 < s * h := Nat.mul_pos hs hh
  obtain ⟨a, ha, haU⟩ := Multiset.le_replicate_iff.1
    (Multiset.inter_le_right (s := U) (t := Multiset.replicate (s * h - 1) (0 : ZMod h)))
  obtain ⟨b, hb, hbU⟩ := Multiset.le_replicate_iff.1 (tsub_le_iff_left.2 hU)
  have hsum := Multiset.sub_add_inter U (Multiset.replicate (s * h - 1) (0 : ZMod h))
  rw [haU, hbU] at hsum
  rw [← hsum, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate, smul_zero, add_zero,
    nsmul_one, ZMod.natCast_eq_zero_iff] at h0
  rw [← hsum, Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate] at hUc
  have hb0 : b = 0 := Nat.eq_zero_of_dvd_of_lt h0 (by omega)
  omega

/-- `thm:EGZ`, second part: `𝗌_{sh}(C_h) = (s + 1)h - 1`. -/
theorem sInv_singleton_mul {h s : ℕ} (hs : 1 ≤ s) (hh : 1 ≤ h) :
    sInv {s * h} (Multiplicative (ZMod h)) = ((s + 1) * h - 1 : ℕ) := by
  have : NeZero h := ⟨Nat.one_le_iff_ne_zero.1 hh⟩
  have hsh : 0 < s * h := Nat.mul_pos hs hh
  refine le_antisymm (iInf₂_le ((s + 1) * h - 1) fun S hS => ?_) (le_iInf₂ fun N hN => ?_)
  · obtain ⟨U, hU, hUc, hU0⟩ := exists_zeroSum_card_eq_mul (s := s) (S.map Multiplicative.toAdd)
      (by rwa [Multiset.card_map, Nat.card_zmod])
    obtain ⟨V, hV, rfl⟩ := exists_le_map_eq hU
    rw [Multiset.card_map, Nat.card_zmod] at hUc
    refine ⟨V, hV, (isProductOne_iff_sum_toAdd V).2 ⟨?_, hU0⟩, hUc⟩
    rintro rfl
    exact hsh.ne (by simpa using hUc)
  · rw [Nat.cast_le]
    by_contra! hlt
    have hh' : (s + 1) * h = s * h + h := Nat.succ_mul _ _
    obtain ⟨U, hU, hU1, hUc⟩ := hN ((Multiset.replicate (s * h - 1) (0 : ZMod h) +
      Multiset.replicate (h - 1) 1).map Multiplicative.ofAdd) (by
        rw [Multiset.card_map, Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate]
        omega)
    refine sum_ne_zero_of_le_replicate hs hh (U := U.map Multiplicative.toAdd) ?_
      (by rw [Multiset.card_map]; exact hUc) ((isProductOne_iff_sum_toAdd U).1 hU1).2
    simpa [Multiset.map_map] using Multiset.map_le_map (f := Multiplicative.toAdd) hU

/-! ### Sequences in a coset of a subgroup -/

/-- `thm:EGZ` for a sequence `T` over `C_M` whose terms belong to the coset `z + J` of a subgroup
`J` of order `h`: if `|T| ≥ kM + h - 1`, then `T` contains a zero-sum subsequence of length `kM`.
This is the form used in Section 5.3 (`sec:proofs-prime-kernel`): apply `thm:EGZ` over `J` to
`T - z`, and use `kMz = 0`. -/
theorem exists_zeroSum_of_sub_mem {M h : ℕ} (hM : 1 ≤ M) (J : AddSubgroup (ZMod M))
    (hJ : Nat.card J = h) (z : ZMod M) (k : ℕ) (T : Multiset (ZMod M))
    (hTJ : ∀ g ∈ T, g - z ∈ J) (hT : k * M + h - 1 ≤ T.card) :
    ∃ U ≤ T, U.card = k * M ∧ U.sum = 0 := by
  have : NeZero M := ⟨Nat.one_le_iff_ne_zero.1 hM⟩
  subst hJ
  have hMJ : k * J.index * Nat.card J = k * M := by
    rw [mul_assoc, mul_comm J.index, J.card_mul_index, Nat.card_zmod]
  -- `T` is the image of a sequence over `J` under the translation by `z`.
  obtain ⟨T', rfl⟩ : ∃ T' : Multiset J, T'.map (fun j : J => (j : ZMod M) + z) = T := by
    refine ⟨T.pmap (fun g hg => ⟨g - z, hg⟩) hTJ, ?_⟩
    simpa [Multiset.map_pmap] using Multiset.pmap_eq_map (fun g => g - z ∈ J) (fun g => g) T hTJ
  rw [Multiset.card_map] at hT
  obtain ⟨U, hU, hUc, hU0⟩ := exists_zeroSum_card_eq_mul (s := k * J.index) T'
    (by rw [Nat.succ_mul, hMJ]; exact hT)
  rw [hMJ] at hUc
  refine ⟨U.map fun j : J => (j : ZMod M) + z, Multiset.map_le_map hU,
    by rw [Multiset.card_map, hUc], ?_⟩
  have hsum : (U.map fun j : J => (j : ZMod M)).sum = 0 := by
    have := map_multiset_sum J.subtype U
    rwa [hU0, map_zero, eq_comm] at this
  rw [Multiset.sum_map_add, hsum, Multiset.map_const', Multiset.sum_replicate, hUc, zero_add,
    nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_mul]

end Davenport

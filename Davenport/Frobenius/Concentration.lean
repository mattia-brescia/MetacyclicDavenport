/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Additive.Concentration
public import Davenport.Sequences.CyclicPermutations
public import Davenport.Frobenius.Structure
public import Davenport.Frobenius.Insertion
public import Davenport.Frobenius.Cosets
public import Davenport.Frobenius.HeavyClass
public import Mathlib

/-!
# Concentration in one coset, for sequences over a Frobenius group

This file covers `prop:concentration` of the paper (Section 5.1). Let `S` be a `q`-short-free
sequence of length `q + M - 1` over `Q = C_M ⋉ C_q` and let `T` be the sequence of the classes of
its terms.

* A zero-sum subsequence of `T` of length `q` would be the image of an `N`-block of length
  `q = |N|`, which contains a product-one subsequence by `lem:strong-bass-normal-subgroup`.
* An element of `C_M` which occurs more than `q` times in `T` would give `q + 1` terms of `S` in the
  same coset of `N`, against `prop:general-identity-free-heavy-class`.

The conclusion on the coset `C₀ = z + J` is then the purely additive theorem
`Davenport.exists_coset_of_no_zeroSum`, which is derived from the theorem of DeVos, Goddyn and Mohar
instead of the one of Grynkiewicz, Marchan and Ordaz quoted in the paper.

## Main statement

* `Davenport.FrobeniusData.concentration` : `prop:concentration`.
-/

@[expose] public section

namespace Davenport

namespace FrobeniusData

variable {Q : Type*} [Group Q] {M q : ℕ} (F : FrobeniusData Q M q)

/-- The first assertion of `prop:concentration`: the sequence of the classes of a `q`-short-free
sequence has no zero-sum subsequence of length `q`. -/
theorem not_exists_zeroSum_of_isShortFree (hq : q.Prime) {S : Multiset Q} (hS : IsShortFree q S) :
    ¬ ∃ U ≤ S.map F.cl, U.card = q ∧ U.sum = 0 := by
  rintro ⟨U, hU, hUq, hU0⟩
  obtain ⟨V, hVS, rfl⟩ := exists_le_map_eq F.cl hU
  rw [Multiset.card_map] at hUq
  have hV : IsBlock F.N V := F.isBlock_N_iff.2
    ⟨Multiset.card_pos.1 (by rw [hUq]; exact hq.pos), hU0⟩
  have : Finite F.N := Nat.finite_of_card_ne_zero (by rw [F.card_ker]; exact hq.ne_zero)
  have := F.isMulCommutative_N hq
  obtain ⟨T, hTV, hT⟩ := exists_isProductOne_le_of_isBlock F.commutator_le_N F.mem_ker_of_commute hV
    (by rw [F.card_ker, hUq])
  exact hS ⟨T, hTV.trans hVS, hT, (Multiset.card_le_card hTV).trans hUq.le⟩

/-- The second assertion of `prop:concentration`: at most `q` terms of a `q`-short-free sequence
belong to the same coset of `N`. -/
theorem count_map_cl_le_of_isShortFree (hM : 0 < M) (hq : q.Prime) {S : Multiset Q}
    (hS : IsShortFree q S) (g : ZMod M) : (S.map F.cl).count g ≤ q := by
  by_contra! hlt
  rw [Multiset.count_map] at hlt
  obtain ⟨T, hTW, hT, hTq⟩ := F.exists_short_of_forall_cl_eq hM hq (a := g)
    (fun x hx => (Multiset.mem_filter.1 hx).2.symm) (Nat.succ_le_of_lt hlt)
  exact hS ⟨T, hTW.trans (Multiset.filter_le _ _), hT, hTq⟩

open scoped Classical in
/-- `prop:concentration`. Let `S` be a `q`-short-free sequence over `Q` of length `q + M - 1` and
let `T` be its image in `Q/N ≃ C_M`. Then `T` has no zero-sum subsequence of length `q` and every
element of `C_M` occurs at most `q` times in `T`. If `M ≥ 2`, there are a non-trivial proper
subgroup `J` of `C_M` and a coset `z + J` not containing `0` such that all but at most
`[C_M : J] - 2` terms of `T` belong to `z + J`.

In particular there is no such sequence `S` when `M` is prime: this is the last assertion of the
proposition in the paper, and it is included in `Davenport.FrobeniusData.sLE_le`. -/
theorem concentration (hM : 0 < M) (hq : q.Prime) {S : Multiset Q} (hS : IsShortFree q S)
    (hcard : S.card = q + M - 1) :
    (¬ ∃ U ≤ S.map F.cl, U.card = q ∧ U.sum = 0) ∧
      (∀ g, (S.map F.cl).count g ≤ q) ∧
      (2 ≤ M → ∃ J : AddSubgroup (ZMod M), J ≠ ⊥ ∧ J ≠ ⊤ ∧ ∃ z : ZMod M, z ∉ J ∧
        ((S.map F.cl).filter (fun g => g - z ∉ J)).card + 2 ≤ J.index) := by
  refine ⟨F.not_exists_zeroSum_of_isShortFree hq hS, F.count_map_cl_le_of_isShortFree hM hq hS,
    fun hM2 => ?_⟩
  obtain ⟨c, hc⟩ := F.dvd_sub_one hM hq
  have hq2 := hq.two_le
  have hqc : q = M * c + 1 := by omega
  have hc0 : 0 < c := Nat.pos_of_ne_zero fun h => by rw [h] at hqc; omega
  exact exists_coset_of_no_zeroSum hM (by rw [hqc, Nat.mul_add_mod])
    (by rw [hqc]; exact Nat.lt_succ_of_le (Nat.le_mul_of_pos_right M hc0)) (S.map F.cl)
    (by rw [Multiset.card_map, hcard]) (F.count_map_cl_le_of_isShortFree hM hq hS)
    (F.not_exists_zeroSum_of_isShortFree hq hS)

end FrobeniusData

end Davenport

/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index

import PaperLib.Combinatorics.Additive.SubproductStabilizer

/-!
# Concentration in one coset

The purely additive part of `prop:concentration` of the paper. Let `q ≡ 1 (mod M)` with `q > M`, and
let `T` be a sequence over `C_M` of length `q + M - 1` in which every element occurs at most `q`
times. If `T` has no zero-sum subsequence of length `q`, then there are a non-trivial proper
subgroup `J` of `C_M` and a coset `z + J` which does not contain `0`, such that all but at most
`[C_M : J] - 2` terms of `T` belong to `z + J`.

## Strategy

The paper applies a theorem of Grynkiewicz, Marchan and Ordaz. Here the statement is derived from
the theorem of DeVos, Goddyn and Mohar for sequences, proved in the vendored library `PaperLib`.
Let `X = Σ_q(T)` be the set of the sums of the subsequences of `T` of length `q`, let `J` be its
stabilizer, let `t = [C_M : J]` and let `v_Q` be the number of terms of `T` in the coset `Q` of `J`.
The theorem says that `|X| ≥ |J| (1 - q + ∑_Q min (q, v_Q))`.

* Since `0 ∉ X` and `X` is a union of cosets of `J`, no element of `X` is in `J`
  (`notMem_stabilizer`). Hence `X` consists of at most `t - 1` cosets of `J` and
  `∑_Q min (q, v_Q) ≤ q + t - 2` (`sum_min_count_add_two_le`).
* If `v_Q ≤ q` for every `Q`, the sum is `|T| = q + M - 1`, which is too large. Thus some coset
  `z + J` contains more than `q` terms of `T`; then the other cosets contain at most `t - 2 < q`
  terms in all (`card_filter_ne_add_two_le`). In particular `t ≥ 2`, i.e. `J` is proper, and `J` is
  not trivial by the hypothesis on the multiplicities.
* The sum of any `q` terms of `T` in `z + J` is an element of `X` in the coset `qz + J`. Therefore
  `qz ∉ J`, and `qz = z` because `q ≡ 1 (mod M)`.

The argument is valid in every finite abelian group, if the last conclusion is stated as `qz ∉ J`:
this is `Davenport.exists_coset_of_forall_sum_ne_zero`.
-/

@[expose] public section

open scoped Pointwise

namespace Davenport

/-! ### Two lemmas on multiplicities -/

/-- If more than `q` terms of `W` are equal to `x₀` and `∑ₓ min (q, v_x(W)) ≤ q + t - 2` with
`t ≤ q + 1`, then at most `t - 2` terms of `W` are different from `x₀`. -/
private theorem card_filter_ne_add_two_le {β : Type*} [DecidableEq β] {W : Multiset β} {q t : ℕ}
    (htq : t ≤ q + 1) {x₀ : β} (hx₀ : q < W.count x₀)
    (hsum : ∑ x ∈ W.toFinset, min q (W.count x) + 2 ≤ q + t) :
    (W.filter (· ≠ x₀)).card + 2 ≤ t := by
  have hmem : x₀ ∈ W.toFinset :=
    Multiset.mem_toFinset.2 (Multiset.count_pos.1 (Nat.zero_lt_of_lt hx₀))
  rw [← Finset.add_sum_erase _ _ hmem, min_eq_left hx₀.le] at hsum
  have hle : ∀ x ∈ W.toFinset.erase x₀, min q (W.count x) = W.count x := by
    intro x hx
    have h : min q (W.count x) ≤ ∑ y ∈ W.toFinset.erase x₀, min q (W.count y) :=
      Finset.single_le_sum (f := fun y => min q (W.count y)) (fun _ _ => Nat.zero_le _) hx
    omega
  rw [Finset.sum_congr rfl hle] at hsum
  have hcard : W.count x₀ + (W.filter (· ≠ x₀)).card = W.card := by
    rw [Multiset.count_eq_card_filter_eq, ← Multiset.card_add,
      Multiset.filter_congr fun x _ => ne_comm]
    exact congrArg Multiset.card (Multiset.filter_add_not (x₀ = ·) W)
  have htot := W.toFinset_sum_count_eq
  rw [← Finset.add_sum_erase _ _ hmem] at htot
  omega

/-- If `|T| ≥ q + M - 1` and `∑ₓ min (q, v_x(W)) ≤ q + t - 2` with `t ≤ M`, where `W` is an image of
`T`, then some element occurs more than `q` times in `W`. -/
private theorem exists_lt_count {β : Type*} [DecidableEq β] {W : Multiset β} {q t M : ℕ}
    (hW : q + M ≤ W.card + 1) (htM : t ≤ M)
    (hsum : ∑ x ∈ W.toFinset, min q (W.count x) + 2 ≤ q + t) : ∃ x₀, q < W.count x₀ := by
  by_contra! h
  rw [Finset.sum_congr rfl fun x _ => min_eq_right (h x), W.toFinset_sum_count_eq] at hsum
  omega

/-! ### The set of the sums of the subsequences of length `q` -/

section Stabilizer

variable {A : Type*} [AddCommGroup A] [DecidableEq A]

/-- If `0 ∉ X`, then no element of `X` belongs to the stabilizer of `X`. -/
private theorem notMem_stabilizer {X : Finset A} (h0 : (0 : A) ∉ X) {x : A} (hx : x ∈ X) :
    x ∉ AddAction.stabilizer A X := by
  intro h
  have h1 : -x +ᵥ X = X := AddAction.mem_stabilizer_iff.1 (neg_mem h)
  refine h0 ?_
  rw [← h1]
  exact Finset.mem_vadd_finset.2 ⟨x, hx, by simp⟩

/-- Let `J` be the stabilizer of the set `X` of the sums of the subsequences of `T` of length `q`.
If `0 ∉ X`, then `∑_Q min (q, v_Q(T)) ≤ q + [A : J] - 2`, where `Q` ranges over the cosets of `J`.
This is the theorem of DeVos, Goddyn and Mohar, together with the remark that `X` does not meet
`J`. -/
private theorem sum_min_count_add_two_le [Finite A] {T : Multiset A} {q : ℕ} (hq : 1 ≤ q)
    (hqT : q ≤ T.card) (h0 : (0 : A) ∉ T.subsumSet q) {J : AddSubgroup A}
    (hJ : J = AddAction.stabilizer A (T.subsumSet q)) [DecidableEq (A ⧸ J)] :
    ∑ x ∈ (T.map (QuotientAddGroup.mk' J)).toFinset,
      min q ((T.map (QuotientAddGroup.mk' J)).count x) + 2 ≤ q + J.index := by
  subst hJ
  have hX : (T.subsumSet q).Nonempty := Multiset.subsumSet_nonempty_iff.2 hqT
  have hdgm := Multiset.card_subsumSet_ge_add_stabilizer T hq hqT
  have hcard := Finset.card_add_addSubgroup_eq_card_image_add_card
    (AddAction.stabilizer A (T.subsumSet q))
    (fun _ => Finset.mem_addStabilizer_iff_mem_stabilizer hX) (T.subsumSet q)
  rw [Finset.add_addStabilizer_eq_self hX] at hcard
  have hle := Nat.le_of_mul_le_mul_right (hdgm.trans hcard.le) (Finset.card_addStabilizer_pos hX)
  have himage : ((T.subsumSet q).image
      (QuotientAddGroup.mk' (AddAction.stabilizer A (T.subsumSet q)))).card + 1 ≤
      (AddAction.stabilizer A (T.subsumSet q)).index := by
    have := Fintype.ofFinite (A ⧸ AddAction.stabilizer A (T.subsumSet q))
    rw [AddSubgroup.index_eq_card, Nat.card_eq_fintype_card, Nat.succ_le_iff]
    refine Finset.card_lt_univ_of_notMem (x := 0) fun h => ?_
    obtain ⟨x, hx, hx0⟩ := Finset.mem_image.1 h
    exact notMem_stabilizer h0 hx ((QuotientAddGroup.eq_zero_iff x).1 hx0)
  omega

end Stabilizer

/-! ### Concentration -/

open scoped Classical in
/-- **Concentration in one coset**, for a finite abelian group `A` of order `M ≤ q + 1`. Let `T` be
a sequence over `A` of length at least `q + M - 1` in which every element occurs at most `q` times.
If `T` has no zero-sum subsequence of length `q`, then there are a non-trivial proper subgroup `J`
of `A` and an element `z` with `qz ∉ J` such that all but at most `[A : J] - 2` terms of `T` belong
to `z + J`. -/
theorem exists_coset_of_forall_sum_ne_zero {A : Type*} [AddCommGroup A] [Finite A] {q : ℕ}
    (hAq : Nat.card A ≤ q + 1) (T : Multiset A) (hT : q + Nat.card A ≤ T.card + 1)
    (hmult : ∀ g, T.count g ≤ q) (h0 : ∀ U ≤ T, U.card = q → U.sum ≠ 0) :
    ∃ J : AddSubgroup A, J ≠ ⊥ ∧ J ≠ ⊤ ∧ ∃ z : A, q • z ∉ J ∧
      (T.filter (fun g => g - z ∉ J)).card + 2 ≤ J.index := by
  have hM : 0 < Nat.card A := Nat.card_pos
  have hq : 1 ≤ q := by
    by_contra! hlt
    exact h0 0 (Multiset.zero_le T) (by rw [Multiset.card_zero]; omega) Multiset.sum_zero
  have h0X : (0 : A) ∉ T.subsumSet q := by
    rw [Multiset.mem_subsumSet]
    rintro ⟨U, hU, hUc, hU0⟩
    exact h0 U hU hUc hU0
  obtain ⟨J, hJ⟩ : ∃ J : AddSubgroup A, J = AddAction.stabilizer A (T.subsumSet q) := ⟨_, rfl⟩
  have hsum := sum_min_count_add_two_le hq (by omega) h0X hJ
  have hstab : ∀ x ∈ T.subsumSet q, x ∉ J := fun x hx => hJ ▸ notMem_stabilizer h0X hx
  have hJM : J.index ≤ Nat.card A := Nat.le_of_dvd hM J.index_dvd_card
  -- Some coset `z + J` contains more than `q` terms of `T`.
  obtain ⟨x₀, hx₀⟩ := exists_lt_count (by rwa [Multiset.card_map]) hJM hsum
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective J x₀
  -- The other cosets contain at most `[A : J] - 2` terms.
  have hout : (T.filter (fun g => g - z ∉ J)).card + 2 ≤ J.index := by
    have h := card_filter_ne_add_two_le (hJM.trans hAq) hx₀ hsum
    rw [Multiset.filter_map, Multiset.card_map] at h
    convert h using 4 with g
    simp [QuotientAddGroup.eq_iff_sub_mem]
  refine ⟨J, ?_, ?_, z, ?_, hout⟩
  · intro hbot
    have hinj : Function.Injective (QuotientAddGroup.mk' J) := by
      rw [← AddMonoidHom.ker_eq_bot_iff, QuotientAddGroup.ker_mk', hbot]
    rw [Multiset.count_map_eq_count' _ _ hinj] at hx₀
    exact absurd (hmult z) (not_le.2 hx₀)
  · intro htop
    rw [AddSubgroup.index_eq_one.2 htop] at hout
    omega
  · intro hz
    -- Any `q` terms of `T` in `z + J` have sum in `J`.
    rw [Multiset.count_map] at hx₀
    obtain ⟨g, hg⟩ := Multiset.subsumSet_nonempty_iff.2 hx₀.le
    obtain ⟨U, hU, hUc, rfl⟩ := Multiset.mem_subsumSet.1 hg
    refine hstab U.sum (Multiset.subsumSet_mono (Multiset.filter_le _ _) hg) ?_
    have hUz : ∀ u ∈ U, QuotientAddGroup.mk' J u = QuotientAddGroup.mk' J z := fun u hu =>
      (Multiset.mem_filter.1 (Multiset.mem_of_le hU hu)).2.symm
    rw [← QuotientAddGroup.ker_mk' J, AddMonoidHom.mem_ker, map_multiset_sum,
      Multiset.map_congr rfl hUz, Multiset.map_const', Multiset.sum_replicate, hUc, ← map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).2 hz

open scoped Classical in
/-- `prop:concentration`, additive part. Let `q ≡ 1 (mod M)` with `q > M`, and let `T` be a sequence
over `C_M` of length `q + M - 1` in which every element occurs at most `q` times. If `T` has no
zero-sum subsequence of length `q`, then there are a non-trivial proper subgroup `J` of `C_M` and a
coset `z + J` not containing `0` such that all but at most `[C_M : J] - 2` terms of `T` belong to
`z + J`.

In particular `T` has a zero-sum subsequence of length `q` when `M = 1` or `M` is prime, because
then there is no such subgroup `J`. -/
theorem exists_coset_of_no_zeroSum {M q : ℕ} (hM : 0 < M) (hq : q % M = 1 % M) (hMq : M < q)
    (T : Multiset (ZMod M)) (hT : T.card = q + M - 1) (hmult : ∀ g, T.count g ≤ q)
    (h0 : ¬ ∃ U ≤ T, U.card = q ∧ U.sum = 0) :
    ∃ J : AddSubgroup (ZMod M), J ≠ ⊥ ∧ J ≠ ⊤ ∧ ∃ z : ZMod M, z ∉ J ∧
      (T.filter (fun g => g - z ∉ J)).card + 2 ≤ J.index := by
  have : NeZero M := ⟨hM.ne'⟩
  have hq1 : (q : ZMod M) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff' q 1 M).2 hq
  obtain ⟨J, hbot, htop, z, hz, hcard⟩ := exists_coset_of_forall_sum_ne_zero (q := q)
    (by rw [Nat.card_zmod]; omega) T (by rw [Nat.card_zmod]; omega) (fun g => by convert hmult g)
    (fun U hU hUc hU0 => h0 ⟨U, hU, hUc, hU0⟩)
  exact ⟨J, hbot, htop, z, by rwa [nsmul_eq_mul, hq1, one_mul] at hz, hcard⟩

end Davenport

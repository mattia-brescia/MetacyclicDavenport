/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Frobenius.Class
public import Davenport.Frobenius.Reduced
import Davenport.Additive.CauchyDavenport
import Davenport.Frobenius.Structure
import Davenport.Invariants.Basic
import Davenport.Sequences.Basic
import Davenport.Sequences.CyclicPermutations
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Group

/-!
# Terms in a coset of the Frobenius kernel

This file covers `loc:lem:fixed-points` and `loc:lem:multiplicity` (Section 4.2 of the paper,
`loc:pre:sec:fixed`): bounds for the number of terms of an `M`-short-free sequence over
`Q = C_M ⋉ C_q` which lie outside the kernel `N`, or in a given coset of `N`.

## Main statements

* `Davenport.FrobeniusData.ncard_setOf_cl_eq` : each class consists of `q` elements.
* `Davenport.FrobeniusData.min_le_ncard_mul` : the Cauchy–Davenport theorem for subsets of two
  cosets of `N`.
* `Davenport.FrobeniusData.card_external_le`, `Davenport.FrobeniusData.count_lt_addOrderOf_cl` :
  `loc:lem:fixed-points`.
* `Davenport.FrobeniusData.min_le_ncard_products` : the lower bound for the number of the products
  of `m` terms of the same class.
* `Davenport.FrobeniusData.conj_mem_prodSet` : the set of the products of `M` terms of the same
  generating class is invariant under conjugation.
* `Davenport.FrobeniusData.dvd_ncard_of_forall_conj_mem` : a normal subset of `N ∖ {1}` has
  cardinality divisible by `M`.
* `Davenport.FrobeniusData.multiplicity_products`, `Davenport.FrobeniusData.card_filter_cl_eq_le` :
  `loc:lem:multiplicity`.
-/

@[expose] public section

open scoped Pointwise

namespace Davenport

/-! ### Product-one subsequences in a subgroup -/

section Group

variable {G : Type*} [Group G]

/-- A sequence of at least `|H|` elements of a finite subgroup `H` contains a product-one
subsequence of length at most `|H|`. -/
theorem exists_isProductOne_le_of_forall_mem (H : Subgroup G) [Finite H] {S : Multiset G}
    (hS : ∀ g ∈ S, g ∈ H) (h : Nat.card H ≤ S.card) :
    ∃ T ≤ S, IsProductOne T ∧ T.card ≤ Nat.card H := by
  lift S to Multiset H using hS
  rw [Multiset.card_map] at h
  obtain ⟨T, hTS, hT, hcard⟩ := exists_isProductOne_le_of_card_le h
  exact ⟨T.map H.subtype, Multiset.map_le_map hTS, hT.map H.subtype, by rwa [Multiset.card_map]⟩

/-- An element `g` which occurs at least `ord(g)` times in `S` gives a product-one subsequence of
length `ord(g)`. -/
theorem exists_isProductOne_le_of_orderOf_le_count [DecidableEq G] {S : Multiset G} {g : G}
    (hg : 0 < orderOf g) (h : orderOf g ≤ S.count g) :
    ∃ T ≤ S, IsProductOne T ∧ T.card = orderOf g := by
  refine ⟨Multiset.replicate (orderOf g) g, Multiset.le_count_iff_replicate_le.1 h, ⟨?_, ?_⟩,
    Multiset.card_replicate _ _⟩
  · rw [← Multiset.card_pos, Multiset.card_replicate]
    exact hg
  · rw [prodSet_replicate, pow_orderOf_eq_one]
    rfl

end Group

/-! ### Squarefree subsequences and products of subsequences of a given length -/

/-- If every element occurs at most `n` times in `T`, then `|T| ≤ sn`, where `s` is the number of
the distinct terms of `T`. -/
theorem card_le_card_toFinset_mul {α : Type*} [DecidableEq α] {T : Multiset α} {n : ℕ}
    (hcount : ∀ g, T.count g ≤ n) : T.card ≤ T.toFinset.card * n := by
  rw [← Multiset.toFinset_sum_count_eq T, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun g _ => hcount g

/-- Let `T` be a sequence of length `i(m+1)` in which every element occurs at most `m + 1` times.
Then `T` contains a squarefree subsequence `A` of length `i` such that every element occurs at most
`m` times in the remaining sequence: it is enough that `A` contains the elements which occur `m + 1`
times. -/
theorem exists_squarefree_le {α : Type*} [DecidableEq α] {T : Multiset α} {m i : ℕ}
    (hcount : ∀ g, T.count g ≤ m + 1) (hcard : T.card = i * (m + 1)) :
    ∃ (A : Finset α) (T' : Multiset α), A.val + T' = T ∧ A.card = i ∧ ∀ g, T'.count g ≤ m := by
  have h1 : (T.toFinset.filter fun g => T.count g = m + 1).card ≤ i := by
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos m)
    rw [← hcard, ← Multiset.toFinset_sum_count_eq T, ← smul_eq_mul, ← Finset.sum_const]
    calc ∑ _g ∈ T.toFinset.filter (fun g => T.count g = m + 1), (m + 1)
        = ∑ g ∈ T.toFinset.filter (fun g => T.count g = m + 1), T.count g :=
          Finset.sum_congr rfl fun g hg => (Finset.mem_filter.1 hg).2.symm
      _ ≤ ∑ g ∈ T.toFinset, T.count g := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have h2 : i ≤ T.toFinset.card := by
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos m)
    rw [← hcard]
    exact card_le_card_toFinset_mul hcount
  obtain ⟨A, hA1, hA2, hAi⟩ :=
    Finset.exists_subsuperset_card_eq (Finset.filter_subset _ T.toFinset) h1 h2
  have hAT : A.val ≤ T :=
    Finset.val_le_iff_val_subset.2 fun g hg => Multiset.mem_toFinset.1 (hA2 hg)
  obtain ⟨T', rfl⟩ := Multiset.le_iff_exists_add.1 hAT
  refine ⟨A, T', rfl, hAi, fun g => ?_⟩
  have h3 := hcount g
  rw [Multiset.count_add] at h3
  by_cases hgA : g ∈ A
  · rw [Multiset.count_eq_one_of_mem A.nodup hgA] at h3
    omega
  · by_contra hlt
    refine hgA (hA1 (Finset.mem_filter.2 ⟨?_, ?_⟩))
    · rw [Multiset.mem_toFinset, ← Multiset.count_pos, Multiset.count_add]
      omega
    · rw [Multiset.count_add]
      omega

/-- The products of the subsequences of `T` of length `m` form a finite set. -/
theorem finite_products {G : Type*} [Monoid G] (T : Multiset G) (m : ℕ) :
    {z | ∃ B ≤ T, B.card = m ∧ z ∈ prodSet B}.Finite := by
  classical
  refine ((T.powerset.toFinset.finite_toSet).biUnion fun B _ => finite_prodSet B).subset ?_
  rintro z ⟨B, hB, -, hz⟩
  refine Set.mem_biUnion ?_ hz
  rw [Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_powerset]
  exact hB

namespace FrobeniusData

variable {Q : Type*} [Group Q] {M q : ℕ} (F : FrobeniusData Q M q)

/-! ### The cosets of the kernel -/

/-- Left translation by `g` maps `N` onto the class of `g`. -/
theorem range_mul_left_N (g : Q) :
    Set.range (fun n : F.N => g * (n : Q)) = {x | F.cl x = F.cl g} := by
  ext x
  change _ ↔ F.cl x = F.cl g
  rw [eq_comm (a := F.cl x), cl_eq_iff]
  constructor
  · rintro ⟨n, rfl⟩
    simpa only [inv_mul_cancel_left] using n.property
  · exact fun h => ⟨⟨g⁻¹ * x, h⟩, mul_inv_cancel_left g x⟩

/-- Right translation by `g` maps `N` onto the class of `g`. -/
theorem range_mul_right_N (g : Q) :
    Set.range (fun n : F.N => (n : Q) * g) = {x | F.cl x = F.cl g} := by
  ext x
  constructor
  · rintro ⟨n, rfl⟩
    rw [Set.mem_ofPred_eq, cl_mul, F.mem_N_iff.1 n.property, zero_add]
  · intro h
    refine ⟨⟨x * g⁻¹, F.mem_N_iff.2 ?_⟩, inv_mul_cancel_right x g⟩
    rw [cl_mul, cl_inv, show F.cl x = F.cl g from h, add_neg_cancel]

/-- Each class consists of `q` elements. -/
theorem ncard_setOf_cl_eq (a : ZMod M) : {x | F.cl x = a}.ncard = q := by
  obtain ⟨g, rfl⟩ := F.cl_surjective a
  rw [← range_mul_left_N, ← Set.image_univ, Set.ncard_image_of_injective, Set.ncard_univ, natCard_N]
  exact fun n m h => Subtype.ext (mul_left_cancel h)

/-- Each class is a finite set. -/
theorem finite_setOf_cl_eq (hq : 0 < q) (a : ZMod M) : {x | F.cl x = a}.Finite :=
  Set.finite_of_ncard_pos (by rwa [ncard_setOf_cl_eq])

/-- The Cauchy–Davenport theorem for two non-empty sets `A` and `B`, each contained in a coset of
`N`: one has `|AB| ≥ min {q, |A| + |B| - 1}`. -/
theorem min_le_ncard_mul (hq : q.Prime) {A B : Set Q} {a b : ZMod M} (hA0 : A.Nonempty)
    (hB0 : B.Nonempty) (hA : ∀ x ∈ A, F.cl x = a) (hB : ∀ x ∈ B, F.cl x = b) :
    min q (A.ncard + B.ncard - 1) ≤ (A * B).ncard := by
  classical
  have := F.finite_N hq.pos
  have := Fintype.ofFinite F.N
  obtain ⟨a₀, ha₀⟩ := hA0
  obtain ⟨b₀, hb₀⟩ := hB0
  -- translate the two sets into `N`
  have hf : Function.Injective fun n : F.N => a₀ * (n : Q) := fun n m h =>
    Subtype.ext (mul_left_cancel h)
  have hg : Function.Injective fun n : F.N => (n : Q) * b₀ := fun n m h =>
    Subtype.ext (mul_right_cancel h)
  let A' : Finset F.N := ((fun n : F.N => a₀ * (n : Q)) ⁻¹' A).toFinset
  let B' : Finset F.N := ((fun n : F.N => (n : Q) * b₀) ⁻¹' B).toFinset
  have hmemA : ∀ n, n ∈ A' ↔ a₀ * (n : Q) ∈ A := fun n => Set.mem_toFinset
  have hmemB : ∀ n, n ∈ B' ↔ (n : Q) * b₀ ∈ B := fun n => Set.mem_toFinset
  have hA' : A'.card = A.ncard := by
    rw [← Set.ncard_eq_toFinset_card', Set.ncard_preimage_of_injective_subset_range hf]
    rw [range_mul_left_N]
    exact fun x hx => (hA x hx).trans (hA a₀ ha₀).symm
  have hB' : B'.card = B.ncard := by
    rw [← Set.ncard_eq_toFinset_card', Set.ncard_preimage_of_injective_subset_range hg]
    rw [range_mul_right_N]
    exact fun x hx => (hB x hx).trans (hB b₀ hb₀).symm
  have h1 : min q (A'.card + B'.card - 1) ≤ (A' * B').card := by
    have hN : (Nat.card F.N).Prime := by rwa [F.natCard_N]
    have h2 := (min_le_min_right _ (natCard_le_minOrder hN)).trans
      (cauchy_davenport_minOrder_mul ⟨1, (hmemA 1).2 (by simpa using ha₀)⟩
        ⟨1, (hmemB 1).2 (by simpa using hb₀)⟩)
    rw [F.natCard_N] at h2
    simpa only [min_le_iff, Nat.cast_le] using h2
  rw [hA', hB'] at h1
  refine h1.trans ?_
  have hfg : Function.Injective fun n : F.N => a₀ * (n : Q) * b₀ := fun n m h =>
    hf (mul_right_cancel h)
  rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ hfg]
  refine Set.ncard_le_ncard ?_ ((F.finite_setOf_cl_eq hq.pos (a + b)).subset ?_)
  · rintro _ ⟨n, hn, rfl⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_mul.1 (Finset.mem_coe.1 hn)
    refine Set.mem_mul.2 ⟨a₀ * x, (hmemA x).1 hx, y * b₀, (hmemB y).1 hy, ?_⟩
    simp only [Subgroup.coe_mul, mul_assoc]
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [Set.mem_ofPred_eq, cl_mul, hA x hx, hB y hy]

/-! ### Terms outside the kernel -/

/-- `loc:lem:fixed-points`, first assertion: an `M`-short-free sequence has at most `q(M-1)`
external terms, because at most `M - 1` of them lie in each of the `q` conjugates of a
complement. -/
theorem card_external_le (hM : 0 < M) (hq : q.Prime) {S : Multiset Q} (hS : IsShortFree M S) :
    (F.external S).card ≤ q * (M - 1) := by
  classical
  obtain ⟨C, col, -, hcard, hcol⟩ := F.exists_colouring hM hq
  -- the external terms in each conjugate of the complement are at most `M - 1`
  have h1 : ∀ j : Fin q, ((F.external S).map col).count j ≤ M - 1 := by
    intro j
    rw [Multiset.count_map]
    by_contra hlt
    have : Finite (C j) := Nat.finite_of_card_ne_zero (by rw [hcard j]; exact hM.ne')
    obtain ⟨T, hT, hT1, hTc⟩ := exists_isProductOne_le_of_forall_mem (C j)
      (S := (F.external S).filter fun g => j = col g) (fun g hg => by
        obtain ⟨hgS, rfl⟩ := Multiset.mem_filter.1 hg
        exact hcol g (F.mem_external.1 hgS).2) (by rw [hcard j]; omega)
    exact hS ⟨T, (hT.trans (Multiset.filter_le _ _)).trans (F.external_le S), hT1, hcard j ▸ hTc⟩
  calc (F.external S).card = ∑ j : Fin q, ((F.external S).map col).count j := by
        rw [Multiset.sum_count_eq_card fun j _ => Finset.mem_univ j, Multiset.card_map]
    _ ≤ ∑ _j : Fin q, (M - 1) := Finset.sum_le_sum fun j _ => h1 j
    _ = q * (M - 1) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- `loc:lem:fixed-points`, second assertion: each element of non-zero class `i` occurs less than
`ord(i)` times in an `M`-short-free sequence. -/
theorem count_lt_addOrderOf_cl [DecidableEq Q] (hM : 0 < M) {S : Multiset Q}
    (hS : IsShortFree M S) {g : Q} (hg : g ∉ F.N) : S.count g < addOrderOf (F.cl g) := by
  have : NeZero M := ⟨hM.ne'⟩
  rw [← F.orderOf_eq_addOrderOf_cl hg]
  by_contra hlt
  have h0 : 0 < orderOf g := F.orderOf_eq_addOrderOf_cl hg ▸ addOrderOf_pos (F.cl g)
  obtain ⟨T, hTS, hT, hcard⟩ := exists_isProductOne_le_of_orderOf_le_count h0 (not_lt.1 hlt)
  refine hS ⟨T, hTS, hT, ?_⟩
  rw [hcard, F.orderOf_eq_addOrderOf_cl hg]
  have := addOrderOf_le_card (x := F.cl g)
  rwa [Nat.card_zmod] at this

/-! ### Products of terms of the same class -/

/-- All the products of a sequence of `m` terms of class `u` have class `mu`. -/
theorem cl_eq_of_mem_prodSet {T : Multiset Q} {u : ZMod M} (hT : ∀ g ∈ T, F.cl g = u) {z : Q}
    (hz : z ∈ prodSet T) : F.cl z = T.card • u := by
  rw [F.cl_prod_eq hz, Multiset.map_congr rfl hT, Multiset.map_const', Multiset.sum_replicate]

/-- Let `T` consist of `im` terms of class `u`, each of which occurs at most `m` times. Then the
products of the subsequences of `T` of length `m` are at least `min {q, m(i-1) + 1}`.

In the paper the terms of `T` are distributed into `m` squarefree subsequences of length `i`, and
the Cauchy–Davenport theorem is applied to the `m` corresponding sets. Here the squarefree
subsequences are split off one at a time (`Davenport.exists_squarefree_le`), and the
Cauchy–Davenport theorem is applied to two sets at each step. -/
theorem min_le_ncard_products (hq : q.Prime) [DecidableEq Q] {u : ZMod M} {i : ℕ} (hi : 1 ≤ i)
    (m : ℕ) {T : Multiset Q} (hTu : ∀ g ∈ T, F.cl g = u) (hcount : ∀ g, T.count g ≤ m)
    (hcard : T.card = i * m) :
    min q (m * (i - 1) + 1) ≤ {z | ∃ B ≤ T, B.card = m ∧ z ∈ prodSet B}.ncard := by
  induction m generalizing T with
  | zero =>
    have h0 : (1 : Q) ∈ {z | ∃ B ≤ T, B.card = 0 ∧ z ∈ prodSet B} :=
      ⟨0, Multiset.zero_le T, rfl, by simp⟩
    have := (Set.ncard_pos (finite_products T 0)).2 ⟨1, h0⟩
    refine (min_le_right _ _).trans ?_
    omega
  | succ m ih =>
    obtain ⟨A, T', rfl, hAi, hcount'⟩ := exists_squarefree_le hcount hcard
    have hcard' : T'.card = i * m := by
      rw [Multiset.card_add, Finset.card_val, hAi, Nat.mul_succ] at hcard
      omega
    have hAu : ∀ g ∈ A, F.cl g = u := fun g hg => hTu g (Multiset.mem_add.2 (Or.inl hg))
    have hT'u : ∀ g ∈ T', F.cl g = u := fun g hg => hTu g (Multiset.mem_add.2 (Or.inr hg))
    have hih := ih hT'u hcount' hcard'
    set X' := {z | ∃ B ≤ T', B.card = m ∧ z ∈ prodSet B} with hX'
    have hX'0 : X'.Nonempty := by
      obtain ⟨B, hB, hBm⟩ := exists_le_card_eq (S := T') (n := m) (by
        rw [hcard']
        exact Nat.le_mul_of_pos_left m hi)
      obtain ⟨z, hz⟩ := prodSet_nonempty B
      exact ⟨z, B, hB, hBm, hz⟩
    have hX'u : ∀ z ∈ X', F.cl z = m • u := by
      rintro z ⟨B, hB, rfl, hz⟩
      exact F.cl_eq_of_mem_prodSet (fun g hg => hT'u g (Multiset.mem_of_le hB hg)) hz
    have hA0 : (A : Set Q).Nonempty := by
      rw [Finset.coe_nonempty, ← Finset.card_pos, hAi]
      exact hi
    have hsub : (A : Set Q) * X' ⊆
        {z | ∃ B ≤ A.val + T', B.card = m + 1 ∧ z ∈ prodSet B} := by
      rintro _ ⟨g, hg, z, ⟨B, hB, hBm, hz⟩, rfl⟩
      refine ⟨{g} + B, add_le_add (Multiset.singleton_le.2 hg) hB, ?_,
        mul_mem_prodSet_add (by simp) hz⟩
      rw [Multiset.card_add, hBm, Multiset.card_singleton, add_comm]
    refine le_trans ?_ ((F.min_le_ncard_mul hq hA0 hX'0 hAu hX'u).trans
      (Set.ncard_le_ncard hsub (finite_products _ _)))
    rw [Set.ncard_coe_finset, hAi]
    have h5 : (m + 1) * (i - 1) = m * (i - 1) + (i - 1) := Nat.succ_mul _ _
    omega

/-! ### Conjugation -/

/-- Conjugation of an element of `N` depends only on the class of the conjugating element. -/
theorem conj_eq_conj_of_cl_eq (hq : q.Prime) {g h z : Q} (hz : z ∈ F.N) (hcl : F.cl g = F.cl h) :
    g⁻¹ * z * g = h⁻¹ * z * h := by
  have h1 : (MulAut.conjNormal g⁻¹ : MulAut F.N) = MulAut.conjNormal h⁻¹ :=
    (F.conjNormal_eq_iff hq).2 (by rw [cl_inv, cl_inv, hcl])
  have h2 := congrArg Subtype.val (DFunLike.congr_fun h1 ⟨z, hz⟩)
  rwa [MulAut.conjNormal_apply, MulAut.conjNormal_apply, inv_inv, inv_inv] at h2

/-- A subset of `N ∖ {1}` invariant under conjugation is a union of conjugacy classes, each of which
has `M` elements. Hence its cardinality is divisible by `M`. -/
theorem dvd_ncard_of_forall_conj_mem {X : Set Q} (hXN : X ⊆ F.N) (h1 : (1 : Q) ∉ X)
    (hX : ∀ z ∈ X, ∀ g : Q, g⁻¹ * z * g ∈ X) : M ∣ X.ncard := by
  obtain ⟨x, hx, hxM⟩ := F.exists_cl_eq_one
  -- the complement `⟨x⟩` acts freely on `X` by conjugation
  let _ : MulAction (Subgroup.zpowers x) X :=
    { smul := fun c z => ⟨(c : Q) * z * (c : Q)⁻¹, by simpa using hX z z.property (c : Q)⁻¹⟩
      one_smul := fun z => Subtype.ext (by
        change ((1 : Subgroup.zpowers x) : Q) * z * ((1 : Subgroup.zpowers x) : Q)⁻¹ = z
        simp)
      mul_smul := fun c d z => Subtype.ext (by
        change ((c * d : Subgroup.zpowers x) : Q) * z * ((c * d : Subgroup.zpowers x) : Q)⁻¹ =
          (c : Q) * ((d : Q) * z * (d : Q)⁻¹) * (c : Q)⁻¹
        rw [Subgroup.coe_mul]
        group) }
  have hfree : ∀ z : X, MulAction.stabilizer (Subgroup.zpowers x) z = ⊥ := by
    intro z
    rw [eq_bot_iff]
    rintro ⟨c, hc⟩ hcz
    have h2 : c * (z : Q) * c⁻¹ = z := congrArg Subtype.val (MulAction.mem_stabilizer_iff.1 hcz)
    have h3 : c ∈ F.N := F.mem_ker_of_commute z (hXN z.property)
      (fun h => h1 (h ▸ z.property)) c (mul_inv_eq_iff_eq_mul.1 h2)
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hc
    rw [Subgroup.mem_bot, Subtype.ext_iff, Subgroup.coe_one, ← orderOf_dvd_iff_zpow_eq_one, hxM]
    rw [MonoidHom.mem_ker, map_zpow] at h3
    have h4 : F.cls x = Multiplicative.ofAdd 1 := by rw [← hx]; rfl
    rw [h4, ← ofAdd_zsmul, ofAdd_eq_one, zsmul_one] at h3
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd k M).1 h3
  have h2 := Nat.card_congr (MulAction.selfEquivOrbitsQuotientProd hfree)
  rw [Nat.card_prod, Nat.card_zpowers, hxM, Nat.card_coe_set_eq] at h2
  exact ⟨_, h2.trans (mul_comm _ _)⟩

/-- If `u` generates `ℤ/Mℤ`, the set `π(B)` is invariant under conjugation for every sequence `B`
of `M` terms of class `u`: the proper partial products of an ordering of `B` represent all the
cosets of `N`, so that the cyclic permutations of an ordering with product `z` give all the
conjugates of `z`. -/
theorem conj_mem_prodSet (hM : 0 < M) (hq : q.Prime) {u : ZMod M} (hu : addOrderOf u = M)
    {B : Multiset Q} (hB : ∀ g ∈ B, F.cl g = u) (hBM : B.card = M) {z : Q} (hz : z ∈ prodSet B)
    (g : Q) : g⁻¹ * z * g ∈ prodSet B := by
  have : NeZero M := ⟨hM.ne'⟩
  have hzN : z ∈ F.N := by
    rw [mem_N_iff, F.cl_eq_of_mem_prodSet hB hz, hBM, ← addOrderOf_dvd_iff_nsmul_eq_zero, hu]
  obtain ⟨l, rfl, rfl⟩ := hz
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k • u = F.cl g := by
    have h1 : AddSubgroup.zmultiples u = ⊤ := by
      rw [← AddSubgroup.card_eq_iff_eq_top, Nat.card_zmultiples, hu, Nat.card_zmod]
    have h2 : F.cl g ∈ AddSubgroup.zmultiples u := h1 ▸ AddSubgroup.mem_top _
    exact (AddSubmonoid.mem_multiples_iff _ _).1 (mem_multiples_iff_mem_zmultiples.2 h2)
  have h3 : F.cl g = F.cl (l.take (k % M)).prod := by
    rw [F.cl_eq_of_mem_prodSet (fun a ha => hB a (List.mem_of_mem_take ha)) (prod_mem_prodSet _),
      Multiset.coe_card, List.length_take, ← Multiset.coe_card l, hBM,
      min_eq_left (Nat.mod_lt k hM).le, ← hk]
    conv_lhs => rw [← mod_addOrderOf_nsmul, hu]
  rw [F.conj_eq_conj_of_cl_eq hq hzN h3]
  exact conj_take_mem_prodSet l _

/-- A subset of `N ∖ {1}` has less than `q` elements. -/
theorem ncard_lt_of_subset_N (hq : 0 < q) {X : Set Q} (hXN : X ⊆ F.N) (h1 : (1 : Q) ∉ X) :
    X.ncard < q := by
  have := F.finite_N hq
  have h := Set.ncard_lt_ncard (Set.ssubset_iff_exists.2 ⟨hXN, 1, F.N.one_mem, h1⟩)
    (Set.toFinite (F.N : Set Q))
  rwa [← Nat.card_coe_set_eq (F.N : Set Q), SetLike.coe_sort_coe, F.natCard_N] at h

/-- `loc:lem:multiplicity`, part (2): if `T` consists of `iM` terms of the generating class `u`, the
set `X` of the products of the subsequences of `T` of length `M` is contained in `N ∖ {1}`, is
invariant under conjugation and has at least `iM` elements. -/
theorem multiplicity_products (hM : 2 ≤ M) (hq : q.Prime) {T : Multiset Q} (hT : IsShortFree M T)
    {u : ZMod M} (hu : addOrderOf u = M) (hTu : ∀ g ∈ T, F.cl g = u) {i : ℕ}
    (hcard : T.card = i * M) {X : Set Q} (hX : X = {z | ∃ B ≤ T, B.card = M ∧ z ∈ prodSet B}) :
    X ⊆ F.N ∧ (1 : Q) ∉ X ∧ (∀ z ∈ X, ∀ g : Q, g⁻¹ * z * g ∈ X) ∧ i * M ≤ X.ncard := by
  classical
  have hM0 : 0 < M := by omega
  have hXN : X ⊆ F.N := by
    rw [hX]
    rintro z ⟨B, hB, hBM, hz⟩
    rw [SetLike.mem_coe, mem_N_iff,
      F.cl_eq_of_mem_prodSet (fun g hg => hTu g (Multiset.mem_of_le hB hg)) hz, hBM,
      ← addOrderOf_dvd_iff_nsmul_eq_zero, hu]
  have hX1 : (1 : Q) ∉ X := by
    rw [hX]
    rintro ⟨B, hB, hBM, hz⟩
    exact hT ⟨B, hB, ⟨by rw [← Multiset.card_pos, hBM]; exact hM0, hz⟩, hBM.le⟩
  have hXc : ∀ z ∈ X, ∀ g : Q, g⁻¹ * z * g ∈ X := by
    rw [hX]
    rintro z ⟨B, hB, hBM, hz⟩ g
    exact ⟨B, hB, hBM, F.conj_mem_prodSet hM0 hq hu
      (fun a ha => hTu a (Multiset.mem_of_le hB ha)) hBM hz g⟩
  refine ⟨hXN, hX1, hXc, ?_⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [zero_mul]
    exact Nat.zero_le _
  -- every element occurs less than `M` times in `T`
  have hcount : ∀ g, T.count g ≤ M := by
    intro g
    by_cases hg : g ∈ T
    · have hgN : g ∉ F.N := fun hgN => by
        rw [mem_N_iff, hTu g hg] at hgN
        rw [hgN, addOrderOf_zero] at hu
        omega
      have := F.count_lt_addOrderOf_cl hM0 hT hgN
      rw [hTu g hg, hu] at this
      exact this.le
    · rw [Multiset.count_eq_zero_of_notMem hg]
      exact Nat.zero_le _
  have h1 := F.min_le_ncard_products hq hi M hTu hcount hcard
  rw [← hX] at h1
  have h2 := F.ncard_lt_of_subset_N hq.pos hXN hX1
  -- the cardinality of `X` is a multiple of `M`, not smaller than `M(i-1) + 1`
  obtain ⟨k, hk⟩ := F.dvd_ncard_of_forall_conj_mem hXN hX1 hXc
  have h3 : M * (i - 1) < M * k := by
    rw [← hk]
    omega
  have h4 : i ≤ k := by
    have := Nat.lt_of_mul_lt_mul_left h3
    omega
  rw [hk, mul_comm]
  exact Nat.mul_le_mul_left M h4

/-- `loc:lem:multiplicity`, part (1). If there were more terms of class `u`, part (2) would give
more than `q - 1` elements of `N ∖ {1}`. -/
theorem card_filter_cl_eq_le (hM : 2 ≤ M) (hq : q.Prime) {S : Multiset Q} (hS : IsShortFree M S)
    {u : ZMod M} (hu : addOrderOf u = M) :
    (S.filter fun g => F.cl g = u).card ≤ q + M - 2 := by
  by_contra hlt
  obtain ⟨c, hc⟩ := F.dvd_sub_one (by omega) hq
  have hq1 := hq.one_lt
  have hcM : (c + 1) * M = q - 1 + M := by rw [hc]; ring
  obtain ⟨T, hTS, hT⟩ := exists_le_card_eq (S := S.filter fun g => F.cl g = u) (n := (c + 1) * M)
    (by omega)
  have hTfree : IsShortFree M T := fun ⟨U, hU, h⟩ =>
    hS ⟨U, (hU.trans hTS).trans (Multiset.filter_le _ _), h⟩
  obtain ⟨hXN, hX1, -, hXcard⟩ := F.multiplicity_products hM hq hTfree hu
    (fun g hg => (Multiset.mem_filter.1 (Multiset.mem_of_le hTS hg)).2) hT rfl
  have := F.ncard_lt_of_subset_N hq.pos hXN hX1
  omega

end FrobeniusData

end Davenport

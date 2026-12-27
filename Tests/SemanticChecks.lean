/-
Copyright (c) 2026 Mattia Brescia. Released under the Apache 2.0 license (see the file LICENSE).
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Mathlib
public import Davenport.Sequences.Defs
public import Davenport.Sequences.PartialProducts
public import Davenport.Invariants.Defs
public import Davenport.Metacyclic.Defs
public import Davenport.Frobenius.Defs
public import Davenport.Additive.InsertionConfiguration

/-!
# Semantic checks of the frozen definitions

Kernel-checked statements which would fail if one of the definitions of `Davenport/**/Defs.lean`,
`PartialProducts.lean` or `InsertionConfiguration.lean`, or one of the statements of
`Challenge/Main.lean`, did not say what arXiv:2612.37532v1 says. Nothing here is used by the
library, and nothing here replaces its proofs: this file belongs to the review
`Audit/reports/2026-12-27_semantic_review_definitions.md`, and it is self-contained on purpose
(it imports the definitions only, not the lemmas of the library on them).

* `Sequences`, `Disjoint`, `Blocks`: `π(S)`, product-one sequences, `k` pairwise disjoint
  subsequences (compared with disjoint sets of indices), blocks.
* `PartialProducts`, `Insertion`: proper partial products, `Ω(V)` and its left/right convention,
  insertion configurations.
* `Presentation`, `Internal`: the presented group has order `m * n` for all admissible parameters,
  `IsSplitMetacyclic` characterizes it, `orderOf λ = m` is faithfulness, explicit examples.
* `NoJunk`: the suprema and infima which define the invariants are attained.
* `LowerBound`, `Values`: the extremal sequences for all parameters (`eq:intro-lower`, and the
  numbers in `LA(A,b)`); the exact values, for every `k`, for `(m,n,λ) = (2,3,-1)`, for the
  non-coprime `(2,4,-1)` and for the trivial group.
* `Versions`: the presented and the internal versions of Theorems 1.1 and 1.2 are equivalent, and
  Corollary 1.3 follows from Theorem 1.2 as formalized.
* `Frobenius`, `LocalAlternative`: for `q` prime, `FrobeniusData Q M q` exists exactly when `Q` is
  `C_M ⋉ C_q` with faithful action; the alternatives `LA`, `LA_s` on explicit sequences.

The statements about finitely many cases are proved by `decide`, some of them by `decide +kernel`,
where the kernel evaluates the decision procedure: no axiom is added by this.
-/

@[expose] public section

open scoped Pointwise

namespace Davenport.SemanticChecks

open DihedralGroup

/-! ## Sequences and their products -/

section Sequences

variable {G : Type*} [Monoid G]

/-- `π(S)` computed from any ordering of `S`: the products of all the permutations of a list. -/
theorem mem_prodSet_coe (l : List G) (g : G) :
    g ∈ prodSet (l : Multiset G) ↔ g ∈ l.permutations'.map List.prod := by
  simp [prodSet, List.mem_map]

theorem isProductOne_coe (l : List G) :
    IsProductOne (l : Multiset G) ↔ l ≠ [] ∧ (1 : G) ∈ l.permutations'.map List.prod := by
  rw [IsProductOne, mem_prodSet_coe, Ne, Multiset.coe_eq_zero]

example (a b : G) : prodSet ({a, b} : Multiset G) = {a * b, b * a} := by
  ext g
  rw [show ({a, b} : Multiset G) = (([a, b] : List G) : Multiset G) from rfl, mem_prodSet_coe]
  simp [List.permutations', List.permutations'Aux]

/-- Two non-commuting elements have exactly two products. -/
example : prodSet ({sr 0, r 1} : Multiset (DihedralGroup 3)) = {sr 1, sr 2} ∧
    (sr 1 : DihedralGroup 3) ≠ sr 2 := by
  refine ⟨?_, by decide⟩
  ext g
  rw [show ({sr 0, r 1} : Multiset (DihedralGroup 3)) =
    (([sr 0, r 1] : List (DihedralGroup 3)) : Multiset _) from rfl, mem_prodSet_coe]
  revert g; decide

/-- The empty sequence has the product `1`, but it is not a product-one sequence. -/
example : prodSet (0 : Multiset G) = {1} ∧ ¬ IsProductOne (0 : Multiset G) := by
  refine ⟨?_, fun h => h.1 rfl⟩
  ext g
  rw [← Multiset.coe_nil, mem_prodSet_coe]
  simp [List.permutations']

example (g : G) : IsProductOne ({g} : Multiset G) ↔ g = 1 := by
  rw [← Multiset.coe_singleton, isProductOne_coe]
  simp [List.permutations', List.permutations'Aux, eq_comm]

/-- The order matters for an ordered sequence and not for a sequence. -/
example : ([sr 0, sr 1, r 1] : List (DihedralGroup 3)).prod ≠ 1 ∧
    IsProductOne ({sr 0, sr 1, r 1} : Multiset (DihedralGroup 3)) :=
  ⟨by decide, (isProductOne_coe [sr 0, sr 1, r 1]).2 (by decide)⟩

/-- A product-one subsequence of `g^{[N]}` has positive length divisible by the order of `g`. -/
theorem dvd_card_of_le_replicate {g : G} {N : ℕ} {T : Multiset G}
    (hT : T ≤ Multiset.replicate N g) (h1 : IsProductOne T) : orderOf g ∣ T.card ∧ 0 < T.card := by
  obtain ⟨h0, l, rfl, hl⟩ := h1
  refine ⟨?_, Multiset.card_pos.2 h0⟩
  have hall : ∀ a ∈ l, a = g := fun a ha =>
    Multiset.eq_of_mem_replicate (Multiset.mem_of_le hT (Multiset.mem_coe.2 ha))
  rw [List.eq_replicate_of_mem hall, List.prod_replicate] at hl
  simpa using orderOf_dvd_of_pow_eq_one hl

end Sequences

/-! ## Pairwise disjoint subsequences -/

section Disjoint

variable {G ι : Type*}

/-- The subsequences of an explicit sequence are given by its sublists. -/
theorem exists_le_coe (P : Multiset G → Prop) (l : List G) :
    (∃ T ≤ (l : Multiset G), P T) ↔ ∃ t ∈ l.sublists', P (t : Multiset G) := by
  constructor
  · rintro ⟨T, hT, hP⟩
    induction T using Quotient.inductionOn with
    | h t =>
      obtain ⟨u, hu, hul⟩ := Multiset.coe_le.1 hT
      exact ⟨u, List.mem_sublists'.2 hul, by rwa [Multiset.coe_eq_coe.2 hu]⟩
  · rintro ⟨t, ht, hP⟩
    exact ⟨t, Multiset.coe_le.2 (List.mem_sublists'.1 ht).subperm, hP⟩

/-- A subsequence of `f(1) ⋯ f(r)` is given by a set of indices. -/
theorem exists_subset_map_eq (f : ι → G) (U : Finset ι) (T : Multiset G)
    (hT : T ≤ U.val.map f) : ∃ I ⊆ U, I.val.map f = T := by
  classical
  obtain ⟨u, hu⟩ : ∃ u : List ι, (u : Multiset ι) = U.val := ⟨U.toList, Finset.coe_toList U⟩
  induction T using Quotient.inductionOn with
  | h t =>
    rw [← hu] at hT
    obtain ⟨t', ht', hsub⟩ := Multiset.coe_le.1 hT
    obtain ⟨v, hv, rfl⟩ := List.sublist_map_iff.1 hsub
    have hle : (v : Multiset ι) ≤ U.val := hu ▸ Multiset.coe_le.2 hv.subperm
    refine ⟨⟨v, Multiset.nodup_of_le hle U.nodup⟩, Finset.val_le_iff.1 hle, ?_⟩
    exact Multiset.coe_eq_coe.2 ht'

theorem exists_disjoint_indices (f : ι → G) :
    ∀ (L : List (Multiset G)) (U : Finset ι), L.sum ≤ U.val.map f →
      ∃ J : List (Finset ι), J.map (fun I => I.val.map f) = L ∧ J.Pairwise Disjoint ∧
        ∀ I ∈ J, I ⊆ U
  | [], _, _ => ⟨[], rfl, List.Pairwise.nil, by simp⟩
  | T :: L, U, h => by
    classical
    rw [List.sum_cons] at h
    obtain ⟨I, hIU, rfl⟩ := exists_subset_map_eq f U T ((Multiset.le_add_right _ _).trans h)
    have hsplit : U.val = I.val + (U \ I).val := by
      rw [Finset.sdiff_val, add_tsub_cancel_of_le (Finset.val_le_iff.2 hIU)]
    rw [hsplit, Multiset.map_add] at h
    obtain ⟨J, hJ, hpw, hsub⟩ := exists_disjoint_indices f L (U \ I) (le_of_add_le_add_left h)
    refine ⟨I :: J, by simp [hJ], List.pairwise_cons.2 ⟨fun K hK => ?_, hpw⟩, ?_⟩
    · exact Finset.disjoint_of_subset_right (hsub K hK) Finset.disjoint_sdiff
    · intro K hK
      rcases List.mem_cons.1 hK with rfl | hK
      · exact hIU
      · exact (hsub K hK).trans Finset.sdiff_subset

/-- **`HasDisjoint P k` is the notion of the paper**: for a sequence `S = f(1) ⋯ f(r)` it says that
there are `k` pairwise disjoint sets of indices such that the corresponding subsequences satisfy
`P`. -/
theorem hasDisjoint_iff_disjoint_indices [Fintype ι] (f : ι → G) (P : Multiset G → Prop) (k : ℕ) :
    HasDisjoint P k (Finset.univ.val.map f) ↔
      ∃ I : Fin k → Finset ι, (∀ i j, i ≠ j → Disjoint (I i) (I j)) ∧
        ∀ i, P ((I i).val.map f) := by
  classical
  constructor
  · rintro ⟨F, rfl, hP, hle⟩
    obtain ⟨L, rfl⟩ : ∃ L : List (Multiset G), (L : Multiset _) = F := ⟨F.toList, F.coe_toList⟩
    rw [Multiset.sum_coe] at hle
    obtain ⟨J, rfl, hpw, -⟩ := exists_disjoint_indices f L Finset.univ hle
    have hlen : J.length = Multiset.card (J.map fun I => I.val.map f : Multiset (Multiset G)) := by
      simp
    refine ⟨fun i => J.get (i.cast hlen.symm), fun i j hij => ?_, fun i => ?_⟩
    · have hne : (i.cast hlen.symm) ≠ (j.cast hlen.symm) := fun h => hij (Fin.cast_injective _ h)
      rcases lt_or_gt_of_ne hne with h | h
      · exact List.pairwise_iff_get.1 hpw _ _ h
      · exact (List.pairwise_iff_get.1 hpw _ _ h).symm
    · exact hP _ (Multiset.mem_coe.2 (List.mem_map.2 ⟨_, J.get_mem _, rfl⟩))
  · rintro ⟨I, hI, hP⟩
    refine ⟨Finset.univ.val.map fun i => (I i).val.map f, by simp, by simpa using hP, ?_⟩
    have h := Finset.disjiUnion_val Finset.univ I (fun i _ j _ hij => hI i j hij)
    have h2 : (Finset.univ.val.map fun i => (I i).val.map f).sum =
        ((Finset.univ.disjiUnion I fun i _ j _ hij => hI i j hij).val).map f := by
      rw [h, Multiset.map_bind]; rfl
    rw [h2]
    exact Multiset.map_le_map (Finset.val_le_iff.2 (Finset.subset_univ _))

theorem hasDisjoint_zero (P : Multiset G → Prop) (S : Multiset G) : HasDisjoint P 0 S :=
  ⟨0, rfl, by simp, by simp⟩

theorem hasDisjoint_one (P : Multiset G → Prop) (S : Multiset G) :
    HasDisjoint P 1 S ↔ ∃ T ≤ S, P T := by
  constructor
  · rintro ⟨F, hF, hP, hS⟩
    obtain ⟨T, rfl⟩ := Multiset.card_eq_one.1 hF
    exact ⟨T, by simpa using hS, hP T (by simp)⟩
  · rintro ⟨T, hT, hP⟩
    exact ⟨{T}, by simp, by simpa using hP, by simpa using hT⟩

theorem hasDisjoint_succ [DecidableEq G] (P : Multiset G → Prop) (k : ℕ) (S : Multiset G) :
    HasDisjoint P (k + 1) S ↔ ∃ T ≤ S, P T ∧ HasDisjoint P k (S - T) := by
  constructor
  · rintro ⟨F, hF, hP, hS⟩
    obtain ⟨T, F, rfl⟩ : ∃ T F', F = T ::ₘ F' := by
      obtain ⟨T, hT⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < F.card)
      exact ⟨T, Multiset.exists_cons_of_mem hT⟩
    rw [Multiset.sum_cons] at hS
    refine ⟨T, (Multiset.le_add_right _ _).trans hS, hP T (Multiset.mem_cons_self _ _), F,
      by simpa using hF, fun U hU => hP U (Multiset.mem_cons_of_mem hU), ?_⟩
    exact le_tsub_of_add_le_left hS
  · rintro ⟨T, hT, hPT, F, hF, hP, hS⟩
    refine ⟨T ::ₘ F, by simp [hF], ?_, ?_⟩
    · intro U hU
      rcases Multiset.mem_cons.1 hU with rfl | hU
      exacts [hPT, hP U hU]
    · rw [Multiset.sum_cons]
      exact (add_le_add_right hS T).trans (add_tsub_cancel_of_le hT).le

theorem hasDisjoint_mono {P P' : Multiset G → Prop} (h : ∀ T, P T → P' T) {k : ℕ}
    {S : Multiset G} (hS : HasDisjoint P k S) : HasDisjoint P' k S := by
  obtain ⟨F, hF, hP, hle⟩ := hS
  exact ⟨F, hF, fun T hT => h T (hP T hT), hle⟩

theorem hasDisjoint_of_le {P : Multiset G → Prop} {j k : ℕ} {S : Multiset G}
    (hjk : j ≤ k) (h : HasDisjoint P k S) : HasDisjoint P j S := by
  obtain ⟨F, rfl, hP, hle⟩ := h
  induction F using Quotient.inductionOn with
  | h l =>
    have hl : ((l.take j : List _) : Multiset (Multiset G)) + (l.drop j : List _) = l := by
      rw [Multiset.coe_add, List.take_append_drop]
    rw [Multiset.quot_mk_to_coe, ← hl, Multiset.sum_add] at hle
    exact ⟨(l.take j : List _), by simpa using hjk, fun T hT => hP T (List.mem_of_mem_take hT),
      (Multiset.le_add_right _ _).trans hle⟩

/-- If every member of a family of `k` disjoint subsequences of `S` has weight at least `c`, then
`S` has weight at least `k * c`. -/
theorem mul_le_weight {P : Multiset G → Prop} {k c : ℕ} {S : Multiset G} (w : G → ℕ)
    (h : HasDisjoint P k S) (hP : ∀ T ≤ S, P T → c ≤ (T.map w).sum) : k * c ≤ (S.map w).sum := by
  obtain ⟨F, rfl, hF, hS⟩ := h
  have hle : ∀ T ∈ F, T ≤ S := fun T hT => (Multiset.single_le_sum (by simp) T hT).trans hS
  have key : F.card * c ≤ (F.sum.map w).sum := by
    clear hS
    induction F using Multiset.induction_on with
    | empty => simp
    | cons T F ih =>
      rw [Multiset.card_cons, Multiset.sum_cons, Multiset.map_add, Multiset.sum_add, add_mul,
        one_mul, add_comm]
      exact add_le_add (hP T (hle T (by simp)) (hF T (by simp)))
        (ih (fun U hU => hF U (Multiset.mem_cons_of_mem hU))
          fun U hU => hle U (Multiset.mem_cons_of_mem hU))
  refine key.trans ?_
  obtain ⟨R, rfl⟩ := Multiset.le_iff_exists_add.1 hS
  rw [Multiset.map_add, Multiset.sum_add]
  exact Nat.le_add_right _ _

/-- Repeated terms: four copies of a reflection contain two disjoint product-one subsequences,
which are equal as sequences; three copies do not. -/
example : HasDisjoint IsProductOne 2 (Multiset.replicate 4 (sr 0 : DihedralGroup 3)) ∧
    ¬ HasDisjoint IsProductOne 2 (Multiset.replicate 3 (sr 0 : DihedralGroup 3)) := by
  constructor
  · refine ⟨{{sr 0, sr 0}, {sr 0, sr 0}}, rfl, ?_, by decide⟩
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, or_self,
      forall_eq]
    exact (isProductOne_coe [sr 0, sr 0]).2 (by decide)
  · intro h
    have := mul_le_weight (c := 2) (fun _ => 1) h fun T hT h1 => by
      have h2 := dvd_card_of_le_replicate hT h1
      rw [orderOf_sr] at h2
      rw [Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one]
      exact Nat.le_of_dvd h2.2 h2.1
    simp at this

end Disjoint

/-! ## Blocks -/

section Blocks

variable {G : Type*} [Group G]

/-- "For trivial `A` the `A`-blocks are the product-one sequences." -/
example (B : Multiset G) : IsBlock ⊥ B ↔ IsProductOne B := by
  simp [IsBlock, IsProductOne]

theorem exists_lift {G H : Type*} (f : G → H) : ∀ (l' : List H) (S : Multiset G),
    S.map f = l' → ∃ l : List G, (l : Multiset G) = S ∧ l.map f = l'
  | [], S, h => ⟨[], by simpa [eq_comm] using h, rfl⟩
  | b :: l', S, h => by
    classical
    rw [← Multiset.cons_coe] at h
    obtain ⟨a, ha, hab, hS⟩ := (Multiset.map_eq_cons _ _ _ _).2 h
    obtain ⟨l, hl, rfl⟩ := exists_lift f l' _ hS
    exact ⟨a :: l, by rw [← Multiset.cons_coe, hl, Multiset.cons_erase ha], by
      rw [List.map_cons, hab]⟩

/-- "If `A` is normal, `B` is an `A`-block if and only if its image in `G/A` is product-one." -/
theorem isBlock_iff_map (A : Subgroup G) [A.Normal] (B : Multiset G) :
    IsBlock A B ↔ IsProductOne (B.map (QuotientGroup.mk' A)) := by
  constructor
  · rintro ⟨h0, _, ⟨l, rfl, rfl⟩, ha⟩
    refine ⟨by simpa using h0, l.map (QuotientGroup.mk' A), by simp, ?_⟩
    rw [← map_list_prod]
    exact (QuotientGroup.eq_one_iff _).2 ha
  · rintro ⟨h0, l', hl', h1⟩
    obtain ⟨l, rfl, rfl⟩ := exists_lift _ l' B hl'.symm
    refine ⟨by simpa using h0, l.prod, ⟨l, rfl, rfl⟩, ?_⟩
    rw [← map_list_prod] at h1
    exact (QuotientGroup.eq_one_iff _).1 h1

end Blocks

/-! ## Partial products and `Ω(V)` -/

section PartialProducts

/-- `𝒫(v₁ ⋯ v_ℓ) = {1, v₁, …, v₁ ⋯ v_{ℓ-1}}`: the element `1` and the products of the first `i`
terms, for `i < ℓ`. -/
theorem mem_partialProds {G : Type*} [Monoid G] [DecidableEq G] (l : List G) (g : G) :
    g ∈ partialProds l ↔ g = 1 ∨ ∃ i < l.length, (l.take i).prod = g := by
  simp only [partialProds, List.mem_toFinset, List.mem_map, List.mem_inits]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases l.eq_nil_or_concat with rfl | ⟨l, a, rfl⟩
    · left
      have : p = [] := by simpa using hp
      simp [this]
    · right
      have hp' : p <+: l := by simpa using hp
      refine ⟨p.length, by simpa using Nat.lt_succ_of_le hp'.length_le, ?_⟩
      rw [List.concat_eq_append, List.take_append_of_le_length hp'.length_le,
        ← List.prefix_iff_eq_take.1 hp']
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨[], List.nil_prefix, rfl⟩
    · refine ⟨l.take i, ?_, rfl⟩
      rw [List.dropLast_eq_take]
      exact List.take_prefix_take_left (by omega)

example : partialSums ([1, 2, 3] : List (ZMod 6)) = {0, 1, 3} := by decide
/-- The total sum `3` is excluded. -/
example : partialSums ([1, 2] : List (ZMod 6)) = {0, 1} := by decide
/-- The order matters. -/
example : partialSums ([3, 1, 2] : List (ZMod 6)) = {0, 3, 4} := by decide
/-- A zero-sum sequence which is not minimal has repeated partial sums. -/
example : partialSums ([2, 4, 1, 5] : List (ZMod 6)) = {0, 1, 2} := by decide
/-- One term, and the empty sequence. -/
example : partialSums ([5] : List (ZMod 6)) = {0} ∧ partialSums ([] : List (ZMod 6)) = {0} := by
  decide

variable {G : Type*} [Group G] (N : Subgroup G) [N.Normal]

/-- `Ω(V)` consists of the automorphisms `w ↦ w^b = b⁻¹wb`, `b` a proper partial product of `V`. -/
theorem mem_Omega [DecidableEq G] (V : List G) (φ : MulAut N) :
    φ ∈ Omega N V ↔ ∃ b ∈ partialProds V, ∀ w : N, ((φ w : N) : G) = b⁻¹ * w * b := by
  simp only [Omega, Set.mem_ofPred_eq, partialProds, List.mem_toFinset, List.mem_map,
    List.mem_inits]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.prod, ⟨p, hp, rfl⟩, fun w => by simp⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, h⟩
    refine ⟨p, hp, ?_⟩
    ext w
    rw [h w]; simp

/-- The convention of the module docstring of `PartialProducts.lean`: the paper's `Ω(W)Ω(Z)⁻¹`, for
automorphisms acting on the right, is `(Omega N Z)⁻¹ * Omega N W`, and consists of the
automorphisms `w ↦ w^{b a⁻¹}`. -/
theorem mem_inv_Omega_mul_Omega [DecidableEq G] (Z W : List G) (φ : MulAut N) :
    φ ∈ (Omega N Z)⁻¹ * Omega N W ↔ ∃ a ∈ partialProds Z, ∃ b ∈ partialProds W,
      ∀ w : N, ((φ w : N) : G) = (b * a⁻¹)⁻¹ * w * (b * a⁻¹) := by
  simp only [Omega, Set.mem_mul, Set.mem_inv, Set.mem_ofPred_eq, partialProds, List.mem_toFinset,
    List.mem_map, List.mem_inits]
  constructor
  · rintro ⟨ψ, ⟨p, hp, hψ⟩, χ, ⟨p', hp', rfl⟩, rfl⟩
    refine ⟨p.prod, ⟨p, hp, rfl⟩, p'.prod, ⟨p', hp', rfl⟩, fun w => ?_⟩
    obtain rfl : ψ = MulAut.conjNormal p.prod := by
      rw [← inv_inv ψ, hψ, map_inv, inv_inv]
    simp [mul_assoc]
  · rintro ⟨_, ⟨p, hp, rfl⟩, _, ⟨p', hp', rfl⟩, h⟩
    refine ⟨MulAut.conjNormal p.prod, ⟨p, hp, by simp⟩, MulAut.conjNormal p'.prod⁻¹,
      ⟨p', hp', rfl⟩, ?_⟩
    ext w
    rw [h w]; simp [mul_assoc]

/-- `lem:block-insertion`, part (1), for one inserted block. With this convention, and with no
commutativity assumption, `w^{Ω(W)Ω(Z)⁻¹} u` consists of products of the sequence `Z ⬝ W`. -/
theorem insertion_mem_prodSet (Z W : List G) (w : N) (hw : W.prod = w) (φ : MulAut N)
    (hφ : φ ∈ (Omega N Z)⁻¹ * Omega N W) :
    ((φ w : N) : G) * Z.prod ∈ prodSet ((Z : Multiset G) + (W : Multiset G)) := by
  classical
  obtain ⟨a, ha, b, hb, h⟩ := (mem_inv_Omega_mul_Omega N Z W φ).1 hφ
  simp only [partialProds, List.mem_toFinset, List.mem_map, List.mem_inits] at ha hb
  obtain ⟨p, hp, rfl⟩ := ha
  obtain ⟨p', hp', rfl⟩ := hb
  obtain ⟨Z', hZ⟩ := hp.trans (List.dropLast_prefix Z)
  obtain ⟨W', hW⟩ := hp'.trans (List.dropLast_prefix W)
  refine ⟨p ++ (W' ++ p') ++ Z', ?_, ?_⟩
  · rw [← hZ, ← hW]
    simp only [← Multiset.coe_add]
    abel
  · rw [h w, ← hw, ← hW, ← hZ]
    simp only [List.prod_append]
    group

/-- In the dihedral group of order 6, `Ω(s₀ s₁)` consists of the identity and of the conjugation
by `s₀`. -/
example (N : Subgroup (DihedralGroup 3)) [N.Normal] (φ : MulAut N) :
    φ ∈ Omega N [sr 0, sr 1] ↔
      (∀ w : N, ((φ w : N) : DihedralGroup 3) = w) ∨
        ∀ w : N, ((φ w : N) : DihedralGroup 3) = sr 0 * (w : DihedralGroup 3) * sr 0 := by
  rw [mem_Omega]
  have : partialProds ([sr 0, sr 1] : List (DihedralGroup 3)) = {1, sr 0} := by decide
  simp only [this, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
    inv_one, one_mul, mul_one, inv_sr]

end PartialProducts

/-! ## Insertion configurations -/

section Insertion

/-- The configuration `(1^{[4]}; 1 3, 1 3)` over `ℤ/4` used in the proof of
`thm:prime-kernel-short-extraction-general`: weight and length are both `8`. -/
example : insertionWeight ([1, 1, 1, 1] : List (ZMod 4)) [[1, 3], [1, 3]] = 8 ∧
    insertionLength ([1, 1, 1, 1] : List (ZMod 4)) [[1, 3], [1, 3]] = 8 := by decide

/-- The second family of `thm:phase-lemma`, for `M = 6`: in `1^{[4]} 3 5` the weight is `M - 1`. -/
example : insertionWeight ([1, 1, 1, 3] : List (ZMod 6)) [[1, 5]] = 5 ∧
    insertionWeight ([1, 5] : List (ZMod 6)) [[1, 1, 1, 3]] = 5 := by decide

/-- The weight is defined by differences and not by sums: for `Z = W = 1 2 4` over `ℤ/7`, with
`𝒫 = {0, 1, 3}`, the seven elements of `ℤ/7` are differences, while `5` is not a sum. -/
example : insertionWeight ([1, 2, 4] : List (ZMod 7)) [[1, 2, 4]] = 7 ∧
    (partialSums ([1, 2, 4] : List (ZMod 7)) +
      partialSums ([1, 2, 4] : List (ZMod 7))).card = 6 := by
  decide

/-- `𝒫(Z) - 𝒫(W)` is the set of the differences, not the set-theoretic difference. -/
example : partialSums ([1, 1, 4] : List (ZMod 6)) - partialSums ([3, 3] : List (ZMod 6)) =
    {0, 1, 2, 3, 4, 5} := by decide

/-- **An insertion configuration in `V`, for all parameters**: ordered, non-empty, zero-sum
sequences `Z; W₁, …, W_ℓ` which, put one after the other, form a subsequence of `V`. This is what
"pairwise disjoint subsequences of `V`" means in `def:insertion-configuration`. -/
theorem isInsertionConfiguration_iff {A : Type*} [AddCommGroup A] (V : Multiset A) (Z : List A)
    (W : List (List A)) :
    IsInsertionConfiguration V Z W ↔ Z ≠ [] ∧ Z.sum = 0 ∧ (∀ w ∈ W, w ≠ [] ∧ w.sum = 0) ∧
      ((Z ++ W.flatten : List A) : Multiset A) ≤ V := by
  have key : ∀ W : List (List A),
      ((W.flatten : List A) : Multiset A) =
        (W.flatMap fun w : List A => [(w : Multiset A)]).sum := by
    intro W
    induction W with
    | nil => rfl
    | cons w W ih =>
      rw [List.flatten_cons, ← Multiset.coe_add, ih, List.flatMap_cons, List.sum_append,
        List.sum_singleton]
  rw [← Multiset.coe_add, key]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, fun w hw => ⟨h3 w hw, h4 w hw⟩, by simpa [List.map_eq_flatMap] using h5⟩
  · rintro ⟨h1, h2, h3, h5⟩
    exact ⟨h1, h2, fun w hw => (h3 w hw).1, fun w hw => (h3 w hw).2, by
      simpa [List.map_eq_flatMap] using h5⟩

/-- The members of a configuration are disjoint: the first example is a configuration in
`1^{[6]} 3^{[2]}`, and not in `1^{[5]} 3^{[2]}`. -/
example : IsInsertionConfiguration ({1, 1, 1, 1, 1, 1, 3, 3} : Multiset (ZMod 4))
      [1, 1, 1, 1] [[1, 3], [1, 3]] ∧
    ¬ IsInsertionConfiguration ({1, 1, 1, 1, 1, 3, 3} : Multiset (ZMod 4))
      [1, 1, 1, 1] [[1, 3], [1, 3]] :=
  ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, fun h => absurd h.le (by decide)⟩

/-- `ℓ = 0` is allowed, with weight `0`. No member may be empty, and all are zero-sum. -/
example : IsInsertionConfiguration ({0} : Multiset (ZMod 4)) [0] [] ∧
    insertionWeight ([0] : List (ZMod 4)) [] = 0 ∧
    ¬ IsInsertionConfiguration ({0} : Multiset (ZMod 4)) [] [] ∧
    ¬ IsInsertionConfiguration ({0} : Multiset (ZMod 4)) [0] [[]] ∧
    ¬ IsInsertionConfiguration ({0, 1} : Multiset (ZMod 4)) [1] [[0]] ∧
    ¬ IsInsertionConfiguration ({0, 1} : Multiset (ZMod 4)) [0] [[1]] :=
  ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, rfl, fun h => h.head_ne_nil rfl,
    fun h => h.ne_nil [] (by simp) rfl, fun h => absurd h.head_sum (by decide),
    fun h => absurd (h.sum_eq_zero [1] (by simp)) (by decide)⟩

end Insertion

/-! ## The presented group -/

section Presentation

variable {m n : ℕ} {lam : ℤ}

/-- Left multiplication by `x` on the elements `x^i y^j`. -/
def permX (m n : ℕ) : Equiv.Perm (ZMod m × ZMod n) where
  toFun p := (1 + p.1, p.2)
  invFun p := (-1 + p.1, p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- Left multiplication by `y` on the elements `x^i y^j`: `y x^i y^j = x^i y^{λ^i + j}`. -/
def permY (m n : ℕ) (lam : ℤ) : Equiv.Perm (ZMod m × ZMod n) where
  toFun p := (p.1, (lam : ZMod n) ^ p.1.val + p.2)
  invFun p := (p.1, -(lam : ZMod n) ^ p.1.val + p.2)
  left_inv p := by simp
  right_inv p := by simp

theorem permX_zpow (z : ℤ) (p : ZMod m × ZMod n) : (permX m n ^ z) p = (z + p.1, p.2) := by
  induction z generalizing p with
  | zero => simp
  | succ k ih => rw [zpow_add_one, Equiv.Perm.mul_apply, ih]; simp [permX]; ring
  | pred k ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
    have : (permX m n)⁻¹ p = (-1 + p.1, p.2) := rfl
    rw [this]; simp; ring

theorem permY_zpow (z : ℤ) (p : ZMod m × ZMod n) :
    (permY m n lam ^ z) p = (p.1, z * (lam : ZMod n) ^ p.1.val + p.2) := by
  induction z generalizing p with
  | zero => simp
  | succ k ih => rw [zpow_add_one, Equiv.Perm.mul_apply, ih]; simp [permY]; ring
  | pred k ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
    have : (permY m n lam)⁻¹ p = (p.1, -(lam : ZMod n) ^ p.1.val + p.2) := rfl
    rw [this]; simp; ring

theorem lam_pow_val (hm : 0 < m) (hlam : lam ^ m ≡ 1 [ZMOD n]) (i : ZMod m) :
    (lam : ZMod n) ^ (1 + i).val = lam * (lam : ZMod n) ^ i.val := by
  have : NeZero m := ⟨hm.ne'⟩
  have h1 : (lam : ZMod n) ^ m = 1 := by
    have := (ZMod.intCast_eq_intCast_iff _ _ _).2 hlam
    simpa using this
  rw [ZMod.val_add, ← pow_eq_pow_mod _ h1, pow_add, ZMod.val_one_eq_one_mod,
    ← pow_eq_pow_mod _ h1, pow_one]

/-- The regular representation of the presented group on the `m * n` symbols `x^i y^j`. -/
noncomputable def regular (hm : 0 < m) (hlam : lam ^ m ≡ 1 [ZMOD n]) :
    MetacyclicGroup m n lam →* Equiv.Perm (ZMod m × ZMod n) :=
  PresentedGroup.toGroup (f := ![permX m n, permY m n lam]) (by
    intro r hr
    simp only [metacyclicRels, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl
    · ext1 p
      have := permX_zpow (m := m) (n := n) m p
      simpa using this
    · ext1 p
      have := permY_zpow (m := m) (n := n) (lam := lam) n p
      simpa using this
    · simp only [map_mul, map_inv, map_zpow, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rw [mul_inv_eq_one, mul_assoc, inv_mul_eq_iff_eq_mul]
      ext1 p
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, permY_zpow]
      simp [permX, permY, lam_pow_val hm hlam])

theorem regular_x (hm : 0 < m) (hlam : lam ^ m ≡ 1 [ZMOD n]) :
    regular hm hlam (PresentedGroup.of 0) = permX m n := by simp [regular]

theorem regular_y (hm : 0 < m) (hlam : lam ^ m ≡ 1 [ZMOD n]) :
    regular hm hlam (PresentedGroup.of 1) = permY m n lam := by simp [regular]

/-- **The presented group is the split metacyclic group of the paper**, for all `m, n ≥ 1` and all
`λ` with `λ^m ≡ 1 (mod n)`: the generators have orders exactly `m` and `n`, they satisfy
`x⁻¹yx = y^λ`, and `⟨y⟩ ∩ ⟨x⟩ = 1`. -/
theorem isSplitMetacyclic_presented (hm : 0 < m) (hn : 0 < n) (hlam : lam ^ m ≡ 1 [ZMOD n]) :
    IsSplitMetacyclic m n lam (PresentedGroup.of 0 : MetacyclicGroup m n lam)
      (PresentedGroup.of 1) := by
  have : NeZero m := ⟨hm.ne'⟩
  set x : MetacyclicGroup m n lam := PresentedGroup.of 0 with hx
  set y : MetacyclicGroup m n lam := PresentedGroup.of 1 with hy
  have rel : ∀ r ∈ metacyclicRels m n lam, PresentedGroup.mk (metacyclicRels m n lam) r = 1 :=
    fun r hr => PresentedGroup.one_of_mem hr
  have hxm : x ^ m = 1 := by
    have h := rel (FreeGroup.of 0 ^ m) (by simp [metacyclicRels])
    rwa [map_pow] at h
  have hyn : y ^ n = 1 := by
    have h := rel (FreeGroup.of 1 ^ n) (by simp [metacyclicRels])
    rwa [map_pow] at h
  have hxy : x⁻¹ * y * x = y ^ lam := by
    have := rel ((FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1 ^ lam)⁻¹)
      (by simp [metacyclicRels])
    rwa [map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul, map_inv, map_zpow] at this
  have hX : ∀ z : ℤ, regular hm hlam (x ^ z) (0, 0) = ((z : ZMod m), 0) := fun z => by
    rw [map_zpow, hx, regular_x, permX_zpow]; simp
  have hY : ∀ z : ℤ, regular hm hlam (y ^ z) (0, 0) = (0, (z : ZMod n)) := fun z => by
    rw [map_zpow, hy, regular_y, permY_zpow]; simp
  have hox : orderOf x = m := by
    refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hxm) ?_
    have h := hX (orderOf x)
    rw [zpow_natCast, pow_orderOf_eq_one, map_one] at h
    have h' := congrArg Prod.fst h
    simp only [Equiv.Perm.coe_one, id_eq, Int.cast_natCast] at h'
    exact (ZMod.natCast_eq_zero_iff _ _).1 h'.symm
  have hoy : orderOf y = n := by
    refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hyn) ?_
    have h := hY (orderOf y)
    rw [zpow_natCast, pow_orderOf_eq_one, map_one] at h
    have h' := congrArg Prod.snd h
    simp only [Equiv.Perm.coe_one, id_eq, Int.cast_natCast] at h'
    exact (ZMod.natCast_eq_zero_iff _ _).1 h'.symm
  refine ⟨hm, hn, hox, hoy, hxy, ?_, ?_⟩
  · rw [eq_bot_iff]
    rintro g ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩
    have h := (hX b).symm.trans ((congrArg (fun g => regular hm hlam g (0, 0)) hb).trans (hY a))
    have h' : (a : ZMod n) = 0 := (congrArg Prod.snd h).symm
    have h'' : (orderOf y : ℤ) ∣ a := by
      rw [hoy]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h'
    exact Subgroup.mem_bot.2 (orderOf_dvd_iff_zpow_eq_one.1 h'')
  · rw [eq_top_iff, ← PresentedGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Subgroup.mem_sup_right (Subgroup.mem_zpowers x)
    · exact Subgroup.mem_sup_left (Subgroup.mem_zpowers y)

end Presentation

/-! ## The internal description -/

section Internal

variable {G : Type*} [Group G] {m n : ℕ} {lam : ℤ} {x y : G}

theorem conj_pow (h : x⁻¹ * y * x = y ^ lam) (i : ℕ) (j : ℤ) :
    (x ^ i)⁻¹ * y ^ j * x ^ i = y ^ (lam ^ i * j) := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    have h1 : x⁻¹ * y ^ j * x = y ^ (lam * j) := by
      have := conj_zpow (i := j) (a := x⁻¹) (b := y)
      rw [inv_inv] at this
      rw [← this, h, ← zpow_mul]
    calc (x ^ (i + 1))⁻¹ * y ^ j * x ^ (i + 1)
        = (x ^ i)⁻¹ * (x⁻¹ * y ^ j * x) * x ^ i := by rw [pow_succ']; group
      _ = y ^ (lam ^ (i + 1) * j) := by rw [h1, ih]; ring_nf

/-- The condition `λ^m ≡ 1 (mod n)` is not a field of `IsSplitMetacyclic`: it follows. -/
theorem lam_modEq (h : IsSplitMetacyclic m n lam x y) : lam ^ m ≡ 1 [ZMOD n] := by
  have h1 := conj_pow h.conj_y m 1
  have hx : x ^ m = 1 := by rw [← h.orderOf_x]; exact pow_orderOf_eq_one x
  rw [hx, inv_one, one_mul, mul_one, mul_one, zpow_eq_zpow_iff_modEq, h.orderOf_y] at h1
  exact h1.symm

/-- **`orderOf λ` measures faithfulness.** Let `⟨z⟩` be normalised by `x`, with `x⁻¹zx = z^λ`. Then
`⟨x⟩` acts faithfully on `⟨z⟩`, in the form used in the internal versions of the theorems, if and
only if the order of `λ` in `ℤ/|z|` is the order of `x`. For `z = y` this is the hypothesis of
Theorem 1.1, for `z` of prime order that of Theorem 1.2. No coprimality is involved. -/
theorem faithful_iff {z : G} (hx : IsOfFinOrder x) (hz : x⁻¹ * z * x = z ^ lam) :
    (∀ c ∈ Subgroup.zpowers x, (∀ a ∈ Subgroup.zpowers z, c⁻¹ * a * c = a) → c = 1) ↔
      orderOf (lam : ZMod (orderOf z)) = orderOf x := by
  have key : ∀ i : ℕ, (∀ a ∈ Subgroup.zpowers z, (x ^ i)⁻¹ * a * x ^ i = a) ↔
      (lam : ZMod (orderOf z)) ^ i = 1 := by
    intro i
    constructor
    · intro H
      have h1 := H (z ^ (1 : ℤ)) ⟨1, rfl⟩
      rw [conj_pow hz, zpow_eq_zpow_iff_modEq] at h1
      simpa using (ZMod.intCast_eq_intCast_iff _ _ _).2 h1
    · rintro H _ ⟨j, rfl⟩
      change (x ^ i)⁻¹ * z ^ j * x ^ i = z ^ j
      rw [conj_pow hz, zpow_eq_zpow_iff_modEq, ← ZMod.intCast_eq_intCast_iff]
      push_cast
      rw [H, one_mul]
  constructor
  · intro H
    refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ?_) ?_
    · rw [← key, pow_orderOf_eq_one]; simp
    · exact orderOf_dvd_of_pow_eq_one (H _ ⟨orderOf (lam : ZMod (orderOf z)), by simp⟩
        ((key _).2 (pow_orderOf_eq_one _)))
  · intro H c hc hca
    obtain ⟨i, rfl⟩ := hx.mem_powers_iff_mem_zpowers.2 hc
    simp only at hca ⊢
    rw [key, ← orderOf_dvd_iff_pow_eq_one, H] at hca
    exact orderOf_dvd_iff_pow_eq_one.1 hca

theorem isOfFinOrder_x (h : IsSplitMetacyclic m n lam x y) : IsOfFinOrder x :=
  orderOf_pos_iff.1 (h.orderOf_x ▸ h.pos_left)

theorem normal_zpowers (h : IsSplitMetacyclic m n lam x y) : (Subgroup.zpowers y).Normal := by
  have hfin : Finite (Subgroup.zpowers y) :=
    Nat.finite_of_card_ne_zero (by rw [Nat.card_zpowers, h.orderOf_y]; exact h.pos_right.ne')
  rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff, ← h.sup_eq_top, sup_le_iff]
  refine ⟨Subgroup.le_normalizer, ?_⟩
  rw [Subgroup.zpowers_le, ← inv_mem_iff]
  refine Subgroup.mem_normalizer_fintype (S := (Subgroup.zpowers y : Set G)) ?_
  rintro _ ⟨j, rfl⟩
  have := conj_pow h.conj_y 1 j
  rw [pow_one, pow_one] at this
  rw [inv_inv]
  exact ⟨lam * j, this.symm⟩

theorem isComplement' (h : IsSplitMetacyclic m n lam x y) :
    (Subgroup.zpowers y).IsComplement' (Subgroup.zpowers x) := by
  have := normal_zpowers h
  refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ (disjoint_iff.2 h.inf_eq_bot) ?_
  rw [← Subgroup.normal_mul, h.sup_eq_top, Subgroup.coe_top]

theorem card_eq (h : IsSplitMetacyclic m n lam x y) : Nat.card G = m * n := by
  rw [← (isComplement' h).card_mul_card, Nat.card_zpowers, Nat.card_zpowers, h.orderOf_x,
    h.orderOf_y, mul_comm]

/-- `IsSplitMetacyclic m n lam x y` determines `G` up to isomorphism: it is the presented group,
with `x` and `y` as generators. -/
theorem exists_mulEquiv (h : IsSplitMetacyclic m n lam x y) :
    ∃ e : MetacyclicGroup m n lam ≃* G, e (PresentedGroup.of 0) = x ∧
      e (PresentedGroup.of 1) = y := by
  have hP := isSplitMetacyclic_presented h.pos_left h.pos_right (lam_modEq h)
  have hx : x ^ m = 1 := by rw [← h.orderOf_x]; exact pow_orderOf_eq_one x
  have hy : y ^ n = 1 := by rw [← h.orderOf_y]; exact pow_orderOf_eq_one y
  let φ : MetacyclicGroup m n lam →* G := PresentedGroup.toGroup (f := ![x, y]) (by
    intro r hr
    simp only [metacyclicRels, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl <;> simp [hx, hy, h.conj_y])
  have h0 : φ (PresentedGroup.of 0) = x := by simp [φ]
  have h1 : φ (PresentedGroup.of 1) = y := by simp [φ]
  have hsurj : Function.Surjective φ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← h.sup_eq_top, sup_le_iff, Subgroup.zpowers_le,
      Subgroup.zpowers_le]
    exact ⟨⟨_, h1⟩, ⟨_, h0⟩⟩
  have hpos : 0 < m * n := Nat.mul_pos h.pos_left h.pos_right
  have : Finite (MetacyclicGroup m n lam) :=
    Nat.finite_of_card_ne_zero (by rw [card_eq hP]; exact hpos.ne')
  have hbij : Function.Bijective φ :=
    (Nat.bijective_iff_surjective_and_card _).2 ⟨hsurj, by rw [card_eq hP, card_eq h]⟩
  exact ⟨MulEquiv.ofBijective φ hbij, h0, h1⟩

/-- The groups of the internal versions of the theorems are split metacyclic. -/
theorem exists_isSplitMetacyclic [Finite G] (N C : Subgroup G) [N.Normal] [IsCyclic N]
    [IsCyclic C] (hNC : N.IsComplement' C) :
    ∃ (x y : G) (lam : ℤ), Subgroup.zpowers y = N ∧ Subgroup.zpowers x = C ∧
      IsSplitMetacyclic (Nat.card C) (Nat.card N) lam x y := by
  obtain ⟨y, rfl⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq N).1 inferInstance
  obtain ⟨x, rfl⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq C).1 inferInstance
  obtain ⟨lam, hlam⟩ : x⁻¹ * y * x ∈ Subgroup.zpowers y := by
    have h : (Subgroup.zpowers y).Normal := inferInstance
    simpa using h.conj_mem y (Subgroup.mem_zpowers y) x⁻¹
  exact ⟨x, y, lam, rfl, rfl, Nat.card_pos, Nat.card_pos, (Nat.card_zpowers x).symm,
    (Nat.card_zpowers y).symm, hlam.symm, hNC.disjoint.eq_bot, hNC.sup_eq_top⟩

/-- The statement of `Davenport.card_metacyclicGroup`. -/
theorem card_presented (hm : 0 < m) (hn : 0 < n) (hlam : lam ^ m ≡ 1 [ZMOD n]) :
    Nat.card (MetacyclicGroup m n lam) = m * n :=
  card_eq (isSplitMetacyclic_presented hm hn hlam)

/-- The dihedral group of order `2n`, for every `n ≥ 1`: `λ = -1`. For even `n` the orders `2` and
`n` are not coprime. -/
theorem isSplitMetacyclic_dihedral {n : ℕ} (hn : 0 < n) :
    IsSplitMetacyclic 2 n (-1) (sr 0 : DihedralGroup n) (r 1) where
  pos_left := two_pos
  pos_right := hn
  orderOf_x := orderOf_sr 0
  orderOf_y := orderOf_r_one
  conj_y := by simp
  inf_eq_bot := by
    rw [eq_bot_iff]
    rintro _ ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩
    have hsq : (sr 0 : DihedralGroup n) ^ (2 : ℤ) = 1 := by
      rw [zpow_two, sr_mul_self]
    obtain ⟨c, rfl | rfl⟩ := Int.even_or_odd' b
    · have : (sr 0 : DihedralGroup n) ^ (2 * c) = 1 := by rw [zpow_mul, hsq, one_zpow]
      exact Subgroup.mem_bot.2 (hb.symm.trans this)
    · have : (sr 0 : DihedralGroup n) ^ (2 * c + 1) = sr 0 := by
        rw [zpow_add, zpow_mul, hsq, one_zpow, one_mul, zpow_one]
      have h : (sr 0 : DihedralGroup n) = r 1 ^ a := this.symm.trans hb
      rw [r_one_zpow] at h
      exact absurd h (by simp)
  sup_eq_top := by
    rw [eq_top_iff]
    rintro (i | i) -
    · refine Subgroup.mem_sup_left ⟨(i.cast : ℤ), ?_⟩
      change (r 1 : DihedralGroup n) ^ (i.cast : ℤ) = r i
      rw [r_one_zpow, ZMod.intCast_zmod_cast]
    · have h1 : (r i : DihedralGroup n) ∈ Subgroup.zpowers (r 1 : DihedralGroup n) :=
        ⟨(i.cast : ℤ), by
          change (r 1 : DihedralGroup n) ^ (i.cast : ℤ) = r i
          rw [r_one_zpow, ZMod.intCast_zmod_cast]⟩
      have : (sr i : DihedralGroup n) = sr 0 * r i := by simp
      rw [this]
      exact mul_mem (Subgroup.mem_sup_right (Subgroup.mem_zpowers _)) (Subgroup.mem_sup_left h1)

/-- Order 6, faithful action. A wrong exponent is refused. -/
example : IsSplitMetacyclic 2 3 (-1) (sr 0 : DihedralGroup 3) (r 1) ∧
    orderOf ((-1 : ℤ) : ZMod 3) = 2 ∧
    ¬ IsSplitMetacyclic 2 3 1 (sr 0 : DihedralGroup 3) (r 1) :=
  ⟨isSplitMetacyclic_dihedral (by norm_num), orderOf_eq_prime (by decide) (by decide),
    fun h => absurd h.conj_y (by decide)⟩

/-- Non-coprime orders: the dihedral group of order 8, faithful action. -/
example : IsSplitMetacyclic 2 4 (-1) (sr 0 : DihedralGroup 4) (r 1) ∧
    orderOf ((-1 : ℤ) : ZMod 4) = 2 ∧ ¬ Nat.Coprime 2 4 :=
  ⟨isSplitMetacyclic_dihedral (by norm_num), orderOf_eq_prime (by decide) (by decide), by decide⟩

/-- The convention is `x⁻¹yx = y^λ` and not `xyx⁻¹ = y^λ`: modulo `7`, `λ = 2` and `λ⁻¹ = 4`. The
statement names the two generators: for *some* `x` and `y` it would hold with both conventions. -/
example : Nat.card (MetacyclicGroup 3 7 2) = 21 ∧
    ∀ x y : MetacyclicGroup 3 7 2, x = PresentedGroup.of 0 → y = PresentedGroup.of 1 →
      x⁻¹ * y * x = y ^ 2 ∧ x * y * x⁻¹ = y ^ 4 ∧ y ^ 2 ≠ y ^ 4 := by
  have h := isSplitMetacyclic_presented (m := 3) (n := 7) (lam := 2) (by norm_num) (by norm_num)
    (by decide)
  have h2 := h.conj_y
  refine ⟨card_presented (by norm_num) (by norm_num) (by decide), ?_⟩
  rintro _ _ rfl rfl
  refine ⟨by exact_mod_cast h2, ?_, ?_⟩
  · have h7 : (PresentedGroup.of 1 : MetacyclicGroup 3 7 2) ^ 7 = 1 := by
      have := pow_orderOf_eq_one (PresentedGroup.of 1 : MetacyclicGroup 3 7 2)
      rwa [h.orderOf_y] at this
    have h3 := conj_pow h.conj_y 1 4
    have h4 : (PresentedGroup.of 1 : MetacyclicGroup 3 7 2) ^ 8 = PresentedGroup.of 1 := by
      rw [show 8 = 7 + 1 from rfl, pow_succ, h7, one_mul]
    norm_num at h3
    rw [h4] at h3
    rw [mul_inv_eq_iff_eq_mul]
    calc PresentedGroup.of 0 * PresentedGroup.of 1
        = PresentedGroup.of 0 * ((PresentedGroup.of 0)⁻¹ * PresentedGroup.of 1 ^ 4 *
            PresentedGroup.of 0 : MetacyclicGroup 3 7 2) := by rw [h3]
      _ = PresentedGroup.of 1 ^ 4 * PresentedGroup.of 0 := by group
  · intro h24
    have := pow_eq_pow_iff_modEq.1 h24
    rw [h.orderOf_y] at this
    exact absurd this (by decide)

/-- The example `G(6,14,3)` of the introduction satisfies the hypotheses of Theorem 1.2, with
`q = 7`; the orders `6` and `14` are not coprime. -/
example : (3 : ℤ) ^ 6 ≡ 1 [ZMOD (14 : ℕ)] ∧ (7 : ℕ).Prime ∧ 7 ∣ 14 ∧
    orderOf ((3 : ℤ) : ZMod 7) = 6 ∧ Nat.card (MetacyclicGroup 6 14 3) = 84 := by
  refine ⟨by decide, by norm_num, by norm_num, ?_,
    card_presented (by norm_num) (by norm_num) (by decide)⟩
  rw [orderOf_eq_iff (by norm_num)]
  decide

/-- `G(3,9,4)` satisfies the hypothesis of Theorem 1.1 and not that of Theorem 1.2. -/
example : (4 : ℤ) ^ 3 ≡ 1 [ZMOD (9 : ℕ)] ∧ orderOf ((4 : ℤ) : ZMod 9) = 3 ∧
    orderOf ((4 : ℤ) : ZMod 3) = 1 := by
  refine ⟨by decide, orderOf_eq_prime (by decide) (by decide), ?_⟩
  rw [orderOf_eq_one_iff]; decide

/-- The boundary `n = 1`: every integer has order `1`, so that the action is faithful only when
`m = 1`. If `λ` is not prime to `n`, its order is `0`, and the hypothesis `orderOf λ = m` fails. -/
example (lam : ℤ) : orderOf (lam : ZMod 1) = 1 ∧ orderOf ((2 : ℤ) : ZMod 4) = 0 := by
  refine ⟨orderOf_eq_one_iff.2 (Subsingleton.elim _ _), orderOf_eq_zero_iff'.2 fun k hk h => ?_⟩
  have h2 := congrArg (· * (2 : ZMod 4)) h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp only [pow_succ, mul_assoc, one_mul] at h2
  rw [show ((2 : ℤ) : ZMod 4) * 2 = 0 from by decide, mul_zero] at h2
  exact absurd h2 (by decide)

end Internal

/-! ## The invariants: no junk values -/

section NoJunk

/-- An ordered sequence of length at least `|G|` has a non-empty ordered subsequence, of length at
most `|G|`, with product `1`. -/
theorem exists_sublist_prod_eq_one {G : Type*} [Group G] [Finite G] (l : List G)
    (hl : Nat.card G ≤ l.length) :
    ∃ t : List G, t.Sublist l ∧ t ≠ [] ∧ t.length ≤ Nat.card G ∧ t.prod = 1 := by
  have := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card] at *
  obtain ⟨i, j, hij, h⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card G + 1) => (l.take i).prod) (by simp)
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm h.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (Fin.lt_def.1 hlt)
  have hj := j.isLt
  have hlen : ((l.drop i).take (d + 1)).length = d + 1 := by
    rw [List.length_take, List.length_drop]; omega
  refine ⟨(l.drop i).take (d + 1), (List.take_sublist _ _).trans (List.drop_sublist _ _),
    ?_, ?_, ?_⟩
  · intro h0
    rw [h0] at hlen
    simp at hlen
  · omega
  · have h1 : l.take j = l.take i ++ (l.drop i).take (d + 1) := by
      rw [hd, add_assoc, List.take_add]
    change (l.take i).prod = (l.take j).prod at h
    rw [h1, List.prod_append] at h
    exact mul_eq_left.1 h.symm

/-- A sequence of length at least `|G|` contains a product-one subsequence of length at most
`|G|`. -/
theorem exists_productOne_of_card_le {G : Type*} [Group G] [Finite G] (S : Multiset G)
    (hS : Nat.card G ≤ S.card) : ∃ T ≤ S, IsProductOne T ∧ T.card ≤ Nat.card G := by
  induction S using Quotient.inductionOn with
  | h l =>
    obtain ⟨t, ht, h0, hlen, h1⟩ := exists_sublist_prod_eq_one l hS
    exact ⟨t, Multiset.coe_le.2 ht.subperm, ⟨by simpa using h0, t, rfl, h1⟩, hlen⟩

/-- `D_ord(G)`, for `G` finite, is one more than the largest length of an *ordered* sequence without
non-empty subsequences whose product, in the given order, is `1`. -/
theorem orderedDavenport_spec {G : Type*} [Group G] [Finite G] :
    (∀ l : List G, orderedDavenport G ≤ l.length →
        ∃ t : List G, t.Sublist l ∧ t ≠ [] ∧ t.prod = 1) ∧
      ∃ l : List G, l.length + 1 = orderedDavenport G ∧
        ∀ t : List G, t.Sublist l → t ≠ [] → t.prod ≠ 1 := by
  have hne : {ℓ : ℕ | 1 ≤ ℓ ∧ ∀ l : List G, l.length = ℓ →
      ∃ t : List G, t.Sublist l ∧ t ≠ [] ∧ t.prod = 1}.Nonempty :=
    ⟨Nat.card G, Nat.card_pos, fun l hl => by
      obtain ⟨t, ht, h0, -, h1⟩ := exists_sublist_prod_eq_one l hl.ge
      exact ⟨t, ht, h0, h1⟩⟩
  obtain ⟨hpos, hD⟩ : 1 ≤ orderedDavenport G ∧ ∀ l : List G, l.length = orderedDavenport G →
    ∃ t : List G, t.Sublist l ∧ t ≠ [] ∧ t.prod = 1 := Nat.sInf_mem hne
  refine ⟨fun l hl => ?_, ?_⟩
  · obtain ⟨t, ht, h⟩ := hD (l.take (orderedDavenport G)) (by simpa using hl)
    exact ⟨t, ht.trans (List.take_sublist _ _), h⟩
  · rcases Nat.lt_or_ge 1 (orderedDavenport G) with h1 | h1
    · have := Nat.notMem_of_lt_sInf (show orderedDavenport G - 1 < orderedDavenport G by omega)
      simp only [Set.mem_ofPred_eq, not_and, not_forall] at this
      obtain ⟨l, hl, h⟩ := this (by omega)
      exact ⟨l, by omega, fun t ht h0 h1 => h ⟨t, ht, h0, h1⟩⟩
    · exact ⟨[], by simp; omega, fun t ht h0 => absurd (List.sublist_nil.1 ht) h0⟩

/-- The statement of `Davenport.isGreatest_smallDavenport`: for `G` finite and `k ≥ 1` the supremum
defining `𝖽ₖ(G)` is a maximum. -/
theorem isGreatest_smallDavenport {G : Type*} [Group G] [Finite G] {k : ℕ} (hk : 1 ≤ k) :
    IsGreatest {n : ℕ | ∃ S : Multiset G, S.card = n ∧ ¬ HasDisjoint IsProductOne k S}
      (smallDavenport k G) := by
  classical
  have hpack : ∀ (k : ℕ) (S : Multiset G), k * Nat.card G ≤ S.card →
      HasDisjoint IsProductOne k S := by
    intro k
    induction k with
    | zero => exact fun S _ => hasDisjoint_zero _ _
    | succ k ih =>
      intro S hS
      rw [add_mul, one_mul] at hS
      obtain ⟨T, hT, h1, h2⟩ := exists_productOne_of_card_le S (by omega)
      refine (hasDisjoint_succ _ _ _).2 ⟨T, hT, h1, ih _ ?_⟩
      rw [Multiset.card_sub hT]; omega
  have hbdd : BddAbove {n : ℕ | ∃ S : Multiset G, S.card = n ∧
      ¬ HasDisjoint IsProductOne k S} := by
    refine ⟨k * Nat.card G, ?_⟩
    rintro _ ⟨S, rfl, hS⟩
    by_contra hlt
    exact hS (hpack k S (by omega))
  refine ⟨Nat.sSup_mem ⟨0, 0, rfl, fun h => ?_⟩ hbdd, fun n hn => le_csSup hbdd hn⟩
  have := mul_le_weight (c := 1) (fun _ => 1) h fun T _ hT => by
    rw [Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one]
    exact Multiset.card_pos.2 hT.1
  simp at this
  omega

variable {G : Type*} [Monoid G]

/-- With no finiteness hypothesis: a positive value of `smallDavenport` is a maximum. -/
theorem isGreatest_of_smallDavenport_ne_zero {k : ℕ} (h : smallDavenport k G ≠ 0) :
    IsGreatest {n : ℕ | ∃ S : Multiset G, S.card = n ∧ ¬ HasDisjoint IsProductOne k S}
      (smallDavenport k G) := by
  have hne : {n : ℕ | ∃ S : Multiset G, S.card = n ∧
      ¬ HasDisjoint IsProductOne k S}.Nonempty := by
    by_contra h0
    rw [Set.not_nonempty_iff_eq_empty] at h0
    exact h (by rw [smallDavenport, h0, sSup_empty]; rfl)
  have hbdd : BddAbove {n : ℕ | ∃ S : Multiset G, S.card = n ∧
      ¬ HasDisjoint IsProductOne k S} := by
    by_contra h0
    exact h (Nat.sSup_of_not_bddAbove h0)
  exact ⟨Nat.sSup_mem hne hbdd, fun n hn => le_csSup hbdd hn⟩

/-- A positive value of `fInv` is a minimum. -/
theorem isLeast_of_fInv_ne_zero (h : fInv G ≠ 0) :
    IsLeast {t : ℕ | 1 ≤ t ∧ ∀ S : Multiset G, S.card = smallDavenport 1 G + 1 →
      ∃ T ≤ S, IsProductOne T ∧ T.card ≤ t} (fInv G) := by
  have hne : {t : ℕ | 1 ≤ t ∧ ∀ S : Multiset G, S.card = smallDavenport 1 G + 1 →
      ∃ T ≤ S, IsProductOne T ∧ T.card ≤ t}.Nonempty := by
    by_contra h0
    rw [Set.not_nonempty_iff_eq_empty] at h0
    exact h (by rw [fInv, h0, Nat.sInf_empty])
  exact ⟨Nat.sInf_mem hne, fun t ht => Nat.sInf_le ht⟩

/-- A finite value of `sInv` is a minimum, and it is positive: `𝗌_L(G)` is the least *positive*
integer of `def:short-extraction`, although `s = 0` is not excluded in the Lean definition. -/
theorem isLeast_of_sInv_eq {L : Set ℕ} {s : ℕ} (h : sInv L G = s) :
    IsLeast {s : ℕ | ∀ S : Multiset G, s ≤ S.card → ∃ T ≤ S, IsProductOne T ∧ T.card ∈ L} s ∧
      1 ≤ s := by
  have hle : ∀ t : ℕ, (∀ S : Multiset G, t ≤ S.card → ∃ T ≤ S, IsProductOne T ∧ T.card ∈ L) →
      s ≤ t := fun t ht => by
    have : sInv L G ≤ t := iInf₂_le t ht
    rw [h] at this
    exact_mod_cast this
  have hmem : ∀ S : Multiset G, s ≤ S.card → ∃ T ≤ S, IsProductOne T ∧ T.card ∈ L := by
    by_contra h0
    have : ((s + 1 : ℕ) : ℕ∞) ≤ sInv L G := le_iInf₂ fun t ht => by
      have h1 := hle t ht
      have h2 : t ≠ s := by rintro rfl; exact h0 ht
      exact_mod_cast (by omega : s + 1 ≤ t)
    rw [h] at this
    have : s + 1 ≤ s := by exact_mod_cast this
    omega
  refine ⟨⟨hmem, fun t ht => hle t ht⟩, ?_⟩
  by_contra h0
  obtain ⟨T, hT, h1, -⟩ := hmem 0 (by simp; omega)
  exact h1.1 (Multiset.le_zero.1 hT)

/-- For `G` finite the infimum defining `f(G)` is a minimum. -/
theorem isLeast_fInv {G : Type*} [Group G] [Finite G] :
    IsLeast {t : ℕ | 1 ≤ t ∧ ∀ S : Multiset G, S.card = smallDavenport 1 G + 1 →
      ∃ T ≤ S, IsProductOne T ∧ T.card ≤ t} (fInv G) := by
  refine ⟨Nat.sInf_mem ⟨smallDavenport 1 G + 1, Nat.le_add_left _ _, fun S hS => ?_⟩,
    fun t ht => Nat.sInf_le ht⟩
  by_contra h0
  have h1 : ¬ HasDisjoint IsProductOne 1 S := fun h => by
    obtain ⟨T, hT, h1⟩ := (hasDisjoint_one _ _).1 h
    exact h0 ⟨T, hT, h1, hS ▸ Multiset.card_le_card hT⟩
  have := (isGreatest_smallDavenport (G := G) (le_refl 1)).2 ⟨S, rfl, h1⟩
  omega

/-- `f(G) = min{ℓ ≥ 1 : 𝗌_{≤ℓ}(G) = 𝖽(G) + 1}`, as the paper says after `def:short-extraction`: the
definitions `fInv`, `sLE` and `smallDavenport` agree with each other. -/
theorem fInv_eq_min {G : Type*} [Group G] [Finite G] :
    IsLeast {ℓ : ℕ | 1 ≤ ℓ ∧ sLE ℓ G = (smallDavenport 1 G + 1 : ℕ)} (fInv G) := by
  obtain ⟨⟨S₀, hS₀, hfree⟩, -⟩ := isGreatest_smallDavenport (G := G) (le_refl 1)
  have hleast := isLeast_fInv (G := G)
  refine ⟨⟨hleast.1.1, le_antisymm (iInf₂_le (smallDavenport 1 G + 1) fun S hS => ?_)
    (le_iInf₂ fun s hs => ?_)⟩, fun ℓ hℓ => hleast.2 ⟨hℓ.1, fun S hS => ?_⟩⟩
  · -- a longer sequence has a subsequence of length `𝖽(G) + 1`
    induction S using Quotient.inductionOn with
    | h l =>
      replace hS : smallDavenport 1 G + 1 ≤ l.length := hS
      obtain ⟨T, hT, h1, h2⟩ := hleast.1.2 (l.take (smallDavenport 1 G + 1) : List G)
        (by simpa using hS)
      exact ⟨T, hT.trans (Multiset.coe_le.2 (List.take_sublist _ _).subperm), h1,
        Multiset.card_pos.2 h1.1, h2⟩
  · by_contra hlt
    have hlt : s < smallDavenport 1 G + 1 := by exact_mod_cast not_le.1 hlt
    obtain ⟨T, hT, h1, -⟩ := hs S₀ (by omega)
    exact hfree ((hasDisjoint_one _ _).2 ⟨T, hT, h1⟩)
  · obtain ⟨T, hT, h1, h2⟩ := (isLeast_of_sInv_eq (L := Set.Icc 1 ℓ) hℓ.2).1.1 S hS.ge
    exact ⟨T, hT, h1, h2.2⟩

/-- `𝗌_L(G) = ∞` exactly when there is no such integer. -/
theorem sInv_eq_top_iff {L : Set ℕ} :
    sInv L G = ⊤ ↔ ∀ s : ℕ, ∃ S : Multiset G, s ≤ S.card ∧
      ∀ T ≤ S, IsProductOne T → T.card ∉ L := by
  constructor
  · intro h s
    by_contra h0
    push Not at h0
    have : sInv L G ≤ s := iInf₂_le s h0
    rw [h] at this
    exact absurd this (by simp)
  · intro h
    refine iInf₂_eq_top.2 fun s hs => ?_
    obtain ⟨S, hS, h0⟩ := h s
    obtain ⟨T, hT, h1, h2⟩ := hs S hS
    exact absurd h2 (h0 T hT h1)

/-- The junk values of `smallDavenport`, which the statements exclude: `k = 0`. -/
theorem smallDavenport_zero : smallDavenport 0 G = 0 := by
  have : {n : ℕ | ∃ S : Multiset G, S.card = n ∧ ¬ HasDisjoint IsProductOne 0 S} = ∅ := by
    ext n; simp [hasDisjoint_zero]
  rw [smallDavenport, this, sSup_empty]; rfl

/-- The junk values of `smallDavenport`, which the statements exclude: an infinite group. -/
theorem smallDavenport_int : smallDavenport 1 (Multiplicative ℤ) = 0 := by
  refine Nat.sSup_of_not_bddAbove ?_
  rintro ⟨B, hB⟩
  have hmem : B + 1 ∈ {n : ℕ | ∃ S : Multiset (Multiplicative ℤ), S.card = n ∧
      ¬ HasDisjoint IsProductOne 1 S} := by
    refine ⟨Multiset.replicate (B + 1) (Multiplicative.ofAdd 1), by simp, fun h => ?_⟩
    obtain ⟨T, hT, h1⟩ := (hasDisjoint_one _ _).1 h
    have h := dvd_card_of_le_replicate hT h1
    have h0 : orderOf (Multiplicative.ofAdd (1 : ℤ)) = 0 := by
      rw [orderOf_ofAdd_eq_addOrderOf]
      exact addOrderOf_eq_zero (not_isOfFinAddOrder_of_isAddTorsionFree one_ne_zero)
    rw [h0, zero_dvd_iff] at h
    omega
  have := hB hmem
  omega

end NoJunk

/-! ## The extremal sequences -/

section LowerBound

variable {G : Type*} [Group G] {m n : ℕ} {lam : ℤ} {x y : G}

/-- `x = y` happens only in the trivial group. -/
theorem eq_one_of_eq (h : IsSplitMetacyclic m n lam x y) (hxy : x = y) : m = 1 ∧ n = 1 := by
  have h1 : x ∈ Subgroup.zpowers y ⊓ Subgroup.zpowers x :=
    ⟨hxy ▸ Subgroup.mem_zpowers x, Subgroup.mem_zpowers x⟩
  rw [h.inf_eq_bot, Subgroup.mem_bot] at h1
  rw [← h.orderOf_x, ← h.orderOf_y, ← hxy, h1, orderOf_one]
  exact ⟨rfl, rfl⟩

open Classical in
/-- The number of the terms different from `y` in a `⟨y⟩`-block with terms in `{x, y}` is divisible
by `m`. -/
theorem dvd_countP_of_isBlock (h : IsSplitMetacyclic m n lam x y) {T : Multiset G}
    (hT : ∀ g ∈ T, g = x ∨ g = y) (hB : IsBlock (Subgroup.zpowers y) T) :
    m ∣ T.countP fun g => g ≠ y := by
  have hN := normal_zpowers h
  obtain ⟨-, _, ⟨l, rfl, rfl⟩, ha⟩ := hB
  -- modulo `⟨y⟩` the product is `x ^ (number of the x's)`
  have hprod : ∀ l : List G, (∀ g ∈ l, g = x ∨ g = y) →
      (QuotientGroup.mk l.prod : G ⧸ Subgroup.zpowers y) =
        QuotientGroup.mk (x ^ (l.countP fun g => g ≠ y)) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons g l ih =>
      intro hl
      have ih := ih fun g hg => hl g (List.mem_cons_of_mem _ hg)
      by_cases hgy : g = y
      · subst hgy
        rw [List.prod_cons, QuotientGroup.mk_mul, ih,
          (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_zpowers _), one_mul]
        simp
      · obtain rfl : g = x := (hl g (by simp)).resolve_right hgy
        rw [List.prod_cons, QuotientGroup.mk_mul, ih, ← QuotientGroup.mk_mul, ← pow_succ']
        simp [hgy]
  have hx := hprod l hT
  rw [(QuotientGroup.eq_one_iff _).2 ha, eq_comm, QuotientGroup.eq_one_iff] at hx
  have hx1 : x ^ (l.countP fun g => g ≠ y) = 1 := by
    have : x ^ (l.countP fun g => g ≠ y) ∈ Subgroup.zpowers y ⊓ Subgroup.zpowers x :=
      ⟨hx, Subgroup.pow_mem _ (Subgroup.mem_zpowers x) _⟩
    rwa [h.inf_eq_bot, Subgroup.mem_bot] at this
  rw [Multiset.coe_countP, ← h.orderOf_x]
  exact orderOf_dvd_of_pow_eq_one hx1

/-- The sequence `x^{[bm-1]} y^{[An-1]}`. -/
def extremalSeq (m n A b : ℕ) (x y : G) : Multiset G :=
  Multiset.replicate (b * m - 1) x + Multiset.replicate (A * n - 1) y

omit [Group G] in
theorem mem_extremalSeq {A b : ℕ} {T : Multiset G} (hT : T ≤ extremalSeq m n A b x y) :
    ∀ g ∈ T, g = x ∨ g = y := fun g hg => by
  have := Multiset.mem_of_le hT hg
  rw [extremalSeq, Multiset.mem_add] at this
  exact this.imp Multiset.eq_of_mem_replicate Multiset.eq_of_mem_replicate

theorem sum_map_ite {α : Type*} (p : α → Prop) [DecidablePred p] (T : Multiset α) :
    (T.map fun g => if p g then 1 else 0).sum = T.countP p := by
  induction T using Multiset.induction_on with
  | empty => rfl
  | cons g T ih => by_cases hg : p g <;> simp [hg, ih, add_comm]

omit [Group G] in
open Classical in
theorem countP_extremalSeq (hxy : x ≠ y) (A b : ℕ) :
    (extremalSeq m n A b x y).countP (fun g => g ≠ y) = b * m - 1 ∧
      (extremalSeq m n A b x y).countP (fun g => g = y) = A * n - 1 := by
  rw [extremalSeq, Multiset.countP_add, Multiset.countP_add, ← Multiset.coe_replicate,
    ← Multiset.coe_replicate]
  simp [List.countP_replicate, hxy]

open Classical in
/-- At most `A + b - 2` disjoint product-one subsequences: at most `b - 1` of them contain `x`, at
most `A - 1` do not. -/
theorem not_hasDisjoint_productOne (h : IsSplitMetacyclic m n lam x y) (hxy : x ≠ y) {A b : ℕ}
    (hA : 1 ≤ A) (hb : 1 ≤ b) :
    ¬ HasDisjoint IsProductOne (A + b - 1) (extremalSeq m n A b x y) := by
  obtain ⟨hcx, hcy⟩ := countP_extremalSeq (m := m) (n := n) hxy A b
  have hbm : 0 < b * m := Nat.mul_pos hb h.pos_left
  have hAn : 0 < A * n := Nat.mul_pos hA h.pos_right
  rintro ⟨F, hF, h1, hle⟩
  have hsplit := Multiset.filter_add_not (fun T : Multiset G => T.countP (fun g => g ≠ y) ≠ 0) F
  have hsum := congrArg Multiset.sum hsplit
  have hcards := congrArg Multiset.card hsplit
  rw [Multiset.sum_add] at hsum
  rw [Multiset.card_add, hF] at hcards
  have hd1 : HasDisjoint (fun T => IsProductOne T ∧ T.countP (fun g => g ≠ y) ≠ 0) _
      (extremalSeq m n A b x y) := ⟨_, rfl, fun T hT => ⟨h1 T (Multiset.mem_of_mem_filter hT),
    (Multiset.mem_filter.1 hT).2⟩, (Multiset.le_add_right _ _).trans (hsum.le.trans hle)⟩
  have hd2 : HasDisjoint (fun T => IsProductOne T ∧ ¬ T.countP (fun g => g ≠ y) ≠ 0) _
      (extremalSeq m n A b x y) := ⟨_, rfl, fun T hT => ⟨h1 T (Multiset.mem_of_mem_filter hT),
    (Multiset.mem_filter.1 hT).2⟩, (Multiset.le_add_left _ _).trans (hsum.le.trans hle)⟩
  have h2 := mul_le_weight (c := m) _ hd1 fun T hT hT1 => by
    rw [sum_map_ite fun g => g ≠ y]
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero hT1.2)
      (dvd_countP_of_isBlock h (mem_extremalSeq hT) ⟨hT1.1.1, 1, hT1.1.2, one_mem _⟩)
  have h3 := mul_le_weight (c := n) _ hd2 fun T hT hT1 => by
    have hall : ∀ g ∈ T, g = y := by simpa [Multiset.countP_eq_zero] using hT1.2
    obtain ⟨h4, h5⟩ := dvd_card_of_le_replicate (Multiset.eq_replicate_of_mem hall).le hT1.1
    rw [h.orderOf_y] at h4
    rw [sum_map_ite fun g => g = y, Multiset.countP_eq_card.2 hall]
    exact Nat.le_of_dvd h5 h4
  rw [sum_map_ite fun g => g ≠ y, hcx] at h2
  rw [sum_map_ite fun g => g = y, hcy] at h3
  have h4 := lt_of_mul_lt_mul_right (h2.trans_lt (Nat.sub_lt hbm one_pos))
  have h5 := lt_of_mul_lt_mul_right (h3.trans_lt (Nat.sub_lt hAn one_pos))
  omega

open Classical in
/-- At most `An + b - 2` disjoint `N`-blocks: with weight `1` for `x` and `m` for `y`, every block
has weight at least `m`. -/
theorem not_hasDisjoint_isBlock (h : IsSplitMetacyclic m n lam x y) (hxy : x ≠ y) {A b : ℕ}
    (hA : 1 ≤ A) (hb : 1 ≤ b) : ¬ HasDisjoint (IsBlock (Subgroup.zpowers y)) (A * n + b - 1)
      (extremalSeq m n A b x y) := by
  obtain ⟨hcx, hcy⟩ := countP_extremalSeq (m := m) (n := n) hxy A b
  have hbm : 0 < b * m := Nat.mul_pos hb h.pos_left
  have hw : ∀ T : Multiset G, (T.map fun g => if g = y then m else 1).sum =
      T.countP (fun g => g ≠ y) + T.countP (fun g => g = y) * m := by
    intro T
    induction T using Multiset.induction_on with
    | empty => simp
    | cons g T ih => by_cases hg : g = y <;> simp [hg, ih] <;> ring
  intro hd
  have h2 := mul_le_weight (c := m) _ hd fun T hT hB => by
    rw [hw]
    by_cases h0 : T.countP (fun g => g ≠ y) = 0
    · have hall : ∀ g ∈ T, g = y := by simpa [Multiset.countP_eq_zero] using h0
      rw [h0, zero_add, Multiset.countP_eq_card.2 hall]
      exact Nat.le_mul_of_pos_left _ (Multiset.card_pos.2 hB.1)
    · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero h0)
        (dvd_countP_of_isBlock h (mem_extremalSeq hT) hB)).trans (Nat.le_add_right _ _)
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hA h.pos_right).ne'
  rw [hw, hcx, hcy, ha, Nat.succ_sub_one, show a.succ + b - 1 = a + b by omega, add_mul] at h2
  omega

/-- **The numbers in `LA(A,b)`, for all parameters.** As the paper says after `loc:def:alternative`,
the sequence `x^{[bm-1]} y^{[An-1]}`, of length `An + bm - 2`, contains at most `A + b - 2` disjoint
product-one subsequences and at most `An + b - 2` disjoint `N`-blocks. No faithfulness is used. -/
theorem not_hasDisjoint_extremalSeq (h : IsSplitMetacyclic m n lam x y) {A b : ℕ} (hA : 1 ≤ A)
    (hb : 1 ≤ b) :
    (extremalSeq m n A b x y).card = A * n + b * m - 2 ∧
      ¬ HasDisjoint IsProductOne (A + b - 1) (extremalSeq m n A b x y) ∧
      ¬ HasDisjoint (IsBlock (Subgroup.zpowers y)) (A * n + b - 1) (extremalSeq m n A b x y) := by
  have hbm : 0 < b * m := Nat.mul_pos hb h.pos_left
  have hAn : 0 < A * n := Nat.mul_pos hA h.pos_right
  have hcard : (extremalSeq m n A b x y).card = A * n + b * m - 2 := by
    simp [extremalSeq]; omega
  refine ⟨hcard, ?_⟩
  by_cases hxy : x = y
  · -- the trivial group: it is enough that the members of a family are not empty
    obtain ⟨hm1, hn1⟩ := eq_one_of_eq h hxy
    have key : ∀ (P : Multiset G → Prop) (j : ℕ), (∀ T, P T → T ≠ 0) →
        HasDisjoint P j (extremalSeq m n A b x y) → j ≤ A * n + b * m - 2 := fun P j hP hj => by
      have := mul_le_weight (c := 1) (fun _ => 1) hj fun T _ hT => by
        rw [Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one]
        exact Multiset.card_pos.2 (hP T hT)
      rwa [Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one, mul_one,
        hcard] at this
    subst hm1 hn1
    refine ⟨fun hd => ?_, fun hd => ?_⟩ <;> have := key _ _ (fun T hT => hT.1) hd <;> omega
  · exact ⟨not_hasDisjoint_productOne h hxy hA hb, not_hasDisjoint_isBlock h hxy hA hb⟩

/-- **`eq:intro-lower`, for all parameters**: the case `b = 1`. -/
theorem not_hasDisjoint_lowerSeq (h : IsSplitMetacyclic m n lam x y) {k : ℕ} (hk : 1 ≤ k) :
    (extremalSeq m n k 1 x y).card = k * n + m - 2 ∧
      ¬ HasDisjoint IsProductOne k (extremalSeq m n k 1 x y) := by
  obtain ⟨h1, h2, -⟩ := not_hasDisjoint_extremalSeq h hk le_rfl
  exact ⟨by rw [h1, one_mul], by simpa using h2⟩

end LowerBound

/-! ## Exact values -/

section Values

variable {G : Type*} [Group G] {m n : ℕ} {lam : ℤ} {x y : G}

/-- If every sequence of length at least `n + m - 1` has a product-one subsequence of length at most
`n`, then all the conclusions of `bass_multiwise`, `one_faithful_prime` and `short_constants` hold
for the group, for every `k ≥ 1`. The proof is that of the paper: extract `k` times. -/
theorem values_of_short (h : IsSplitMetacyclic m n lam x y)
    (hshort : ∀ S : Multiset G, n + m - 1 ≤ S.card → ∃ T ≤ S, IsProductOne T ∧ T.card ≤ n) :
    (∀ k, 1 ≤ k → smallDavenport k G = k * n + m - 2) ∧
      (∀ k, 1 ≤ k → ∀ S : Multiset G, k * n + m - 1 ≤ S.card →
        HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ n) k S) ∧
      fInv G = n ∧ sLE n G = (n + m - 1 : ℕ) := by
  classical
  have hm := h.pos_left
  have hn := h.pos_right
  have hpack : ∀ (k : ℕ) (S : Multiset G), k * n + m - 1 ≤ S.card →
      HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ n) k S := by
    intro k
    induction k with
    | zero => exact fun S _ => hasDisjoint_zero _ _
    | succ k ih =>
      intro S hS
      rw [add_mul, one_mul] at hS
      obtain ⟨T, hT, h1, h2⟩ := hshort S (by omega)
      refine (hasDisjoint_succ _ _ _).2 ⟨T, hT, ⟨h1, h2⟩, ih _ ?_⟩
      rw [Multiset.card_sub hT]; omega
  have hd : ∀ k, 1 ≤ k → smallDavenport k G = k * n + m - 2 := by
    intro k hk
    obtain ⟨h1, h2⟩ := not_hasDisjoint_lowerSeq h hk
    refine IsGreatest.csSup_eq ⟨⟨_, h1, h2⟩, ?_⟩
    rintro _ ⟨S, rfl, hS⟩
    by_contra hlt
    exact hS (hasDisjoint_mono (fun T hT => hT.1) (hpack k S (by omega)))
  refine ⟨hd, fun k _ => hpack k, ?_, ?_⟩
  · have hd1 := hd 1 le_rfl
    rw [one_mul] at hd1
    refine IsLeast.csInf_eq ⟨⟨hn, fun S hS => hshort S (by omega)⟩, ?_⟩
    rintro t ⟨-, ht⟩
    obtain ⟨T, hT, h3, h4⟩ := ht (Multiset.replicate (n + m - 1) y)
      (by rw [hd1, Multiset.card_replicate]; omega)
    obtain ⟨h5, h6⟩ := dvd_card_of_le_replicate hT h3
    rw [h.orderOf_y] at h5
    exact (Nat.le_of_dvd h6 h5).trans h4
  · obtain ⟨h1, h2⟩ := not_hasDisjoint_lowerSeq h (le_refl 1)
    refine le_antisymm (iInf₂_le (n + m - 1) fun S hS => ?_) (le_iInf₂ fun s hs => ?_)
    · obtain ⟨T, hT, h3, h4⟩ := hshort S hS
      exact ⟨T, hT, h3, Multiset.card_pos.2 h3.1, h4⟩
    · by_contra hlt
      have hlt : s < n + m - 1 := by exact_mod_cast not_le.1 hlt
      obtain ⟨T, hT, h3, -⟩ := hs (extremalSeq m n 1 1 x y) (by rw [h1]; omega)
      exact h2 ((hasDisjoint_one _ _).2 ⟨T, hT, h3⟩)

/-- To find a short product-one subsequence of an explicit sequence. -/
theorem exists_short {t l : List G} {u : ℕ} (ht : t.Sublist l) (h0 : t ≠ []) (hu : t.length ≤ u)
    (h1 : (1 : G) ∈ t.permutations'.map List.prod) :
    ∃ T ≤ (l : Multiset G), IsProductOne T ∧ T.card ≤ u :=
  ⟨t, Multiset.coe_le.2 ht.subperm, (isProductOne_coe t).2 ⟨h0, h1⟩, by simpa using hu⟩

/-! ### the trivial group -/

theorem trivial_short [Subsingleton G] (S : Multiset G) (hS : 1 + 1 - 1 ≤ S.card) :
    ∃ T ≤ S, IsProductOne T ∧ T.card ≤ 1 := by
  obtain ⟨g, hg⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < S.card)
  exact ⟨{g}, Multiset.singleton_le.2 hg, ⟨by simp, [g], rfl, Subsingleton.elim _ _⟩, by simp⟩

/-- `m = n = 1`: `𝖽ₖ(1) = k - 1`; in particular `𝖽(1) = 0`, and `f(1) = 𝗌_{≤1}(1) = 1`. The value
`0` is a maximum here, attained by the empty sequence. -/
example [Subsingleton G] : (∀ k, 1 ≤ k → smallDavenport k G = k * 1 + 1 - 2) ∧
    smallDavenport 1 G = 0 ∧ smallDavenport 5 G = 4 ∧ fInv G = 1 ∧ sLE 1 G = (1 : ℕ) := by
  have h : IsSplitMetacyclic 1 1 0 (1 : G) 1 := ⟨one_pos, one_pos, orderOf_one, orderOf_one,
    Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  obtain ⟨h1, -, h3, h4⟩ := values_of_short h trivial_short
  exact ⟨h1, h1 1 le_rfl, h1 5 (by norm_num), h3, h4⟩

/-! ### the dihedral group of order 6 -/

set_option maxRecDepth 100000 in
theorem four_terms : ∀ a b c d : DihedralGroup 3, ∃ t ∈ [a, b, c, d].sublists',
    t ≠ [] ∧ t.length ≤ 3 ∧ (1 : DihedralGroup 3) ∈ t.permutations'.map List.prod := by
  decide +kernel

theorem dihedral_three_short (S : Multiset (DihedralGroup 3)) (hS : 3 + 2 - 1 ≤ S.card) :
    ∃ T ≤ S, IsProductOne T ∧ T.card ≤ 3 := by
  induction S using Quotient.inductionOn with
  | h l =>
    match l, hS with
    | a :: b :: c :: d :: l, _ =>
      obtain ⟨t, ht, h0, h3, h1⟩ := four_terms a b c d
      exact exists_short ((List.mem_sublists'.1 ht).trans (by simp)) h0 h3 h1

/-- `(m,n,λ) = (2,3,-1)`: the conclusions of the three theorems, for every `k ≥ 1`. -/
theorem values_dihedral_three :
    (∀ k, 1 ≤ k → smallDavenport k (DihedralGroup 3) = k * 3 + 2 - 2) ∧
      (∀ k, 1 ≤ k → ∀ S : Multiset (DihedralGroup 3), k * 3 + 2 - 1 ≤ S.card →
        HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ 3) k S) ∧
      fInv (DihedralGroup 3) = 3 ∧ sLE 3 (DihedralGroup 3) = (3 + 2 - 1 : ℕ) :=
  values_of_short (isSplitMetacyclic_dihedral (by norm_num)) dihedral_three_short

/-- The value `∞`: arbitrarily long sequences have no short product-one subsequence. -/
example : sLE 2 (DihedralGroup 3) = ⊤ := by
  refine sInv_eq_top_iff.2 fun s => ⟨Multiset.replicate s (r 1), by simp, fun T hT h1 h2 => ?_⟩
  obtain ⟨h3, h4⟩ := dvd_card_of_le_replicate hT h1
  rw [orderOf_r_one] at h3
  have := Nat.le_of_dvd h4 h3
  have := h2.2
  omega

/-! ### the dihedral group of order 8: orders which are not coprime -/

/-- An enumeration of the dihedral group of order 8, used to sort sequences. -/
def key : DihedralGroup 4 → ℕ
  | r i => i.val
  | sr i => 4 + i.val

/-- The elements which follow `a` in the enumeration, `a` included. -/
def next (a : DihedralGroup 4) : List (DihedralGroup 4) :=
  [r 0, r 1, r 2, r 3, sr 0, sr 1, sr 2, sr 3].filter fun b => key a ≤ key b

theorem mem_next {a b : DihedralGroup 4} (h : key a ≤ key b) : b ∈ next a := by
  revert a b; decide

set_option maxRecDepth 100000 in
theorem five_terms : ∀ a : DihedralGroup 4, ∀ b ∈ next a, ∀ c ∈ next b, ∀ d ∈ next c,
    ∀ e ∈ next d, ∃ t ∈ [a, b, c, d, e].sublists', t ≠ [] ∧ t.length ≤ 4 ∧
      (1 : DihedralGroup 4) ∈ t.permutations'.map List.prod := by
  decide +kernel

theorem dihedral_four_short (S : Multiset (DihedralGroup 4)) (hS : 4 + 2 - 1 ≤ S.card) :
    ∃ T ≤ S, IsProductOne T ∧ T.card ≤ 4 := by
  induction S using Quotient.inductionOn with
  | h l =>
    have hperm := List.mergeSort_perm l fun a b => decide (key a ≤ key b)
    have hsort : (l.mergeSort fun a b => decide (key a ≤ key b)).Pairwise
        fun a b => key a ≤ key b := by
      have := List.pairwise_mergeSort (le := fun a b : DihedralGroup 4 => decide (key a ≤ key b))
        (fun a b c h1 h2 => by simp at *; omega) (fun a b => by simp; omega) l
      simpa using this
    have hlen : 5 ≤ (l.mergeSort fun a b => decide (key a ≤ key b)).length := by
      rw [hperm.length_eq]; exact hS
    generalize (l.mergeSort fun a b => decide (key a ≤ key b)) = l' at hperm hsort hlen
    rw [show (Quotient.mk _ l : Multiset (DihedralGroup 4)) = (l' : Multiset _) from
      (Multiset.coe_eq_coe.2 hperm).symm]
    match l', hlen with
    | a :: b :: c :: d :: e :: l', _ =>
      simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hsort
      obtain ⟨t, ht, h0, h4, h1⟩ := five_terms a b (mem_next hsort.1.1) c
        (mem_next hsort.2.1.1) d (mem_next hsort.2.2.1.1) e (mem_next hsort.2.2.2.1.1)
      exact exists_short ((List.mem_sublists'.1 ht).trans (by simp)) h0 h4 h1

/-- `(m,n,λ) = (2,4,-1)`, where `m` and `n` are not coprime and `n` is not prime: the conclusions of
the three theorems, for every `k ≥ 1`. Theorem 1.2 does not apply (`-1 = 1` modulo `2`). -/
theorem values_dihedral_four :
    (∀ k, 1 ≤ k → smallDavenport k (DihedralGroup 4) = k * 4 + 2 - 2) ∧
      (∀ k, 1 ≤ k → ∀ S : Multiset (DihedralGroup 4), k * 4 + 2 - 1 ≤ S.card →
        HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ 4) k S) ∧
      fInv (DihedralGroup 4) = 4 ∧ sLE 4 (DihedralGroup 4) = (4 + 2 - 1 : ℕ) :=
  values_of_short (isSplitMetacyclic_dihedral (by norm_num)) dihedral_four_short

/-! ### a set `L` which is not an initial interval, and the ordered constant -/

/-- `𝗌_{{2}}(C₂) = 3`, as in `thm:EGZ` with `h = 2`, `s = 1`. -/
example : sInv {2} (Multiplicative (ZMod 2)) = (3 : ℕ) := by
  have key : ∀ a b c : Multiplicative (ZMod 2), a * b = 1 ∨ a * c = 1 ∨ b * c = 1 := by decide
  refine le_antisymm (iInf₂_le 3 fun S hS => ?_) (le_iInf₂ fun s hs => ?_)
  · induction S using Quotient.inductionOn with
    | h l =>
      match l, hS with
      | a :: b :: c :: l, _ =>
        have mk : ∀ u v : Multiplicative (ZMod 2), [u, v].Sublist (a :: b :: c :: l) → u * v = 1 →
            ∃ T ≤ ((a :: b :: c :: l : List _) : Multiset (Multiplicative (ZMod 2))),
              IsProductOne T ∧ T.card ∈ ({2} : Set ℕ) := fun u v hs h1 =>
          ⟨([u, v] : List _), Multiset.coe_le.2 hs.subperm, ⟨by simp, [u, v], rfl, by simpa⟩, rfl⟩
        rcases key a b c with h | h | h
        exacts [mk a b (by simp) h, mk a c (by simp) h, mk b c (by simp) h]
  · by_contra hlt
    have hlt : s < 3 := by exact_mod_cast not_le.1 hlt
    obtain ⟨T, hT, h1, h2⟩ := hs {1, Multiplicative.ofAdd 1} (by simp; omega)
    obtain rfl := Multiset.eq_of_le_of_card_le hT (by rw [h2]; rfl)
    obtain ⟨-, l, hl, h3⟩ := h1
    have h4 := congrArg Multiset.prod hl
    rw [Multiset.prod_coe, h3] at h4
    exact absurd h4 (by decide)

set_option maxRecDepth 100000 in
theorem four_ordered : ∀ a b c d : DihedralGroup 3, ∃ t ∈ [a, b, c, d].sublists', t ≠ [] ∧
    t.prod = 1 := by
  decide +kernel

/-- `D_ord` of the dihedral group of order 6 is `4 = 2 + 2`, as in `pp:thm:ordinary` with `p = 3`,
`r = 2`, `α = 1`, `A = C₃`. -/
example : orderedDavenport (DihedralGroup 3) = 4 := by
  refine IsLeast.csInf_eq ⟨⟨by norm_num, fun l hl => ?_⟩, ?_⟩
  · match l, hl with
    | [a, b, c, d], _ =>
      obtain ⟨t, ht, h0, h1⟩ := four_ordered a b c d
      exact ⟨t, List.mem_sublists'.1 ht, h0, h1⟩
  · rintro ℓ ⟨h1, h⟩
    by_contra hlt
    obtain ⟨t, ht, h0, h2⟩ := h ([sr 0, sr 1, r 1].take ℓ) (by simp; omega)
    have key : ∀ t ∈ ([sr 0, sr 1, r 1] : List (DihedralGroup 3)).sublists', t ≠ [] →
        t.prod ≠ 1 := by decide
    exact key t (List.mem_sublists'.2 (ht.trans (List.take_sublist _ _))) h0 h2

/-- The exchange of the coordinates of `C₂ × C₂`. -/
def swapAut : MulAut (Multiplicative (ZMod 2 × ZMod 2)) where
  toFun v := .ofAdd (v.toAdd.2, v.toAdd.1)
  invFun v := .ofAdd (v.toAdd.2, v.toAdd.1)
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide

/-- The action of `C₄` on `C₂ × C₂` by the powers of `swapAut`. -/
def swapHom : Multiplicative (ZMod 4) →* MulAut (Multiplicative (ZMod 2 × ZMod 2)) :=
  MonoidHom.mk' (fun i => swapAut ^ i.toAdd.val) (by
    intro i j; ext1 v; revert i j v; decide)

/-- **`D_ord` depends on the order.** In the group `(C₂ × C₂) ⋊ C₄` of order 16 the ordered sequence
below, of length `6`, has no non-empty subsequence with product `1` in the given order, so that
`D_ord ≥ 7`. (Without the order the constant would be `𝖽 + 1 = 6`: this value was computed by a
separate program and is not proved here.) -/
example : 7 ≤ orderedDavenport
    (Multiplicative (ZMod 2 × ZMod 2) ⋊[swapHom] Multiplicative (ZMod 4)) := by
  have : Finite (Multiplicative (ZMod 2 × ZMod 2) ⋊[swapHom] Multiplicative (ZMod 4)) :=
    Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let g (a b : ZMod 2) (c : ZMod 4) :
      Multiplicative (ZMod 2 × ZMod 2) ⋊[swapHom] Multiplicative (ZMod 4) :=
    ⟨.ofAdd (a, b), .ofAdd c⟩
  by_contra h
  obtain ⟨t, ht, h0, h1⟩ := orderedDavenport_spec.1
    [g 0 0 1, g 0 0 1, g 0 0 1, g 0 1 0, g 1 0 1, g 1 0 0] (by simp; omega)
  have key : ∀ t ∈ [g 0 0 1, g 0 0 1, g 0 0 1, g 0 1 0, g 1 0 1, g 1 0 0].sublists', t ≠ [] →
      t.prod ≠ 1 := by decide
  exact key t (List.mem_sublists'.2 ht) h0 h1

/-- `D_ord` of the trivial group is `1`: the least *positive* integer. -/
example [Subsingleton G] : orderedDavenport G = 1 := by
  refine IsLeast.csInf_eq ⟨⟨le_rfl, fun l hl => ?_⟩, fun ℓ hℓ => hℓ.1⟩
  exact ⟨l, List.Sublist.refl l, by rintro rfl; simp at hl, Subsingleton.elim _ _⟩

end Values

/-! ## The two versions of the main theorems -/

section Transport

universe u v
variable {G : Type u} {H : Type v} [Group G] [Group H]

theorem isProductOne_map (e : G ≃* H) {S : Multiset G} (h : IsProductOne S) :
    IsProductOne (S.map e) := by
  obtain ⟨h0, l, rfl, hl⟩ := h
  exact ⟨by simpa using h0, l.map e, by simp, by rw [← map_list_prod, hl, map_one]⟩

theorem hasDisjoint_map (e : G ≃* H) {P : Multiset G → Prop} {P' : Multiset H → Prop}
    (hP : ∀ T, P T → P' (T.map e)) {k : ℕ} {S : Multiset G} (h : HasDisjoint P k S) :
    HasDisjoint P' k (S.map e) := by
  obtain ⟨F, hF, h1, h2⟩ := h
  refine ⟨F.map (Multiset.map e), by simpa using hF, ?_, ?_⟩
  · intro T hT
    obtain ⟨U, hU, rfl⟩ := Multiset.mem_map.1 hT
    exact hP U (h1 U hU)
  · have := map_multiset_sum (Multiset.mapAddMonoidHom e) F
    exact (this.symm.le).trans (Multiset.map_le_map h2)

theorem hasDisjoint_map_iff (e : G ≃* H) {k : ℕ} {S : Multiset G} :
    HasDisjoint IsProductOne k (S.map e) ↔ HasDisjoint IsProductOne k S := by
  refine ⟨fun h => ?_, hasDisjoint_map e fun T hT => isProductOne_map e hT⟩
  simpa using hasDisjoint_map e.symm (fun T hT => isProductOne_map e.symm hT) h

/-- `𝖽ₖ(G)` depends only on the isomorphism class of `G`. -/
theorem smallDavenport_congr (e : G ≃* H) (k : ℕ) : smallDavenport k G = smallDavenport k H := by
  rw [smallDavenport, smallDavenport]
  congr 1
  ext n
  constructor
  · rintro ⟨S, rfl, hS⟩
    exact ⟨S.map e, by simp, by rwa [hasDisjoint_map_iff]⟩
  · rintro ⟨S, rfl, hS⟩
    exact ⟨S.map e.symm, by simp, by rwa [hasDisjoint_map_iff]⟩

end Transport

section Versions

universe u

/-- The statement of `Davenport.bass_multiwise` in `Challenge/Main.lean`. -/
def BassMultiwise : Prop :=
  ∀ {m n : ℕ} {lam : ℤ} (_ : 0 < m) (_ : 0 < n) (_ : lam ^ m ≡ 1 [ZMOD n])
    (_ : orderOf (lam : ZMod n) = m) {k : ℕ} (_ : 1 ≤ k),
    smallDavenport k (MetacyclicGroup m n lam) = k * n + m - 2

/-- The statement of `Davenport.bass_multiwise_internal` in `Challenge/Main.lean`. -/
def BassMultiwiseInternal : Prop :=
  ∀ {G : Type u} [Group G] [Finite G] (N C : Subgroup G) [N.Normal] [IsCyclic N] [IsCyclic C]
    (_ : N.IsComplement' C) (_ : ∀ c ∈ C, (∀ a ∈ N, c⁻¹ * a * c = a) → c = 1) {k : ℕ} (_ : 1 ≤ k),
    smallDavenport k G = k * Nat.card N + Nat.card C - 2

/-- The statement of `Davenport.one_faithful_prime` in `Challenge/Main.lean`. -/
def OneFaithfulPrime : Prop :=
  ∀ {m n : ℕ} {lam : ℤ} (_ : 0 < m) (_ : 0 < n) (_ : lam ^ m ≡ 1 [ZMOD n]) {q : ℕ} (_ : q.Prime)
    (_ : q ∣ n) (_ : orderOf (lam : ZMod q) = m) {k : ℕ} (_ : 1 ≤ k)
    (S : Multiset (MetacyclicGroup m n lam)) (_ : k * n + m - 1 ≤ S.card),
    HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ n) k S

/-- The statement of `Davenport.one_faithful_prime_internal` in `Challenge/Main.lean`. -/
def OneFaithfulPrimeInternal : Prop :=
  ∀ {G : Type u} [Group G] [Finite G] (N C : Subgroup G) [N.Normal] [IsCyclic N] [IsCyclic C]
    (_ : N.IsComplement' C) (P : Subgroup G) (_ : P ≤ N) (_ : (Nat.card P).Prime)
    (_ : ∀ c ∈ C, (∀ a ∈ P, c⁻¹ * a * c = a) → c = 1) {k : ℕ} (_ : 1 ≤ k) (S : Multiset G)
    (_ : k * Nat.card N + Nat.card C - 1 ≤ S.card),
    HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ Nat.card N) k S

/-- The statement of `Davenport.short_constants` in `Challenge/Main.lean`. -/
def ShortConstants : Prop :=
  ∀ {m n : ℕ} {lam : ℤ} (_ : 0 < m) (_ : 0 < n) (_ : lam ^ m ≡ 1 [ZMOD n]) {q : ℕ} (_ : q.Prime)
    (_ : q ∣ n) (_ : orderOf (lam : ZMod q) = m),
    fInv (MetacyclicGroup m n lam) = n ∧ sLE n (MetacyclicGroup m n lam) = (n + m - 1 : ℕ)

/-- Theorem 1.1 for the presented groups implies the internal version, in every universe. -/
theorem internal_of_bassMultiwise (H : BassMultiwise) : BassMultiwiseInternal.{u} := by
  intro G _ _ N C _ _ _ hNC hf k hk
  obtain ⟨x, y, lam, rfl, rfl, h⟩ := exists_isSplitMetacyclic N C hNC
  obtain ⟨e, -, -⟩ := exists_mulEquiv h
  rw [← smallDavenport_congr e k]
  refine H h.pos_left h.pos_right (lam_modEq h) ?_ hk
  have := (faithful_iff (isOfFinOrder_x h) h.conj_y).1 hf
  rwa [h.orderOf_x, h.orderOf_y] at this

/-- The internal version of Theorem 1.1 implies the version for the presented groups. -/
theorem bassMultiwise_of_internal (H : BassMultiwiseInternal.{0}) : BassMultiwise := by
  intro m n lam hm hn hlam hord k hk
  have h := isSplitMetacyclic_presented hm hn hlam
  have hfin : Finite (MetacyclicGroup m n lam) :=
    Nat.finite_of_card_ne_zero (by rw [card_eq h]; exact (Nat.mul_pos hm hn).ne')
  have hN := normal_zpowers h
  have h1 := H (Subgroup.zpowers (PresentedGroup.of 1)) (Subgroup.zpowers (PresentedGroup.of 0))
    (isComplement' h) ((faithful_iff (isOfFinOrder_x h) h.conj_y).2
      (by rw [h.orderOf_x, h.orderOf_y]; exact hord)) hk
  rwa [Nat.card_zpowers, Nat.card_zpowers, h.orderOf_x, h.orderOf_y] at h1

/-- Theorem 1.2 for the presented groups implies the internal version, in every universe. -/
theorem internal_of_oneFaithfulPrime (H : OneFaithfulPrime) : OneFaithfulPrimeInternal.{u} := by
  intro G _ _ N C _ _ _ hNC P hPN hP hf k hk S hS
  obtain ⟨x, y, lam, rfl, rfl, h⟩ := exists_isSplitMetacyclic N C hNC
  obtain ⟨e, -, -⟩ := exists_mulEquiv h
  have : Fact (Nat.card P).Prime := ⟨hP⟩
  obtain ⟨z, rfl⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq P).1 (isCyclic_of_prime_card rfl)
  obtain ⟨j, rfl⟩ := hPN (Subgroup.mem_zpowers z)
  have hz : x⁻¹ * y ^ j * x = (y ^ j) ^ lam := by
    have := conj_pow h.conj_y 1 j
    rw [pow_one, pow_one] at this
    rw [this, ← zpow_mul, mul_comm]
  have hord := (faithful_iff (isOfFinOrder_x h) hz).1 hf
  rw [Nat.card_zpowers] at hP
  have h1 := H h.pos_left h.pos_right (lam_modEq h) hP
    (by rw [← h.orderOf_y]; exact orderOf_dvd_of_mem_zpowers ⟨j, rfl⟩)
    (hord.trans h.orderOf_x) hk (S.map e.symm) (by simpa using hS)
  have h2 := hasDisjoint_map e (P' := fun T => IsProductOne T ∧
    T.card ≤ Nat.card (Subgroup.zpowers y)) (fun T hT => ⟨isProductOne_map e hT.1, by
      simpa using hT.2⟩) h1
  simpa using h2

/-- The internal version of Theorem 1.2 implies the version for the presented groups. -/
theorem oneFaithfulPrime_of_internal (H : OneFaithfulPrimeInternal.{0}) : OneFaithfulPrime := by
  intro m n lam hm hn hlam q hq hqn hord k hk S hS
  have h := isSplitMetacyclic_presented hm hn hlam
  have hfin : Finite (MetacyclicGroup m n lam) :=
    Nat.finite_of_card_ne_zero (by rw [card_eq h]; exact (Nat.mul_pos hm hn).ne')
  have hN := normal_zpowers h
  set x : MetacyclicGroup m n lam := PresentedGroup.of 0
  set y : MetacyclicGroup m n lam := PresentedGroup.of 1
  have hoz : orderOf (y ^ (n / q)) = q := by
    have := orderOf_pow_orderOf_div (x := y) (n := q) (by rw [h.orderOf_y]; exact hn.ne')
      (by rwa [h.orderOf_y])
    rwa [h.orderOf_y] at this
  have hz : x⁻¹ * y ^ (n / q) * x = (y ^ (n / q)) ^ lam := by
    have := conj_pow h.conj_y 1 (n / q : ℕ)
    rw [pow_one, pow_one, zpow_natCast] at this
    rw [this, mul_comm, zpow_mul, zpow_natCast]
  have h1 := H (Subgroup.zpowers y) (Subgroup.zpowers x) (isComplement' h)
    (Subgroup.zpowers (y ^ (n / q)))
    (Subgroup.zpowers_le.2 (Subgroup.pow_mem _ (Subgroup.mem_zpowers y) _))
    (by rwa [Nat.card_zpowers, hoz]) ((faithful_iff (isOfFinOrder_x h) hz).2
      (by rw [hoz, h.orderOf_x]; exact hord)) hk S
    (by rwa [Nat.card_zpowers, Nat.card_zpowers, h.orderOf_x, h.orderOf_y])
  simpa only [Nat.card_zpowers, h.orderOf_y] using h1

/-- Corollary 1.3 follows from the formal statement of Theorem 1.2, as in the paper. -/
theorem shortConstants_of_oneFaithfulPrime (H : OneFaithfulPrime) : ShortConstants := by
  intro m n lam hm hn hlam q hq hqn hord
  refine (values_of_short (isSplitMetacyclic_presented hm hn hlam) fun S hS => ?_).2.2
  exact (hasDisjoint_one _ _).1 (H hm hn hlam hq hqn hord le_rfl S (by rwa [one_mul]))

/-- The conclusion of `bass_multiwise` for the presented group with `(m,n,λ) = (2,4,-1)`. -/
example {k : ℕ} (hk : 1 ≤ k) : smallDavenport k (MetacyclicGroup 2 4 (-1)) = k * 4 + 2 - 2 := by
  obtain ⟨e, -, -⟩ := exists_mulEquiv (isSplitMetacyclic_dihedral (n := 4) (by norm_num))
  rw [smallDavenport_congr e k]
  exact values_dihedral_four.1 k hk

end Versions

/-! ## Frobenius groups with kernel of prime order -/

section Frobenius

variable {Q : Type*} [Group Q] {M q : ℕ}

theorem exists_pow_of_mem {x y : Q} {m n : ℕ} {lam : ℤ} (h : IsSplitMetacyclic m n lam x y) {c : Q}
    (hc : c ∈ Subgroup.zpowers x) : ∃ i : ℕ, x ^ i = c :=
  (isOfFinOrder_x h).mem_powers_iff_mem_zpowers.2 hc

theorem cls_pow_mem_iff (F : FrobeniusData Q M q) {g : Q}
    (hg : F.cls g = Multiplicative.ofAdd 1) (i : ℤ) : g ^ i ∈ F.N ↔ (M : ℤ) ∣ i := by
  rw [MonoidHom.mem_ker, map_zpow, hg, ← ofAdd_zsmul, zsmul_one, ofAdd_eq_one,
    ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- **No more.** For `q` prime, a group with `FrobeniusData Q M q` is `C_M ⋉ C_q` with faithful
action, `N` is its normal subgroup of order `q`, and the class function is the one of the paper for
a suitable generator `x` of a complement. In particular `M ≥ 1`. -/
theorem split_of_frobeniusData (hq : q.Prime) (F : FrobeniusData Q M q) :
    ∃ (x y : Q) (lam : ℤ), Subgroup.zpowers y = F.N ∧ F.cls x = Multiplicative.ofAdd 1 ∧
      IsSplitMetacyclic M q lam x y ∧ orderOf (lam : ZMod q) = M := by
  have : Fact q.Prime := ⟨hq⟩
  have hcyc : IsCyclic F.N := isCyclic_of_prime_card F.card_ker
  obtain ⟨y, hy⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq F.N).1 hcyc
  have hoy : orderOf y = q := by rw [← Nat.card_zpowers, hy]; exact F.card_ker
  have hyN : y ∈ F.N := hy ▸ Subgroup.mem_zpowers y
  have hy1 : y ≠ 1 := by
    rintro rfl
    rw [orderOf_one] at hoy
    exact hq.one_lt.ne hoy
  obtain ⟨g, hg⟩ := F.cls_surjective (Multiplicative.ofAdd 1)
  obtain ⟨lam, hlam⟩ : g⁻¹ * y * g ∈ Subgroup.zpowers y := by
    have h : F.N.Normal := inferInstance
    rw [hy]
    simpa using h.conj_mem y hyN g⁻¹
  replace hlam : g⁻¹ * y * g = y ^ lam := hlam.symm
  -- `g ^ i` commutes with `y` iff `λ ^ i = 1`
  have hcomm : ∀ i : ℕ, Commute (g ^ i) y ↔ (lam : ZMod q) ^ i = 1 := by
    intro i
    have h1 := conj_pow hlam i 1
    rw [mul_one, zpow_one] at h1
    rw [← Int.cast_pow, ← Int.cast_one, ZMod.intCast_eq_intCast_iff, ← hoy,
      ← zpow_eq_zpow_iff_modEq, ← h1, zpow_one, mul_assoc, inv_mul_eq_iff_eq_mul, commute_iff_eq]
    exact eq_comm
  have hord : orderOf (lam : ZMod q) = M := by
    have key : ∀ i : ℕ, (lam : ZMod q) ^ i = 1 ↔ M ∣ i := by
      intro i
      rw [← hcomm, ← Int.natCast_dvd_natCast, ← cls_pow_mem_iff F hg, zpow_natCast]
      constructor
      · exact fun h => F.mem_ker_of_commute y hyN hy1 _ h
      · intro h
        rw [← hy] at h
        obtain ⟨j, hj⟩ := h
        rw [← hj]
        exact (Commute.refl y).zpow_left j
    exact Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ((key M).2 dvd_rfl))
      ((key _).1 (pow_orderOf_eq_one _))
  have hlam0 : (lam : ZMod q) ≠ 0 := by
    intro h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← hoy, orderOf_dvd_iff_zpow_eq_one, ← hlam] at h0
    apply hy1
    have : y = g * (g⁻¹ * y * g) * g⁻¹ := by group
    rw [this, h0]; group
  have hMq : M ∣ q - 1 := hord ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hlam0)
  have hM : 0 < M := Nat.pos_of_dvd_of_pos hMq (by have := hq.two_le; omega)
  rcases Nat.lt_or_ge 1 M with hM1 | hM1
  · refine ⟨g, y, lam, hy, hg, ⟨hM, hq.pos, ?_, hoy, hlam, ?_, ?_⟩, hord⟩
    · have hgM : g ^ M = 1 := by
        by_contra hne
        have hmem : g ^ M ∈ F.N := by
          have := (cls_pow_mem_iff F hg M).2 dvd_rfl
          rwa [zpow_natCast] at this
        have h1 := F.mem_ker_of_commute _ hmem hne g ((Commute.refl g).pow_right M)
        have h2 := (cls_pow_mem_iff F hg 1).1 (by rwa [zpow_one])
        have h3 := Int.le_of_dvd one_pos h2
        omega
      refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hgM) ?_
      have h1 := (cls_pow_mem_iff F hg (orderOf g)).1 (by
        rw [zpow_natCast, pow_orderOf_eq_one]; exact one_mem _)
      exact_mod_cast h1
    · rw [eq_bot_iff]
      rintro h ⟨h1, ⟨b, hb⟩⟩
      change g ^ b = h at hb
      subst hb
      rw [hy] at h1
      obtain ⟨c, rfl⟩ := (cls_pow_mem_iff F hg b).1 h1
      have hgM : g ^ M = 1 := by
        by_contra hne
        have hmem : g ^ M ∈ F.N := by
          have := (cls_pow_mem_iff F hg M).2 dvd_rfl
          rwa [zpow_natCast] at this
        have h1 := F.mem_ker_of_commute _ hmem hne g ((Commute.refl g).pow_right M)
        have h2 := (cls_pow_mem_iff F hg 1).1 (by rwa [zpow_one])
        have h3 := Int.le_of_dvd one_pos h2
        omega
      rw [Subgroup.mem_bot, zpow_mul, zpow_natCast, hgM, one_zpow]
    · rw [eq_top_iff]
      intro h _
      obtain ⟨z, hz⟩ := ZMod.intCast_surjective (Multiplicative.toAdd (F.cls h))
      have hmem : h * (g ^ z)⁻¹ ∈ F.N := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, hg, ← ofAdd_zsmul, zsmul_one, hz,
          ofAdd_toAdd, mul_inv_cancel]
      have : h = h * (g ^ z)⁻¹ * g ^ z := by group
      rw [this, hy]
      exact mul_mem (Subgroup.mem_sup_left hmem) (Subgroup.mem_sup_right ⟨z, rfl⟩)
  · obtain rfl : M = 1 := by omega
    have htop : F.N = ⊤ := by
      rw [eq_top_iff]; intro h _
      exact MonoidHom.mem_ker.2 (Subsingleton.elim (α := ZMod 1) _ _)
    refine ⟨1, y, 1, hy, Subsingleton.elim (α := ZMod 1) _ _,
      ⟨one_pos, hq.pos, orderOf_one, hoy, by simp, by simp, ?_⟩, by simp⟩
    rw [hy, htop, top_sup_eq]

/-- **No fewer.** Every split metacyclic group `C_M ⋉ C_q` with `q` prime and faithful action
carries such data, with `N = ⟨y⟩`. -/
theorem frobeniusData_of_split (hq : q.Prime) {x y : Q} {lam : ℤ}
    (h : IsSplitMetacyclic M q lam x y) (hlam : orderOf (lam : ZMod q) = M) :
    ∃ F : FrobeniusData Q M q, F.N = Subgroup.zpowers y := by
  have : Fact q.Prime := ⟨hq⟩
  have hN := normal_zpowers h
  have hc := isComplement' h
  have hcard : Nat.card (Q ⧸ Subgroup.zpowers y) = M := by
    rw [← h.orderOf_x, ← Nat.card_zpowers x]
    exact hc.symm.index_eq_card
  have hdecomp : ∀ g : Q, ∃ (a : ℤ) (i : ℕ), g = y ^ a * x ^ i := by
    intro g
    have hg : g ∈ (Subgroup.zpowers y ⊔ Subgroup.zpowers x : Subgroup Q) := by
      rw [h.sup_eq_top]; trivial
    rw [← SetLike.mem_coe, Subgroup.normal_mul] at hg
    obtain ⟨_, ⟨a, rfl⟩, c, hc, rfl⟩ := hg
    obtain ⟨i, rfl⟩ := exists_pow_of_mem h hc
    exact ⟨a, i, rfl⟩
  have hcyc : IsCyclic (Q ⧸ Subgroup.zpowers y) := by
    refine ⟨QuotientGroup.mk x, fun g => ?_⟩
    induction g using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨a, i, rfl⟩ := hdecomp g
      refine ⟨i, ?_⟩
      change (QuotientGroup.mk x : Q ⧸ Subgroup.zpowers y) ^ (i : ℤ) = _
      rw [zpow_natCast, ← QuotientGroup.mk_pow, QuotientGroup.eq]
      have := conj_pow h.conj_y i a
      rw [← mul_assoc, this]
      exact ⟨_, rfl⟩
  obtain ⟨e⟩ : Nonempty (Multiplicative (ZMod M) ≃* Q ⧸ Subgroup.zpowers y) := by
    rw [← hcard]; exact ⟨zmodCyclicMulEquiv hcyc⟩
  have hker : (e.symm.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.zpowers y))).ker =
      Subgroup.zpowers y := by
    ext g
    simp
  refine ⟨⟨e.symm.toMonoidHom.comp (QuotientGroup.mk' _),
    e.symm.surjective.comp (QuotientGroup.mk'_surjective _), ?_, ?_⟩, hker⟩
  · rw [hker, Nat.card_zpowers, h.orderOf_y]
  · rw [hker]
    rintro _ ⟨j, rfl⟩ hj1 g hcomm
    change y ^ j ≠ 1 at hj1
    change Commute g (y ^ j) at hcomm
    obtain ⟨a, i, rfl⟩ := hdecomp g
    have h1 : (x ^ i)⁻¹ * y ^ j * x ^ i = y ^ j := by
      have h2 : Commute (x ^ i) (y ^ j) := by
        have h3 : Commute (y ^ a)⁻¹ (y ^ j) := ((Commute.refl y).zpow_zpow a j).inv_left
        have := h3.mul_left hcomm
        rwa [inv_mul_cancel_left] at this
      rw [mul_assoc, ← h2.eq, inv_mul_cancel_left]
    rw [conj_pow h.conj_y, zpow_eq_zpow_iff_modEq, h.orderOf_y, ← ZMod.intCast_eq_intCast_iff,
      Int.cast_mul, Int.cast_pow] at h1
    have hj0 : (j : ZMod q) ≠ 0 := by
      intro h0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← h.orderOf_y, orderOf_dvd_iff_zpow_eq_one] at h0
      exact hj1 h0
    have h2 : (lam : ZMod q) ^ i = 1 := mul_right_cancel₀ hj0 (by rw [h1, one_mul])
    rw [← orderOf_dvd_iff_pow_eq_one, hlam, ← h.orderOf_x, orderOf_dvd_iff_pow_eq_one] at h2
    rw [h2, mul_one]
    exact ⟨a, rfl⟩

/-- **For `q` prime, `FrobeniusData Q M q` exists exactly when `Q` is `C_M ⋉ C_q` with faithful
action.** The conditions `M ≥ 1` and `M ∣ q - 1` are consequences. -/
theorem nonempty_frobeniusData_iff (hq : q.Prime) :
    Nonempty (FrobeniusData Q M q) ↔
      ∃ (x y : Q) (lam : ℤ), IsSplitMetacyclic M q lam x y ∧ orderOf (lam : ZMod q) = M := by
  constructor
  · rintro ⟨F⟩
    obtain ⟨x, y, lam, -, -, h1, h2⟩ := split_of_frobeniusData hq F
    exact ⟨x, y, lam, h1, h2⟩
  · rintro ⟨x, y, lam, h1, h2⟩
    obtain ⟨F, -⟩ := frobeniusData_of_split hq h1 h2
    exact ⟨F⟩

/-- For `q` prime, `N` does not depend on the data: `LA(A,b)` and `LA_s(A,b)` are properties of the
group `Q`, as in the paper. -/
theorem N_unique (hq : q.Prime) (F F' : FrobeniusData Q M q) : F.N = F'.N := by
  have key : ∀ F F' : FrobeniusData Q M q, F'.N ≤ F.N := by
    intro F F' g hg
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨x, y, lam, -, -, h, hord⟩ := split_of_frobeniusData hq F
    have hlam0 : (lam : ZMod q) ≠ 0 := by
      intro h0
      have h1 : (lam : ZMod q) ^ M = 1 := by rw [← hord]; exact pow_orderOf_eq_one _
      rw [h0, zero_pow h.pos_left.ne'] at h1
      exact zero_ne_one h1
    have hMq : M ∣ q - 1 := hord ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hlam0)
    have hcop : Nat.Coprime q M := by
      refine (Nat.Prime.coprime_iff_not_dvd hq).2 fun hd => ?_
      have := Nat.le_of_dvd (by have := hq.two_le; omega) (hd.trans hMq)
      have := hq.two_le
      omega
    have h1 : g ^ q = 1 := by
      have := pow_card_eq_one' (x := (⟨g, hg⟩ : F'.N))
      rw [F'.card_ker] at this
      exact congrArg Subtype.val this
    have h2 : F.cls g ^ q = 1 := by rw [← map_pow, h1, map_one]
    have h3 : F.cls g ^ M = 1 := by
      have : F.cls g ^ Nat.card (Multiplicative (ZMod M)) = 1 := pow_card_eq_one'
      rwa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at this
    have h4 := pow_gcd_eq_one.2 ⟨h2, h3⟩
    rw [hcop.gcd_eq_one, pow_one] at h4
    exact h4
  exact le_antisymm (key F' F) (key F F')

end Frobenius

/-! ## Blocks and the local alternative on dihedral groups -/

section LocalAlternative

/-- The parity of the number of reflections. -/
def parity (n : ℕ) : DihedralGroup n →* Multiplicative (ZMod 2) :=
  MonoidHom.mk' (fun | r _ => 1 | sr _ => Multiplicative.ofAdd 1) (by
    rintro (i | i) (j | j) <;> first | rfl | (simp; rfl))

theorem mem_ker_parity {n : ℕ} (g : DihedralGroup n) : g ∈ (parity n).ker ↔ ∃ i, g = r i := by
  rcases g with i | i
  · exact ⟨fun _ => ⟨i, rfl⟩, fun _ => rfl⟩
  · refine ⟨fun h => ?_, by rintro ⟨j, hj⟩; cases hj⟩
    exact absurd (show (Multiplicative.ofAdd (1 : ZMod 2)) = 1 from h) (by decide)

/-- The data of the dihedral group of order `2n`, when `C_n` has no element of order `2`. -/
def dihedralData (n : ℕ) (hn : ∀ i : ZMod n, 2 * i = 0 → i = 0) :
    FrobeniusData (DihedralGroup n) 2 n where
  cls := parity n
  cls_surjective a := by
    obtain rfl | rfl : a = 1 ∨ a = Multiplicative.ofAdd 1 := by revert a; decide
    exacts [⟨1, rfl⟩, ⟨sr 0, rfl⟩]
  card_ker := by
    have h : (parity n).ker = Subgroup.zpowers (r 1) := by
      ext g
      rw [mem_ker_parity]
      constructor
      · rintro ⟨i, rfl⟩
        refine ⟨(i.cast : ℤ), ?_⟩
        change (r 1 : DihedralGroup n) ^ (i.cast : ℤ) = r i
        rw [r_one_zpow, ZMod.intCast_zmod_cast]
      · rintro ⟨z, rfl⟩
        exact ⟨z, r_one_zpow z⟩
    rw [h, Nat.card_zpowers, orderOf_r_one]
  mem_ker_of_commute := by
    intro h hh h1 g hg
    obtain ⟨i, rfl⟩ := (mem_ker_parity h).1 hh
    rcases g with j | j
    · exact (mem_ker_parity _).2 ⟨j, rfl⟩
    · exfalso
      have h2 : sr j * r i = r i * sr j := hg
      rw [sr_mul_r, r_mul_sr, sr.injEq, ← sub_eq_zero] at h2
      exact h1 (by rw [hn i (by linear_combination h2)]; rfl)

/-- **The primality of `q` is not part of the structure**: it has to be a hypothesis of every
theorem which needs it. There are data with `q = 9`, with `q = 1`, and with `q = 0` and infinite
kernel. There are none with `M = 2`, `q = 4` for the dihedral group of order 8, where the action is
faithful but a non-identity element of `N` is central. -/
example : Nonempty (FrobeniusData (DihedralGroup 9) 2 9) ∧
    Nonempty (FrobeniusData (Multiplicative (ZMod 5)) 5 1) ∧
    Nonempty (FrobeniusData (DihedralGroup 0) 2 0) ∧
    IsEmpty (FrobeniusData (DihedralGroup 4) 2 4) := by
  refine ⟨⟨dihedralData 9 (by decide)⟩, ⟨⟨MonoidHom.id _, Function.surjective_id, by simp, ?_⟩⟩,
    ⟨dihedralData 0 (show ∀ i : ℤ, 2 * i = 0 → i = 0 from fun i hi => by omega)⟩, ⟨fun F => ?_⟩⟩
  · exact fun h hh h1 => absurd hh h1
  · -- the square `r 2` of the class of `r 1` is central and lies in `N`
    have hsq : ∀ a : Multiplicative (ZMod 2), a * a = 1 := by decide
    have h2 : (r 2 : DihedralGroup 4) ∈ F.cls.ker := by
      rw [MonoidHom.mem_ker, show (r 2 : DihedralGroup 4) = r 1 * r 1 from by decide, map_mul, hsq]
    have htop : ∀ g : DihedralGroup 4, g ∈ F.cls.ker := fun g =>
      F.mem_ker_of_commute _ h2 (by decide) g (by
        revert g; simp only [commute_iff_eq]; decide)
    obtain ⟨g, hg⟩ := F.cls_surjective (Multiplicative.ofAdd 1)
    have := MonoidHom.mem_ker.1 (htop g)
    rw [hg] at this
    exact absurd this (by decide)

/-- The automorphism `(a, b) ↦ (b, a + b)` of order `3` of `C₂ × C₂`. -/
def rot : MulAut (Multiplicative (ZMod 2 × ZMod 2)) where
  toFun v := .ofAdd (v.toAdd.2, v.toAdd.1 + v.toAdd.2)
  invFun v := .ofAdd (v.toAdd.1 + v.toAdd.2, v.toAdd.1)
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide

/-- The action of `C₃` on `C₂ × C₂` by the powers of `rot`. -/
def rotHom : Multiplicative (ZMod 3) →* MulAut (Multiplicative (ZMod 2 × ZMod 2)) :=
  MonoidHom.mk' (fun i => rot ^ i.toAdd.val) (by
    intro i j; ext1 v; revert i j v; decide)

/-- For `q` not prime the kernel need not even be cyclic: the group `(C₂ × C₂) ⋊ C₃` of order 12
has `FrobeniusData` with `M = 3` and `q = 4`, and the squares of the elements of `N` are trivial. -/
example : ∃ F : FrobeniusData (Multiplicative (ZMod 2 × ZMod 2) ⋊[rotHom] Multiplicative (ZMod 3))
    3 4, ∀ h ∈ F.N, h ^ 2 = 1 := by
  have key : ∀ (a b : Multiplicative (ZMod 2 × ZMod 2)) (i : Multiplicative (ZMod 3)), a ≠ 1 →
      b * rotHom i a = a * b → i = 1 := by decide
  refine ⟨⟨SemidirectProduct.rightHom, SemidirectProduct.rightHom_surjective, ?_, ?_⟩, ?_⟩
  · rw [← SemidirectProduct.range_inl_eq_ker_rightHom,
      ← Nat.card_congr (MonoidHom.ofInjective SemidirectProduct.inl_injective).toEquiv]
    simp
  · rintro ⟨a, c⟩ hc h1 ⟨b, i⟩ hcomm
    obtain rfl : c = 1 := hc
    have h2 := congrArg SemidirectProduct.left hcomm.eq
    simp only [SemidirectProduct.mul_left, map_one, MulAut.one_apply] at h2
    exact key a b i (fun h => h1 (by rw [h]; rfl)) h2
  · rintro ⟨a, c⟩ hc
    obtain rfl : c = 1 := hc
    have h3 : a * a = 1 := by revert a; decide
    rw [pow_two]
    ext1
    · simpa using h3
    · simp

/-- Weight `2` for a rotation, `1` for a reflection: every `N`-block has weight at least `2`. -/
def wt {n : ℕ} : DihedralGroup n → ℕ
  | r _ => 2
  | sr _ => 1

theorem two_le_wt {n : ℕ} (hn : ∀ i : ZMod n, 2 * i = 0 → i = 0)
    {T : Multiset (DihedralGroup n)} (hT : IsBlock (dihedralData n hn).N T) :
    2 ≤ (T.map wt).sum := by
  have hpos : ∀ g : DihedralGroup n, 1 ≤ wt g := by rintro (i | i) <;> simp [wt]
  obtain ⟨h0, a, ⟨l, rfl, rfl⟩, ha⟩ := hT
  match l with
  | [] => simp at h0
  | [g] =>
    obtain ⟨i, hi⟩ := (mem_ker_parity _).1 ha
    simp only [List.prod_singleton] at hi
    simp [hi, wt]
  | g :: h :: l =>
    have h1 := hpos g
    have h2 := hpos h
    simp only [Multiset.map_coe, List.map_cons, Multiset.sum_coe, List.sum_cons]
    omega

/-- In the group of order 6, two distinct reflections form a minimal `N`-block. -/
example : IsMinimalBlock (dihedralData 3 (by decide)).N {sr 0, sr 1} := by
  refine ⟨⟨by simp, r 1, ⟨[sr 0, sr 1], rfl, by decide⟩, (mem_ker_parity _).2 ⟨_, rfl⟩⟩, ?_⟩
  intro T hT hB
  have h2 := two_le_wt _ hB
  obtain ⟨g, hg⟩ := Multiset.lt_iff_cons_le.1 hT
  have h3 : ((g ::ₘ T).map wt).sum ≤ 2 := by
    obtain ⟨R, hR⟩ := Multiset.le_iff_exists_add.1 hg
    have := congrArg (fun S => (Multiset.map wt S).sum) hR
    simp [wt] at this ⊢
    omega
  have h4 : 1 ≤ wt g := by rcases g with i | i <;> simp [wt]
  simp at h3
  omega

/-- Two terms of `N` form a block which is not minimal: all the proper subsequences count. -/
example : IsBlock (dihedralData 3 (by decide)).N {r 1, r 2} ∧
    ¬ IsMinimalBlock (dihedralData 3 (by decide)).N {r 1, r 2} := by
  refine ⟨⟨by simp, r 0, ⟨[r 1, r 2], rfl, by decide⟩, (mem_ker_parity _).2 ⟨_, rfl⟩⟩, fun h => ?_⟩
  exact h.2 {r 1} (lt_of_le_of_ne (by decide) (by decide))
    ⟨by simp, r 1, ⟨[r 1], rfl, by simp⟩, (mem_ker_parity _).2 ⟨_, rfl⟩⟩

/-- A longer block which is not minimal. -/
example : IsBlock (dihedralData 3 (by decide)).N {sr 0, sr 1, r 1} ∧
    ¬ IsMinimalBlock (dihedralData 3 (by decide)).N {sr 0, sr 1, r 1} := by
  refine ⟨⟨by simp, r 2, ⟨[sr 0, sr 1, r 1], rfl, by decide⟩, (mem_ker_parity _).2 ⟨_, rfl⟩⟩, ?_⟩
  intro h
  exact h.2 {r 1} (lt_of_le_of_ne (by decide) (by decide))
    ⟨by simp, r 1, ⟨[r 1], rfl, by simp⟩, (mem_ker_parity _).2 ⟨_, rfl⟩⟩

/-- A reflection is not an `N`-block. -/
example : ¬ IsBlock (dihedralData 3 (by decide)).N {sr 0} := fun h =>
  absurd (two_le_wt _ h) (by simp [wt])

/-- "For `b = 1`, condition (I_s) holds": `LA_s(A,1)` and `LA(A,1)` in the group of order 6, for
every `A ≥ 1`. -/
example {A : ℕ} (hA : 1 ≤ A) :
    (dihedralData 3 (by decide)).LAs A 1 ∧ (dihedralData 3 (by decide)).LA A 1 := by
  have key : ∀ S : Multiset (DihedralGroup 3), S.card = A * 3 + 1 * 2 - 1 →
      HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ 3) (A + 1 - 1) S := fun S hS => by
    rw [Nat.add_sub_cancel]
    exact values_dihedral_three.2.1 A hA S (by omega)
  exact ⟨fun S hS => .inl (key S hS),
    fun S hS => .inl (hasDisjoint_mono (fun _ hT => hT.1) (key S hS))⟩

theorem exists_eq_map_add_map {n : ℕ} (S : Multiset (DihedralGroup n)) :
    ∃ R T : Multiset (ZMod n), S = R.map r + T.map sr := by
  induction S using Multiset.induction_on with
  | empty => exact ⟨0, 0, rfl⟩
  | cons g S ih =>
    obtain ⟨R, T, rfl⟩ := ih
    rcases g with i | i
    · exact ⟨i ::ₘ R, T, by simp⟩
    · exact ⟨R, i ::ₘ T, by simp⟩

/-- Every rotation is an `N`-block, and so is every pair of reflections. -/
theorem hasDisjoint_isBlock_dihedral {n : ℕ} (hn : ∀ i : ZMod n, 2 * i = 0 → i = 0)
    (R T : Multiset (ZMod n)) :
    HasDisjoint (IsBlock (dihedralData n hn).N) (R.card + T.card / 2) (R.map r + T.map sr) := by
  induction R using Multiset.induction_on with
  | cons i R ih =>
    rw [Multiset.card_cons, add_right_comm, hasDisjoint_succ]
    refine ⟨{r i}, by simp,
      ⟨by simp, r i, ⟨[r i], rfl, by simp⟩, (mem_ker_parity _).2 ⟨_, rfl⟩⟩, ?_⟩
    rw [Multiset.map_cons, Multiset.cons_add, ← Multiset.singleton_add, add_tsub_cancel_left]
    exact ih
  | empty =>
    induction hc : T.card using Nat.strong_induction_on generalizing T with
    | ind c ih =>
      rcases lt_or_ge c 2 with h | h
      · rw [Nat.div_eq_of_lt h]; exact hasDisjoint_zero _ _
      · obtain ⟨a, T, rfl⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < T.card) |>.imp
          fun a ha => Multiset.exists_cons_of_mem ha
        rw [Multiset.card_cons] at hc
        obtain ⟨b, T, rfl⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < T.card) |>.imp
          fun a ha => Multiset.exists_cons_of_mem ha
        rw [Multiset.card_cons] at hc
        have := ih T.card (by omega) T rfl
        rw [show Multiset.card (0 : Multiset (ZMod n)) + c / 2 = 0 + T.card / 2 + 1 by
          rw [Multiset.card_zero]; omega, hasDisjoint_succ]
        refine ⟨{sr a, sr b}, by simp, ⟨by simp, sr a * sr b, ⟨[sr a, sr b], rfl, by simp⟩,
          (mem_ker_parity _).2 ⟨b - a, by simp⟩⟩, ?_⟩
        have hS : Multiset.map r (0 : Multiset (ZMod n)) + (a ::ₘ b ::ₘ T).map sr =
            {sr a, sr b} + (Multiset.map r (0 : Multiset (ZMod n)) + T.map sr) := by simp
        rw [hS, add_tsub_cancel_left]
        simpa using this

/-- **`LA_s(1,2)` in the group of order 6**: every sequence of length `3 + 4 - 1 = 6` contains two
disjoint short product-one subsequences or four disjoint `N`-blocks. With at most four reflections
there are four blocks; with five, two of them are equal, and four terms remain. -/
theorem dihedral_three_LAs_one_two : (dihedralData 3 (by decide)).LAs 1 2 := by
  intro S hS
  obtain ⟨R, T, rfl⟩ := exists_eq_map_add_map S
  have hcard : R.card + T.card = 6 := by simpa using hS
  rcases Nat.lt_or_ge T.card 5 with hT | hT
  · exact .inr (hasDisjoint_of_le (by omega) (hasDisjoint_isBlock_dihedral _ R T))
  · left
    have hdup : ¬ T.Nodup := fun h => by
      have := Finset.card_le_univ (⟨T, h⟩ : Finset (ZMod 3))
      rw [ZMod.card] at this
      change T.card ≤ 3 at this
      omega
    rw [Multiset.nodup_iff_le] at hdup
    push Not at hdup
    obtain ⟨a, ha⟩ := hdup
    obtain ⟨T, rfl⟩ := Multiset.le_iff_exists_add.1 ha
    have hle : ({sr a, sr a} : Multiset (DihedralGroup 3)) ≤
        R.map r + (a ::ₘ a ::ₘ 0 + T).map sr := by
      rw [Multiset.map_add]
      exact (Multiset.le_add_right _ _).trans (Multiset.le_add_left _ _)
    refine (hasDisjoint_succ _ _ _).2 ⟨{sr a, sr a}, hle,
      ⟨⟨by simp, [sr a, sr a], rfl, by simp⟩, by simp⟩, (hasDisjoint_one _ _).2 ?_⟩
    refine dihedral_three_short _ ?_
    rw [Multiset.card_sub hle]
    simp at hcard ⊢
    omega

/-- "For `b > 1`, even condition (I) need not hold, which motivates the introduction of (II)": the
three reflections and `r₁^{[3]}` do not contain two disjoint product-one subsequences, and contain
four disjoint `N`-blocks but not five. Six reflections do not contain four blocks. -/
example :
    ¬ HasDisjoint IsProductOne 2
      ({sr 0, sr 1, sr 2, r 1, r 1, r 1} : Multiset (DihedralGroup 3)) ∧
    HasDisjoint (IsBlock (dihedralData 3 (by decide)).N) 4 {sr 0, sr 1, sr 2, r 1, r 1, r 1} ∧
    ¬ HasDisjoint (IsBlock (dihedralData 3 (by decide)).N) 5 {sr 0, sr 1, sr 2, r 1, r 1, r 1} ∧
    ¬ HasDisjoint (IsBlock (dihedralData 3 (by decide)).N) 4 (Multiset.replicate 6 (sr 0)) := by
  refine ⟨fun h => ?_, ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨T, hT, h1, h2⟩ := (hasDisjoint_succ _ _ _).1 h
    rw [hasDisjoint_one] at h2
    revert h2
    have key : ∀ t ∈ ([sr 0, sr 1, sr 2, r 1, r 1, r 1] : List (DihedralGroup 3)).sublists',
        (t ≠ [] ∧ (1 : DihedralGroup 3) ∈ t.permutations'.map List.prod) →
        ∀ u ∈ (([sr 0, sr 1, sr 2, r 1, r 1, r 1] : List (DihedralGroup 3)).diff t).sublists',
          ¬ (u ≠ [] ∧ (1 : DihedralGroup 3) ∈ u.permutations'.map List.prod) := by
      decide +kernel
    have := exists_le_coe (fun T => IsProductOne T ∧
      ∃ U ≤ (([sr 0, sr 1, sr 2, r 1, r 1, r 1] : List (DihedralGroup 3)) :
        Multiset (DihedralGroup 3)) - T,
        IsProductOne U) [sr 0, sr 1, sr 2, r 1, r 1, r 1]
    intro h2
    obtain ⟨t, ht, h3, h4⟩ := this.1 ⟨T, hT, h1, h2⟩
    rw [Multiset.coe_sub, exists_le_coe] at h4
    obtain ⟨u, hu, h4⟩ := h4
    exact key t ht ((isProductOne_coe t).1 h3) u hu ((isProductOne_coe u).1 h4)
  · have hS : ({sr 0, sr 1, sr 2, r 1, r 1, r 1} : Multiset (DihedralGroup 3)) =
        Multiset.map r {1, 1, 1} + Multiset.map sr {0, 1, 2} := by decide
    rw [hS]
    exact hasDisjoint_isBlock_dihedral (n := 3) (by decide) {1, 1, 1} {0, 1, 2}
  · have := mul_le_weight wt h fun T _ hT => two_le_wt _ hT
    simp [wt] at this
  · have := mul_le_weight wt h fun T _ hT => two_le_wt _ hT
    simp [wt] at this

/-- The numbers of `loc:def:alternative` computed by hand for `(M,q) = (2,5)` and `(A,b) = (1,2)`:
length `5 + 4 - 1 = 8`, and `1 + 2 - 1 = 2` product-one subsequences or `5 + 2 - 1 = 6` blocks. -/
example {Q : Type*} [Group Q] (F : FrobeniusData Q 2 5) :
    (F.LA 1 2 ↔ ∀ S : Multiset Q, S.card = 8 →
      HasDisjoint IsProductOne 2 S ∨ HasDisjoint (IsBlock F.N) 6 S) ∧
    (F.LAs 1 2 ↔ ∀ S : Multiset Q, S.card = 8 →
      HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ 5) 2 S ∨ HasDisjoint (IsBlock F.N) 6 S) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-- "Clearly, `LA_s(A,b)` implies `LA(A,b)`." -/
example {Q : Type*} [Group Q] {M q A b : ℕ} (F : FrobeniusData Q M q) (h : F.LAs A b) :
    F.LA A b := fun S hS =>
  (h S hS).imp_left (hasDisjoint_mono fun _ hT => hT.1)

/-- "The length in the definition is best possible": for all `A, b ≥ 1` and `q` prime there is a
sequence shorter by one term which satisfies neither (I) nor (II). -/
example {Q : Type*} [Group Q] {M q A b : ℕ} (hq : q.Prime) (F : FrobeniusData Q M q) (hA : 1 ≤ A)
    (hb : 1 ≤ b) : ∃ S : Multiset Q, S.card + 1 = A * q + b * M - 1 ∧
      ¬ HasDisjoint IsProductOne (A + b - 1) S ∧
      ¬ HasDisjoint (IsBlock F.N) (A * q + b - 1) S := by
  obtain ⟨x, y, lam, hN, -, h, -⟩ := split_of_frobeniusData hq F
  obtain ⟨h1, h2, h3⟩ := not_hasDisjoint_extremalSeq h hA hb
  have h4 : 0 < b * M := Nat.mul_pos hb h.pos_left
  have h5 : 0 < A * q := Nat.mul_pos hA h.pos_right
  exact ⟨_, by rw [h1]; omega, h2, hN ▸ h3⟩

/-- The example after `loc:thm:dihedral`: `q = 5`, `(A,b) = (1,2)`, all five reflections and three
copies of a generator of `N`. The sequence has length `Aq + bM - 1`, is `2`-short-free, does not
contain `Aq + b - 1 = 6` disjoint `N`-blocks, but contains `A + b - 1 = 2` disjoint short
product-one subsequences. -/
def exampleSeq : Multiset (DihedralGroup 5) :=
  ↑([sr 0, sr 1, sr 2, sr 3, sr 4, r 1, r 1, r 1] : List (DihedralGroup 5))

example : exampleSeq.card = 1 * 5 + 2 * 2 - 1 := rfl

/-- It is `2`-short-free and not `3`-short-free, because of `s₁ s₀ r₁`. -/
example : IsShortFree 2 exampleSeq ∧ ¬ IsShortFree 3 exampleSeq := by
  constructor
  · rw [IsShortFree, exampleSeq, exists_le_coe]
    simp only [isProductOne_coe, Multiset.coe_card, and_comm (b := List.length _ ≤ 2)]
    decide +kernel
  · exact fun h => h ⟨([sr 1, sr 0, r 1] : List (DihedralGroup 5)), by decide,
      (isProductOne_coe _).2 (by decide), by decide⟩

example : ¬ HasDisjoint (IsBlock (dihedralData 5 (by decide)).N) (1 * 5 + 2 - 1) exampleSeq := by
  intro h
  have := mul_le_weight wt h fun T _ hT => two_le_wt _ hT
  simp [exampleSeq, wt] at this

example : HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ 5) (1 + 2 - 1) exampleSeq := by
  refine ⟨{(([sr 1, sr 0, r 1] : List (DihedralGroup 5)) : Multiset (DihedralGroup 5)),
    (([sr 4, sr 2, r 1, r 1] : List (DihedralGroup 5)) : Multiset (DihedralGroup 5))}, rfl, ?_,
    by decide⟩
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
    forall_eq_or_imp, forall_eq, isProductOne_coe, Multiset.coe_card]
  decide

end LocalAlternative

end Davenport.SemanticChecks

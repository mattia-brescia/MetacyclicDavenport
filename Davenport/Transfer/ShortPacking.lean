/-
Copyright (c) 2026 Mattia Brescia. Released under the Apache 2.0 license (see the file LICENSE).
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Invariants.Defs
public import Mathlib.GroupTheory.QuotientGroup.Defs
import Davenport.Invariants.Basic
import Davenport.Sequences.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Ring

/-!
# Passing to a quotient and to the corresponding normal subgroup

This file covers `lem:inductive-short-packing` and the general form of the lower bound
`eq:intro-lower`.

## Main statements

* `Davenport.hasDisjoint_isBlock_of_sLE` : `lem:inductive-short-packing`, part (1).
* `Davenport.sLE_mul_le` : `lem:inductive-short-packing`, part (2).
* `Davenport.smallDavenport_le_smallDavenport_quotient` : `lem:inductive-short-packing`, part (3).
* `Davenport.smallDavenport_le_add_mul_fInv`, `Davenport.sLE_fInv_mul_fInv_le`,
  `Davenport.smallDavenport_le_fInv_mul_add` and `Davenport.fInv_le_fInv_mul_fInv` : the bounds of
  Babu, Bera, Ghosh and Sury in terms of the invariant `f`, which the paper deduces from the lemma.
* `Davenport.smallDavenport_add_smallDavenport_quotient_le` :
  `𝖽ₖ(A) + 𝖽(G/A) ≤ 𝖽ₖ(G)` for every normal subgroup `A`.
-/

@[expose] public section

namespace Davenport

variable {G : Type*} [Group G]

/-- Disjoint product-one subsequences of the image of `S` in `G/A` are the images of disjoint
`A`-blocks. -/
theorem hasDisjoint_map_mk_iff (A : Subgroup G) [A.Normal] {k : ℕ} {S : Multiset G} :
    HasDisjoint IsProductOne k (S.map (QuotientGroup.mk' A)) ↔ HasDisjoint (IsBlock A) k S := by
  rw [hasDisjoint_map_iff]
  simp only [← isBlock_iff_isProductOne_map]

/-- `lem:inductive-short-packing`, part (1): for every `r ≥ 1`, every sequence over `G` of length at
least `𝗌_{≤ℓ}(G/A) + (r-1)ℓ` contains `r` pairwise disjoint `A`-blocks, each of length at most
`ℓ`. -/
theorem hasDisjoint_isBlock_of_sLE (A : Subgroup G) [A.Normal] {ℓ r : ℕ} {S : Multiset G}
    (hS : sLE ℓ (G ⧸ A) + ((r - 1) * ℓ : ℕ) ≤ S.card) :
    HasDisjoint (fun B => IsBlock A B ∧ B.card ≤ ℓ) r S := by
  induction hs : sLE ℓ (G ⧸ A) using ENat.recTopCoe with
  | top => simp [hs] at hS
  | coe s =>
    rw [hs, ← Nat.cast_add, Nat.cast_le] at hS
    refine hasDisjoint_of_forall_exists (n := s) (fun U hU => ?_) r hS
    obtain ⟨T, hTU, hT, hcard⟩ := sLE_le_natCast_iff.1 hs.le (U.map (QuotientGroup.mk' A))
      (by rwa [Multiset.card_map])
    obtain ⟨B, hBU, rfl⟩ := exists_le_map_eq _ hTU
    exact ⟨B, hBU, (isBlock_iff_isProductOne_map A).2 hT, by rwa [Multiset.card_map] at hcard⟩

/-- `lem:inductive-short-packing`, part (2):
`𝗌_{≤ℓℓ'}(G) ≤ ℓ(𝗌_{≤ℓ'}(A) - 1) + 𝗌_{≤ℓ}(G/A)`. -/
theorem sLE_mul_le (A : Subgroup G) [A.Normal] {ℓ ℓ' : ℕ} (hℓ : 1 ≤ ℓ) :
    sLE (ℓ * ℓ') G ≤ ℓ * (sLE ℓ' A - 1) + sLE ℓ (G ⧸ A) := by
  induction hs : sLE ℓ (G ⧸ A) using ENat.recTopCoe with
  | top => simp
  | coe s =>
    induction hs' : sLE ℓ' A using ENat.recTopCoe with
    | top =>
      have : ((ℓ : ℕ) : ℕ∞) ≠ 0 := by
        rw [Nat.cast_ne_zero]; omega
      simp [ENat.mul_top this]
    | coe s' =>
      have h : ((ℓ : ℕ∞) * ((s' : ℕ∞) - 1) + s) = ((ℓ * (s' - 1) + s : ℕ) : ℕ∞) := by
        push_cast
        rfl
      rw [h, sLE_le_natCast_iff]
      intro S hS
      have h1 : HasDisjoint (fun B => IsBlock A B ∧ B.card ≤ ℓ) s' S := by
        refine hasDisjoint_isBlock_of_sLE A ?_
        rw [hs, ← Nat.cast_add, Nat.cast_le]
        calc s + (s' - 1) * ℓ = ℓ * (s' - 1) + s := by ring
          _ ≤ S.card := hS
      refine hasDisjoint_one.1 (h1.of_blocks_card_le (j := 1) fun T hT => hasDisjoint_one.2 ?_)
      exact sLE_le_natCast_iff.1 hs'.le T hT.ge

/-- `lem:inductive-short-packing`, part (3): `𝖽ₖ(G) ≤ 𝖽_{𝖽ₖ(A)+1}(G/A)`. -/
theorem smallDavenport_le_smallDavenport_quotient [Finite G] (A : Subgroup G) [A.Normal] (k : ℕ) :
    smallDavenport k G ≤ smallDavenport (smallDavenport k A + 1) (G ⧸ A) := by
  rw [smallDavenport_le_iff]
  intro S hS
  have h1 : HasDisjoint IsProductOne (smallDavenport k A + 1) (S.map (QuotientGroup.mk' A)) :=
    hasDisjoint_of_smallDavenport_lt (by rwa [Multiset.card_map])
  rw [hasDisjoint_map_mk_iff] at h1
  exact h1.of_isBlock fun T hT => hasDisjoint_of_smallDavenport_lt (by omega)

/-! ### Bounds in terms of the invariant `f` -/

/-- `𝖽ₖ(G) ≤ 𝖽(G) + (k-1)f(G)`: part (1) of `lem:inductive-short-packing` with `A = 1`. -/
theorem smallDavenport_le_add_mul_fInv (G : Type*) [Group G] [Finite G] (k : ℕ) :
    smallDavenport k G ≤ smallDavenport 1 G + (k - 1) * fInv G :=
  smallDavenport_le_of_forall fun S hS =>
    (hasDisjoint_of_forall_exists (n := smallDavenport 1 G + 1)
      (fun _ hU => exists_isProductOne_card_le_fInv hU) k (by omega)).mono fun _ _ hT => hT.1

/-- `𝗌_{≤f(A)f(G/A)}(G) ≤ f(G/A)𝖽(A) + 𝖽(G/A) + 1`: part (2) of `lem:inductive-short-packing` with
`ℓ = f(G/A)` and `ℓ' = f(A)`. -/
theorem sLE_fInv_mul_fInv_le [Finite G] (A : Subgroup G) [A.Normal] :
    sLE (fInv A * fInv (G ⧸ A)) G ≤
      (fInv (G ⧸ A) * smallDavenport 1 A + smallDavenport 1 (G ⧸ A) + 1 : ℕ) := by
  have h := sLE_mul_le A (ℓ' := fInv A) (fInv_pos (G ⧸ A))
  rw [sLE_fInv A, sLE_fInv (G ⧸ A), mul_comm (fInv (G ⧸ A)) (fInv A)] at h
  refine h.trans (le_of_eq ?_)
  norm_cast

/-- `𝖽(G) ≤ f(G/A)𝖽(A) + 𝖽(G/A)`. -/
theorem smallDavenport_le_fInv_mul_add [Finite G] (A : Subgroup G) [A.Normal] :
    smallDavenport 1 G ≤ fInv (G ⧸ A) * smallDavenport 1 A + smallDavenport 1 (G ⧸ A) :=
  smallDavenport_le_of_sLE_le (sLE_fInv_mul_fInv_le A)

/-- If equality holds in `Davenport.smallDavenport_le_fInv_mul_add`, then `f(G) ≤ f(A)f(G/A)`. -/
theorem fInv_le_fInv_mul_fInv [Finite G] (A : Subgroup G) [A.Normal]
    (h : smallDavenport 1 G =
      fInv (G ⧸ A) * smallDavenport 1 A + smallDavenport 1 (G ⧸ A)) :
    fInv G ≤ fInv A * fInv (G ⧸ A) :=
  (isLeast_fInv G).2 ⟨Nat.mul_pos (fInv_pos A) (fInv_pos (G ⧸ A)),
    le_antisymm (h ▸ sLE_fInv_mul_fInv_le A) (smallDavenport_add_one_le_sLE _ G)⟩

/-! ### The lower bound -/

/-- `𝖽ₖ(A) + 𝖽(G/A) ≤ 𝖽ₖ(G)` for every normal subgroup `A` of a finite group `G` and every `k ≥ 1`.
This is the general form of the lower bound `eq:intro-lower`. -/
theorem smallDavenport_add_smallDavenport_quotient_le [Finite G] (A : Subgroup G) [A.Normal]
    {k : ℕ} (hk : 1 ≤ k) :
    smallDavenport k A + smallDavenport 1 (G ⧸ A) ≤ smallDavenport k G := by
  obtain ⟨S, hS, hS1⟩ := exists_card_eq_smallDavenport (G := A) hk
  obtain ⟨T, hT, hT1⟩ := exists_card_eq_smallDavenport (G := G ⧸ A) le_rfl
  obtain ⟨T', rfl⟩ : ∃ T' : Multiset G, T'.map (QuotientGroup.mk' A) = T :=
    ⟨T.map (Function.surjInv (QuotientGroup.mk'_surjective A)), by
      simp only [Multiset.map_map, Function.comp_apply,
        Function.surjInv_eq (QuotientGroup.mk'_surjective A), Multiset.map_id']⟩
  rw [← hS, ← hT, Multiset.card_map, ← Multiset.card_map A.subtype S, ← Multiset.card_add]
  refine card_le_smallDavenport fun h => hS1 ?_
  classical
  -- the terms of `T'` lie outside `A`
  have hT'A : ∀ a ∈ T', a ∉ A := fun a ha haA => hT1 <| hasDisjoint_one.2
    ⟨{(QuotientGroup.mk' A) a},
      Multiset.singleton_le.2 (Multiset.mem_map_of_mem _ ha), by simp, by
        rw [prodSet_singleton, Set.mem_singleton_iff]
        exact ((QuotientGroup.eq_one_iff a).2 haA).symm⟩
  -- the terms of a product-one subsequence lie in `A`
  have key : ∀ U ≤ S.map A.subtype + T', IsProductOne U → ∀ a ∈ U, a ∈ A := by
    intro U hU hU1
    by_contra hcon
    push Not at hcon
    obtain ⟨a, haU, haA⟩ := hcon
    refine hT1 (hasDisjoint_one.2
      ⟨(U.filter (· ∉ A)).map (QuotientGroup.mk' A), Multiset.map_le_map ?_, ?_, ?_⟩)
    · have h1 : (S.map A.subtype).filter (· ∉ A) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro b hb
        obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hb
        exact not_not.2 c.property
      calc U.filter (· ∉ A)
          ≤ (S.map A.subtype + T').filter (· ∉ A) := Multiset.filter_le_filter _ hU
        _ ≤ T' := by
          rw [Multiset.filter_add, h1, zero_add]
          exact Multiset.filter_le _ _
    · intro h0
      rw [Multiset.map_eq_zero, Multiset.filter_eq_nil] at h0
      exact h0 a haU haA
    · have h2 := map_mem_prodSet_map (QuotientGroup.mk' A) hU1.2
      rw [← Multiset.filter_add_not (· ∉ A) U, Multiset.map_add, map_one,
        prodSet_add_of_forall_eq_one] at h2
      · exact h2
      · intro b hb
        obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hb
        have := (Multiset.mem_filter.1 hc).2
        rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        exact not_not.1 this
  have h3 := h.filter (p := (· ∈ A)) fun U hU hU1 => key U hU hU1
  have h4 : (S.map A.subtype + T').filter (· ∈ A) = S.map A.subtype := by
    rw [Multiset.filter_add, Multiset.filter_eq_nil.2 hT'A, add_zero, Multiset.filter_eq_self]
    intro b hb
    obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hb
    exact c.property
  rw [h4] at h3
  exact (hasDisjoint_isProductOne_map_iff A.subtype_injective).1 h3

end Davenport

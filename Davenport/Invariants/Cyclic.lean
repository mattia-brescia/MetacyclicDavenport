/-
Copyright (c) 2026 Mattia Brescia. Released under the Apache 2.0 license (see the file LICENSE).
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Invariants.Defs
public import Mathlib.GroupTheory.OrderOfElement
import Davenport.Invariants.Basic
import Davenport.Sequences.Basic
import Mathlib.Algebra.Torsor.Defs
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Order.CompletePartialOrder

/-!
# Davenport constants of cyclic groups

This file covers `eq:cyclic-multiwise` and the equality `𝗌_{≤n}(C_n) = n` which follows it in
Section 2 of the paper.

## Main statements

* `Davenport.smallDavenport_le_mul_card_sub_one` : `𝖽ₖ(G) ≤ k|G| - 1` for every finite group.
* `Davenport.smallDavenport_of_isCyclic` : `𝖽ₖ(C_n) = kn - 1`.
* `Davenport.sLE_natCard_of_isCyclic` : `𝗌_{≤n}(C_n) = n`.
-/

@[expose] public section

namespace Davenport

variable {G α : Type*}

/-- `k` disjoint subsequences of length at least `c` have total length at least `kc`. -/
theorem HasDisjoint.mul_le_card {P : Multiset α → Prop} {k c : ℕ} {S : Multiset α}
    (h : HasDisjoint P k S) (hP : ∀ T ≤ S, P T → c ≤ T.card) : k * c ≤ S.card := by
  induction k generalizing S with
  | zero => simp
  | succ k ih =>
    obtain ⟨T, U, rfl, hT, hU⟩ := hasDisjoint_succ.1 h
    have h1 := hP T (Multiset.le_add_right T U) hT
    have h2 := ih hU fun V hV => hP V (hV.trans (Multiset.le_add_left U T))
    rw [Multiset.card_add, add_mul, one_mul]
    omega

/-- A product-one sequence consisting of copies of `g` has length at least the order of `g`. -/
theorem orderOf_le_card_of_isProductOne [Monoid G] {g : G} {T : Multiset G} (hT : IsProductOne T)
    (h : ∀ a ∈ T, a = g) : orderOf g ≤ T.card := by
  refine orderOf_le_of_pow_eq_one hT.card_pos ?_
  have h1 := hT.2
  rw [Multiset.eq_replicate_card.2 h, prodSet_replicate, Set.mem_singleton_iff] at h1
  exact h1.symm

/-- `𝖽ₖ(G) ≤ k|G| - 1` for every finite group `G`. -/
theorem smallDavenport_le_mul_card_sub_one [Group G] [Finite G] {k : ℕ} (hk : 1 ≤ k) :
    smallDavenport k G ≤ k * Nat.card G - 1 := by
  refine smallDavenport_le_of_forall fun S hS => ?_
  have h0 : 0 < k * Nat.card G := Nat.mul_pos hk Nat.card_pos
  exact (hasDisjoint_isProductOne_of_mul_card_le (k := k) (by omega)).mono fun T _ hT => hT.1

/-- If `g ∈ G` has order `n`, then `𝖽ₖ(G) ≥ kn - 1`. -/
theorem mul_orderOf_sub_one_le_smallDavenport [Group G] [Finite G] {k : ℕ} (hk : 1 ≤ k) (g : G) :
    k * orderOf g - 1 ≤ smallDavenport k G := by
  have h0 : 0 < k * orderOf g := Nat.mul_pos hk (orderOf_pos g)
  have : ¬ HasDisjoint IsProductOne k (Multiset.replicate (k * orderOf g - 1) g) := fun h => by
    have := h.mul_le_card (c := orderOf g) fun T hT hT1 =>
      orderOf_le_card_of_isProductOne hT1 fun a ha =>
        Multiset.eq_of_mem_replicate (Multiset.mem_of_le hT ha)
    rw [Multiset.card_replicate] at this
    omega
  simpa using card_le_smallDavenport this

/-- `eq:cyclic-multiwise`: `𝖽ⱼ(C_n) = jn - 1` for `j ≥ 1`. -/
theorem smallDavenport_of_isCyclic [Group G] [Finite G] [IsCyclic G] {j : ℕ} (hj : 1 ≤ j) :
    smallDavenport j G = j * Nat.card G - 1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  refine le_antisymm (smallDavenport_le_mul_card_sub_one hj) ?_
  have := mul_orderOf_sub_one_le_smallDavenport hj g
  rwa [orderOf_eq_card_of_forall_mem_zpowers hg] at this

/-- `𝗌_{≤n}(C_n) = n`. -/
theorem sLE_natCard_of_isCyclic [Group G] [Finite G] [IsCyclic G] :
    sLE (Nat.card G) G = Nat.card G := by
  refine le_antisymm (sLE_le_card le_rfl) ?_
  have h := smallDavenport_add_one_le_sLE (Nat.card G) G
  rwa [smallDavenport_of_isCyclic le_rfl, one_mul, Nat.sub_add_cancel Nat.card_pos] at h

end Davenport

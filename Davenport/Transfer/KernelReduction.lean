/-
Copyright (c) 2026 Mattia Brescia. Released under the Apache 2.0 license (see the file LICENSE).
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Invariants.Defs
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Davenport.Invariants.Basic
import Davenport.Invariants.Cyclic
import Davenport.Sequences.Basic
import Davenport.Transfer.ShortPacking
import Mathlib.Algebra.Torsor.Defs
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Ring

/-!
# Reduction to a quotient by a cyclic normal subgroup

This file contains the general form of `prop:kernel-reduction`: if `A` is a cyclic normal subgroup
of `G` of order `n / r` and `𝗌_{≤r}(G/A) ≤ m + r - 1`, then `𝗌_{≤n}(G) ≤ n + m - 1`, and every
sequence over `G` of length at least `kn + m - 1` contains `k` disjoint product-one subsequences of
length at most `n`.

## Main statements

* `Davenport.hasDisjoint_short_of_sLE_le` : `lem:inductive-short-packing`, part (1), for the trivial
  subgroup.
* `Davenport.sLE_le_of_isCyclic_of_quotient` : the bound for `𝗌_{≤n}(G)` in `prop:kernel-reduction`.
* `Davenport.smallDavenport_le_of_sLE_le_add` : the upper bound for `𝖽ₖ(G)` which follows from it.
-/

@[expose] public section

namespace Davenport

variable {G : Type*} [Group G]

/-- If `𝗌_{≤ℓ}(G) ≤ s`, every sequence of length at least `s + (k-1)ℓ` contains `k` pairwise
disjoint product-one subsequences, each of length at most `ℓ`. -/
theorem hasDisjoint_short_of_sLE_le {ℓ s k : ℕ} (h : sLE ℓ G ≤ s) {S : Multiset G}
    (hS : s + (k - 1) * ℓ ≤ S.card) : HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ ℓ) k S :=
  hasDisjoint_of_forall_exists (fun U hU => sLE_le_natCast_iff.1 h U hU) k hS

/-- If `𝗌_{≤n}(G) ≤ n + m - 1`, every sequence of length at least `kn + m - 1` contains `k` pairwise
disjoint product-one subsequences, each of length at most `n`. -/
theorem hasDisjoint_short_of_sLE_le_add {m n k : ℕ} (hm : 1 ≤ m)
    (h : sLE n G ≤ (n + m - 1 : ℕ)) {S : Multiset G} (hS : k * n + m - 1 ≤ S.card) :
    HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ n) k S := by
  rcases k with _ | k
  · exact hasDisjoint_zero
  · refine hasDisjoint_short_of_sLE_le h ?_
    have : (k + 1) * n = k * n + n := by ring
    rw [Nat.add_sub_cancel]
    omega

/-- If `𝗌_{≤n}(G) ≤ n + m - 1`, then `𝖽ₖ(G) ≤ kn + m - 2` for every `k ≥ 1`. -/
theorem smallDavenport_le_of_sLE_le_add {m n k : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (h : sLE n G ≤ (n + m - 1 : ℕ)) : smallDavenport k G ≤ k * n + m - 2 := by
  refine smallDavenport_le_of_forall fun S hS => ?_
  have : 1 ≤ k * n := Nat.mul_pos hk hn
  exact (hasDisjoint_short_of_sLE_le_add hm h (k := k) (by omega)).mono fun T _ hT => hT.1

/-- The main step of `prop:kernel-reduction`: if `A` is a cyclic normal subgroup of `G` with
`|A| r = n` and `𝗌_{≤r}(G/A) ≤ m + r - 1`, then `𝗌_{≤n}(G) ≤ n + m - 1`. -/
theorem sLE_le_of_isCyclic_of_quotient [Finite G] (A : Subgroup G) [A.Normal] [IsCyclic A]
    {m n r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (hA : Nat.card A * r = n)
    (h : sLE r (G ⧸ A) ≤ (m + r - 1 : ℕ)) : sLE n G ≤ (n + m - 1 : ℕ) := by
  have h1 := sLE_mul_le A (ℓ := r) (ℓ' := Nat.card A) hr
  rw [mul_comm r, hA, sLE_natCard_of_isCyclic] at h1
  refine h1.trans ((add_le_add_right h _).trans ?_)
  have h2 : 1 ≤ Nat.card A := Nat.card_pos
  have h3 : ((r : ℕ∞) * ((Nat.card A : ℕ∞) - 1) + ((m + r - 1 : ℕ) : ℕ∞)) =
      ((r * (Nat.card A - 1) + (m + r - 1) : ℕ) : ℕ∞) := by
    push_cast
    rfl
  rw [h3, Nat.cast_le, ← hA]
  obtain ⟨a, ha⟩ : ∃ a, Nat.card A = a + 1 := ⟨Nat.card A - 1, by omega⟩
  rw [ha, Nat.add_sub_cancel]
  have : (a + 1) * r = r * a + r := by ring
  omega

end Davenport

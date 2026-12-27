/-
Copyright (c) 2026 Mattia Brescia. Released under the Apache 2.0 license (see the file LICENSE).
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Frobenius.Defs
import Davenport.Sequences.Basic

/-!
# External terms and reduced sequences

For `F : FrobeniusData Q M q`, the paper calls the terms of a sequence which lie in the kernel `N`
*normal* and the others *external*. Here `F.external S` and `F.normal S` are the corresponding
subsequences `E = S(Q ∖ N)` and `R = S(N)`, and `F.IsReduced A b S` is `loc:def:reduced`.
-/

@[expose] public section

namespace Davenport

namespace FrobeniusData

variable {Q : Type*} [Group Q] {M q : ℕ} (F : FrobeniusData Q M q)

open Classical in
/-- The subsequence `E = S(Q ∖ N)` of the external terms of `S`. -/
noncomputable def external (S : Multiset Q) : Multiset Q := S.filter fun g => g ∉ F.N

open Classical in
/-- The subsequence `R = S(N)` of the normal terms of `S`. -/
noncomputable def normal (S : Multiset Q) : Multiset Q := S.filter fun g => g ∈ F.N

/-- `S = E · R`. -/
theorem external_add_normal (S : Multiset Q) : F.external S + F.normal S = S := by
  classical
  rw [add_comm, external, normal, Multiset.filter_add_not]

theorem external_le (S : Multiset Q) : F.external S ≤ S := by
  classical
  exact Multiset.filter_le _ _

theorem normal_le (S : Multiset Q) : F.normal S ≤ S := by
  classical
  exact Multiset.filter_le _ _

theorem mem_external {S : Multiset Q} {g : Q} : g ∈ F.external S ↔ g ∈ S ∧ g ∉ F.N := by
  classical
  exact Multiset.mem_filter

theorem mem_normal {S : Multiset Q} {g : Q} : g ∈ F.normal S ↔ g ∈ S ∧ g ∈ F.N := by
  classical
  exact Multiset.mem_filter

/-- The normal terms of a subsequence. -/
theorem normal_le_normal {S T : Multiset Q} (h : T ≤ S) : F.normal T ≤ F.normal S := by
  classical
  exact Multiset.filter_le_filter _ h

/-- The normal terms of a concatenation. -/
theorem normal_add (S T : Multiset Q) : F.normal (S + T) = F.normal S + F.normal T := by
  classical
  exact Multiset.filter_add _ _ _

/-- All the terms of a sequence over `N` are normal. -/
theorem normal_eq_self {S : Multiset Q} (h : ∀ g ∈ S, g ∈ F.N) : F.normal S = S := by
  classical
  exact Multiset.filter_eq_self.2 h

theorem card_external_add_card_normal (S : Multiset Q) :
    (F.external S).card + (F.normal S).card = S.card := by
  rw [← Multiset.card_add, external_add_normal]

/-- `loc:def:reduced`: a sequence `S` over `Q` is *reduced for `(A,b)`* if `|S| = Aq + bM - 1`, `S`
is `M`-short-free and more than `bM` terms of `S` lie outside `N`. -/
structure IsReduced (A b : ℕ) (S : Multiset Q) : Prop where
  card_eq : S.card = A * q + b * M - 1
  isShortFree : IsShortFree M S
  lt_card_external : b * M < (F.external S).card

/-- `LA_s(A,b)` implies `LA(A,b)`. -/
theorem LAs.LA {A b : ℕ} (h : F.LAs A b) : F.LA A b := fun S hS =>
  (h S hS).imp (fun h1 => h1.mono fun _ _ hT => hT.1) id

end FrobeniusData

end Davenport

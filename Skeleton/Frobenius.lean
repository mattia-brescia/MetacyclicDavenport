/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Additive.InsertionConfiguration
public import Davenport.Frobenius.Reduced
public import Davenport.Invariants.Cyclic
public import Davenport.Sequences.PartialProducts
public import Davenport.Transfer.BlockInsertion
public import Davenport.Transfer.KernelReduction
public import Mathlib

/-!
# Skeleton: Frobenius groups (Sections 2.3, 4, 5 and 6)

**Provisional.** These are the statements, with `sorry`, which are being proved in
`Davenport/Frobenius/`. Files in `Wip/` may import this module in order to be developed in
parallel; no file in `Davenport/` may import it. The names and the statements are fixed: the file
which proves one of them must use the same name and the same statement.
-/

@[expose] public section

open scoped Pointwise

namespace Davenport

/-! ### Section 2.3: blocks and cyclic permutations -/

section Blocks

variable {G : Type*} [Group G] {N : Subgroup G} [N.Normal]

/-- `lem:minimal-normal-block-cyclic-width`. -/
theorem card_le_ncard_prodSet_of_isMinimalBlock (hab : commutator G ≤ N)
    (hcent : ∀ h ∈ N, h ≠ 1 → ∀ g : G, Commute g h → g ∈ N) {B : Multiset G}
    (hB : IsMinimalBlock N B) (h1 : (1 : G) ∉ prodSet B) : B.card ≤ (prodSet B).ncard := sorry

/-- `lem:strong-bass-normal-subgroup`. -/
theorem exists_isProductOne_le_of_isBlock [Finite N] [IsMulCommutative N] (hab : commutator G ≤ N)
    (hcent : ∀ h ∈ N, h ≠ 1 → ∀ g : G, Commute g h → g ∈ N) {W : Multiset G} (hW : IsBlock N W)
    (hcard : Nat.card N ≤ W.card) : ∃ T ≤ W, IsProductOne T := sorry

end Blocks

namespace FrobeniusData

variable {Q : Type*} [Group Q] {M q : ℕ} (F : FrobeniusData Q M q)

/-! ### Section 4: structure of `Q` -/

theorem natCard_eq (F : FrobeniusData Q M q) : Nat.card Q = M * q := sorry

theorem finite (F : FrobeniusData Q M q) (hM : 0 < M) (hq : 0 < q) : Finite Q := sorry

theorem commutator_le_N : commutator Q ≤ F.N := sorry

theorem isCyclic_N (hq : q.Prime) : IsCyclic F.N := sorry

theorem isMulCommutative_N (hq : q.Prime) : IsMulCommutative F.N := sorry

theorem dvd_sub_one (F : FrobeniusData Q M q) (hM : 0 < M) (hq : q.Prime) : M ∣ q - 1 := sorry

/-- An element outside the kernel has the same order as its class. -/
theorem orderOf_eq_addOrderOf_cl {g : Q} (hg : g ∉ F.N) : orderOf g = addOrderOf (F.cl g) := sorry

/-- The elements outside `N` are partitioned by the `q` conjugates of a complement, which are cyclic
of order `M`: `col g` is the index of the conjugate containing `g`. -/
theorem exists_colouring (hM : 0 < M) (hq : q.Prime) :
    ∃ (C : Fin q → Subgroup Q) (col : Q → Fin q), (∀ j, IsCyclic (C j)) ∧
      (∀ j, Nat.card (C j) = M) ∧ ∀ g, g ∉ F.N → g ∈ C (col g) := sorry

/-! ### Section 4.1: insertions -/

/-- `eq:insertion-partial-sums`: `|Ω(W)Ω(Z)⁻¹| = |𝒫(W) - 𝒫(Z)|`. -/
theorem ncard_inv_Omega_mul_Omega (hq : q.Prime) (Z W : List Q) :
    ((Omega F.N Z)⁻¹ * Omega F.N W).ncard =
      (partialSums (Z.map F.cl) - partialSums (W.map F.cl)).card := sorry

/-- An insertion configuration of weight at least `q - 1` in the sequence of the classes of `S`
gives a product-one subsequence of `S`, not longer than the configuration. -/
theorem exists_isProductOne_of_insertionConfiguration (hq : q.Prime) {S : Multiset Q}
    {Z : List (ZMod M)} {W : List (List (ZMod M))}
    (h : IsInsertionConfiguration (S.map F.cl) Z W) (hw : q - 1 ≤ insertionWeight Z W) :
    ∃ T ≤ S, IsProductOne T ∧ T.card ≤ insertionLength Z W := sorry

/-- `loc:pre:completion`: a minimal `N`-block `B` can be completed to a product-one sequence with at
most `c'` of the terms of a sequence `R'` of at least `c'` non-identity elements of `N`, as soon as
`q - 1 ≤ c'|B|`. -/
theorem exists_completion (hq : q.Prime) {B R' : Multiset Q} (hB : IsMinimalBlock F.N B) {c' : ℕ}
    (hc : q - 1 ≤ c' * B.card) (hR' : ∀ r ∈ R', r ∈ F.N ∧ r ≠ 1) (hcard : c' ≤ R'.card) :
    ∃ U ≤ R', U.card ≤ c' ∧ IsProductOne (B + U) := sorry

/-! ### Section 4.2: terms in a coset of the kernel -/

/-- `loc:lem:fixed-points`, first assertion. -/
theorem card_external_le (hM : 0 < M) (hq : q.Prime) {S : Multiset Q} (hS : IsShortFree M S) :
    (F.external S).card ≤ q * (M - 1) := sorry

/-- `loc:lem:fixed-points`, second assertion. -/
theorem count_lt_addOrderOf_cl [DecidableEq Q] (hM : 0 < M) {S : Multiset Q}
    (hS : IsShortFree M S) {g : Q} (hg : g ∉ F.N) : S.count g < addOrderOf (F.cl g) := sorry

/-- `loc:lem:multiplicity`, part (1). -/
theorem card_filter_cl_eq_le (hM : 2 ≤ M) (hq : q.Prime) {S : Multiset Q} (hS : IsShortFree M S)
    {u : ZMod M} (hu : addOrderOf u = M) :
    (S.filter fun g => F.cl g = u).card ≤ q + M - 2 := sorry

/-- `loc:lem:multiplicity`, part (2): if `T` consists of `iM` terms of the generating class `u`, the
set `X` of the products of the subsequences of `T` of length `M` is contained in `N ∖ {1}`, is
invariant under conjugation and has at least `iM` elements. -/
theorem multiplicity_products (hM : 2 ≤ M) (hq : q.Prime) {T : Multiset Q} (hT : IsShortFree M T)
    {u : ZMod M} (hu : addOrderOf u = M) (hTu : ∀ g ∈ T, F.cl g = u) {i : ℕ}
    (hcard : T.card = i * M) {X : Set Q} (hX : X = {z | ∃ B ≤ T, B.card = M ∧ z ∈ prodSet B}) :
    X ⊆ F.N ∧ (1 : Q) ∉ X ∧ (∀ z ∈ X, ∀ g : Q, g⁻¹ * z * g ∈ X) ∧ i * M ≤ X.ncard := sorry

/-- `prop:general-identity-free-heavy-class`. -/
theorem exists_short_of_forall_cl_eq (hM : 0 < M) (hq : q.Prime) {W : Multiset Q} {a : ZMod M}
    (hW : ∀ g ∈ W, F.cl g = a) (hcard : q + 1 ≤ W.card) :
    ∃ T ≤ W, IsProductOne T ∧ T.card ≤ q := sorry

/-! ### Section 5: short product-one subsequences -/

/-- `thm:prime-kernel-short-extraction-general`: `𝗌_{≤q}(Q) ≤ q + M - 1`. -/
theorem sLE_le (F : FrobeniusData Q M q) (hM : 0 < M) (hq : q.Prime) :
    sLE q Q ≤ (q + M - 1 : ℕ) := sorry

/-- `thm:prime-kernel-short-extraction-general`, second assertion. -/
theorem hasDisjoint_short (F : FrobeniusData Q M q) (hM : 0 < M) (hq : q.Prime) {k : ℕ}
    {S : Multiset Q} (hS : k * q + M - 1 ≤ S.card) :
    HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ q) k S :=
  hasDisjoint_short_of_sLE_le_add hM (F.sLE_le hM hq) hS

/-! ### Section 6: the local alternative -/

/-- `loc:lem:moves`, part (1): disjoint short product-one subsequences with total saving at least
`(b-1)(q-M)` can be completed to `A + b - 1` of them. -/
theorem hasDisjoint_short_of_saving (F : FrobeniusData Q M q) (hM : 2 ≤ M) (hq : q.Prime)
    {A b : ℕ} (hA : 1 ≤ A) (hb : 1 ≤ b) {S : Multiset Q} (hS : S.card = A * q + b * M - 1) {P : Multiset (Multiset Q)}
    (hPS : P.sum ≤ S) (hP : ∀ T ∈ P, IsProductOne T ∧ T.card ≤ q) (hPcard : P.card ≤ A + b - 1)
    (hsav : (b - 1) * (q - M) ≤ (P.map fun T => q - T.card).sum) :
    HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ q) (A + b - 1) S := sorry

/-- `loc:lem:moves`, part (2). -/
theorem LAs_one (hM : 2 ≤ M) (hq : q.Prime) {A : ℕ} (hA : 1 ≤ A) : F.LAs A 1 := sorry

/-- `loc:lem:moves`, parts (3) and (4): in proving `LA_s(A,b)` by induction on `b` it is enough to
consider reduced sequences. -/
theorem LAs_of_forall_isReduced (hM : 2 ≤ M) (hq : q.Prime) {A b : ℕ} (hA : 1 ≤ A) (hb : 2 ≤ b)
    (hind : F.LAs A (b - 1)) (h : ∀ S, F.IsReduced A b S →
      HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ q) (A + b - 1) S) : F.LAs A b := sorry

/-- `loc:thm:main`. -/
theorem LAs_of_cofactor_two_or_three (hM : 4 ≤ M) (hq : q.Prime) {c A b : ℕ} (hc : c = 2 ∨ c = 3)
    (hqM : q = M * c + 1) (hA : 1 ≤ A) (hb : 1 ≤ b) (hAb : b ≤ A + 1)
    (hcost : 0 ≤ ((A : ℤ) - b - M + 2) * q + b * (M + 1) - 2) : F.LAs A b := sorry

/-- `loc:cor:cofactor-one`. -/
theorem LAs_of_cofactor_one (hM : 4 ≤ M) (hq : q.Prime) (hqM : q = M + 1) {A b : ℕ}
    (hA : M ≤ A + 2) (hb : 1 ≤ b) : F.LAs A b := sorry

/-- `loc:thm:dihedral`. -/
theorem LAs_of_two (F : FrobeniusData Q 2 q) (hq : q.Prime) {A b : ℕ} (hA : 1 ≤ A) (hb : 1 ≤ b) :
    F.LAs A b := sorry

/-- `loc:thm:three`. -/
theorem LAs_of_three (F : FrobeniusData Q 3 7) {A b : ℕ} (hb : 1 ≤ b) (hAb : b ≤ A) :
    F.LAs A b := sorry

/-- `tr:prop:local-input`. -/
theorem local_input (F : FrobeniusData Q M q) (hM : 2 ≤ M) (hq : q.Prime) {c A b : ℕ}
    (hqM : q = M * c + 1) (hA : 1 ≤ A) (hb : 1 ≤ b)
    (h : (M = 2 ∨ (M = 3 ∧ q = 7 ∧ b ≤ A)) ∨ (c = 1 ∧ 4 ≤ M ∧ M ≤ A + 2) ∨
      (4 ≤ M ∧ (c = 2 ∨ c = 3) ∧ b ≤ A + 1 ∧
        0 ≤ ((A : ℤ) - b - M + 2) * q + b * (M + 1) - 2)) : F.LAs A b := sorry

theorem LAs.LA {A b : ℕ} (h : F.LAs A b) : F.LA A b := fun S hS =>
  (h S hS).imp (fun h1 => h1.mono fun _ _ hT => hT.1) id

end FrobeniusData

end Davenport

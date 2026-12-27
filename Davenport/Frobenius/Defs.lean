/-
Copyright (c) 2026 Mattia Brescia. Released under the Apache 2.0 license (see the file LICENSE).
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Sequences.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Frobenius groups with kernel of prime order

Sections 3–6 of the paper study `Q = C_M ⋉ C_q`, with `q` prime and faithful action. All the
arguments use only the following data, collected in `Davenport.FrobeniusData Q M q`: a surjective
homomorphism `cls : Q → C_M` (the *class* of an element) whose kernel `N` has order `q` and
contains the centralizer of each of its non-identity elements.

A quotient of a split metacyclic group carries such data without having to choose an isomorphism
with a fixed model of `C_M ⋉ C_q`. The class group is written `Multiplicative (ZMod M)`.

## Main definitions

* `Davenport.FrobeniusData` and `Davenport.FrobeniusData.N`.
* `Davenport.FrobeniusData.LA F A b` : the local alternative `LA(A,b)` (`loc:def:alternative`).
* `Davenport.FrobeniusData.LAs F A b` : its short form `LA_s(A,b)`.
* `Davenport.IsShortFree u S` : `S` contains no product-one subsequence of length at most `u`.
-/

@[expose] public section

namespace Davenport

/-- `S` is `u`-short-free: it contains no non-empty product-one subsequence of length at most
`u`. -/
def IsShortFree {G : Type*} [Monoid G] (u : ℕ) (S : Multiset G) : Prop :=
  ¬ ∃ T ≤ S, IsProductOne T ∧ T.card ≤ u

/-- The structure of `Q = C_M ⋉ C_q` with faithful action used in the paper: a surjective
homomorphism onto the cyclic group of order `M`, whose kernel has order `q` and contains the
centralizer of each of its non-identity elements. -/
structure FrobeniusData (Q : Type*) [Group Q] (M q : ℕ) where
  /-- The class of an element, i.e. its image in `Q / N ≃ C_M`. -/
  cls : Q →* Multiplicative (ZMod M)
  cls_surjective : Function.Surjective cls
  card_ker : Nat.card cls.ker = q
  mem_ker_of_commute : ∀ h ∈ cls.ker, h ≠ 1 → ∀ g : Q, Commute g h → g ∈ cls.ker

namespace FrobeniusData

variable {Q : Type*} [Group Q] {M q : ℕ}

/-- The Frobenius kernel `N ≃ C_q` of `Q`. -/
abbrev N (F : FrobeniusData Q M q) : Subgroup Q := F.cls.ker

/-- The local alternative `LA(A,b)`: every sequence over `Q` of length `Aq + bM - 1` contains
`A + b - 1` pairwise disjoint product-one subsequences, or `Aq + b - 1` pairwise disjoint
`N`-blocks (`loc:def:alternative`). -/
def LA (F : FrobeniusData Q M q) (A b : ℕ) : Prop :=
  ∀ S : Multiset Q, S.card = A * q + b * M - 1 →
    HasDisjoint IsProductOne (A + b - 1) S ∨ HasDisjoint (IsBlock F.N) (A * q + b - 1) S

/-- The short local alternative `LA_s(A,b)`: as `LA(A,b)`, with product-one subsequences of length
at most `q` in the first case. -/
def LAs (F : FrobeniusData Q M q) (A b : ℕ) : Prop :=
  ∀ S : Multiset Q, S.card = A * q + b * M - 1 →
    HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ q) (A + b - 1) S ∨
      HasDisjoint (IsBlock F.N) (A * q + b - 1) S

end FrobeniusData

end Davenport

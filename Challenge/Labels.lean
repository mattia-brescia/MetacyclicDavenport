/-
Copyright (c) 2026 Mattia Brescia. Released under the Apache 2.0 license (see the file LICENSE).
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Algebra.Group.Equiv.Finite
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.BigOperators
public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.GroupWithZero.Nat
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Pointwise.Stabilizer
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.Combinatorics.Additive.CauchyDavenport
public import Mathlib.Combinatorics.Additive.ETransform
public import Mathlib.Combinatorics.Additive.ErdosGinzburgZiv
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Data.Fintype.List
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Multiset.Powerset
public import Mathlib.Data.Nat.Factorization.PrimePow
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.Data.ZMod.Units
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.Frattini
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.IndexNormal
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Order.Min
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import Mathlib.GroupTheory.SpecificGroups.ZGroup
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Order.Lattice.Nat
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.FiniteLength
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.IntegralDomain
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.RingTheory.Nilpotent.Defs
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

/-!
# All the statements of the paper

This file contains the Lean statements of all the results of arXiv:2612.37532v1, in the form in which the library proves
them, with all their definitions. It imports only Mathlib, and all the proofs are `sorry` on purpose: see
`Challenge/README.md`. The order is that of the library.

Before a declaration which corresponds to a label of the paper there is a line with the label, the number in the paper
and the full name of the declaration. A label can correspond to several declarations, and a declaration to several
labels. The labels without a colon, or which are not in the source of the paper, are those of `Audit/graph.toml` for
definitions, results of the literature and claims made in the text; the last section lists those for which there is a
theorem of Mathlib. The declarations without a label are needed by the others.

The file has been written by `scripts/challenge_labels.py` from the statements reviewed at commit `f226bcd`.
-/

@[expose] public section

/-! ### `Davenport/Sequences/Defs.lean` -/

section

namespace Davenport

variable {G : Type*}

section Monoid

variable [Monoid G]

-- `def:sequences`, Section 2: `Davenport.prodSet`
/-- `π(S)`: the set of the products of the terms of the sequence `S`, in all possible orders. -/
def prodSet (S : Multiset G) : Set G :=
  {g | ∃ l : List G, (l : Multiset G) = S ∧ l.prod = g}

-- `def:sequences`, Section 2: `Davenport.IsProductOne`
/-- A sequence is *product-one* if it is non-empty and its terms can be ordered with product `1`. -/
def IsProductOne (S : Multiset G) : Prop :=
  S ≠ 0 ∧ (1 : G) ∈ prodSet S

end Monoid

-- `def:sequences`, Section 2: `Davenport.HasDisjoint`
/-- `S` contains `k` pairwise disjoint subsequences, each of which satisfies `P`.

Subsequences are disjoint when they use distinct occurrences of terms, so that a disjoint family
of `k` subsequences is a family of `k` multisets whose *sum* is a subsequence of `S`. The family is
itself a multiset, because equal subsequences on different occurrences are allowed. The
equivalence with families of disjoint sets of indices is `Davenport.hasDisjoint_iff_indexed`. -/
def HasDisjoint (P : Multiset G → Prop) (k : ℕ) (S : Multiset G) : Prop :=
  ∃ F : Multiset (Multiset G), F.card = k ∧ (∀ T ∈ F, P T) ∧ F.sum ≤ S

section Group

variable [Group G]

-- `def:H-blocks`, Definition 2.1: `Davenport.IsBlock`
/-- A sequence `B` over `G` is an *`A`-block* if it is non-empty and some ordering of its terms has
product in `A` (`def:H-blocks`). -/
def IsBlock (A : Subgroup G) (B : Multiset G) : Prop :=
  B ≠ 0 ∧ ∃ a ∈ prodSet B, a ∈ A

-- `def:H-blocks`, Definition 2.1: `Davenport.IsMinimalBlock`
/-- An `A`-block is *minimal* if none of its proper non-empty subsequences is an `A`-block. -/
def IsMinimalBlock (A : Subgroup G) (B : Multiset G) : Prop :=
  IsBlock A B ∧ ∀ T < B, ¬ IsBlock A T

end Group

end Davenport

end

/-! ### `Davenport/Sequences/Basic.lean` -/

section

namespace Davenport

variable {α β G H : Type*}

section HasDisjoint

variable {P Q : Multiset α → Prop} {j k : ℕ} {S T : Multiset α}

-- `def:sequences`, Section 2: `Davenport.hasDisjoint_iff_indexed`
/-- The sequence `S`, written with an explicit index type `ι` for the occurrences of its terms,
contains `k` disjoint subsequences satisfying `P` if and only if there are `k` pairwise disjoint
sets of indices such that the corresponding subsequences satisfy `P`. -/
theorem hasDisjoint_iff_indexed {ι : Type*} [Fintype ι] (s : ι → α) :
    HasDisjoint P k (Finset.univ.val.map s) ↔
      ∃ I : Fin k → Finset ι, Pairwise (fun i j => Disjoint (I i) (I j)) ∧
        ∀ i, P ((I i).val.map s) := sorry

end HasDisjoint

end Davenport

end

/-! ### `Davenport/Sequences/PartialProducts.lean` -/

section

open scoped Pointwise

namespace Davenport

/-- The finite set of the partial products `1, v₁, v₁v₂, …, v₁⋯v_{ℓ-1}` of the ordered sequence
`v₁ ⋯ v_ℓ` (proper initial segments, the empty one included). -/
@[to_additive partialSums /-- The finite set `𝒫(X) = {0, x₁, x₁ + x₂, …, x₁ + ⋯ + x_{ℓ-1}}` of the
partial sums of the proper initial segments of the ordered sequence `X = x₁ ⋯ x_ℓ`. -/]
def partialProds {G : Type*} [Monoid G] [DecidableEq G] (l : List G) : Finset G :=
  (l.dropLast.inits.map List.prod).toFinset

/-- `Ω(V)`: the set of the automorphisms `w ↦ g⁻¹wg` of the normal subgroup `N`, where `g` ranges
over the proper partial products of the ordered sequence `V`. -/
def Omega {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (V : List G) : Set (MulAut N) :=
  {φ | ∃ p : List G, p <+: V.dropLast ∧ φ = MulAut.conjNormal p.prod⁻¹}

end Davenport

end

/-! ### `Davenport/Additive/Scherk.lean` -/

section

open scoped Pointwise

namespace Davenport

-- `scherk`, Theorem 2.5: `Davenport.kemperman_scherk`
-- `scherk`, Theorem 2.5: `Davenport.kemperman_scherk_add`
/-- The **Kemperman–Scherk theorem** (`scherk`), in multiplicative notation: if the finite subsets
`Aᵢ`, `i ∈ s`, of a commutative group contain `1` and `∏ᵢ aᵢ = 1` with `aᵢ ∈ Aᵢ` holds only when
every `aᵢ` is `1`, then their product set has at least `∑ᵢ (|Aᵢ| - 1) + 1` elements. -/
@[to_additive kemperman_scherk_add /-- The **Kemperman–Scherk theorem** (`scherk`): if the finite
subsets `Aᵢ`, `i ∈ s`, of an additive commutative group contain `0` and `∑ᵢ aᵢ = 0` with `aᵢ ∈ Aᵢ`
holds only when every `aᵢ` is `0`, then their sumset has at least `∑ᵢ (|Aᵢ| - 1) + 1` elements. -/]
theorem kemperman_scherk {G : Type*} [CommGroup G] [DecidableEq G] {ι : Type*} (s : Finset ι)
    (A : ι → Finset G) (h1 : ∀ i ∈ s, (1 : G) ∈ A i)
    (huniq : ∀ a : ι → G, (∀ i ∈ s, a i ∈ A i) → ∏ i ∈ s, a i = 1 → ∀ i ∈ s, a i = 1) :
    ∑ i ∈ s, ((A i).card - 1) + 1 ≤ (∏ i ∈ s, A i).card := sorry

end Davenport

end

/-! ### `Davenport/Sequences/CyclicPermutations.lean` -/

section

open scoped Pointwise IsMulCommutative

namespace Davenport

variable {G : Type*} [Group G] {N : Subgroup G}

variable [N.Normal]

-- `lem:minimal-normal-block-cyclic-width`, Lemma 2.8: `Davenport.card_le_ncard_prodSet_of_isMinimalBlock`
/-- `lem:minimal-normal-block-cyclic-width`. Let `N ⊴ G` be such that `G/N` is abelian and
`C_G(h) ≤ N` for every `1 ≠ h ∈ N`. If `B` is a minimal `N`-block and `1 ∉ π(B)`, then
`|π(B)| ≥ |B|`. -/
theorem card_le_ncard_prodSet_of_isMinimalBlock (hab : commutator G ≤ N)
    (hcent : ∀ h ∈ N, h ≠ 1 → ∀ g : G, Commute g h → g ∈ N) {B : Multiset G}
    (hB : IsMinimalBlock N B) (h1 : (1 : G) ∉ prodSet B) : B.card ≤ (prodSet B).ncard := sorry

-- `lem:strong-bass-normal-subgroup`, Lemma 2.9: `Davenport.exists_isProductOne_le_of_isBlock`
/-- `lem:strong-bass-normal-subgroup`. Let `N ⊴ G` be finite and abelian, with `G/N` abelian and
`C_G(h) ≤ N` for every `1 ≠ h ∈ N`. If `W` is an `N`-block over `G` with `|W| ≥ |N|`, then `W`
contains a product-one subsequence. -/
theorem exists_isProductOne_le_of_isBlock [Finite N] [IsMulCommutative N] (hab : commutator G ≤ N)
    (hcent : ∀ h ∈ N, h ≠ 1 → ∀ g : G, Commute g h → g ∈ N) {W : Multiset G} (hW : IsBlock N W)
    (hcard : Nat.card N ≤ W.card) : ∃ T ≤ W, IsProductOne T := sorry

end Davenport

end

/-! ### `Davenport/Invariants/Defs.lean` -/

section

namespace Davenport

-- `def:constants`, Section 1: `Davenport.smallDavenport`
/-- The `k`-th small Davenport constant `𝖽ₖ(G)`: the largest length of a sequence over `G` which
does not contain `k` pairwise disjoint product-one subsequences. -/
noncomputable def smallDavenport (k : ℕ) (G : Type*) [Monoid G] : ℕ :=
  sSup {n : ℕ | ∃ S : Multiset G, S.card = n ∧ ¬ HasDisjoint IsProductOne k S}

-- `def:constants`, Section 1: `Davenport.sInv`
-- `def:short-extraction`, Definition 2.2: `Davenport.sInv`
/-- `𝗌_L(G)`: the least `s` such that every sequence over `G` of length at least `s` contains a
non-empty product-one subsequence whose length belongs to `L`, and `⊤` if there is no such `s`
(`def:short-extraction`). -/
noncomputable def sInv (L : Set ℕ) (G : Type*) [Monoid G] : ℕ∞ :=
  ⨅ s ∈ {s : ℕ | ∀ S : Multiset G, s ≤ S.card → ∃ T ≤ S, IsProductOne T ∧ T.card ∈ L}, (s : ℕ∞)

-- `def:constants`, Section 1: `Davenport.sLE`
-- `def:short-extraction`, Definition 2.2: `Davenport.sLE`
/-- `𝗌_{≤ℓ}(G)`: the constant `𝗌_L(G)` for `L = {1, …, ℓ}`. -/
noncomputable def sLE (ℓ : ℕ) (G : Type*) [Monoid G] : ℕ∞ :=
  sInv (Set.Icc 1 ℓ) G

-- `def:constants`, Section 1: `Davenport.fInv`
/-- The invariant `f(G)`: the least positive integer `t` such that every sequence over `G` of
length `𝖽(G) + 1` contains a product-one subsequence of length at most `t`. -/
noncomputable def fInv (G : Type*) [Monoid G] : ℕ :=
  sInf {t : ℕ | 1 ≤ t ∧ ∀ S : Multiset G, S.card = smallDavenport 1 G + 1 →
    ∃ T ≤ S, IsProductOne T ∧ T.card ≤ t}

/-- The ordered Davenport constant `D_ord(G)`: the least positive integer `ℓ` such that every
ordered sequence of length `ℓ` over `G` has a non-empty (ordered) subsequence with product `1`. -/
noncomputable def orderedDavenport (G : Type*) [Monoid G] : ℕ :=
  sInf {ℓ : ℕ | 1 ≤ ℓ ∧ ∀ l : List G, l.length = ℓ →
    ∃ t : List G, t.Sublist l ∧ t ≠ [] ∧ t.prod = 1}

end Davenport

end

/-! ### `Davenport/Invariants/Basic.lean` -/

section

namespace Davenport

variable {G H : Type*}

section SmallDavenport

-- `def:constants`, Section 1: `Davenport.isGreatest_smallDavenport`
/-- The supremum defining `𝖽ₖ(G)` is a maximum when `G` is finite and `k ≥ 1`. -/
theorem isGreatest_smallDavenport [Group G] [Finite G] {k : ℕ} (hk : 1 ≤ k) :
    IsGreatest {n : ℕ | ∃ S : Multiset G, S.card = n ∧ ¬ HasDisjoint IsProductOne k S}
      (smallDavenport k G) := sorry

end SmallDavenport

section Comparison

variable [Group G] [Finite G] {ℓ n : ℕ}

-- `unlabelled-remarks`, Sections 2 and 5: `Davenport.isLeast_fInv`
/-- `f(G) = min{ℓ ≥ 1 : 𝗌_{≤ℓ}(G) = 𝖽(G) + 1}`, as it is stated after `def:short-extraction`. -/
theorem isLeast_fInv (G : Type*) [Group G] [Finite G] :
    IsLeast {ℓ : ℕ | 1 ≤ ℓ ∧ sLE ℓ G = (smallDavenport 1 G + 1 : ℕ)} (fInv G) := sorry

end Comparison

end Davenport

end

/-! ### `Davenport/Invariants/Cyclic.lean` -/

section

namespace Davenport

variable {G α : Type*}

-- `eq:cyclic-multiwise`, (2): `Davenport.smallDavenport_of_isCyclic`
/-- `eq:cyclic-multiwise`: `𝖽ⱼ(C_n) = jn - 1` for `j ≥ 1`. -/
theorem smallDavenport_of_isCyclic [Group G] [Finite G] [IsCyclic G] {j : ℕ} (hj : 1 ≤ j) :
    smallDavenport j G = j * Nat.card G - 1 := sorry

-- `eq:cyclic-multiwise`, (2): `Davenport.sLE_natCard_of_isCyclic`
/-- `𝗌_{≤n}(C_n) = n`. -/
theorem sLE_natCard_of_isCyclic [Group G] [Finite G] [IsCyclic G] :
    sLE (Nat.card G) G = Nat.card G := sorry

end Davenport

end

/-! ### `Davenport/Invariants/MinimalProductOne.lean` -/

section

namespace Davenport

-- `holomorph`, Section 9: `Davenport.eInv`
/-- The invariant `e(G)`: the largest length of a product-one sequence over `G` which contains no
proper non-empty product-one subsequence. -/
noncomputable def eInv (G : Type*) [Monoid G] : ℕ :=
  sSup {n : ℕ | ∃ S : Multiset G, S.card = n ∧ IsProductOne S ∧ ∀ T < S, ¬ IsProductOne T}

variable {G : Type*} [Group G] [Finite G]

-- `holomorph`, Section 9: `Davenport.isGreatest_eInv`
/-- For a finite group `G`, `e(G)` is a maximum. -/
theorem isGreatest_eInv (G : Type*) [Group G] [Finite G] :
    IsGreatest {n : ℕ | ∃ S : Multiset G, S.card = n ∧ IsProductOne S ∧
      ∀ T < S, ¬ IsProductOne T} (eInv G) := sorry

-- `holomorph`, Section 9: `Davenport.fInv_le_eInv`
/-- `f(G) ≤ e(G)`. -/
theorem fInv_le_eInv (G : Type*) [Group G] [Finite G] : fInv G ≤ eInv G := sorry

-- `holomorph`, Section 9: `Davenport.eInv_le`
/-- `e(G) ≤ 𝖽(G) + 1`. -/
theorem eInv_le (G : Type*) [Group G] [Finite G] : eInv G ≤ smallDavenport 1 G + 1 := sorry

end Davenport

end

/-! ### `Davenport/Additive/CauchyDavenport.lean` -/

section

open scoped Pointwise

namespace Davenport

-- `cauchy-davenport`, Section 2.2: `Davenport.min_card_le_card_prod`
-- `cauchy-davenport`, Section 2.2: `Davenport.min_card_le_card_sum`
/-- The **Cauchy–Davenport theorem** for several sets (Section 2.2 of the paper): if `N` is a group
of prime order `q` and `Aᵢ`, `i ∈ s`, are non-empty subsets of `N`, then their product set has at
least `min {q, ∑ᵢ (|Aᵢ| - 1) + 1}` elements. -/
@[to_additive /-- The **Cauchy–Davenport theorem** for several sets (Section 2.2 of the paper): if
`N` is an additive group of prime order `q` and `Aᵢ`, `i ∈ s`, are non-empty subsets of `N`, then
their sumset has at least `min {q, ∑ᵢ (|Aᵢ| - 1) + 1}` elements. -/]
theorem min_card_le_card_prod {N : Type*} [CommGroup N] [DecidableEq N]
    (hN : (Nat.card N).Prime) {ι : Type*} (s : Finset ι) (A : ι → Finset N)
    (hA : ∀ i ∈ s, (A i).Nonempty) :
    min (Nat.card N) (∑ i ∈ s, ((A i).card - 1) + 1) ≤ (∏ i ∈ s, A i).card := sorry

end Davenport

end

/-! ### `vendor/formal-papers/PaperLib/Combinatorics/Additive/Kneser.lean` -/

section

open scoped Pointwise

namespace Finset

section Group

variable {G : Type*} [Group G] [DecidableEq G] {s : Finset G} {g : G}

/-- The computable finite carrier of the left pointwise stabilizer of a finset `s : Finset G`.
When `s` is nonempty, `s.mulStabilizer` consists precisely of those `g : G` satisfying `g • s = s`,
and coincides with `MulAction.stabilizer G s`. For `s = ∅`, it returns `∅`. -/
@[to_additive
/-- The computable finite carrier of the left pointwise stabilizer of a finset `s : Finset G`.
When `s` is nonempty, `s.addStabilizer` consists precisely of those `g : G` satisfying `g +ᵥ s = s`,
and coincides with `AddAction.stabilizer G s`. For `s = ∅`, it returns `∅`. -/]
def mulStabilizer (s : Finset G) : Finset G :=
  (s / s).filter fun g ↦ g • s = s

end Group

section KneserTheorems

variable {G : Type*} [CommGroup G] [DecidableEq G]

-- `thm:Kneser`, Theorem 2.6: `Finset.card_add_stabilizer_add_le`
/-- Kneser's multiplication theorem (subtraction-free strong form): for nonempty finite subsets
`A, B` of a commutative group `G` with stabilizer `H := (A * B).mulStabilizer`,
`#(A * H) + #(B * H) ≤ #(A * B) + #H`. -/
@[to_additive
/-- Kneser's addition theorem (subtraction-free strong form): for nonempty finite subsets `A, B`
of an additive commutative group `G` with stabilizer `H := (A + B).addStabilizer`,
`#(A + H) + #(B + H) ≤ #(A + B) + #H`. -/]
theorem card_mul_stabilizer_add_le {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    #(A * (A * B).mulStabilizer) + #(B * (A * B).mulStabilizer) ≤
      #(A * B) + #(A * B).mulStabilizer := sorry

end KneserTheorems

end Finset

end

/-! ### `Davenport/Additive/Kneser.lean` -/

section

open scoped Pointwise

namespace Davenport

variable {G : Type*} [CommGroup G] [DecidableEq G]

-- `thm:Kneser`, Theorem 2.6: `Davenport.kneser_mul_stabilizer`
/-- **Kneser's theorem** (`thm:Kneser`), in multiplicative notation and with the stabilizer as a
subgroup: if `A, B` are non-empty finite subsets of a commutative group and `E` is the stabilizer of
`AB`, then `|AE| + |BE| ≤ |AB| + |E|`. -/
@[to_additive /-- **Kneser's theorem** (`thm:Kneser`), with the stabilizer as a subgroup: if `A, B`
are non-empty finite subsets of an additive commutative group and `E` is the stabilizer of `A + B`,
then `|A + E| + |B + E| ≤ |A + B| + |E|`. -/]
theorem kneser_mul_stabilizer {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) {E : Subgroup G}
    (hE : E = MulAction.stabilizer G (A * B)) :
    (A * E : Set G).ncard + (B * E : Set G).ncard ≤ (A * B).card + Nat.card E := sorry

variable {ι : Type*}

-- `thm:Kneser`, Theorem 2.6: `Davenport.kneser_prod_stabilizer`
/-- **Kneser's theorem** for several sets (formula displayed after `thm:Kneser`), in multiplicative
notation and with the stabilizer as a subgroup: if `Aᵢ`, `i ∈ s`, are `t ≥ 1` non-empty finite
subsets of a commutative group and `H` is the stabilizer of their product, then
`∑ᵢ |AᵢH| ≤ |∏ᵢ Aᵢ| + (t - 1)|H|`. -/
@[to_additive /-- **Kneser's theorem** for several sets (formula displayed after `thm:Kneser`), with
the stabilizer as a subgroup: if `Aᵢ`, `i ∈ s`, are `t ≥ 1` non-empty finite subsets of an additive
commutative group and `H` is the stabilizer of their sum, then
`∑ᵢ |Aᵢ + H| ≤ |∑ᵢ Aᵢ| + (t - 1)|H|`. -/]
theorem kneser_prod_stabilizer {s : Finset ι} (hs : s.Nonempty) (A : ι → Finset G)
    (hA : ∀ i ∈ s, (A i).Nonempty) {H : Subgroup G}
    (hH : H = MulAction.stabilizer G (∏ i ∈ s, A i)) :
    ∑ i ∈ s, (A i * H : Set G).ncard ≤ (∏ i ∈ s, A i).card + (s.card - 1) * Nat.card H := sorry

end Davenport

end

/-! ### `Davenport/Additive/ErdosGinzburgZiv.lean` -/

section

namespace Davenport

-- `thm:EGZ`, Theorem 2.7: `Davenport.hasDisjoint_zeroSum_of_card`
/-- `thm:EGZ`, first part: every sequence over `C_h` of length at least `(s + 1)h - 1` contains `s`
pairwise disjoint zero-sum subsequences of length `h`. -/
theorem hasDisjoint_zeroSum_of_card {h s : ℕ} (hh : 0 < h) (T : Multiset (ZMod h))
    (hT : (s + 1) * h - 1 ≤ T.card) :
    HasDisjoint (fun U => U.card = h ∧ U.sum = 0) s T := sorry

-- `thm:EGZ`, Theorem 2.7: `Davenport.sInv_singleton_mul`
/-- `thm:EGZ`, second part: `𝗌_{sh}(C_h) = (s + 1)h - 1`. -/
theorem sInv_singleton_mul {h s : ℕ} (hs : 1 ≤ s) (hh : 1 ≤ h) :
    sInv {s * h} (Multiplicative (ZMod h)) = ((s + 1) * h - 1 : ℕ) := sorry

-- `thm:EGZ`, Theorem 2.7: `Davenport.exists_zeroSum_of_sub_mem`
/-- `thm:EGZ` for a sequence `T` over `C_M` whose terms belong to the coset `z + J` of a subgroup
`J` of order `h`: if `|T| ≥ kM + h - 1`, then `T` contains a zero-sum subsequence of length `kM`.
This is the form used in Section 5.3 (`sec:proofs-prime-kernel`): apply `thm:EGZ` over `J` to
`T - z`, and use `kMz = 0`. -/
theorem exists_zeroSum_of_sub_mem {M h : ℕ} (hM : 1 ≤ M) (J : AddSubgroup (ZMod M))
    (hJ : Nat.card J = h) (z : ZMod M) (k : ℕ) (T : Multiset (ZMod M))
    (hTJ : ∀ g ∈ T, g - z ∈ J) (hT : k * M + h - 1 ≤ T.card) :
    ∃ U ≤ T, U.card = k * M ∧ U.sum = 0 := sorry

end Davenport

end

/-! ### `vendor/formal-papers/PaperLib/Combinatorics/Additive/SubproductStabilizer.lean` -/

section

open scoped Finset Pointwise

namespace Multiset

section CommMonoid

variable {G H : Type*} [CommMonoid G] [DecidableEq G] [CommMonoid H] [DecidableEq H]

/-- The finset of all products of `k`-element submultisets of `S`. -/
@[to_additive subsumSet /-- The finset of all sums of `k`-element submultisets of `S`. -/]
def subprodSet (k : ℕ) (S : Multiset G) : Finset G :=
  (S.powersetCard k).toFinset.image Multiset.prod

end CommMonoid

section DevosGoddynMohar

variable {G : Type*} [CommGroup G] [DecidableEq G]

-- `devos-goddyn-mohar`, Section 5.1: `Multiset.card_subsumSet_ge_add_stabilizer`
/-- **DeVos–Goddyn–Mohar theorem** (general commutative-group form): for any multiset `S` in a
commutative group `G` and `1 ≤ k ≤ S.card`, let `X := S.subprodSet k`,
`H := MulAction.stabilizer G X`, and `π := QuotientGroup.mk' H`. Then
`((∑ q ∈ (S.map π).toFinset, min k ((S.map π).count q)) - k + 1) * #X.mulStabilizer ≤ #X`. -/
@[to_additive card_subsumSet_ge_add_stabilizer
/-- **DeVos–Goddyn–Mohar theorem** (general commutative-group form, additive): for any multiset
`S` in an additive commutative group `G` and `1 ≤ k ≤ S.card`, let `X := S.subsumSet k`,
`H := AddAction.stabilizer G X`, and `π := QuotientAddGroup.mk' H`. Then
`((∑ q ∈ (S.map π).toFinset, min k ((S.map π).count q)) - k + 1) * #X.addStabilizer ≤ #X`. -/]
theorem card_subprodSet_ge_mul_stabilizer (S : Multiset G) {k : ℕ} (hk1 : 1 ≤ k)
    (hkS : k ≤ S.card) [DecidableEq (G ⧸ MulAction.stabilizer G (S.subprodSet k))] :
    ((∑ q ∈ (S.map (QuotientGroup.mk' (MulAction.stabilizer G (S.subprodSet k)))).toFinset,
        min k ((S.map (QuotientGroup.mk' (MulAction.stabilizer G (S.subprodSet k)))).count q)) -
      k + 1) * #(S.subprodSet k).mulStabilizer ≤ #(S.subprodSet k) := sorry

end DevosGoddynMohar

end Multiset

end

/-! ### `Davenport/Additive/Concentration.lean` -/

section

open scoped Pointwise

namespace Davenport

-- `prop:concentration`, Proposition 5.2: `Davenport.exists_coset_of_no_zeroSum`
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
      (T.filter (fun g => g - z ∉ J)).card + 2 ≤ J.index := sorry

end Davenport

end

/-! ### `Davenport/Additive/InsertionConfiguration.lean` -/

section

open scoped Pointwise

namespace Davenport

variable {A : Type*} [AddCommGroup A]

-- `def:insertion-configuration`, Definition 5.3: `Davenport.IsInsertionConfiguration`
/-- `(Z; W₁, …, W_ℓ)` is an insertion configuration in `V`. -/
structure IsInsertionConfiguration (V : Multiset A) (Z : List A) (W : List (List A)) : Prop where
  head_ne_nil : Z ≠ []
  head_sum : Z.sum = 0
  ne_nil : ∀ w ∈ W, w ≠ []
  sum_eq_zero : ∀ w ∈ W, w.sum = 0
  le : (Z : Multiset A) + (W.map fun w : List A => (w : Multiset A)).sum ≤ V

-- `def:insertion-configuration`, Definition 5.3: `Davenport.insertionWeight`
/-- The weight `∑ⱼ |𝒫(Z) - 𝒫(Wⱼ)|` of the configuration `(Z; W₁, …, W_ℓ)`. -/
def insertionWeight [DecidableEq A] (Z : List A) (W : List (List A)) : ℕ :=
  (W.map fun w => (partialSums Z - partialSums w).card).sum

-- `def:insertion-configuration`, Definition 5.3: `Davenport.insertionLength`
/-- The length `|Z| + ∑ⱼ |Wⱼ|` of the configuration `(Z; W₁, …, W_ℓ)`. -/
def insertionLength (Z : List A) (W : List (List A)) : ℕ :=
  Z.length + (W.map List.length).sum

end Davenport

end

/-! ### `Davenport/Additive/PrefixSets.lean` -/

section

open scoped Pointwise

namespace Davenport

section PartialSums

variable {A : Type*} [DecidableEq A]

section Group

variable [AddCommGroup A] {l : List A}

-- `lem:prefix-sets`, Lemma 4.2: `Davenport.closure_partialSums`
/-- `lem:prefix-sets`, part (2): the partial sums of a zero-sum sequence generate the same subgroup
as its terms. -/
theorem closure_partialSums (hl : l.sum = 0) :
    AddSubgroup.closure (partialSums l : Set A) = AddSubgroup.closure {x | x ∈ l} := sorry

-- `unlabelled-remarks`, Sections 2 and 5: `Davenport.card_partialSums_replicate`
/-- If all the terms of the non-empty zero-sum sequence `W` are equal to `b`, then
`|𝒫(W)| = ord(b)`. -/
theorem card_partialSums_replicate {b : A} {k : ℕ} (hk : 0 < k) (h : k • b = 0) :
    (partialSums (List.replicate k b)).card = addOrderOf b := sorry

end Group

end PartialSums

section Minimal

variable {A : Type*} [AddCommGroup A]

/-- A sequence over an abelian group is a *minimal zero-sum sequence* if it is non-empty, its sum is
zero and none of its proper non-empty subsequences has sum zero. -/
structure IsMinimalZeroSum (S : Multiset A) : Prop where
  ne_zero : S ≠ 0
  sum_eq_zero : S.sum = 0
  sum_ne_zero_of_lt : ∀ T : Multiset A, T ≠ 0 → T < S → T.sum ≠ 0

namespace IsMinimalZeroSum

variable {X : Multiset A}

-- `lem:prefix-sets`, Lemma 4.2: `Davenport.IsMinimalZeroSum.partialSums_swap_sdiff`
/-- The exchange of two consecutive distinct terms `u, v` of a minimal zero-sum sequence removes
exactly the partial sum between them from the set of partial sums. This is the observation in the
middle of the proof of `lem:prefix-sets`; by `partialSums_cons_eq_vadd` it is enough to consider the
first two terms. -/
theorem partialSums_swap_sdiff [DecidableEq A] {u v : A} {l : List A}
    (hX : IsMinimalZeroSum ((u :: v :: l : List A) : Multiset A)) (huv : u ≠ v) :
    partialSums (u :: v :: l) \ partialSums (v :: u :: l) = {u} := sorry

-- `lem:prefix-sets`, Lemma 4.2: `Davenport.IsMinimalZeroSum.card_partialSums`
/-- `lem:prefix-sets`, part (1): the proper partial sums of a minimal zero-sum sequence `X` are
pairwise distinct, that is `|𝒫(X)| = |X|`, for every ordering of `X`. -/
theorem card_partialSums [DecidableEq A] (hX : IsMinimalZeroSum X) {l : List A}
    (hl : (l : Multiset A) = X) : (partialSums l).card = X.card := sorry

-- `lem:prefix-sets`, Lemma 4.2: `Davenport.IsMinimalZeroSum.card_le_card_closure`
/-- `lem:prefix-sets`, part (3), first half: the length of a minimal zero-sum sequence over a finite
abelian group is at most the order of the subgroup generated by its terms. -/
theorem card_le_card_closure [Finite A] (hX : IsMinimalZeroSum X) :
    X.card ≤ Nat.card (AddSubgroup.closure {x | x ∈ X}) := sorry

-- `lem:prefix-sets`, Lemma 4.2: `Davenport.IsMinimalZeroSum.card_eq_card_closure_iff`
/-- `lem:prefix-sets`, part (3), second half: a minimal zero-sum sequence over a finite abelian
group has as many terms as the order of the subgroup which they generate if and only if it is
homogeneous. -/
theorem card_eq_card_closure_iff [Finite A] (hX : IsMinimalZeroSum X) :
    X.card = Nat.card (AddSubgroup.closure {x | x ∈ X}) ↔ ∀ x ∈ X, ∀ y ∈ X, x = y := sorry

end IsMinimalZeroSum

end Minimal

section Pigeonhole

variable {A : Type*} [AddCommGroup A] [DecidableEq A]

-- `lem:prefix-sets`, Lemma 4.2: `Davenport.sub_eq_univ_of_card_lt`
/-- `lem:prefix-sets`, part (4), first half: if `|B| + |C| > |Γ|`, then `B - C = Γ`. -/
theorem sub_eq_univ_of_card_lt [Fintype A] {B C : Finset A}
    (h : Fintype.card A < B.card + C.card) : B - C = Finset.univ := sorry

-- `lem:prefix-sets`, Lemma 4.2: `Davenport.sub_ne_univ_iff_of_card_eq`
/-- `lem:prefix-sets`, part (4), second half: if `|B| + |C| = |Γ|`, then `B - C ≠ Γ` if and only if
some translate of `C` is the complement of `B`. -/
theorem sub_ne_univ_iff_of_card_eq [Fintype A] {B C : Finset A}
    (h : B.card + C.card = Fintype.card A) :
    B - C ≠ Finset.univ ↔ ∃ g : A, g +ᵥ C = Bᶜ := sorry

end Pigeonhole

end Davenport

end

/-! ### `Davenport/Additive/PhaseThreeFactors.lean` -/

section

open scoped Pointwise

namespace Davenport

variable {Γ : Type*} [AddCommGroup Γ]

section Weight

variable [DecidableEq Γ]

variable {Z T : Multiset Γ} {L : AddSubgroup Γ}

variable [Finite Γ]

-- `prop:phase-three-factors`, Proposition 5.4: `Davenport.exists_insertionConfiguration_of_three_factors`
/-- `prop:phase-three-factors` for an arbitrary finite abelian group: let `V` be a non-homogeneous
sequence with non-zero terms whose length is a multiple of the order of the subgroup generated by
its terms. If `V` has a factorization into at least three minimal zero-sum sequences, then it
contains an insertion configuration of weight at least `|V|`. -/
theorem exists_insertionConfiguration_of_three_factors {V : Multiset Γ} (h0 : (0 : Γ) ∉ V)
    (hne : ∃ x ∈ V, ∃ y ∈ V, x ≠ y)
    (hdvd : Nat.card (AddSubgroup.closure {x | x ∈ V}) ∣ V.card)
    {F : Multiset (Multiset Γ)} (hF : ∀ T ∈ F, IsMinimalZeroSum T) (hFV : F.sum = V)
    (h3 : 3 ≤ F.card) :
    ∃ Z W, IsInsertionConfiguration V Z W ∧ V.card ≤ insertionWeight Z W := sorry

end Weight

-- `prop:phase-three-factors`, Proposition 5.4: `Davenport.phase_three_factors`
/-- `prop:phase-three-factors`: let `V` be a non-homogeneous zero-sum sequence over `C_M ∖ {0}` of
length `M`. If `V` has a factorization into at least three minimal zero-sum sequences, then it
contains an insertion configuration of weight at least `M`. (That `V` is zero-sum follows from the
existence of the factorization.) -/
theorem phase_three_factors {M : ℕ} (V : Multiset (ZMod M)) (h0 : (0 : ZMod M) ∉ V)
    (hcard : V.card = M) (hne : ¬ ∃ b, V = Multiset.replicate M b)
    (F : Multiset (Multiset (ZMod M))) (hF : ∀ T ∈ F, IsMinimalZeroSum T) (hFV : F.sum = V)
    (h3 : 3 ≤ F.card) :
    ∃ Z W, IsInsertionConfiguration V Z W ∧ M ≤ insertionWeight Z W := sorry

end Davenport

end

/-! ### `Davenport/Additive/PhaseLemma.lean` -/

section

open scoped Pointwise

namespace Davenport

variable {Γ : Type*} [AddCommGroup Γ]

-- `thm:phase-lemma`, Theorem 5.5: `Davenport.phase_lemma`
/-- `thm:phase-lemma`: let `M ≥ 2` and let `V` be a zero-sum sequence over `C_M ∖ {0}` of length
`M`. Then `V` contains no insertion configuration of weight at least `M` if and only if `V` is
homogeneous or `V = g^[M-2] w₁ w₂` with `ord g = M` and `w₁, w₂ ≠ g`. -/
theorem phase_lemma {M : ℕ} (hM : 2 ≤ M) (V : Multiset (ZMod M)) (h0 : (0 : ZMod M) ∉ V)
    (hsum : V.sum = 0) (hcard : V.card = M) :
    (¬ ∃ Z W, IsInsertionConfiguration V Z W ∧ M ≤ insertionWeight Z W) ↔
      (∃ b, V = Multiset.replicate M b) ∨
      (∃ g w₁ w₂, addOrderOf g = M ∧ w₁ ≠ g ∧ w₂ ≠ g ∧
        V = Multiset.replicate (M - 2) g + {w₁, w₂}) := sorry

-- `thm:phase-lemma`, Theorem 5.5: `Davenport.insertionWeight_lt_iff`
/-- `thm:phase-lemma` in the form given in the introduction: the zero-sum sequences `V` of length
`M` over `C_M ∖ {0}` for which `∑ⱼ |𝒫(Z) - 𝒫(Wⱼ)| < M`, for every family `(Z; W₁, …, W_ℓ)` of
disjoint non-empty ordered zero-sum subsequences, are precisely those whose terms are all equal or
which contain at least `M - 2` copies of a generator. -/
theorem insertionWeight_lt_iff {M : ℕ} (hM : 2 ≤ M) (V : Multiset (ZMod M))
    (h0 : (0 : ZMod M) ∉ V) (hsum : V.sum = 0) (hcard : V.card = M) :
    (∀ Z W, IsInsertionConfiguration V Z W → insertionWeight Z W < M) ↔
      (∀ a ∈ V, ∀ b ∈ V, a = b) ∨ ∃ g, addOrderOf g = M ∧ M - 2 ≤ V.count g := sorry

end Davenport

end

/-! ### `Davenport/Transfer/ShortPacking.lean` -/

section

namespace Davenport

variable {G : Type*} [Group G]

-- `lem:inductive-short-packing`, Lemma 2.3: `Davenport.hasDisjoint_isBlock_of_sLE`
/-- `lem:inductive-short-packing`, part (1): for every `r ≥ 1`, every sequence over `G` of length at
least `𝗌_{≤ℓ}(G/A) + (r-1)ℓ` contains `r` pairwise disjoint `A`-blocks, each of length at most
`ℓ`. -/
theorem hasDisjoint_isBlock_of_sLE (A : Subgroup G) [A.Normal] {ℓ r : ℕ} {S : Multiset G}
    (hS : sLE ℓ (G ⧸ A) + ((r - 1) * ℓ : ℕ) ≤ S.card) :
    HasDisjoint (fun B => IsBlock A B ∧ B.card ≤ ℓ) r S := sorry

-- `lem:inductive-short-packing`, Lemma 2.3: `Davenport.sLE_mul_le`
/-- `lem:inductive-short-packing`, part (2):
`𝗌_{≤ℓℓ'}(G) ≤ ℓ(𝗌_{≤ℓ'}(A) - 1) + 𝗌_{≤ℓ}(G/A)`. -/
theorem sLE_mul_le (A : Subgroup G) [A.Normal] {ℓ ℓ' : ℕ} (hℓ : 1 ≤ ℓ) :
    sLE (ℓ * ℓ') G ≤ ℓ * (sLE ℓ' A - 1) + sLE ℓ (G ⧸ A) := sorry

-- `lem:inductive-short-packing`, Lemma 2.3: `Davenport.smallDavenport_le_smallDavenport_quotient`
/-- `lem:inductive-short-packing`, part (3): `𝖽ₖ(G) ≤ 𝖽_{𝖽ₖ(A)+1}(G/A)`. -/
theorem smallDavenport_le_smallDavenport_quotient [Finite G] (A : Subgroup G) [A.Normal] (k : ℕ) :
    smallDavenport k G ≤ smallDavenport (smallDavenport k A + 1) (G ⧸ A) := sorry

-- `unlabelled-remarks`, Sections 2 and 5: `Davenport.smallDavenport_le_add_mul_fInv`
/-- `𝖽ₖ(G) ≤ 𝖽(G) + (k-1)f(G)`: part (1) of `lem:inductive-short-packing` with `A = 1`. -/
theorem smallDavenport_le_add_mul_fInv (G : Type*) [Group G] [Finite G] (k : ℕ) :
    smallDavenport k G ≤ smallDavenport 1 G + (k - 1) * fInv G := sorry

-- `unlabelled-remarks`, Sections 2 and 5: `Davenport.sLE_fInv_mul_fInv_le`
/-- `𝗌_{≤f(A)f(G/A)}(G) ≤ f(G/A)𝖽(A) + 𝖽(G/A) + 1`: part (2) of `lem:inductive-short-packing` with
`ℓ = f(G/A)` and `ℓ' = f(A)`. -/
theorem sLE_fInv_mul_fInv_le [Finite G] (A : Subgroup G) [A.Normal] :
    sLE (fInv A * fInv (G ⧸ A)) G ≤
      (fInv (G ⧸ A) * smallDavenport 1 A + smallDavenport 1 (G ⧸ A) + 1 : ℕ) := sorry

-- `unlabelled-remarks`, Sections 2 and 5: `Davenport.smallDavenport_le_fInv_mul_add`
/-- `𝖽(G) ≤ f(G/A)𝖽(A) + 𝖽(G/A)`. -/
theorem smallDavenport_le_fInv_mul_add [Finite G] (A : Subgroup G) [A.Normal] :
    smallDavenport 1 G ≤ fInv (G ⧸ A) * smallDavenport 1 A + smallDavenport 1 (G ⧸ A) := sorry

-- `unlabelled-remarks`, Sections 2 and 5: `Davenport.fInv_le_fInv_mul_fInv`
/-- If equality holds in `Davenport.smallDavenport_le_fInv_mul_add`, then `f(G) ≤ f(A)f(G/A)`. -/
theorem fInv_le_fInv_mul_fInv [Finite G] (A : Subgroup G) [A.Normal]
    (h : smallDavenport 1 G =
      fInv (G ⧸ A) * smallDavenport 1 A + smallDavenport 1 (G ⧸ A)) :
    fInv G ≤ fInv A * fInv (G ⧸ A) := sorry

-- `eq:intro-lower`, (1): `Davenport.smallDavenport_add_smallDavenport_quotient_le`
/-- `𝖽ₖ(A) + 𝖽(G/A) ≤ 𝖽ₖ(G)` for every normal subgroup `A` of a finite group `G` and every `k ≥ 1`.
This is the general form of the lower bound `eq:intro-lower`. -/
theorem smallDavenport_add_smallDavenport_quotient_le [Finite G] (A : Subgroup G) [A.Normal]
    {k : ℕ} (hk : 1 ≤ k) :
    smallDavenport k A + smallDavenport 1 (G ⧸ A) ≤ smallDavenport k G := sorry

end Davenport

end

/-! ### `Davenport/Transfer/BlockInsertion.lean` -/

section

open scoped Pointwise IsMulCommutative

namespace Davenport

variable {G ι : Type*} [Group G] {N : Subgroup G} [N.Normal]

variable [IsMulCommutative N]

-- `lem:block-insertion`, Lemma 2.10: `Davenport.block_insertion_subset`
/-- `lem:block-insertion`, part (1). Let `N` be an abelian normal subgroup of `G` and let `Z` and
`W i`, `i ∈ s`, be ordered sequences with products `u` and `w i` in `N`. The union of the product
sets of `Z · ∏_{i ∈ I} W i`, for `I ⊆ s`, contains `u · ∏ᵢ ({1} ∪ (w i)^{Ω(Wᵢ)Ω(Z)⁻¹})`. -/
theorem block_insertion_subset (s : Finset ι) {Z : List G} {W : ι → List G} {u : N} {w : ι → N}
    (hZ : Z.prod = u) (hW : ∀ i ∈ s, (W i).prod = w i) :
    {u} * ∏ i ∈ s, insert 1 ((fun φ : MulAut N => φ (w i)) '' ((Omega N Z)⁻¹ * Omega N (W i))) ⊆
      {n : N | ∃ I ⊆ s, (n : G) ∈ prodSet ((Z : Multiset G) + ∑ i ∈ I, (W i : Multiset G))} := sorry

-- `lem:block-insertion`, Lemma 2.10: `Davenport.exists_isProductOne_of_card_le`
/-- `lem:block-insertion`, part (2). If `|N| = q` is prime, `w i ≠ 1` for every `i ∈ s` and
`∑ᵢ |Ω(Wᵢ)Ω(Z)⁻¹| ≥ q - 1`, then `Z · ∏_{i ∈ I} W i` is product-one for some `I ⊆ s`. -/
theorem exists_isProductOne_of_card_le (hN : (Nat.card N).Prime) (s : Finset ι) {Z : List G}
    {W : ι → List G} {u : N} {w : ι → N} (hZ0 : Z ≠ []) (hZ : Z.prod = u)
    (hW : ∀ i ∈ s, (W i).prod = w i) (hw : ∀ i ∈ s, w i ≠ 1)
    (hcard : Nat.card N - 1 ≤ ∑ i ∈ s, ((Omega N Z)⁻¹ * Omega N (W i)).ncard) :
    ∃ I ⊆ s, IsProductOne ((Z : Multiset G) + ∑ i ∈ I, (W i : Multiset G)) := sorry

end Davenport

end

/-! ### `Davenport/Transfer/KernelReduction.lean` -/

section

namespace Davenport

variable {G : Type*} [Group G]

-- `prop:kernel-reduction`, Proposition 2.4: `Davenport.hasDisjoint_short_of_sLE_le_add`
/-- If `𝗌_{≤n}(G) ≤ n + m - 1`, every sequence of length at least `kn + m - 1` contains `k` pairwise
disjoint product-one subsequences, each of length at most `n`. -/
theorem hasDisjoint_short_of_sLE_le_add {m n k : ℕ} (hm : 1 ≤ m)
    (h : sLE n G ≤ (n + m - 1 : ℕ)) {S : Multiset G} (hS : k * n + m - 1 ≤ S.card) :
    HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ n) k S := sorry

-- `prop:kernel-reduction`, Proposition 2.4: `Davenport.smallDavenport_le_of_sLE_le_add`
/-- If `𝗌_{≤n}(G) ≤ n + m - 1`, then `𝖽ₖ(G) ≤ kn + m - 2` for every `k ≥ 1`. -/
theorem smallDavenport_le_of_sLE_le_add {m n k : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (h : sLE n G ≤ (n + m - 1 : ℕ)) : smallDavenport k G ≤ k * n + m - 2 := sorry

-- `prop:kernel-reduction`, Proposition 2.4: `Davenport.sLE_le_of_isCyclic_of_quotient`
/-- The main step of `prop:kernel-reduction`: if `A` is a cyclic normal subgroup of `G` with
`|A| r = n` and `𝗌_{≤r}(G/A) ≤ m + r - 1`, then `𝗌_{≤n}(G) ≤ n + m - 1`. -/
theorem sLE_le_of_isCyclic_of_quotient [Finite G] (A : Subgroup G) [A.Normal] [IsCyclic A]
    {m n r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (hA : Nat.card A * r = n)
    (h : sLE r (G ⧸ A) ≤ (m + r - 1 : ℕ)) : sLE n G ≤ (n + m - 1 : ℕ) := sorry

end Davenport

end

/-! ### `Davenport/Frobenius/Defs.lean` -/

section

namespace Davenport

/-- `S` is `u`-short-free: it contains no non-empty product-one subsequence of length at most
`u`. -/
def IsShortFree {G : Type*} [Monoid G] (u : ℕ) (S : Multiset G) : Prop :=
  ¬ ∃ T ≤ S, IsProductOne T ∧ T.card ≤ u

-- `frobenius-structure`, Section 4: `Davenport.FrobeniusData`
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

-- `loc:def:alternative`, Definition 3.2: `Davenport.FrobeniusData.LA`
/-- The local alternative `LA(A,b)`: every sequence over `Q` of length `Aq + bM - 1` contains
`A + b - 1` pairwise disjoint product-one subsequences, or `Aq + b - 1` pairwise disjoint
`N`-blocks (`loc:def:alternative`). -/
def LA (F : FrobeniusData Q M q) (A b : ℕ) : Prop :=
  ∀ S : Multiset Q, S.card = A * q + b * M - 1 →
    HasDisjoint IsProductOne (A + b - 1) S ∨ HasDisjoint (IsBlock F.N) (A * q + b - 1) S

-- `loc:def:alternative`, Definition 3.2: `Davenport.FrobeniusData.LAs`
/-- The short local alternative `LA_s(A,b)`: as `LA(A,b)`, with product-one subsequences of length
at most `q` in the first case. -/
def LAs (F : FrobeniusData Q M q) (A b : ℕ) : Prop :=
  ∀ S : Multiset Q, S.card = A * q + b * M - 1 →
    HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ q) (A + b - 1) S ∨
      HasDisjoint (IsBlock F.N) (A * q + b - 1) S

end FrobeniusData

end Davenport

end

/-! ### `Davenport/Transfer/LocalAlternative.lean` -/

section

namespace Davenport

variable {G : Type*} [Group G]

-- `loc:int:transfer`, Proposition 3.3: `Davenport.smallDavenport_le_of_LA`
set_option linter.unusedVariables false in
/-- `loc:int:transfer`. Let `H ≤ K` be normal subgroups of `G` such that `G/H` is a Frobenius group
with kernel `K/H` of order `q`. If `𝖽ₖ(H) ≤ A + b - 2`, `𝖽ₖ(K) ≤ Aq + b - 2` and `LA(A,b)` holds in
`G/H`, then `𝖽ₖ(G) ≤ Aq + bM - 2`. -/
theorem smallDavenport_le_of_LA {G : Type*} [Group G] [Finite G] (H K : Subgroup G) [H.Normal]
    [K.Normal] {M q : ℕ} (F : FrobeniusData (G ⧸ H) M q)
    (hK : F.N.comap (QuotientGroup.mk' H) = K) {A b k : ℕ} (hA : 1 ≤ A) (hb : 1 ≤ b) (hk : 1 ≤ k)
    (hM : 0 < M) (hq : 0 < q) (hLA : F.LA A b) (hdH : smallDavenport k H ≤ A + b - 2)
    (hdK : smallDavenport k K ≤ A * q + b - 2) :
    smallDavenport k G ≤ A * q + b * M - 2 := sorry

end Davenport

end

/-! ### `Davenport/Frobenius/Class.lean` -/

section

namespace Davenport

namespace FrobeniusData

variable {Q : Type*} [Group Q] {M q : ℕ} (F : FrobeniusData Q M q)

/-- The class of an element of `Q`, as an element of `ℤ/Mℤ`. -/
def cl (g : Q) : ZMod M := (F.cls g).toAdd

end FrobeniusData

end Davenport

end

/-! ### `Davenport/Frobenius/Structure.lean` -/

section

open scoped Pointwise

namespace Davenport

namespace FrobeniusData

variable {Q : Type*} [Group Q] {M q : ℕ} (F : FrobeniusData Q M q)

-- `frobenius-structure`, Section 4: `Davenport.FrobeniusData.natCard_eq`
/-- `|Q| = Mq`. -/
theorem natCard_eq (F : FrobeniusData Q M q) : Nat.card Q = M * q := sorry

-- `frobenius-structure`, Section 4: `Davenport.FrobeniusData.commutator_le_N`
/-- `Q/N` is abelian. -/
theorem commutator_le_N : commutator Q ≤ F.N := sorry

-- `frobenius-structure`, Section 4: `Davenport.FrobeniusData.dvd_sub_one`
/-- `M` divides `q - 1`: the class group acts faithfully on `N`. (The hypothesis `0 < M` is
redundant, because it follows from the finiteness of `Aut(N)`.) -/
theorem dvd_sub_one (F : FrobeniusData Q M q) (hM : 0 < M) (hq : q.Prime) : M ∣ q - 1 := sorry

-- `frobenius-structure`, Section 4: `Davenport.FrobeniusData.orderOf_eq_addOrderOf_cl`
/-- An element outside the kernel has the same order as its class. -/
theorem orderOf_eq_addOrderOf_cl {g : Q} (hg : g ∉ F.N) : orderOf g = addOrderOf (F.cl g) := sorry

-- `frobenius-structure`, Section 4: `Davenport.FrobeniusData.centralizer_eq_N`
/-- `C_Q(h) = N` for every `1 ≠ h ∈ N`. -/
theorem centralizer_eq_N (hq : q.Prime) {h : Q} (hh : h ∈ F.N) (h1 : h ≠ 1) :
    Subgroup.centralizer {h} = F.N := sorry

-- `frobenius-structure`, Section 4: `Davenport.FrobeniusData.exists_isComplement'`
/-- The kernel `N` has a complement, cyclic of order `M`. -/
theorem exists_isComplement' :
    ∃ x : Q, F.cl x = 1 ∧ orderOf x = M ∧ F.N.IsComplement' (Subgroup.zpowers x) := sorry

-- `frobenius-structure`, Section 4: `Davenport.FrobeniusData.conj_smul_eq_centralizer`
variable {F} in
/-- Let `C` be a complement of `N`. If a conjugate of `C` contains the element `g ∉ N`, then it is
the centralizer of `g`. -/
theorem conj_smul_eq_centralizer {C : Subgroup Q} (hC : F.N.IsComplement' C) {g h : Q}
    (hg : g ∉ F.N) (hgh : g ∈ MulAut.conj h • C) :
    MulAut.conj h • C = Subgroup.centralizer {g} := sorry

-- `frobenius-structure`, Section 4: `Davenport.FrobeniusData.existsUnique_mem_conj_smul`
variable {F} in
/-- Let `C` be a complement of `N`. Every element `g ∉ N` belongs to a unique conjugate of `C`; by
`conj_smul_eq_centralizer`, it is the centralizer of `g`. -/
theorem existsUnique_mem_conj_smul {C : Subgroup Q} (hC : F.N.IsComplement' C) (hq : 0 < q)
    {g : Q} (hg : g ∉ F.N) : ∃! D : Subgroup Q, (∃ h : Q, MulAut.conj h • C = D) ∧ g ∈ D := sorry

-- `frobenius-structure`, Section 4: `Davenport.FrobeniusData.exists_colouring`
/-- The elements outside `N` are partitioned by the `q` conjugates of a complement, which are cyclic
of order `M`: `col g` is the index of the conjugate containing `g`. -/
theorem exists_colouring (hq : q.Prime) :
    ∃ (C : Fin q → Subgroup Q) (col : Q → Fin q), (∀ j, IsCyclic (C j)) ∧
      (∀ j, Nat.card (C j) = M) ∧ ∀ g, g ∉ F.N → g ∈ C (col g) := sorry

end FrobeniusData

end Davenport

end

/-! ### `Davenport/Transfer/Colours.lean` -/

section

namespace Davenport

-- `pre:lem:colours`, Lemma 2.13: `Davenport.card_filter_notMem_le`
open scoped Classical in
/-- `pre:lem:colours`. Let `K` be a normal subgroup of `X` such that `X/K` is a Frobenius group
`C_d ⋉ C_q`, and let `L` be the preimage of its kernel. If `S` is `u`-short-free and
`d(𝖽(K) + 1) ≤ u`, then `S` has at most `d𝖽(K) + q(d-1)` terms outside `L`. -/
theorem card_filter_notMem_le {X : Type*} [Group X] [Finite X] (K : Subgroup X) [K.Normal]
    {d q : ℕ} (F : FrobeniusData (X ⧸ K) d q) (hd : 0 < d) (hq : q.Prime) {L : Subgroup X}
    (hL : F.N.comap (QuotientGroup.mk' K) = L) {u : ℕ} {S : Multiset X} (hS : IsShortFree u S)
    (hu : d * (smallDavenport 1 K + 1) ≤ u) :
    (S.filter fun g => g ∉ L).card ≤ d * smallDavenport 1 K + q * (d - 1) := sorry

end Davenport

end

/-! ### `Davenport/Transfer/LargeCofactor.lean` -/

section

open scoped Pointwise

namespace Davenport

section Cases

variable {G : Type*} [Group G]

-- `cl:lem:large-cofactor`, Proposition 8.2: `Davenport.smallDavenport_le_of_large_cofactor`
set_option linter.unusedVariables false in
/-- The group-theoretic content of `cl:lem:large-cofactor`. Let `Z ≤ L` and `W` be normal subgroups
of `G`, where `Z` has prime order `p` and centralizer `L` and `G/W` is a Frobenius group `C_d ⋉ C_p`
with kernel `L/W`. Assume that `𝖽(W) ≤ A + b - 2`, `𝖽ⱼ(L) ≤ jpA + b - 2` and
`𝖽ⱼ(L/Z) ≤ jA + b - 2` for every `j ≥ 1`, where `b < A` and `p < A`. If `p ≥ 4d + 1`, then
`𝖽ₖ(G) ≤ kpA + db - 2` for every `k ≥ 1`. The proof is that of the paper, with the simplifications
listed at the beginning of this file. -/
theorem smallDavenport_le_of_large_cofactor {G : Type*} [Group G] [Finite G] (Z W L : Subgroup G)
    [Z.Normal] [W.Normal] [L.Normal] {p d A b : ℕ} (hp : p.Prime) (hd : 2 ≤ d)
    (hpd : 4 * d + 1 ≤ p) (hb : 1 ≤ b) (hbA : b < A) (hpA : p < A) (hZ : Nat.card Z = p)
    (hZL : Subgroup.centralizer (Z : Set G) = L) (F : FrobeniusData (G ⧸ W) d p)
    (hF : F.N.comap (QuotientGroup.mk' W) = L) (hdW : smallDavenport 1 W ≤ A + b - 2)
    (hdL : ∀ j, 1 ≤ j → smallDavenport j L ≤ j * (p * A) + b - 2)
    (hdJ : ∀ j, 1 ≤ j → smallDavenport j (L ⧸ Z.subgroupOf L) ≤ j * A + b - 2) {k : ℕ}
    (hk : 1 ≤ k) : smallDavenport k G ≤ k * (p * A) + d * b - 2 := sorry

end Cases

end Davenport

end

/-! ### `Davenport/Frobenius/Reduced.lean` -/

section

namespace Davenport

namespace FrobeniusData

variable {Q : Type*} [Group Q] {M q : ℕ} (F : FrobeniusData Q M q)

open Classical in
/-- The subsequence `E = S(Q ∖ N)` of the external terms of `S`. -/
noncomputable def external (S : Multiset Q) : Multiset Q := S.filter fun g => g ∉ F.N

open Classical in
/-- The subsequence `R = S(N)` of the normal terms of `S`. -/
noncomputable def normal (S : Multiset Q) : Multiset Q := S.filter fun g => g ∈ F.N

-- `loc:def:reduced`, Definition 6.2: `Davenport.FrobeniusData.IsReduced`
/-- `loc:def:reduced`: a sequence `S` over `Q` is *reduced for `(A,b)`* if `|S| = Aq + bM - 1`, `S`
is `M`-short-free and more than `bM` terms of `S` lie outside `N`. -/
structure IsReduced (A b : ℕ) (S : Multiset Q) : Prop where
  card_eq : S.card = A * q + b * M - 1
  isShortFree : IsShortFree M S
  lt_card_external : b * M < (F.external S).card

-- `loc:def:alternative`, Definition 3.2: `Davenport.FrobeniusData.LAs.LA`
/-- `LA_s(A,b)` implies `LA(A,b)`. -/
theorem LAs.LA {A b : ℕ} (h : F.LAs A b) : F.LA A b := sorry

end FrobeniusData

end Davenport

end

/-! ### `Davenport/Frobenius/Insertion.lean` -/

section

open scoped Pointwise

namespace Davenport

namespace FrobeniusData

variable {Q : Type*} [Group Q] {M q : ℕ} (F : FrobeniusData Q M q)

-- `eq:insertion-partial-sums`, (3): `Davenport.FrobeniusData.ncard_inv_Omega_mul_Omega`
/-- `eq:insertion-partial-sums`: `|Ω(W)Ω(Z)⁻¹| = |𝒫(W) - 𝒫(Z)|`. -/
theorem ncard_inv_Omega_mul_Omega (hq : q.Prime) (Z W : List Q) :
    ((Omega F.N Z)⁻¹ * Omega F.N W).ncard =
      (partialSums (Z.map F.cl) - partialSums (W.map F.cl)).card := sorry

-- `eq:insertion-partial-sums`, (3): `Davenport.FrobeniusData.exists_isProductOne_of_insertionConfiguration`
/-- An insertion configuration of weight at least `q - 1` in the sequence of the classes of `S`
gives a product-one subsequence of `S`, not longer than the configuration. -/
theorem exists_isProductOne_of_insertionConfiguration (hq : q.Prime) {S : Multiset Q}
    {Z : List (ZMod M)} {W : List (List (ZMod M))}
    (h : IsInsertionConfiguration (S.map F.cl) Z W) (hw : q - 1 ≤ insertionWeight Z W) :
    ∃ T ≤ S, IsProductOne T ∧ T.card ≤ insertionLength Z W := sorry

-- `loc:pre:completion`, Corollary 4.3: `Davenport.FrobeniusData.exists_completion`
/-- `loc:pre:completion`: a minimal `N`-block `B` can be completed to a product-one sequence with at
most `c'` of the terms of a sequence `R'` of at least `c'` non-identity elements of `N`, as soon as
`q - 1 ≤ c'|B|`. -/
theorem exists_completion (hq : q.Prime) {B R' : Multiset Q} (hB : IsMinimalBlock F.N B) {c' : ℕ}
    (hc : q - 1 ≤ c' * B.card) (hR' : ∀ r ∈ R', r ∈ F.N ∧ r ≠ 1) (hcard : c' ≤ R'.card) :
    ∃ U ≤ R', U.card ≤ c' ∧ IsProductOne (B + U) := sorry

-- `loc:pre:completion`, Corollary 4.3: `Davenport.FrobeniusData.card_add_ceilDiv_le`
/-- `loc:pre:completion`, last assertion: put `c = (q - 1)/M` and `c_ℓ = ⌈(q - 1)/ℓ⌉`. If `c ≥ 2`,
then `ℓ + c_ℓ ≤ (q - 1)/2 + 2 ≤ q` for the length `ℓ ≥ 2` of every minimal `N`-block. -/
theorem card_add_ceilDiv_le (hq : q.Prime) {c : ℕ} (hqc : q - 1 = M * c) (hc : 2 ≤ c)
    {B : Multiset Q} (hB : IsMinimalBlock F.N B) (h2 : 2 ≤ B.card) :
    B.card + (q - 1) ⌈/⌉ B.card ≤ (q - 1) / 2 + 2 ∧ (q - 1) / 2 + 2 ≤ q := sorry

end FrobeniusData

end Davenport

end

/-! ### `Davenport/Frobenius/Cosets.lean` -/

section

open scoped Pointwise

namespace Davenport

namespace FrobeniusData

variable {Q : Type*} [Group Q] {M q : ℕ} (F : FrobeniusData Q M q)

-- `loc:lem:fixed-points`, Lemma 4.4: `Davenport.FrobeniusData.card_external_le`
/-- `loc:lem:fixed-points`, first assertion: an `M`-short-free sequence has at most `q(M-1)`
external terms, because at most `M - 1` of them lie in each of the `q` conjugates of a
complement. -/
theorem card_external_le (hM : 0 < M) (hq : q.Prime) {S : Multiset Q} (hS : IsShortFree M S) :
    (F.external S).card ≤ q * (M - 1) := sorry

-- `loc:lem:fixed-points`, Lemma 4.4: `Davenport.FrobeniusData.count_lt_addOrderOf_cl`
/-- `loc:lem:fixed-points`, second assertion: each element of non-zero class `i` occurs less than
`ord(i)` times in an `M`-short-free sequence. -/
theorem count_lt_addOrderOf_cl [DecidableEq Q] (hM : 0 < M) {S : Multiset Q}
    (hS : IsShortFree M S) {g : Q} (hg : g ∉ F.N) : S.count g < addOrderOf (F.cl g) := sorry

-- `loc:lem:multiplicity`, Lemma 4.5: `Davenport.FrobeniusData.multiplicity_products`
/-- `loc:lem:multiplicity`, part (2): if `T` consists of `iM` terms of the generating class `u`, the
set `X` of the products of the subsequences of `T` of length `M` is contained in `N ∖ {1}`, is
invariant under conjugation and has at least `iM` elements. -/
theorem multiplicity_products (hM : 2 ≤ M) (hq : q.Prime) {T : Multiset Q} (hT : IsShortFree M T)
    {u : ZMod M} (hu : addOrderOf u = M) (hTu : ∀ g ∈ T, F.cl g = u) {i : ℕ}
    (hcard : T.card = i * M) {X : Set Q} (hX : X = {z | ∃ B ≤ T, B.card = M ∧ z ∈ prodSet B}) :
    X ⊆ F.N ∧ (1 : Q) ∉ X ∧ (∀ z ∈ X, ∀ g : Q, g⁻¹ * z * g ∈ X) ∧ i * M ≤ X.ncard := sorry

-- `loc:lem:multiplicity`, Lemma 4.5: `Davenport.FrobeniusData.card_filter_cl_eq_le`
/-- `loc:lem:multiplicity`, part (1). If there were more terms of class `u`, part (2) would give
more than `q - 1` elements of `N ∖ {1}`. -/
theorem card_filter_cl_eq_le (hM : 2 ≤ M) (hq : q.Prime) {S : Multiset Q} (hS : IsShortFree M S)
    {u : ZMod M} (hu : addOrderOf u = M) :
    (S.filter fun g => F.cl g = u).card ≤ q + M - 2 := sorry

end FrobeniusData

end Davenport

end

/-! ### `Davenport/Frobenius/HeavyClass.lean` -/

section

open scoped Pointwise

namespace Davenport

namespace FrobeniusData

variable {Q : Type*} [Group Q] {M q : ℕ} (F : FrobeniusData Q M q)

-- `prop:general-identity-free-heavy-class`, Proposition 4.6: `Davenport.FrobeniusData.exists_short_of_forall_cl_eq`
/-- `prop:general-identity-free-heavy-class`: `q + 1` terms in the same coset of `N` contain a
product-one subsequence of length at most `q`. -/
theorem exists_short_of_forall_cl_eq (hM : 0 < M) (hq : q.Prime) {W : Multiset Q} {a : ZMod M}
    (hW : ∀ g ∈ W, F.cl g = a) (hcard : q + 1 ≤ W.card) :
    ∃ T ≤ W, IsProductOne T ∧ T.card ≤ q := sorry

end FrobeniusData

end Davenport

end

/-! ### `Davenport/Frobenius/Concentration.lean` -/

section

namespace Davenport

namespace FrobeniusData

variable {Q : Type*} [Group Q] {M q : ℕ} (F : FrobeniusData Q M q)

-- `prop:concentration`, Proposition 5.2: `Davenport.FrobeniusData.concentration`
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
        ((S.map F.cl).filter (fun g => g - z ∉ J)).card + 2 ≤ J.index) := sorry

end FrobeniusData

end Davenport

end

/-! ### `Davenport/Frobenius/ShortExtraction.lean` -/

section

open scoped Pointwise

namespace Davenport

namespace FrobeniusData

variable {Q : Type*} [Group Q] {M q : ℕ} (F : FrobeniusData Q M q)

-- `thm:prime-kernel-short-extraction-general`, Theorem 5.1: `Davenport.FrobeniusData.sLE_le`
/-- `thm:prime-kernel-short-extraction-general`: `𝗌_{≤q}(Q) ≤ q + M - 1`. -/
theorem sLE_le (F : FrobeniusData Q M q) (hM : 0 < M) (hq : q.Prime) :
    sLE q Q ≤ (q + M - 1 : ℕ) := sorry

-- `thm:prime-kernel-short-extraction-general`, Theorem 5.1: `Davenport.FrobeniusData.hasDisjoint_short`
-- `loc:lem:moves`, Lemma 6.1: `Davenport.FrobeniusData.hasDisjoint_short`
/-- `thm:prime-kernel-short-extraction-general`, second assertion. -/
theorem hasDisjoint_short (F : FrobeniusData Q M q) (hM : 0 < M) (hq : q.Prime) {k : ℕ}
    {S : Multiset Q} (hS : k * q + M - 1 ≤ S.card) :
    HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ q) k S := sorry

-- `metamn`, Remark 4.1: `Davenport.FrobeniusData.smallDavenport_eq`
-- `thm:prime-kernel-short-extraction-general`, Theorem 5.1: `Davenport.FrobeniusData.smallDavenport_eq`
/-- `thm:prime-kernel-short-extraction-general`, third assertion: `𝖽ₖ(Q) = kq + M - 2`. -/
theorem smallDavenport_eq (F : FrobeniusData Q M q) (hM : 0 < M) (hq : q.Prime) {k : ℕ}
    (hk : 1 ≤ k) : smallDavenport k Q = k * q + M - 2 := sorry

-- `metamn`, Remark 4.1: `Davenport.FrobeniusData.exists_isProductOne_le_of_maximal_block`
/-- The argument of the remark `metamn`: if `W` is a maximal `N`-block of a sequence `S` of length
`q + M - 1`, then `|SW⁻¹| ≤ M - 1`, so that `|W| ≥ q`, and `W` contains a product-one
subsequence. -/
theorem exists_isProductOne_le_of_maximal_block (F : FrobeniusData Q M q) (hM : 0 < M)
    (hq : q.Prime) {S W : Multiset Q} (hS : S.card = q + M - 1) (hW : W ≤ S) (hWN : IsBlock F.N W)
    (hmax : ∀ W' ≤ S, IsBlock F.N W' → W ≤ W' → W' = W) :
    S.card - W.card ≤ M - 1 ∧ q ≤ W.card ∧ ∃ T ≤ W, IsProductOne T := sorry

end FrobeniusData

end Davenport

end

/-! ### `Davenport/Frobenius/Moves.lean` -/

section

namespace Davenport

namespace FrobeniusData

variable {Q : Type*} [Group Q] {M q : ℕ} (F : FrobeniusData Q M q)

-- `loc:lem:moves`, Lemma 6.1: `Davenport.FrobeniusData.hasDisjoint_short_of_saving`
set_option linter.unusedVariables false in
/-- `loc:lem:moves`, part (1): disjoint short product-one subsequences with total saving at least
`(b-1)(q-M)` can be completed to `A + b - 1` of them. -/
theorem hasDisjoint_short_of_saving (F : FrobeniusData Q M q) (hM : 2 ≤ M) (hq : q.Prime)
    {A b : ℕ} (hA : 1 ≤ A) (hb : 1 ≤ b) {S : Multiset Q} (hS : S.card = A * q + b * M - 1)
    {P : Multiset (Multiset Q)}
    (hPS : P.sum ≤ S) (hP : ∀ T ∈ P, IsProductOne T ∧ T.card ≤ q) (hPcard : P.card ≤ A + b - 1)
    (hsav : (b - 1) * (q - M) ≤ (P.map fun T => q - T.card).sum) :
    HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ q) (A + b - 1) S := sorry

-- `loc:lem:moves`, Lemma 6.1: `Davenport.FrobeniusData.LAs_one`
/-- `loc:lem:moves`, part (2). -/
theorem LAs_one (hM : 2 ≤ M) (hq : q.Prime) {A : ℕ} (hA : 1 ≤ A) : F.LAs A 1 := sorry

-- `loc:lem:moves`, Lemma 6.1: `Davenport.FrobeniusData.LAs_of_not_isShortFree`
/-- `loc:lem:moves`, part (3): if `LA_s(A,b-1)` holds and `S` contains a product-one subsequence of
length at most `M`, then `S` satisfies one of the two conditions of `LA_s(A,b)`. -/
theorem LAs_of_not_isShortFree (hM : 2 ≤ M) (hq : q.Prime) {A b : ℕ} (hA : 1 ≤ A) (hb : 2 ≤ b)
    (hind : F.LAs A (b - 1)) {S : Multiset Q} (hS : S.card = A * q + b * M - 1)
    (hfree : ¬ IsShortFree M S) :
    HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ q) (A + b - 1) S ∨
      HasDisjoint (IsBlock F.N) (A * q + b - 1) S := sorry

-- `loc:lem:moves`, Lemma 6.1: `Davenport.FrobeniusData.hasDisjoint_isBlock_of_card_external_le`
/-- `loc:lem:moves`, part (4): if at most `bM` terms of `S` lie outside `N`, then `S` contains
`Aq + b - 1` pairwise disjoint `N`-blocks. -/
theorem hasDisjoint_isBlock_of_card_external_le (hM : 2 ≤ M) {A b : ℕ} (hb : 1 ≤ b)
    {S : Multiset Q} (hS : S.card = A * q + b * M - 1) (he : (F.external S).card ≤ b * M) :
    HasDisjoint (IsBlock F.N) (A * q + b - 1) S := sorry

-- `loc:lem:moves`, Lemma 6.1: `Davenport.FrobeniusData.LAs_of_forall_isReduced`
/-- `loc:lem:moves`, parts (3) and (4): in proving `LA_s(A,b)` by induction on `b` it is enough to
consider reduced sequences. -/
theorem LAs_of_forall_isReduced (hM : 2 ≤ M) (hq : q.Prime) {A b : ℕ} (hA : 1 ≤ A) (hb : 2 ≤ b)
    (hind : F.LAs A (b - 1)) (h : ∀ S, F.IsReduced A b S →
      HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ q) (A + b - 1) S) : F.LAs A b := sorry

end FrobeniusData

end Davenport

end

/-! ### `Davenport/Frobenius/Dihedral.lean` -/

section

namespace Davenport

namespace FrobeniusData

variable {Q : Type*} [Group Q] {q : ℕ} (F : FrobeniusData Q 2 q)

variable {F}

variable (F)

variable {F}

variable (F)

-- `loc:thm:dihedral`, Theorem 6.6: `Davenport.FrobeniusData.LAs_of_two`
/-- `loc:thm:dihedral`, first assertion: if `M = 2`, then `LA_s(A,b)` holds for all `A, b ≥ 1`. The
tree used in the paper is replaced by an induction on the normal terms, see `exists_vertices`. -/
theorem LAs_of_two (F : FrobeniusData Q 2 q) (hq : q.Prime) {A b : ℕ} (hA : 1 ≤ A) (hb : 1 ≤ b) :
    F.LAs A b := sorry

-- `loc:thm:dihedral`, Theorem 6.6: `Davenport.FrobeniusData.LAs_of_two_blocks`
/-- `loc:thm:dihedral`, second assertion: if `M = 2`, the `N`-blocks in the second case of
`LA_s(A,b)` may be chosen to be single terms of `N` or pairs of reflections, since every `N`-block
contains a subsequence of one of these two forms. -/
theorem LAs_of_two_blocks (F : FrobeniusData Q 2 q) (hq : q.Prime) {A b : ℕ} (hA : 1 ≤ A)
    (hb : 1 ≤ b) {S : Multiset Q} (hS : S.card = A * q + b * 2 - 1) :
    HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ q) (A + b - 1) S ∨
      HasDisjoint (fun B => (∃ g ∈ F.N, B = {g}) ∨ (∃ g h, g ∉ F.N ∧ h ∉ F.N ∧ B = {g, h}))
        (A * q + b - 1) S := sorry

end FrobeniusData

end Davenport

end

/-! ### `Davenport/Frobenius/CofactorOne.lean` -/

section

namespace Davenport

namespace FrobeniusData

variable {Q : Type*} [Group Q] {M q : ℕ} (F : FrobeniusData Q M q)

-- `loc:cor:cofactor-one`, Proposition 6.5: `Davenport.FrobeniusData.LAs_of_cofactor_one`
/-- `loc:cor:cofactor-one`: if `q = M + 1` is prime, `M ≥ 4` and `A ≥ M - 2`, then `LA_s(A,b)` holds
for every `b ≥ 1`. -/
theorem LAs_of_cofactor_one (F : FrobeniusData Q M q) (hM : 4 ≤ M) (hq : q.Prime)
    (hqM : q = M + 1) {A b : ℕ} (hA : M ≤ A + 2) (hb : 1 ≤ b) : F.LAs A b := sorry

end FrobeniusData

end Davenport

end

/-! ### `Davenport/Frobenius/Three.lean` -/

section

namespace Davenport

-- `loc:thm:three`, Theorem 6.7: `Davenport.FrobeniusData.LAs_of_three`
/-- `loc:thm:three`: if `(M,q) = (3,7)`, then `LA_s(A,b)` holds whenever `A ≥ b ≥ 1`. -/
theorem FrobeniusData.LAs_of_three {Q : Type*} [Group Q] (F : FrobeniusData Q 3 7) {A b : ℕ}
    (hb : 1 ≤ b) (hAb : b ≤ A) : F.LAs A b := sorry

end Davenport

end

/-! ### `Davenport/Frobenius/LocalCore.lean` -/

section

namespace Davenport

namespace FrobeniusData

variable {Q : Type*} [Group Q] {M q : ℕ} (F : FrobeniusData Q M q)

-- `loc:prop:core`, Proposition 6.3: `Davenport.FrobeniusData.hasDisjoint_short_of_isReduced`
/-- `loc:prop:core`. Let `M ≥ 4`, `q = Mc + 1` with `c ∈ {2, 3}`, `b ≥ 2` and `A ≥ b - 1`. If `S` is
reduced for `(A, b)` and contains at least `(b-1)(q-1)` normal terms, then `S` contains `A + b - 1`
pairwise disjoint product-one subsequences of length at most `q`.

The proof is the one of the paper, except that minimal blocks are completed with a simpler choice of
the number of normal terms (see `LocalCore.hasSaving_of_isMinimalBlock`) and that the lengths of the
two minimal factors of a non-minimal block are not taken into account. -/
theorem hasDisjoint_short_of_isReduced (hM : 4 ≤ M) (hq : q.Prime) {c A b : ℕ}
    (hc : c = 2 ∨ c = 3) (hqM : q = M * c + 1) (hb : 2 ≤ b) (hAb : b ≤ A + 1) {S : Multiset Q}
    (hS : F.IsReduced A b S) (hR : (b - 1) * (q - 1) ≤ (F.normal S).card) :
    HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ q) (A + b - 1) S := sorry

-- `loc:thm:main`, Corollary 6.4: `Davenport.FrobeniusData.LAs_of_cofactor_two_or_three`
/-- `loc:thm:main`. -/
theorem LAs_of_cofactor_two_or_three (hM : 4 ≤ M) (hq : q.Prime) {c A b : ℕ} (hc : c = 2 ∨ c = 3)
    (hqM : q = M * c + 1) (hA : 1 ≤ A) (hb : 1 ≤ b) (hAb : b ≤ A + 1)
    (hcost : 0 ≤ ((A : ℤ) - b - M + 2) * q + b * (M + 1) - 2) : F.LAs A b := sorry

end FrobeniusData

end Davenport

end

/-! ### `Davenport/Frobenius/LocalInput.lean` -/

section

namespace Davenport

namespace FrobeniusData

variable {Q : Type*} [Group Q] {M q : ℕ} (F : FrobeniusData Q M q)

-- `tr:prop:local-input`, Proposition 3.5: `Davenport.FrobeniusData.local_input`
/-- `tr:prop:local-input`. -/
theorem local_input (F : FrobeniusData Q M q) (hM : 2 ≤ M) (hq : q.Prime) {c A b : ℕ}
    (hqM : q = M * c + 1) (hA : 1 ≤ A) (hb : 1 ≤ b)
    (h : (M = 2 ∨ (M = 3 ∧ q = 7 ∧ b ≤ A)) ∨ (c = 1 ∧ 4 ≤ M ∧ M ≤ A + 2) ∨
      (4 ≤ M ∧ (c = 2 ∨ c = 3) ∧ b ≤ A + 1 ∧
        0 ≤ ((A : ℤ) - b - M + 2) * q + b * (M + 1) - 2)) : F.LAs A b := sorry

end FrobeniusData

end Davenport

end

/-! ### `Davenport/Primary/GroupAlgebraFiltration.lean` -/

section

open Polynomial

namespace Davenport

section FiltrationPrinciple

variable {k X : Type*} [CommRing k] [Monoid X]

-- `eq:scalar-filtration`, (5): `Davenport.exists_sublist_prod_eq_one_of_filtration`
/-- **The filtration principle.** Let `V 0, V 1, …` be submodules of the monoid algebra `k[X]` with
`1 ∈ V 0` and `V L = 0`, and suppose that for every `t` and every `g ∈ X` there is a scalar `c` such
that `V t (1 - c g) ⊆ V (t + 1)`. Then every ordered sequence of length `L` over `X` has a non-empty
ordered subsequence with product `1`.

When `V t` is the `t`-th power of the augmentation ideal (and `c = 1`) this is Dimitrov's bound by
the Loewy length. -/
theorem exists_sublist_prod_eq_one_of_filtration [Nontrivial k]
    (V : ℕ → Submodule k (MonoidAlgebra k X)) (h0 : 1 ∈ V 0)
    (hV : ∀ (t : ℕ) (g : X), ∃ c : k, ∀ w ∈ V t, w * (1 - MonoidAlgebra.single g c) ∈ V (t + 1))
    {L : ℕ} (hL : V L = ⊥) (l : List X) (hl : l.length = L) :
    ∃ s : List X, s.Sublist l ∧ s ≠ [] ∧ s.prod = 1 := sorry

end FiltrationPrinciple

section Augmentation

variable (k A : Type*) [CommRing k] [CommGroup A]

/-- The augmentation ideal of the group algebra `k[A]` of an abelian group `A`: the ideal generated
by the elements `v - 1`, with `v ∈ A`. -/
noncomputable def augIdeal : Ideal (MonoidAlgebra k A) :=
  Ideal.span (Set.range fun v : A => MonoidAlgebra.single v 1 - 1)

end Augmentation

section ScalarPoly

variable {k : Type*} [CommRing k]

/-- The polynomial `P_j(Z) = ∏_{h < j} (Z - ξ ^ h)`. -/
noncomputable def scalarPoly (ξ : k) (j : ℕ) : k[X] :=
  ∏ h ∈ Finset.range j, (X - C (ξ ^ h))

end ScalarPoly

section MixedFiltration

variable {k B R : Type*} [CommRing k] [CommRing B] [Algebra k B] [Ring R] [Algebra k R]
  (I : Ideal B) (φ : B →ₐ[k] R) (ξ : k) (x : R)

/-- The filtration `V_t = ∑_{i + j ≥ t} P_j(x) I ^ i` of the algebra `R`, where `I` is an ideal of a
commutative algebra `B` with a homomorphism `φ : B → R`, and `x` is an element of `R`. In
`pp:thm:ordinary`, `R = 𝔽_p[X]`, `B = 𝔽_p[A]` and `I` is the augmentation ideal of `B`. -/
noncomputable def mixedFiltration (t : ℕ) : Submodule k R :=
  Submodule.span k {w | ∃ i j : ℕ, t ≤ i + j ∧ ∃ a ∈ I ^ i, w = aeval x (scalarPoly ξ j) * φ a}

variable {I φ ξ x}

-- `eq:scalar-filtration`, (5): `Davenport.one_mem_mixedFiltration`
/-- `1 ∈ V_0`. -/
theorem one_mem_mixedFiltration : 1 ∈ mixedFiltration I φ ξ x 0 := sorry

end MixedFiltration

section Group

variable {p : ℕ} [Fact p.Prime]

-- `eq:scalar-filtration`, (5): `Davenport.groupFiltration`
variable (p) in
/-- The filtration `V_t = ∑_{i + j ≥ t} P_j(x) I ^ i` of `𝔽_p[X]` of Section 7 of the paper, where
`I` is the augmentation ideal of `𝔽_p[A]`. Here `A` is an abelian group with a homomorphism
`j : A → X`, which need not be injective, and `ξ` is the element of `𝔽_p` which occurs in the
polynomials `P_j`. -/
noncomputable abbrev groupFiltration {A X : Type*} [CommGroup A] [Group X] (j : A →* X)
    (ξ : ZMod p) (x : X) : ℕ → Submodule (ZMod p) (MonoidAlgebra (ZMod p) X) :=
  mixedFiltration (augIdeal (ZMod p) A) (MonoidAlgebra.mapDomainAlgHom (ZMod p) (ZMod p) j) ξ
    (MonoidAlgebra.single x 1)

section GroupFiltration

variable {A X : Type*} [CommGroup A] [Group X] (j : A →* X) {x : X} {ξ : ℤ} (σ : A →* A)
  (hσ : ∀ v, j v * x = x * j (σ v)) (hσp : ∀ v, ∃ w, σ v = v ^ ξ * w ^ p)

include hσ hσp

-- `eq:scalar-filtration`, (5): `Davenport.mul_one_sub_single_mem_groupFiltration`
/-- `eq:scalar-filtration`: `V_t (1 - ξ ^ (-t u) g) ⊆ V_{t + 1}` for every `t` and every
`g = x ^ u j(v)`, with `v ∈ A`. -/
theorem mul_one_sub_single_mem_groupFiltration (hξ : (ξ : ZMod p) ≠ 0) (t u : ℕ) (v : A)
    {w : MonoidAlgebra (ZMod p) X} (hw : w ∈ groupFiltration p j ξ x t) :
    w * (1 - MonoidAlgebra.single (x ^ u * j v) ((ξ : ZMod p) ^ (t * u))⁻¹) ∈
      groupFiltration p j ξ x (t + 1) := sorry

end GroupFiltration

-- `eq:scalar-filtration`, (5): `Davenport.groupFiltration_eq_bot`
/-- `V_{m + δ} = 0`, where `m = r p ^ a` and `δ = ∑ᵢ (p ^ bᵢ - 1)`: here `A` is generated by
elements `y i` with `(y i) ^ (p ^ b i) = 1`, `x ^ (r p ^ a) = 1` and `ξ` has order `r`. -/
theorem groupFiltration_eq_bot {A X : Type*} [CommGroup A] [Group X] {ι : Type*} [Fintype ι]
    {y : ι → A} (hy : Subgroup.closure (Set.range y) = ⊤) {b : ι → ℕ}
    (hb : ∀ i, y i ^ p ^ b i = 1) (j : A →* X) {x : X} {r a : ℕ} (hr : 0 < r)
    (hx : x ^ (r * p ^ a) = 1) {ξ : ZMod p} (hξ : orderOf ξ = r) :
    groupFiltration p j ξ x (r * p ^ a + ∑ i, (p ^ b i - 1)) = ⊥ := sorry

-- `pp:thm:ordinary`, Theorem 7.1: `Davenport.exists_sublist_prod_eq_one_of_hom`
/-- `pp:thm:ordinary`, upper bound, in terms of a homomorphism `j : A → X` from an abelian group `A`
generated by elements `y i` with `(y i) ^ (p ^ b i) = 1`. Every element of `X` has the form
`x ^ u j(v)`, and `σ` is the endomorphism `v ↦ v ^ x` of `A`. -/
theorem exists_sublist_prod_eq_one_of_hom {A X : Type*} [CommGroup A] [Group X]
    {ι : Type*} [Fintype ι] {y : ι → A} (hy : Subgroup.closure (Set.range y) = ⊤) {b : ι → ℕ}
    (hb : ∀ i, y i ^ p ^ b i = 1) (j : A →* X) {x : X} {r a : ℕ} (hr : 0 < r)
    (hx : x ^ (r * p ^ a) = 1) (hcov : ∀ g : X, ∃ (u : ℕ) (v : A), g = x ^ u * j v) {ξ : ℤ}
    (hξ : orderOf (ξ : ZMod p) = r) (σ : A →* A) (hσ : ∀ v, j v * x = x * j (σ v))
    (hσp : ∀ v, ∃ w, σ v = v ^ ξ * w ^ p) (l : List X)
    (hl : l.length = r * p ^ a + ∑ i, (p ^ b i - 1)) :
    ∃ s : List X, s.Sublist l ∧ s ≠ [] ∧ s.prod = 1 := sorry

-- `pp:thm:ordinary`, Theorem 7.1: `Davenport.exists_sublist_prod_eq_one_of_primary`
/-- **`pp:thm:ordinary`, upper bound.** Let `A` be a normal abelian subgroup of `X`, direct product
of cyclic groups of orders `p ^ b i`, let `X = A⟨x⟩` with `x ^ (r p ^ a) = 1`, `r ∣ p - 1`, and
suppose that `x` acts on `A / A ^ p` as multiplication by an element `ξ` of order `r` of `𝔽_pˣ`,
represented here by an integer. Then every ordered sequence over `X` of length
`r p ^ a + ∑ i, (p ^ b i - 1)` has a non-empty ordered subsequence with product `1`. -/
theorem exists_sublist_prod_eq_one_of_primary {X : Type*} [Group X] {ι : Type*} [Fintype ι]
    {b : ι → ℕ} (A : Subgroup X) [A.Normal] (e : A ≃* Multiplicative (∀ i, ZMod (p ^ b i)))
    {x : X} {r a : ℕ} (hr : r ∣ p - 1) (hx : x ^ (r * p ^ a) = 1)
    (hsup : A ⊔ Subgroup.zpowers x = ⊤) {ξ : ℤ} (hξ : orderOf (ξ : ZMod p) = r)
    (hact : ∀ v ∈ A, ∃ w ∈ A, x⁻¹ * v * x = v ^ ξ * w ^ p)
    (l : List X) (hl : l.length = r * p ^ a + ∑ i, (p ^ b i - 1)) :
    ∃ s : List X, s.Sublist l ∧ s ≠ [] ∧ s.prod = 1 := sorry

end Group

end Davenport

end

/-! ### `Davenport/Metacyclic/Defs.lean` -/

section

namespace Davenport

/-- The relations `x^m = 1`, `y^n = 1`, `x⁻¹yx = y^λ` on the free generators `x = of 0`,
`y = of 1`. -/
def metacyclicRels (m n : ℕ) (lam : ℤ) : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.of 0 ^ m, FreeGroup.of 1 ^ n,
    (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1 ^ lam)⁻¹}

-- `metacyclic-groups`, Section 3: `Davenport.MetacyclicGroup`
/-- The group `G(m,n,λ) = ⟨x, y ∣ x^m = y^n = 1, x⁻¹yx = y^λ⟩`. When `0 < m`, `0 < n` and
`λ^m ≡ 1 (mod n)` it is the split metacyclic group `C_m ⋉_λ C_n`, of order `m * n`. -/
abbrev MetacyclicGroup (m n : ℕ) (lam : ℤ) : Type :=
  PresentedGroup (metacyclicRels m n lam)

-- `metacyclic-groups`, Section 3: `Davenport.IsSplitMetacyclic`
/-- The elements `x, y` exhibit the group `G` as the split metacyclic group `G(m,n,λ)`: `x` has
order `m > 0`, `y` has order `n > 0`, `x⁻¹yx = y^λ`, and `G = ⟨y⟩⟨x⟩` with `⟨y⟩ ∩ ⟨x⟩ = 1`. -/
structure IsSplitMetacyclic {G : Type*} [Group G] (m n : ℕ) (lam : ℤ) (x y : G) : Prop where
  pos_left : 0 < m
  pos_right : 0 < n
  orderOf_x : orderOf x = m
  orderOf_y : orderOf y = n
  conj_y : x⁻¹ * y * x = y ^ lam
  inf_eq_bot : Subgroup.zpowers y ⊓ Subgroup.zpowers x = ⊥
  sup_eq_top : Subgroup.zpowers y ⊔ Subgroup.zpowers x = ⊤

end Davenport

end

/-! ### `Davenport/Metacyclic/Basic.lean` -/

section

namespace Davenport

namespace IsSplitMetacyclic

variable {G : Type*} [Group G] {m n : ℕ} {lam : ℤ} {x y : G}

section

variable (h : IsSplitMetacyclic m n lam x y)

include h

-- `introduction-remarks`, Section 1: `Davenport.IsSplitMetacyclic.faithful_iff`
/-- The complement `C = ⟨x⟩` acts faithfully on `N = ⟨y⟩` if and only if `ord_n(λ) = m`. -/
theorem faithful_iff :
    (∀ c ∈ Subgroup.zpowers x, (∀ a ∈ Subgroup.zpowers y, c⁻¹ * a * c = a) → c = 1) ↔
      orderOf (lam : ZMod n) = m := sorry

end

end IsSplitMetacyclic

end Davenport

end

/-! ### `Davenport/Primary/OrderedDavenport.lean` -/

section

namespace Davenport

section Theorem

variable {p : ℕ} [Fact p.Prime]

-- `pp:thm:ordinary`, Theorem 7.1: `Davenport.orderedDavenport_eq_and_smallDavenport_eq`
/-- **`pp:thm:ordinary`.** Let `p` be a prime and `r ∣ p - 1`. Let `A` be the direct product of
cyclic groups of orders `p ^ b i` and let `X` be the semidirect product of `A` by a cyclic group
`⟨x⟩` of order `r p ^ a`, with `A` normal in `X`. Suppose that `x` acts on `A / Φ(A) = A / A ^ p` as
multiplication by an element `ξ` of order `r` of `𝔽_pˣ`, represented here by an integer. Then
`D_ord(X) = 𝖽(X) + 1 = r p ^ a + ∑ i, (p ^ b i - 1)`.

The hypotheses `s ≥ 1` and `b_ν ≥ 1` of the paper are not needed, and `X` is not assumed to be
finite, since this follows from the other hypotheses. See
`orderedDavenport_eq_and_smallDavenport_eq_of_frattini` for the version with `Φ(A)`. -/
theorem orderedDavenport_eq_and_smallDavenport_eq {X : Type*} [Group X] {ι : Type*} [Fintype ι]
    {b : ι → ℕ} (A : Subgroup X) [A.Normal] (e : A ≃* Multiplicative (∀ i, ZMod (p ^ b i)))
    {x : X} {r a : ℕ} (hr : r ∣ p - 1) (hx : orderOf x = r * p ^ a)
    (hinf : A ⊓ Subgroup.zpowers x = ⊥) (hsup : A ⊔ Subgroup.zpowers x = ⊤)
    {ξ : ℤ} (hξ : orderOf (ξ : ZMod p) = r)
    (hact : ∀ v ∈ A, ∃ w ∈ A, x⁻¹ * v * x = v ^ ξ * w ^ p) :
    orderedDavenport X = r * p ^ a + ∑ i, (p ^ b i - 1) ∧
      smallDavenport 1 X + 1 = r * p ^ a + ∑ i, (p ^ b i - 1) := sorry

-- `pp:thm:ordinary`, Theorem 7.1: `Davenport.orderedDavenport_eq_and_smallDavenport_eq_of_frattini`
/-- **`pp:thm:ordinary`**, with the hypothesis on the action in the words of the paper: `x` acts on
`A / Φ(A)` as multiplication by `ξ`, where `Φ(A)` is the Frattini subgroup. -/
theorem orderedDavenport_eq_and_smallDavenport_eq_of_frattini {X : Type*} [Group X] {ι : Type*}
    [Fintype ι] {b : ι → ℕ} (A : Subgroup X) [A.Normal]
    (e : A ≃* Multiplicative (∀ i, ZMod (p ^ b i)))
    {x : X} {r a : ℕ} (hr : r ∣ p - 1) (hx : orderOf x = r * p ^ a)
    (hinf : A ⊓ Subgroup.zpowers x = ⊥) (hsup : A ⊔ Subgroup.zpowers x = ⊤)
    {ξ : ℤ} (hξ : orderOf (ξ : ZMod p) = r)
    (hact : ∀ v : A, ∃ w ∈ frattini A, x⁻¹ * v * x = v ^ ξ * w) :
    orderedDavenport X = r * p ^ a + ∑ i, (p ^ b i - 1) ∧
      smallDavenport 1 X + 1 = r * p ^ a + ∑ i, (p ^ b i - 1) := sorry

end Theorem

end Davenport

end

/-! ### `Davenport/Primary/ElementaryAbelian.lean` -/

section

namespace Davenport

variable {p : ℕ} [Fact p.Prime]

-- `pre:lem:ranktwo`, Lemma 2.11: `Davenport.exists_short_zero_sum_rank_two`
/-- `𝗌_{≤p}(C_p ^ 2) ≤ 3p - 2`: every sequence of length at least `3p - 2` over `C_p ^ 2` has a
non-empty zero-sum subsequence of length at most `p` (`pre:lem:ranktwo`). -/
theorem exists_short_zero_sum_rank_two (S : Multiset (ZMod p × ZMod p))
    (hS : 3 * p - 2 ≤ S.card) : ∃ T ≤ S, T ≠ 0 ∧ T.sum = 0 ∧ T.card ≤ p := sorry

-- `pre:lem:ranktwo`, Lemma 2.11: `Davenport.hasDisjoint_zero_sum_rank_two`
/-- `𝖽_j(C_p ^ 2) ≤ jp + p - 2`: every sequence of length at least `jp + p - 1` over `C_p ^ 2`
contains `j` pairwise disjoint non-empty zero-sum subsequences (`pre:lem:ranktwo`). -/
theorem hasDisjoint_zero_sum_rank_two {j : ℕ} (hj : 1 ≤ j) (S : Multiset (ZMod p × ZMod p))
    (hS : j * p + p - 1 ≤ S.card) : HasDisjoint (fun T => T ≠ 0 ∧ T.sum = 0) j S := sorry

end Davenport

end

/-! ### `Davenport/Primary/LoewyLength.lean` -/

section

namespace Davenport

section LoewyLength

variable {R : Type*} [Ring R]

-- `app:cor:dimitrov`, Corollary 9.7: `Davenport.loewyLength`
variable (R) in
/-- The *Loewy length* of a ring `R` with nilpotent Jacobson radical: the least positive integer `ℓ`
such that the `ℓ`-th power of the Jacobson radical of `R` is zero. -/
noncomputable def loewyLength : ℕ :=
  sInf {ℓ : ℕ | 1 ≤ ℓ ∧ Ring.jacobson R ^ ℓ = ⊥}

end LoewyLength

section Dimitrov

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]

-- `app:cor:dimitrov`, Corollary 9.7: `Davenport.orderedDavenport_le_loewyLength`
/-- **Dimitrov's inequality** `D_ord(G) ≤ L(G)`, for every finite `p`-group `G`, where `L(G)` is the
Loewy length of `𝔽_p[G]`. If the ordered sequence `g₁ ⋯ g_ℓ` has no non-empty subsequence with
product `1`, then the coefficient of `1` in the element `(1 - g₁) ⋯ (1 - g_ℓ)` of `J ^ ℓ` is `1`, so
that `J ^ ℓ ≠ 0`. The paper quotes this inequality from Dimitrov. -/
theorem orderedDavenport_le_loewyLength (hG : IsPGroup p G) :
    orderedDavenport G ≤ loewyLength (MonoidAlgebra (ZMod p) G) := sorry

end Dimitrov

section Corollary

open scoped IsMulCommutative

variable {p : ℕ} [Fact p.Prime]

-- `app:cor:dimitrov`, Corollary 9.7: `Davenport.orderedDavenport_eq_loewyLength`
/-- **`app:cor:dimitrov`.** Let `G` be a finite `p`-group which is the semidirect product of an
abelian normal subgroup `A` by a cyclic subgroup `C`. If `C` acts trivially on `A / Φ(A)`, then
`D_ord(G) = 𝖽(G) + 1 = L(G)`, where `L(G)` is the Loewy length of `𝔽_p[G]`.

Unlike in the paper, the case `A = 1` need not be treated separately. -/
theorem orderedDavenport_eq_loewyLength {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G)
    (A C : Subgroup G) [A.Normal] [IsMulCommutative A] [IsCyclic C] (hinf : A ⊓ C = ⊥)
    (hsup : A ⊔ C = ⊤) (hact : ∀ c ∈ C, ∀ v : A, ∃ w ∈ frattini A, (c⁻¹ * v * c : G) = v * w) :
    orderedDavenport G = smallDavenport 1 G + 1 ∧
      orderedDavenport G = loewyLength (MonoidAlgebra (ZMod p) G) := sorry

end Corollary

end Davenport

end

/-! ### `Davenport/Primary/Olson.lean` -/

section

open scoped IsMulCommutative

namespace Davenport

variable {p : ℕ} [Fact p.Prime]

-- `pp:thm:ordinary`, Theorem 7.1: `Davenport.smallDavenport_one_of_primary`
/-- **Olson's theorem**: `𝖽(A) = ∑ᵢ (p ^ bᵢ - 1)` for a finite abelian `p`-group of type
`(p ^ b₁, …, p ^ b_s)`. -/
theorem smallDavenport_one_of_primary {A : Type*} [CommGroup A] {ι : Type*} [Fintype ι] {b : ι → ℕ}
    (e : A ≃* Multiplicative (∀ i, ZMod (p ^ b i))) :
    smallDavenport 1 A = ∑ i, (p ^ b i - 1) := sorry

section Semidirect

variable {X : Type*} [Group X]

-- `pp:thm:ordinary`, Theorem 7.1: `Davenport.exists_orderOf_eq_mul_pow_iff`
/-- Let `x` act on `A / A^p` as the power of exponent `ξ`, where `A ≠ 1` is an abelian normal
`p`-subgroup, and let `r` be the order of `ξ` modulo `p`. Then `ord(x) = r p^a` for some `a` if and
only if the kernel of the action of `⟨x⟩` on `A` is a `p`-group. This is the comment which follows
the proof of `pp:thm:ordinary` in the paper. -/
theorem exists_orderOf_eq_mul_pow_iff [Finite X] {A : Subgroup X} [A.Normal] [IsMulCommutative A]
    (hA : IsPGroup p A) (hA1 : A ≠ ⊥) {x : X} {ξ : ℤ}
    (hact : ∀ v ∈ A, ∃ w ∈ A, x⁻¹ * v * x = v ^ ξ * w ^ p) :
    (∃ a, orderOf x = orderOf (ξ : ZMod p) * p ^ a) ↔
      IsPGroup p (Subgroup.zpowers x ⊓ Subgroup.centralizer (A : Set X) : Subgroup X) := sorry

end Semidirect

-- `pp:thm:ordinary`, Theorem 7.1: `Davenport.orderedDavenport_eq_card_add_smallDavenport`
/-- `pp:thm:ordinary` as it is stated in the introduction. Let `X = C ⋉ A`, where `A` is a finite
abelian `p`-group and `C` is cyclic. If the kernel of the action of `C` on `A` is a `p`-group and
`C` induces a group of scalar automorphisms on `A / Φ(A)`, then
`D_ord(X) = 𝖽(X) + 1 = |C| + 𝖽(A)`. -/
theorem orderedDavenport_eq_card_add_smallDavenport {X : Type*} [Group X] [Finite X]
    (A C : Subgroup X) [A.Normal] [IsMulCommutative A] [IsCyclic C] (hA : IsPGroup p A)
    (hinf : A ⊓ C = ⊥) (hsup : A ⊔ C = ⊤)
    (hker : IsPGroup p (C ⊓ Subgroup.centralizer (A : Set X) : Subgroup X))
    (hact : ∀ c ∈ C, ∃ ξ : ℤ, ∀ v : A, ∃ w ∈ frattini A, (c⁻¹ * v * c : X) = (v : X) ^ ξ * w) :
    orderedDavenport X = Nat.card C + smallDavenport 1 A ∧
      smallDavenport 1 X + 1 = Nat.card C + smallDavenport 1 A := sorry

end Davenport

end

/-! ### `Davenport/Metacyclic/Coordinate.lean` -/

section

namespace Davenport

variable {G : Type*} [Group G]

/-- The coordinate subgroup `⟨x^t, y^s⟩`. -/
def coordSubgroup (x y : G) (t s : ℕ) : Subgroup G := Subgroup.closure {x ^ t, y ^ s}

theorem pow_left_mem_coordSubgroup (x y : G) (t s : ℕ) : x ^ t ∈ coordSubgroup x y t s := sorry

theorem pow_right_mem_coordSubgroup (x y : G) (t s : ℕ) : y ^ s ∈ coordSubgroup x y t s := sorry

end Davenport

end

/-! ### `Davenport/Metacyclic/Formula.lean` -/

section

namespace Davenport

-- `eq:inductive-hypothesis`, (6): `Davenport.DavenportFormula`
/-- The formula `𝖽ₖ(G(m,n,λ)) = kn + m - 2` for every `k ≥ 1`. -/
def DavenportFormula (m n : ℕ) (lam : ℤ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → smallDavenport k (MetacyclicGroup m n lam) = k * n + m - 2

-- `eq:inductive-hypothesis`, (6): `Davenport.InductiveHypothesis`
/-- `eq:inductive-hypothesis`: the formula holds for every type `(m', n', λ')` with faithful action,
`n' ∣ n` and `m'n' < mn`. -/
def InductiveHypothesis (m n : ℕ) : Prop :=
  ∀ (m' n' : ℕ) (lam' : ℤ), 0 < m' → n' ∣ n → m' * n' < m * n →
    orderOf (lam' : ZMod n') = m' → DavenportFormula m' n' lam'

end Davenport

end

/-! ### `Davenport/Metacyclic/Presentation.lean` -/

section

namespace Davenport

-- `metacyclic-groups`, Section 3: `Davenport.isSplitMetacyclic_metacyclicGroup`
/-- The presented group has type `(m, n, λ)`. -/
theorem isSplitMetacyclic_metacyclicGroup {m n : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hlam : lam ^ m ≡ 1 [ZMOD n]) :
    IsSplitMetacyclic m n lam (PresentedGroup.of 0 : MetacyclicGroup m n lam)
      (PresentedGroup.of 1) := sorry

-- `metacyclic-groups`, Section 3: `Davenport.card_metacyclicGroup`
/-- The presentation defines a group of order `m * n`. -/
theorem card_metacyclicGroup {m n : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hlam : lam ^ m ≡ 1 [ZMOD n]) : Nat.card (MetacyclicGroup m n lam) = m * n := sorry

namespace IsSplitMetacyclic

variable {G : Type*} [Group G] {m n : ℕ} {lam : ℤ} {x y : G}

-- `metacyclic-groups`, Section 3: `Davenport.IsSplitMetacyclic.nonempty_mulEquiv`
/-- The type determines the group up to isomorphism. -/
theorem nonempty_mulEquiv (h : IsSplitMetacyclic m n lam x y) :
    Nonempty (MetacyclicGroup m n lam ≃* G) := sorry

end IsSplitMetacyclic

end Davenport

end

/-! ### `Davenport/Metacyclic/Quotients.lean` -/

section

open scoped commutatorElement

namespace Davenport

namespace IsSplitMetacyclic

variable {G : Type*} [Group G] {m n : ℕ} {lam : ℤ} {x y : G}

-- `metacyclic-groups`, Section 3: `Davenport.IsSplitMetacyclic.coordSubgroup_type`
/-- The coordinate subgroup `⟨x^t, y^s⟩` has type `(m/t, n/s, λ^t)`. -/
theorem coordSubgroup_type (h : IsSplitMetacyclic m n lam x y) {t s : ℕ} (ht : t ∣ m)
    (hs : s ∣ n) :
    IsSplitMetacyclic (m / t) (n / s) (lam ^ t)
      (⟨x ^ t, pow_left_mem_coordSubgroup x y t s⟩ : coordSubgroup x y t s)
      ⟨y ^ s, pow_right_mem_coordSubgroup x y t s⟩ := sorry

-- `metacyclic-groups`, Section 3: `Davenport.IsSplitMetacyclic.normal_coordSubgroup_iff`
/-- For `t ∣ m` and `s ∣ n`, the subgroup `⟨x^t, y^s⟩` is normal if and only if `s ∣ λ^t - 1`. -/
theorem normal_coordSubgroup_iff (h : IsSplitMetacyclic m n lam x y) {t s : ℕ} (ht : t ∣ m)
    (hs : s ∣ n) : (coordSubgroup x y t s).Normal ↔ (s : ℤ) ∣ lam ^ t - 1 := sorry

-- `metacyclic-groups`, Section 3: `Davenport.IsSplitMetacyclic.quotient_type`
/-- The quotient by the normal coordinate subgroup `⟨x^t, y^s⟩` has type `(t, s, λ)`. -/
theorem quotient_type (h : IsSplitMetacyclic m n lam x y) {t s : ℕ} (ht : t ∣ m) (hs : s ∣ n)
    [(coordSubgroup x y t s).Normal] :
    IsSplitMetacyclic t s lam (QuotientGroup.mk' (coordSubgroup x y t s) x)
      (QuotientGroup.mk' (coordSubgroup x y t s) y) := sorry

-- `metacyclic-groups`, Section 3: `Davenport.IsSplitMetacyclic.mem_coordSubgroup_orderOf_iff`
/-- The centralizer of `N/N^r`, where `N = ⟨y⟩` and `r ∣ n`, is `⟨x^d, y⟩`, with `d = ord_r(λ)`: an
element `g` belongs to this subgroup if and only if `a^g ≡ a (mod N^r)` for every `a ∈ N`. For `r`
prime it is the subgroup `L_r = C_G(N/N^r)` of Sections 3 and 8 of the paper; by
`centralizer_zpowers_pow`, it is also the centralizer of the subgroup of order `r` of `N`. -/
theorem mem_coordSubgroup_orderOf_iff (h : IsSplitMetacyclic m n lam x y) {r : ℕ} (hr : r ∣ n)
    {g : G} : g ∈ coordSubgroup x y (orderOf (lam : ZMod r)) 1 ↔
      ∀ a ∈ Subgroup.zpowers y, g⁻¹ * a * g * a⁻¹ ∈ Subgroup.zpowers (y ^ r) := sorry

-- `metacyclic-groups`, Section 3: `Davenport.IsSplitMetacyclic.zpowers_sup_inf_coordSubgroup`
/-- `N^s (C ∩ L) = ⟨x^d, y^s⟩` for `L = ⟨x^d, y⟩`, `N = ⟨y⟩`, `C = ⟨x⟩` and `d ∣ m`. In the notation
of the paper, for `d = ord_p(λ)` the case `s = 1` is `L_p = N(C ∩ L_p)`, and the case `s = p` says
that the subgroup `W = N^p D` of `cl:lem:centralizer` is `⟨x^d, y^p⟩`. -/
theorem zpowers_sup_inf_coordSubgroup (h : IsSplitMetacyclic m n lam x y) {d : ℕ} (hd : d ∣ m)
    (s : ℕ) : Subgroup.zpowers (y ^ s) ⊔ (Subgroup.zpowers x ⊓ coordSubgroup x y d 1) =
      coordSubgroup x y d s := sorry

-- `metacyclic-groups`, Section 3: `Davenport.IsSplitMetacyclic.normal_coordSubgroup_iff_commutator_le`
/-- The criterion of Section 3 of the paper: for `A = ⟨y^s⟩ ≤ N` and `B = ⟨x^t⟩ ≤ C`, the subgroup
`AB` is normal in `G` if and only if `[N, B] ≤ A`. -/
theorem normal_coordSubgroup_iff_commutator_le (h : IsSplitMetacyclic m n lam x y) {t s : ℕ}
    (ht : t ∣ m) (hs : s ∣ n) : (coordSubgroup x y t s).Normal ↔
      ⁅Subgroup.zpowers y, Subgroup.zpowers (x ^ t)⁆ ≤ Subgroup.zpowers (y ^ s) := sorry

-- `frobenius-structure`, Section 4: `Davenport.IsSplitMetacyclic.exists_frobeniusData_quotient`
/-- For a prime divisor `p` of `n` and `d = ord_p(λ)`, the quotient by `W = ⟨x^d, y^p⟩` is a
Frobenius group `C_d ⋉ C_p` whose kernel is `L/W`, where `L = ⟨x^d, y⟩`. -/
theorem exists_frobeniusData_quotient (h : IsSplitMetacyclic m n lam x y) {p d : ℕ} (hp : p.Prime)
    (hpn : p ∣ n) (hd : orderOf (lam : ZMod p) = d) [(coordSubgroup x y d p).Normal] :
    ∃ F : FrobeniusData (G ⧸ coordSubgroup x y d p) d p,
      F.N.comap (QuotientGroup.mk' (coordSubgroup x y d p)) = coordSubgroup x y d 1 := sorry

end IsSplitMetacyclic

end Davenport

end

/-! ### `Davenport/Metacyclic/Frobenius.lean` -/

section

namespace Davenport

-- `frobenius-structure`, Section 4: `Davenport.nonempty_frobeniusData_iff`
/-- For `q` prime, the groups `Q` with a `FrobeniusData Q M q` are exactly the groups `C_M ⋉ C_q`
with faithful action. -/
theorem nonempty_frobeniusData_iff {Q : Type*} [Group Q] {M q : ℕ} (hq : q.Prime) :
    Nonempty (FrobeniusData Q M q) ↔
      ∃ (x y : Q) (lam : ℤ), IsSplitMetacyclic M q lam x y ∧ orderOf (lam : ZMod q) = M := sorry

-- `frobenius-structure`, Section 4: `Davenport.FrobeniusData.nonempty_mulEquiv`
/-- For `q` prime, the group `Q = C_M ⋉ C_q` with faithful action is determined by `q` and `M` up to
isomorphism. -/
theorem FrobeniusData.nonempty_mulEquiv {Q Q' : Type*} [Group Q] [Group Q'] {M q : ℕ}
    (F : FrobeniusData Q M q) (F' : FrobeniusData Q' M q) (hq : q.Prime) : Nonempty (Q ≃* Q') := sorry

end Davenport

end

/-! ### `Davenport/Metacyclic/LowerBound.lean` -/

section

namespace Davenport

namespace IsSplitMetacyclic

variable {G : Type*} [Group G] {m n : ℕ} {lam : ℤ} {x y : G}

-- `eq:intro-lower`, (1): `Davenport.IsSplitMetacyclic.le_smallDavenport`
/-- `eq:intro-lower`: `𝖽ₖ(G(m,n,λ)) ≥ kn + m - 2`, regardless of the action. -/
theorem le_smallDavenport (h : IsSplitMetacyclic m n lam x y) {k : ℕ} (hk : 1 ≤ k) :
    k * n + m - 2 ≤ smallDavenport k G := sorry

end IsSplitMetacyclic

end Davenport

end

/-! ### `Davenport/Metacyclic/Reductions.lean` -/

section

namespace Davenport

-- `pre:lem:ranktwo`, Lemma 2.11: `Davenport.smallDavenport_rank_two`
/-- `pre:lem:ranktwo`, first formula: `𝖽ⱼ(C_p²) = jp + p - 2`. -/
theorem smallDavenport_rank_two {p : ℕ} (hp : p.Prime) {j : ℕ} (hj : 1 ≤ j) :
    smallDavenport j (Multiplicative (ZMod p × ZMod p)) = j * p + p - 2 := sorry

-- `pre:lem:ranktwo`, Lemma 2.11: `Davenport.sLE_rank_two`
/-- `pre:lem:ranktwo`, second formula: `𝗌_{≤p}(C_p²) = 3p - 2`. -/
theorem sLE_rank_two {p : ℕ} (hp : p.Prime) :
    sLE p (Multiplicative (ZMod p × ZMod p)) = (3 * p - 2 : ℕ) := sorry

-- `pre:lem:ranktwo`, Lemma 2.11: `Davenport.davenportFormula_prime_prime`
/-- `pre:lem:ranktwo` for the type `(p, p, λ)` with trivial action. -/
theorem davenportFormula_prime_prime {p : ℕ} (hp : p.Prime) {lam : ℤ} (hlam : lam ≡ 1 [ZMOD p]) :
    DavenportFormula p p lam ∧ sLE p (MetacyclicGroup p p lam) = (3 * p - 2 : ℕ) := sorry

-- `pre:lem:divisible`, Lemma 2.12: `Davenport.davenportFormula_of_dvd`
/-- `pre:lem:divisible`. -/
theorem davenportFormula_of_dvd {m n : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hlam : lam ^ m ≡ 1 [ZMOD n]) (hmn : m ∣ n) :
    DavenportFormula m n lam ∧ sLE n (MetacyclicGroup m n lam) ≤ (n + 2 * m - 2 : ℕ) := sorry

-- `tr:lem:normal`, Lemma 3.1: `Davenport.davenportFormula_coordSubgroup`
/-- `tr:lem:normal`. -/
theorem davenportFormula_coordSubgroup {m n t s : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hord : orderOf (lam : ZMod n) = m) (hind : InductiveHypothesis m n) (ht : t ∣ m) (hs : s ∣ n)
    (hproper : 1 < t * s) (hts : (s : ℤ) ∣ lam ^ t - 1) :
    DavenportFormula (m / t) (n / s) (lam ^ t) := sorry

-- `tr:prop:transfer`, Proposition 3.4: `Davenport.davenportFormula_of_dvd_of_modEq_one`
/-- `tr:prop:transfer`, part (1). -/
theorem davenportFormula_of_dvd_of_modEq_one {m n p : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hord : orderOf (lam : ZMod n) = m) (hind : InductiveHypothesis m n) (hp : p.Prime)
    (hpn : p ∣ n) (hpm : p ∣ m) (hlam : lam ≡ 1 [ZMOD p]) : DavenportFormula m n lam := sorry

end Davenport

end

/-! ### `Davenport/Metacyclic/OneFaithfulPrime.lean` -/

section

namespace Davenport

namespace IsSplitMetacyclic

variable {G : Type*} [Group G] {m n : ℕ} {lam : ℤ} {x y : G}

-- `prop:kernel-reduction`, Proposition 2.4: `Davenport.IsSplitMetacyclic.sLE_le_of_dvd_right`
/-- The main step of `prop:kernel-reduction`: if `r ∣ n` and `𝗌_{≤r}(G(m,r,λ)) ≤ m + r - 1`, then
`𝗌_{≤n}(G) ≤ n + m - 1` for every group `G` of type `(m, n, λ)`. -/
theorem sLE_le_of_dvd_right (h : IsSplitMetacyclic m n lam x y) {r : ℕ} (hr : r ∣ n)
    (hQ : sLE r (MetacyclicGroup m r lam) ≤ (m + r - 1 : ℕ)) : sLE n G ≤ (n + m - 1 : ℕ) := sorry

-- `prop:kernel-reduction`, Proposition 2.4: `Davenport.IsSplitMetacyclic.kernel_reduction`
/-- `prop:kernel-reduction`, for every group `G` of type `(m, n, λ)`: if `r ∣ n` and
`𝗌_{≤r}(G(m,r,λ)) ≤ m + r - 1`, then for every `k ≥ 1` every sequence over `G` of length at least
`kn + m - 1` contains `k` pairwise disjoint product-one subsequences, each of length at most `n`,
and `𝖽ₖ(G) = kn + m - 2`. -/
theorem kernel_reduction (h : IsSplitMetacyclic m n lam x y) {r : ℕ} (hr : r ∣ n)
    (hQ : sLE r (MetacyclicGroup m r lam) ≤ (m + r - 1 : ℕ)) {k : ℕ} (hk : 1 ≤ k) :
    (∀ S : Multiset G, k * n + m - 1 ≤ S.card →
      HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ n) k S) ∧
      smallDavenport k G = k * n + m - 2 := sorry

variable {q : ℕ}

-- `thm:one-faithful-prime`, Theorem 1.2: `Davenport.IsSplitMetacyclic.sLE_le_of_one_faithful_prime`
/-- `thm:one-faithful-prime` in the form `𝗌_{≤n}(G) ≤ n + m - 1`, for every group `G` of type
`(m, n, λ)` such that `ord_q(λ) = m` for some prime divisor `q` of `n`. -/
theorem sLE_le_of_one_faithful_prime (h : IsSplitMetacyclic m n lam x y) (hq : q.Prime)
    (hqn : q ∣ n) (hord : orderOf (lam : ZMod q) = m) : sLE n G ≤ (n + m - 1 : ℕ) := sorry

-- `thm:one-faithful-prime`, Theorem 1.2: `Davenport.IsSplitMetacyclic.hasDisjoint_short_of_one_faithful_prime`
/-- `thm:one-faithful-prime`, for every group `G` of type `(m, n, λ)`: if `ord_q(λ) = m` for some
prime divisor `q` of `n`, every sequence over `G` of length at least `kn + m - 1` contains `k`
pairwise disjoint product-one subsequences, each of length at most `n`. -/
theorem hasDisjoint_short_of_one_faithful_prime (h : IsSplitMetacyclic m n lam x y)
    (hq : q.Prime) (hqn : q ∣ n) (hord : orderOf (lam : ZMod q) = m) {k : ℕ} {S : Multiset G}
    (hS : k * n + m - 1 ≤ S.card) : HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ n) k S := sorry

-- `thm:one-faithful-prime`, Theorem 1.2: `Davenport.IsSplitMetacyclic.smallDavenport_eq_of_one_faithful_prime`
/-- If `ord_q(λ) = m` for some prime divisor `q` of `n`, then `𝖽ₖ(G) = kn + m - 2` for every group
`G` of type `(m, n, λ)` and every `k ≥ 1`. -/
theorem smallDavenport_eq_of_one_faithful_prime (h : IsSplitMetacyclic m n lam x y)
    (hq : q.Prime) (hqn : q ∣ n) (hord : orderOf (lam : ZMod q) = m) {k : ℕ} (hk : 1 ≤ k) :
    smallDavenport k G = k * n + m - 2 := sorry

-- `cor:short-constants`, Corollary 1.3: `Davenport.IsSplitMetacyclic.sLE_eq_of_one_faithful_prime`
/-- `cor:short-constants`, for every group `G` of type `(m, n, λ)`: `𝗌_{≤n}(G) = n + m - 1`. -/
theorem sLE_eq_of_one_faithful_prime (h : IsSplitMetacyclic m n lam x y) (hq : q.Prime)
    (hqn : q ∣ n) (hord : orderOf (lam : ZMod q) = m) : sLE n G = (n + m - 1 : ℕ) := sorry

-- `cor:short-constants`, Corollary 1.3: `Davenport.IsSplitMetacyclic.fInv_eq_of_one_faithful_prime`
/-- `cor:short-constants`, for every group `G` of type `(m, n, λ)`: `f(G) = n`. -/
theorem fInv_eq_of_one_faithful_prime (h : IsSplitMetacyclic m n lam x y) (hq : q.Prime)
    (hqn : q ∣ n) (hord : orderOf (lam : ZMod q) = m) : fInv G = n := sorry

end IsSplitMetacyclic

-- `thm:one-faithful-prime`, Theorem 1.2: `Davenport.one_faithful_prime`
set_option linter.unusedVariables false in
/-- **Theorem 1.2** (`thm:one-faithful-prime`). If `ord_q(λ) = m` for some prime divisor `q` of `n`,
then every sequence over `G(m,n,λ)` of length at least `kn + m - 1` contains `k` pairwise disjoint
non-empty product-one subsequences, each of length at most `n`. -/
theorem one_faithful_prime {m n : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hlam : lam ^ m ≡ 1 [ZMOD n]) {q : ℕ} (hq : q.Prime) (hqn : q ∣ n)
    (hord : orderOf (lam : ZMod q) = m) {k : ℕ} (hk : 1 ≤ k)
    (S : Multiset (MetacyclicGroup m n lam)) (hS : k * n + m - 1 ≤ S.card) :
    HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ n) k S := sorry

-- `thm:one-faithful-prime`, Theorem 1.2: `Davenport.one_faithful_prime_internal`
set_option linter.unusedVariables false in
/-- **Theorem 1.2**, in the language of internal semidirect products: `C` acts faithfully on some
subgroup `P` of prime order of `N`. -/
theorem one_faithful_prime_internal {G : Type*} [Group G] [Finite G] (N C : Subgroup G) [N.Normal]
    [IsCyclic N] [IsCyclic C] (hNC : N.IsComplement' C) (P : Subgroup G) (hPN : P ≤ N)
    (hP : (Nat.card P).Prime) (hfaithful : ∀ c ∈ C, (∀ a ∈ P, c⁻¹ * a * c = a) → c = 1)
    {k : ℕ} (hk : 1 ≤ k) (S : Multiset G) (hS : k * Nat.card N + Nat.card C - 1 ≤ S.card) :
    HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ Nat.card N) k S := sorry

-- `cor:short-constants`, Corollary 1.3: `Davenport.short_constants`
/-- **Corollary 1.3** (`cor:short-constants`). Under the hypothesis of Theorem 1.2, `f(G) = n` and
`𝗌_{≤n}(G) = n + m - 1`. -/
theorem short_constants {m n : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hlam : lam ^ m ≡ 1 [ZMOD n]) {q : ℕ} (hq : q.Prime) (hqn : q ∣ n)
    (hord : orderOf (lam : ZMod q) = m) :
    fInv (MetacyclicGroup m n lam) = n ∧
      sLE n (MetacyclicGroup m n lam) = (n + m - 1 : ℕ) := sorry

end Davenport

end

/-! ### `Davenport/Metacyclic/Transfer.lean` -/

section

namespace Davenport

-- `tr:lem:normal`, Lemma 3.1: `Davenport.smallDavenport_coordSubgroup`
-- `cl:lem:centralizer`, Lemma 8.1: `Davenport.smallDavenport_coordSubgroup`
/-- `tr:lem:normal`, for the coordinate subgroups of a group `G` of type `(m, n, λ)`:
`𝖽ₖ(⟨x^t, y^s⟩) = k n/s + m/t - 2`. -/
theorem smallDavenport_coordSubgroup {G : Type*} [Group G] {x y : G} {m n t s : ℕ} {lam : ℤ}
    (h : IsSplitMetacyclic m n lam x y) (hord : orderOf (lam : ZMod n) = m)
    (hind : InductiveHypothesis m n) (ht : t ∣ m) (hs : s ∣ n) (hproper : 1 < t * s)
    (hts : (s : ℤ) ∣ lam ^ t - 1) {k : ℕ} (hk : 1 ≤ k) :
    smallDavenport k (coordSubgroup x y t s) = k * (n / s) + m / t - 2 := sorry

-- `tr:prop:transfer`, Proposition 3.4: `Davenport.davenportFormula_of_LA`
/-- `tr:prop:transfer`, part (2). Let `p` be a prime divisor of `n` and suppose that
`d = ord_p(λ) ≥ 2`. If `LA(kn/p, m/d)` holds in the Frobenius groups `C_d ⋉ C_p` for every `k ≥ 1`,
then `𝖽ₖ(G(m,n,λ)) = kn + m - 2` for every `k ≥ 1`. -/
theorem davenportFormula_of_LA {m n p d : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hord : orderOf (lam : ZMod n) = m) (hind : InductiveHypothesis m n) (hp : p.Prime)
    (hpn : p ∣ n) (hdp : orderOf (lam : ZMod p) = d) (hd : 2 ≤ d)
    (hLA : ∀ (Q : Type) [Group Q] (F : FrobeniusData Q d p) (k : ℕ), 1 ≤ k →
      F.LA (k * (n / p)) (m / d)) : DavenportFormula m n lam := sorry

end Davenport

end

/-! ### `Davenport/Metacyclic/Primary.lean` -/

section

namespace Davenport

namespace IsSplitMetacyclic

variable {G : Type*} [Group G] {m n : ℕ} {lam : ℤ} {x y : G}

variable {p a e r : ℕ}

-- `pp:thm:primary`, Theorem 7.2: `Davenport.IsSplitMetacyclic.exists_eq_orderOf_mul_pow`
/-- If `G = NC` has type `(m, p^e, λ)`, where `p` is a prime and `e ≥ 1`, and `C_C(N)` is a
`p`-group, then `m = ord_p(λ) p^a` for some `a`. -/
theorem exists_eq_orderOf_mul_pow (h : IsSplitMetacyclic m (p ^ e) lam x y) (hp : p.Prime)
    (he : 1 ≤ e) (hC : IsPGroup p (Subgroup.zpowers x ⊓
      Subgroup.centralizer (Subgroup.zpowers y : Set G) : Subgroup G)) :
    ∃ a, m = orderOf (lam : ZMod p) * p ^ a := sorry

-- `pp:thm:primary`, Theorem 7.2: `Davenport.IsSplitMetacyclic.smallDavenport_eq_of_isPGroup`
/-- **`pp:thm:primary`**, in the words of the paper: let `G = NC` be a group of type `(m, p^e, λ)`,
where `p` is a prime and `e ≥ 1`. If `m ≤ p^e` and `C_C(N)` is a `p`-group, then
`𝖽ₖ(G) = kp^e + m - 2` for every `k ≥ 1`. -/
theorem smallDavenport_eq_of_isPGroup (h : IsSplitMetacyclic m (p ^ e) lam x y) (hp : p.Prime)
    (he : 1 ≤ e) (hle : m ≤ p ^ e) (hC : IsPGroup p (Subgroup.zpowers x ⊓
      Subgroup.centralizer (Subgroup.zpowers y : Set G) : Subgroup G)) {k : ℕ} (hk : 1 ≤ k) :
    smallDavenport k G = k * p ^ e + m - 2 := sorry

end IsSplitMetacyclic

-- `unlabelled-remarks`, Sections 2 and 5: `Davenport.one_faithful_prime_of_prime_pow`
/-- The case `n = q^e` of `thm:one-faithful-prime`, which the paper states after its proof: if `q`
is a prime, `e ≥ 1`, `M ∣ q - 1` and `ord_{q^e}(λ) = M`, then also `ord_q(λ) = M`. Hence every
sequence over `C_M ⋉ C_{q^e}` of length `kq^e + M - 1` contains `k` disjoint product-one
subsequences of length at most `q^e`, and `𝖽ₖ = kq^e + M - 2`. -/
theorem one_faithful_prime_of_prime_pow {q e M : ℕ} {lam : ℤ} (hq : q.Prime) (he : 1 ≤ e)
    (hM : M ∣ q - 1) (hord : orderOf (lam : ZMod (q ^ e)) = M) :
    orderOf (lam : ZMod q) = M ∧ ∀ k, 1 ≤ k →
      (∀ S : Multiset (MetacyclicGroup M (q ^ e) lam), S.card = k * q ^ e + M - 1 →
        HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ q ^ e) k S) ∧
      smallDavenport k (MetacyclicGroup M (q ^ e) lam) = k * q ^ e + M - 2 := sorry

-- `pp:thm:primary`, Theorem 7.2: `Davenport.davenportFormula_of_primary`
/-- **`pp:thm:primary`** for the type `(r p^a, p^e, λ)`, with `ord_p(λ) = r` and `r p^a ≤ p^e`.

The hypothesis `0 < r`, i.e. `p ∤ λ`, cannot be omitted. If `r = 0`, the other hypotheses hold when
`p ∣ λ`, but in this case the relations give `y = 1` and `G(0, p^e, λ) = ⟨x⟩` is infinite cyclic. -/
theorem davenportFormula_of_primary {p a e r : ℕ} {lam : ℤ} (hp : p.Prime) (he : 1 ≤ e)
    (hr0 : 0 < r) (hlam : lam ^ (r * p ^ a) ≡ 1 [ZMOD (p ^ e : ℕ)])
    (hr : orderOf (lam : ZMod p) = r) (hle : r * p ^ a ≤ p ^ e) :
    DavenportFormula (r * p ^ a) (p ^ e) lam := sorry

end Davenport

end

/-! ### `Davenport/Metacyclic/Final.lean` -/

section

namespace Davenport

-- `cl:lem:centralizer`, Lemma 8.1: `Davenport.div_orderOf_lt_div`
/-- The bound `b < A` of `cl:lem:centralizer`: if `n` is not a prime power, `p ∣ n` is prime and
`d = ord_p(λ)`, then `m/d < n/p`. -/
theorem div_orderOf_lt_div {m n p : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hord : orderOf (lam : ZMod n) = m) (hp : p.Prime) (hpn : p ∣ n) (hpp : ¬ IsPrimePow n) :
    m / orderOf (lam : ZMod p) < n / p := sorry

section Centralizer

variable {G : Type*} [Group G]

variable {x y : G} {m n p d : ℕ} {lam : ℤ}

-- `cl:lem:centralizer`, Lemma 8.1: `Davenport.smallDavenport_quotient_zpowers`
/-- `cl:lem:centralizer`, third formula: `𝖽ⱼ(L/U_p) = jA + b - 2`, where `U_p = ⟨y^{n/p}⟩`,
`L = ⟨x^d, y⟩`, `d = ord_p(λ)`, `A = n/p` and `b = m/d`. Indeed, `L/U_p` has the same type as
`W = ⟨x^d, y^p⟩`. -/
theorem smallDavenport_quotient_zpowers (h : IsSplitMetacyclic m n lam x y)
    (hord : orderOf (lam : ZMod n) = m) (hind : InductiveHypothesis m n) (hp : p.Prime)
    (hpn : p ∣ n) (hdp : orderOf (lam : ZMod p) = d)
    [(Subgroup.zpowers (y ^ (n / p))).Normal] {j : ℕ} (hj : 1 ≤ j) :
    smallDavenport j (coordSubgroup x y d 1 ⧸
        (Subgroup.zpowers (y ^ (n / p))).subgroupOf (coordSubgroup x y d 1)) =
      j * (n / p) + m / d - 2 := sorry

end Centralizer

-- `cl:lem:large-cofactor`, Proposition 8.2: `Davenport.davenportFormula_of_large_cofactor`
/-- `cl:lem:large-cofactor`. -/
theorem davenportFormula_of_large_cofactor {m n p : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hord : orderOf (lam : ZMod n) = m) (hind : InductiveHypothesis m n) (hp : p.Prime)
    (hpn : p ∣ n) (hmin : ∀ q : ℕ, q.Prime → q ∣ n → p ≤ q) (hpp : ¬ IsPrimePow n)
    (hd : 2 ≤ orderOf (lam : ZMod p)) (hpd : 4 * orderOf (lam : ZMod p) + 1 ≤ p) :
    DavenportFormula m n lam := sorry

-- `thm:main`, Theorem 1.1: `Davenport.davenportFormula_of_faithful`
/-- `thm:main`, in terms of types. -/
theorem davenportFormula_of_faithful {m n : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hord : orderOf (lam : ZMod n) = m) : DavenportFormula m n lam := sorry

end Davenport

end

/-! ### `Davenport/Metacyclic/Main.lean` -/

section

namespace Davenport

-- `thm:main`, Theorem 1.1: `Davenport.bass_multiwise`
set_option linter.unusedVariables false in
/-- **Theorem 1.1** (`thm:main`). If `ord_n(λ) = m`, then `𝖽ₖ(G(m,n,λ)) = kn + m - 2` for every
positive integer `k`. -/
theorem bass_multiwise {m n : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hlam : lam ^ m ≡ 1 [ZMOD n]) (hord : orderOf (lam : ZMod n) = m) {k : ℕ} (hk : 1 ≤ k) :
    smallDavenport k (MetacyclicGroup m n lam) = k * n + m - 2 := sorry

-- `thm:main`, Theorem 1.1: `Davenport.bass_multiwise_internal`
/-- **Theorem 1.1**, in the language of internal semidirect products: `G = NC`, where `N` is a
normal cyclic subgroup, `C` is a cyclic complement of `N` and `C` acts faithfully on `N` by
conjugation. -/
theorem bass_multiwise_internal {G : Type*} [Group G] [Finite G] (N C : Subgroup G) [N.Normal]
    [IsCyclic N] [IsCyclic C] (hNC : N.IsComplement' C)
    (hfaithful : ∀ c ∈ C, (∀ a ∈ N, c⁻¹ * a * c = a) → c = 1) {k : ℕ} (hk : 1 ≤ k) :
    smallDavenport k G = k * Nat.card N + Nat.card C - 2 := sorry

end Davenport

end

/-! ### `Davenport/Metacyclic/NonFaithful.lean` -/

section

namespace Davenport

-- `app:prop:nonfaithful`, Proposition 9.1: `Davenport.davenportFormula_of_nonfaithful`
/-- `app:prop:nonfaithful`, in terms of types: the kernel of the action has order `m / ord_n(λ)`. If
`p` is one of the prime divisors of this number, `⟨x^p, y^p⟩` is a normal subgroup of type
`(m/p, n/p, λ^p)` with quotient `C_p²`, and it inherits the hypotheses. -/
theorem davenportFormula_of_nonfaithful {m n : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hlam : lam ^ m ≡ 1 [ZMOD n])
    (hK : ∀ p : ℕ, p.Prime → p ∣ m / orderOf (lam : ZMod n) →
      padicValNat p m ≤ padicValNat p n ∧ lam ≡ 1 [ZMOD p]) : DavenportFormula m n lam := sorry

-- `app:prop:nonfaithful`, Proposition 9.1: `Davenport.IsSplitMetacyclic.smallDavenport_eq_of_nonfaithful`
/-- **`app:prop:nonfaithful`**, for every group `G = NC` of type `(m, n, λ)`. Let `K = C_C(N)` and
suppose that `v_p(m) ≤ v_p(n)` and `λ ≡ 1 (mod p)` for every prime divisor `p` of `|K|`. Then
`𝖽ₖ(G) = kn + m - 2` for every `k ≥ 1`. -/
theorem IsSplitMetacyclic.smallDavenport_eq_of_nonfaithful {G : Type*} [Group G] {m n : ℕ}
    {lam : ℤ} {x y : G} (h : IsSplitMetacyclic m n lam x y)
    (hK : ∀ p : ℕ, p.Prime →
      p ∣ Nat.card (Subgroup.zpowers x ⊓ Subgroup.centralizer (Subgroup.zpowers y : Set G) :
        Subgroup G) →
      padicValNat p m ≤ padicValNat p n ∧ lam ≡ 1 [ZMOD p]) {k : ℕ} (hk : 1 ≤ k) :
    smallDavenport k G = k * n + m - 2 := sorry

-- `app:prop:nonfaithful`, Proposition 9.1: `Davenport.bass_multiwise_nonfaithful`
/-- **`app:prop:nonfaithful`**. Let `G = G(m,n,λ)`, with `N = ⟨y⟩` and `C = ⟨x⟩`, and put
`K = C_C(N)`. Suppose that, for every prime divisor `p` of `|K|`, we have `v_p(m) ≤ v_p(n)` and
`λ ≡ 1 (mod p)`. Then `𝖽ₖ(G) = kn + m - 2` for every `k ≥ 1`. -/
theorem bass_multiwise_nonfaithful {m n : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hlam : lam ^ m ≡ 1 [ZMOD n])
    (hK : ∀ p : ℕ, p.Prime →
      p ∣ Nat.card (Subgroup.zpowers (PresentedGroup.of 0 : MetacyclicGroup m n lam) ⊓
        Subgroup.centralizer (Subgroup.zpowers (PresentedGroup.of 1 : MetacyclicGroup m n lam)) :
          Subgroup (MetacyclicGroup m n lam)) →
      padicValNat p m ≤ padicValNat p n ∧ lam ≡ 1 [ZMOD p]) {k : ℕ} (hk : 1 ≤ k) :
    smallDavenport k (MetacyclicGroup m n lam) = k * n + m - 2 := sorry

end Davenport

end

/-! ### `Davenport/Metacyclic/NonFaithfulPrimary.lean` -/

section

namespace Davenport

namespace IsSplitMetacyclic

variable {G : Type*} [Group G] {m n : ℕ} {lam : ℤ} {x y : G}

variable {p b : ℕ}

-- `app:cor:primary-nonfaithful`, Corollary 9.2: `Davenport.IsSplitMetacyclic.forall_smallDavenport_eq_iff_of_prime_pow`
/-- **`app:cor:primary-nonfaithful`**, for every group `G = NC` of type `(m, p^b, λ)`, where `p` is
a prime and `b ≥ 1`: the formula `𝖽ₖ(G) = kp^b + m - 2` holds for every `k ≥ 1` if and only if
`m ≤ p^b` and `C_C(N)` is a `p`-group. -/
theorem forall_smallDavenport_eq_iff_of_prime_pow (h : IsSplitMetacyclic m (p ^ b) lam x y)
    (hp : p.Prime) (hb : 1 ≤ b) :
    (∀ k : ℕ, 1 ≤ k → smallDavenport k G = k * p ^ b + m - 2) ↔
      m ≤ p ^ b ∧ IsPGroup p (Subgroup.zpowers x ⊓
        Subgroup.centralizer (Subgroup.zpowers y : Set G) : Subgroup G) := sorry

-- `app:cor:primary-nonfaithful`, Corollary 9.2: `Davenport.IsSplitMetacyclic.orderedDavenport_eq_of_isPGroup`
/-- **`app:cor:primary-nonfaithful`**, last assertion, for every group `G = NC` of type
`(m, p^b, λ)`: if `C_C(N)` is a `p`-group, then `D_ord(G) = p^b + m - 1`. The condition `m ≤ p^b` is
not needed here. -/
theorem orderedDavenport_eq_of_isPGroup (h : IsSplitMetacyclic m (p ^ b) lam x y)
    (hp : p.Prime) (hb : 1 ≤ b) (hK : IsPGroup p (Subgroup.zpowers x ⊓
      Subgroup.centralizer (Subgroup.zpowers y : Set G) : Subgroup G)) :
    orderedDavenport G = p ^ b + m - 1 := sorry

end IsSplitMetacyclic

-- `app:cor:primary-nonfaithful`, Corollary 9.2: `Davenport.bass_multiwise_prime_pow_iff`
/-- **`app:cor:primary-nonfaithful`**. Let `G = G(m,p^b,λ)`, where `p` is a prime and `b ≥ 1`. The
following conditions are equivalent:

1. `𝖽ₖ(G) = kp^b + m - 2` for every `k ≥ 1`;
2. `m ≤ p^b` and `C_C(N)` is a `p`-group.

Moreover, if these conditions are satisfied, then `D_ord(G) = p^b + m - 1`. -/
theorem bass_multiwise_prime_pow_iff {m p b : ℕ} {lam : ℤ} (hm : 0 < m) (hp : p.Prime)
    (hb : 1 ≤ b) (hlam : lam ^ m ≡ 1 [ZMOD (p ^ b : ℕ)]) :
    ((∀ k : ℕ, 1 ≤ k → smallDavenport k (MetacyclicGroup m (p ^ b) lam) = k * p ^ b + m - 2) ↔
      m ≤ p ^ b ∧ IsPGroup p
        (Subgroup.zpowers (PresentedGroup.of 0 : MetacyclicGroup m (p ^ b) lam) ⊓
          Subgroup.centralizer
            (Subgroup.zpowers (PresentedGroup.of 1 : MetacyclicGroup m (p ^ b) lam)) :
              Subgroup (MetacyclicGroup m (p ^ b) lam))) ∧
    (m ≤ p ^ b ∧ IsPGroup p
        (Subgroup.zpowers (PresentedGroup.of 0 : MetacyclicGroup m (p ^ b) lam) ⊓
          Subgroup.centralizer
            (Subgroup.zpowers (PresentedGroup.of 1 : MetacyclicGroup m (p ^ b) lam)) :
              Subgroup (MetacyclicGroup m (p ^ b) lam)) →
      orderedDavenport (MetacyclicGroup m (p ^ b) lam) = p ^ b + m - 1) := sorry

end Davenport

end

/-! ### `Davenport/Metacyclic/CentralQuotients.lean` -/

section

namespace Davenport

-- `app:cor:central-quotients`, Corollary 9.3: `Davenport.bass_multiwise_quotient_center`
set_option linter.unusedVariables false in
/-- **`app:cor:central-quotients`**. Let `G = G(m,n,λ)`, where `ord_n(λ) = m`, i.e. the action is
faithful, and let `Z` be a subgroup of the centre of `G`. Then `𝖽ₖ(G/Z) = kn/|Z| + m - 2` for every
`k ≥ 1`. Here `|Z|` divides `n`, by `IsSplitMetacyclic.natCard_dvd_of_le_center`, and `Z` is always
normal, by `Subgroup.normal_of_le_center`. -/
theorem bass_multiwise_quotient_center {m n : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hlam : lam ^ m ≡ 1 [ZMOD n]) (hord : orderOf (lam : ZMod n) = m)
    (Z : Subgroup (MetacyclicGroup m n lam)) [Z.Normal]
    (hZ : Z ≤ Subgroup.center (MetacyclicGroup m n lam)) {k : ℕ} (hk : 1 ≤ k) :
    smallDavenport k (MetacyclicGroup m n lam ⧸ Z) = k * (n / Nat.card Z) + m - 2 := sorry

-- `app:cor:central-quotients`, Corollary 9.3: `Davenport.bass_multiwise_quotient_center_internal`
/-- **`app:cor:central-quotients`**, in the language of internal semidirect products: `G = NC`,
where `N` is a normal cyclic subgroup, `C` is a cyclic complement of `N` and `C` acts faithfully on
`N` by conjugation, and `Z` is a subgroup of the centre of `G`. Here `|Z|` divides `|N|`, because
`Z ≤ N`, and `Z` is always normal, by `Subgroup.normal_of_le_center`. -/
theorem bass_multiwise_quotient_center_internal {G : Type*} [Group G] [Finite G]
    (N C : Subgroup G) [N.Normal] [IsCyclic N] [IsCyclic C] (hNC : N.IsComplement' C)
    (hfaithful : ∀ c ∈ C, (∀ a ∈ N, c⁻¹ * a * c = a) → c = 1) (Z : Subgroup G) [Z.Normal]
    (hZ : Z ≤ Subgroup.center G) {k : ℕ} (hk : 1 ≤ k) :
    smallDavenport k (G ⧸ Z) = k * (Nat.card N / Nat.card Z) + Nat.card C - 2 := sorry

end Davenport

end

/-! ### `Davenport/Metacyclic/Exponent.lean` -/

section

namespace Davenport

namespace IsSplitMetacyclic

variable {G : Type*} [Group G] {m n : ℕ} {lam : ℤ} {x y : G}

-- `cor:eta`, Corollary 9.5: `Davenport.IsSplitMetacyclic.isLeast_length_short_exponent`
/-- **`cor:eta`**, for every group `G = NC` of type `(m, n, λ)`. Suppose that `v_p(m) ≤ v_p(n)` and
`λ ≡ 1 (mod p)` for every prime divisor `p` of `|C_C(N)|`, and that `m ∤ n` or `ord_q(λ) = m` for
some prime divisor `q` of `n`. Then, for every `k ≥ 1`, the least length of a sequence over `G`
which guarantees `k` pairwise disjoint non-empty product-one subsequences, each of length at most
`exp(G)`, is `kn + m - 1`. -/
theorem isLeast_length_short_exponent (h : IsSplitMetacyclic m n lam x y)
    (hK : ∀ p : ℕ, p.Prime →
      p ∣ Nat.card (Subgroup.zpowers x ⊓ Subgroup.centralizer (Subgroup.zpowers y : Set G) :
        Subgroup G) →
      padicValNat p m ≤ padicValNat p n ∧ lam ≡ 1 [ZMOD p])
    (hor : ¬ m ∣ n ∨ ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ orderOf (lam : ZMod q) = m) {k : ℕ}
    (hk : 1 ≤ k) :
    IsLeast {s : ℕ | ∀ S : Multiset G, s ≤ S.card →
      HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ Monoid.exponent G) k S}
      (k * n + m - 1) := sorry

-- `cor:eta`, Corollary 9.5: `Davenport.IsSplitMetacyclic.sLE_exponent_eq`
/-- **`cor:eta`**, last assertion, for every group `G = NC` of type `(m, n, λ)`: under the same
hypotheses, `η(G) = 𝗌_{≤exp(G)}(G) = n + m - 1`. -/
theorem sLE_exponent_eq (h : IsSplitMetacyclic m n lam x y)
    (hK : ∀ p : ℕ, p.Prime →
      p ∣ Nat.card (Subgroup.zpowers x ⊓ Subgroup.centralizer (Subgroup.zpowers y : Set G) :
        Subgroup G) →
      padicValNat p m ≤ padicValNat p n ∧ lam ≡ 1 [ZMOD p])
    (hor : ¬ m ∣ n ∨ ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ orderOf (lam : ZMod q) = m) :
    sLE (Monoid.exponent G) G = (n + m - 1 : ℕ) := sorry

end IsSplitMetacyclic

-- `cor:eta`, Corollary 9.5: `Davenport.short_constants_exponent`
/-- **`cor:eta`**. Let `G = G(m,n,λ)` and suppose that, for every prime divisor `p` of `|C_C(N)|`,
we have `v_p(m) ≤ v_p(n)` and `λ ≡ 1 (mod p)`. If `m ∤ n` or `ord_q(λ) = m` for some prime divisor
`q` of `n`, then, for every `k ≥ 1`, the least length of a sequence over `G` which guarantees `k`
pairwise disjoint non-empty product-one subsequences, each of length at most `exp(G)`, is
`kn + m - 1`. In particular, `η(G) = 𝗌_{≤exp(G)}(G) = n + m - 1`. -/
theorem short_constants_exponent {m n : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hlam : lam ^ m ≡ 1 [ZMOD n])
    (hK : ∀ p : ℕ, p.Prime →
      p ∣ Nat.card (Subgroup.zpowers (PresentedGroup.of 0 : MetacyclicGroup m n lam) ⊓
        Subgroup.centralizer (Subgroup.zpowers (PresentedGroup.of 1 : MetacyclicGroup m n lam)) :
          Subgroup (MetacyclicGroup m n lam)) →
      padicValNat p m ≤ padicValNat p n ∧ lam ≡ 1 [ZMOD p])
    (hor : ¬ m ∣ n ∨ ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ orderOf (lam : ZMod q) = m) :
    (∀ k : ℕ, 1 ≤ k → IsLeast {s : ℕ | ∀ S : Multiset (MetacyclicGroup m n lam), s ≤ S.card →
        HasDisjoint (fun T => IsProductOne T ∧
          T.card ≤ Monoid.exponent (MetacyclicGroup m n lam)) k S} (k * n + m - 1)) ∧
      sLE (Monoid.exponent (MetacyclicGroup m n lam)) (MetacyclicGroup m n lam) =
        (n + m - 1 : ℕ) := sorry

end Davenport

end

/-! ### `Davenport/Metacyclic/NonSplit.lean` -/

section

universe u

namespace Davenport

section NonSplit

variable {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal] [IsCyclic N]

-- `app:prop:nonsplit`, Proposition 9.6: `Davenport.smallDavenport_of_nonsplit`
/-- **`app:prop:nonsplit`**, first part. Let `N` be a normal cyclic subgroup of order `n` and index
`m` of the finite group `G`. Suppose that `m ∣ n` and that there is an element `x` of `G` such that
`G = N⟨x⟩` and `x ^ m ∈ N ^ m`. Then `𝖽ₖ(G) = kn + m - 2` for every `k ≥ 1`. -/
theorem smallDavenport_of_nonsplit {x : G} (hx : N ⊔ Subgroup.zpowers x = ⊤)
    (hdvd : N.index ∣ Nat.card N) (hpow : ∃ a ∈ N, a ^ N.index = x ^ N.index) {k : ℕ}
    (hk : 1 ≤ k) : smallDavenport k G = k * Nat.card N + N.index - 2 := sorry

-- `app:prop:nonsplit`, Proposition 9.6: `Davenport.sLE_le_of_nonsplit`
/-- **`app:prop:nonsplit`**, second part. Under the same hypotheses, `𝗌_{≤n}(G) ≤ n + 2m - 2`. -/
theorem sLE_le_of_nonsplit {x : G} (hx : N ⊔ Subgroup.zpowers x = ⊤)
    (hdvd : N.index ∣ Nat.card N) (hpow : ∃ a ∈ N, a ^ N.index = x ^ N.index) :
    sLE (Nat.card N) G ≤ (Nat.card N + 2 * N.index - 2 : ℕ) := sorry

-- `app:prop:nonsplit`, Proposition 9.6: `Davenport.nonsplit_hypotheses_of_natCard_eq_exponent`
/-- If the order of the normal cyclic subgroup `N` is the exponent of `G` and `G/N` is cyclic, the
hypotheses of `app:prop:nonsplit` are satisfied: `m ∣ n` and, for every `x` with `G = N⟨x⟩`,
`(x ^ m) ^ (n / m) = 1`, so that `x ^ m ∈ N ^ m`. -/
theorem nonsplit_hypotheses_of_natCard_eq_exponent [IsCyclic (G ⧸ N)]
    (hN : Nat.card N = Monoid.exponent G) :
    N.index ∣ Nat.card N ∧ ∃ x : G, N ⊔ Subgroup.zpowers x = ⊤ ∧
      ∃ a ∈ N, a ^ N.index = x ^ N.index := sorry

-- `app:prop:nonsplit`, Proposition 9.6: `Davenport.smallDavenport_of_natCard_eq_exponent`
/-- The consequence of `app:prop:nonsplit` stated after its proof: if the finite group `G` has a
normal cyclic subgroup `N` of order `exp(G)` and `G/N` is cyclic, then
`𝖽ₖ(G) = k exp(G) + |G:N| - 2` for every `k ≥ 1`. -/
theorem smallDavenport_of_natCard_eq_exponent [IsCyclic (G ⧸ N)]
    (hN : Nat.card N = Monoid.exponent G) {k : ℕ} (hk : 1 ≤ k) :
    smallDavenport k G = k * Monoid.exponent G + N.index - 2 := sorry

end NonSplit

end Davenport

end

/-! ### `Davenport/Metacyclic/Congruence.lean` -/

section

namespace Davenport

section MetacyclicGroup

variable {m n r : ℕ} {lam : ℤ}

-- `cor:congruence`, Corollary 9.4: `Davenport.isLeast_dvd_card_of_faithful`
/-- **`cor:congruence`.** Let `G = G(m,n,λ)`, where `ord_n(λ) = m`, i.e. `C` acts faithfully on `N`.
Let `r` be a positive integer and put `h = gcd(n, r)` and `ℓ = lcm(n, r)`. If `gcd(m, h) = 1` and
`λ ≡ 1 (mod h)`, then, for every `k ≥ 1`, the least length of a sequence over `G` which guarantees
`k` pairwise disjoint product-one subsequences, each of length divisible by `r`, is
`kℓ + mh - 1`.

The condition `λ ^ m ≡ 1 (mod n)`, under which the paper defines `G(m,n,λ)`, follows from
`ord_n(λ) = m`. -/
theorem isLeast_dvd_card_of_faithful (hm : 0 < m) (hn : 0 < n) (hlam : lam ^ m ≡ 1 [ZMOD n])
    (hord : orderOf (lam : ZMod n) = m) (hr : 0 < r) (hmh : Nat.Coprime m (Nat.gcd n r))
    (hlamh : lam ≡ 1 [ZMOD (Nat.gcd n r : ℕ)]) {k : ℕ} (hk : 1 ≤ k) :
    IsLeast {s : ℕ | ∀ S : Multiset (MetacyclicGroup m n lam), s ≤ S.card →
      HasDisjoint (fun T => IsProductOne T ∧ r ∣ T.card) k S}
      (k * Nat.lcm n r + m * Nat.gcd n r - 1) := sorry

-- `cor:congruence`, Corollary 9.4: `Davenport.sInv_dvd_card_of_faithful`
/-- **`cor:congruence`**, last formula: `𝗌_{rℕ}(G) = lcm(n, r) + m gcd(n, r) - 1`. -/
theorem sInv_dvd_card_of_faithful (hm : 0 < m) (hn : 0 < n) (hlam : lam ^ m ≡ 1 [ZMOD n])
    (hord : orderOf (lam : ZMod n) = m) (hr : 0 < r) (hmh : Nat.Coprime m (Nat.gcd n r))
    (hlamh : lam ≡ 1 [ZMOD (Nat.gcd n r : ℕ)]) :
    sInv {j : ℕ | 0 < j ∧ r ∣ j} (MetacyclicGroup m n lam) =
      (Nat.lcm n r + m * Nat.gcd n r - 1 : ℕ) := sorry

-- `cor:congruence`, Corollary 9.4: `Davenport.isLeast_dvd_card_of_coprime`
/-- The remark after `cor:congruence`: if `gcd(n, r) = 1`, the hypotheses on `h = gcd(n, r)` are
satisfied, and the least length is `krn + m - 1`. -/
theorem isLeast_dvd_card_of_coprime (hm : 0 < m) (hn : 0 < n) (hlam : lam ^ m ≡ 1 [ZMOD n])
    (hord : orderOf (lam : ZMod n) = m) (hr : 0 < r) (hnr : Nat.Coprime n r) {k : ℕ}
    (hk : 1 ≤ k) :
    IsLeast {s : ℕ | ∀ S : Multiset (MetacyclicGroup m n lam), s ≤ S.card →
      HasDisjoint (fun T => IsProductOne T ∧ r ∣ T.card) k S} (k * r * n + m - 1) := sorry

end MetacyclicGroup

end Davenport

end

/-! ### `Davenport/Metacyclic/Holomorph.lean` -/

section

namespace Davenport

-- `holomorph`, Section 9: `Davenport.fInv_holomorph`
/-- `f(Hol(C)) = p`, where `C` is a group of prime order `p` and `Hol(C) = Aut(C) ⋉ C` with the
natural action. -/
theorem fInv_holomorph {C : Type*} [Group C] (hp : (Nat.card C).Prime) :
    fInv (C ⋊[MonoidHom.id (MulAut C)] MulAut C) = Nat.card C := sorry

-- `holomorph`, Section 9: `Davenport.smallDavenport_holomorph`
/-- `𝖽ₖ(Hol(C)) = kp + p - 3`, where `C` is a group of prime order `p`; in particular,
`𝖽(Hol(C)) + 1 = 2p - 2`. -/
theorem smallDavenport_holomorph {C : Type*} [Group C] (hp : (Nat.card C).Prime) {k : ℕ}
    (hk : 1 ≤ k) : smallDavenport k (C ⋊[MonoidHom.id (MulAut C)] MulAut C) =
      k * Nat.card C + Nat.card C - 3 := sorry

-- `holomorph`, Section 9: `Davenport.fInv_lt_eInv_lt_holomorph`
/-- If `C` is a group of prime order `p ≥ 5`, then `f(Hol(C)) < e(Hol(C)) < 𝖽(Hol(C)) + 1`. In the
paper this follows from the results of Babu et al. on `e(Hol(C))`: the three invariants are distinct
for `p = 5`, and `p + 1 ≤ e(Hol(C)) ≤ (3p - 3)/2` for `p > 5`. Here the first inequality comes from
an explicit sequence of length `p + 1` (`Davenport.FrobeniusData.add_two_le_eInv`), and the second
one from `f(Hol(C)) < 𝖽(Hol(C)) + 1` (`Davenport.eInv_lt_of_fInv_lt`). -/
theorem fInv_lt_eInv_lt_holomorph {C : Type*} [Group C] (hp : (Nat.card C).Prime)
    (h5 : 5 ≤ Nat.card C) :
    fInv (C ⋊[MonoidHom.id (MulAut C)] MulAut C) < eInv (C ⋊[MonoidHom.id (MulAut C)] MulAut C) ∧
      eInv (C ⋊[MonoidHom.id (MulAut C)] MulAut C) <
        smallDavenport 1 (C ⋊[MonoidHom.id (MulAut C)] MulAut C) + 1 := sorry

end Davenport

end

/-! ### `Davenport/Metacyclic/Introduction.lean` -/

section

namespace Davenport

namespace IsSplitMetacyclic

variable {G : Type*} [Group G] {m n : ℕ} {lam : ℤ} {x y : G}

-- `introduction-remarks`, Section 1: `Davenport.IsSplitMetacyclic.fInv_eq_iff`
/-- For a split metacyclic group with faithful action, `f(G) = n` if and only if, for every
`k ≥ 1`, every sequence of length at least `kn + m - 1` contains `k` pairwise disjoint product-one
subsequences, each of length at most `n`. -/
theorem fInv_eq_iff (h : IsSplitMetacyclic m n lam x y) (hord : orderOf (lam : ZMod n) = m) :
    fInv G = n ↔ ∀ k : ℕ, 1 ≤ k → ∀ S : Multiset G, k * n + m - 1 ≤ S.card →
      HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ n) k S := sorry

end IsSplitMetacyclic

-- `introduction-remarks`, Section 1: `Davenport.nonempty_metacyclicGroup_six_fourteen_mulEquiv`
/-- `G(6,14,3) ≃ C₂ × Hol(C₇)`, where `Hol(C₇) = Aut(C₇) ⋉ C₇` with the natural action. -/
theorem nonempty_metacyclicGroup_six_fourteen_mulEquiv :
    Nonempty (MetacyclicGroup 6 14 3 ≃* Multiplicative (ZMod 2) ×
      (Multiplicative (ZMod 7) ⋊[MonoidHom.id (MulAut (Multiplicative (ZMod 7)))]
        MulAut (Multiplicative (ZMod 7)))) := sorry

-- `introduction-remarks`, Section 1: `Davenport.center_metacyclicGroup_six_fourteen_ne_bot`
/-- `G(6,14,3)` is not a Frobenius group, because its centre is not trivial. -/
theorem center_metacyclicGroup_six_fourteen_ne_bot :
    Subgroup.center (MetacyclicGroup 6 14 3) ≠ ⊥ := sorry

-- `introduction-remarks`, Section 1: `Davenport.fInv_metacyclicGroup_six_fourteen`
/-- For `G = G(6,14,3) ≃ C₂ × Hol(C₇)` one has `f(G) = 14`. -/
theorem fInv_metacyclicGroup_six_fourteen : fInv (MetacyclicGroup 6 14 3) = 14 := sorry

-- `introduction-remarks`, Section 1: `Davenport.smallDavenport_metacyclicGroup_six_fourteen`
/-- For `G = G(6,14,3) ≃ C₂ × Hol(C₇)` one has `𝖽ₖ(G) = 14k + 4` for every `k ≥ 1`. -/
theorem smallDavenport_metacyclicGroup_six_fourteen {k : ℕ} (hk : 1 ≤ k) :
    smallDavenport k (MetacyclicGroup 6 14 3) = 14 * k + 4 := sorry

end Davenport

end

/-! ### Results of Mathlib -/

-- `cauchy-davenport`, Section 2.2: `cauchy_davenport_minOrder_mul`

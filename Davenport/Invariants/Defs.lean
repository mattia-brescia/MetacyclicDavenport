/-
Copyright (c) 2026 Mattia Brescia. Released under the Apache 2.0 license (see the file LICENSE).
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Sequences.Defs
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Order.Lattice.Nat

/-!
# Davenport constants and short product-one subsequences

## Main definitions

* `Davenport.smallDavenport k G` : the `k`-th small Davenport constant `𝖽ₖ(G)`, the largest length
  of a sequence over `G` without `k` pairwise disjoint product-one subsequences.
* `Davenport.sInv L G` : the constant `𝗌_L(G)` of `def:short-extraction`, with values in `ℕ∞`.
* `Davenport.sLE ℓ G` : the constant `𝗌_{≤ℓ}(G)`.
* `Davenport.fInv G` : the invariant `f(G)` of Babu, Bera, Ghosh and Sury.
* `Davenport.orderedDavenport G` : the ordered Davenport constant `D_ord(G)` of Olson and White.

`smallDavenport` is a supremum of natural numbers: it has its intended meaning when `G` is finite
and `1 ≤ k`, in which case the maximum exists (`Davenport.isGreatest_smallDavenport`). It is *not*
increased by one, and it is not the large Davenport constant.
-/

@[expose] public section

namespace Davenport

/-- The `k`-th small Davenport constant `𝖽ₖ(G)`: the largest length of a sequence over `G` which
does not contain `k` pairwise disjoint product-one subsequences. -/
noncomputable def smallDavenport (k : ℕ) (G : Type*) [Monoid G] : ℕ :=
  sSup {n : ℕ | ∃ S : Multiset G, S.card = n ∧ ¬ HasDisjoint IsProductOne k S}

/-- `𝗌_L(G)`: the least `s` such that every sequence over `G` of length at least `s` contains a
non-empty product-one subsequence whose length belongs to `L`, and `⊤` if there is no such `s`
(`def:short-extraction`). -/
noncomputable def sInv (L : Set ℕ) (G : Type*) [Monoid G] : ℕ∞ :=
  ⨅ s ∈ {s : ℕ | ∀ S : Multiset G, s ≤ S.card → ∃ T ≤ S, IsProductOne T ∧ T.card ∈ L}, (s : ℕ∞)

/-- `𝗌_{≤ℓ}(G)`: the constant `𝗌_L(G)` for `L = {1, …, ℓ}`. -/
noncomputable def sLE (ℓ : ℕ) (G : Type*) [Monoid G] : ℕ∞ :=
  sInv (Set.Icc 1 ℓ) G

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

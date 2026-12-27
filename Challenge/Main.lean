/-
Copyright (c) 2026 Mattia Brescia. Released under the Apache 2.0 license (see the file LICENSE).
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Mathlib

/-!
# Challenge: the main theorems

This file states the main theorems of

> M. Brescia, *Bass' conjecture and the multiwise Davenport constants of split metacyclic groups*,
> arXiv:2612.37532v1 (22 December 2026).

It imports only Mathlib and repeats every definition on which the statements depend, so that it can
be read and judged on its own. It is **frozen**: see `Challenge/README.md` for the procedure by
which it may be changed. The proofs are left as `sorry` on purpose. The library proves theorems
with the same names and the same statements, and `lake comparator` checks that the statements, and
all the definitions they use, coincide.
-/

@[expose] public section

namespace Davenport

/-! ### Sequences -/

section Sequences

variable {G : Type*}

section Monoid

variable [Monoid G]

/-- `π(S)`: the set of the products of the terms of the sequence `S`, in all possible orders. -/
def prodSet (S : Multiset G) : Set G :=
  {g | ∃ l : List G, (l : Multiset G) = S ∧ l.prod = g}

/-- A sequence is *product-one* if it is non-empty and its terms can be ordered with product `1`. -/
def IsProductOne (S : Multiset G) : Prop :=
  S ≠ 0 ∧ (1 : G) ∈ prodSet S

end Monoid

/-- `S` contains `k` pairwise disjoint subsequences, each of which satisfies `P`: there are `k`
multisets satisfying `P` whose sum is a subsequence of `S`. -/
def HasDisjoint (P : Multiset G → Prop) (k : ℕ) (S : Multiset G) : Prop :=
  ∃ F : Multiset (Multiset G), F.card = k ∧ (∀ T ∈ F, P T) ∧ F.sum ≤ S

end Sequences

/-! ### Invariants -/

/-- The `k`-th small Davenport constant `𝖽ₖ(G)`: the largest length of a sequence over `G` which
does not contain `k` pairwise disjoint product-one subsequences. -/
noncomputable def smallDavenport (k : ℕ) (G : Type*) [Monoid G] : ℕ :=
  sSup {n : ℕ | ∃ S : Multiset G, S.card = n ∧ ¬ HasDisjoint IsProductOne k S}

/-- `𝗌_L(G)`: the least `s` such that every sequence over `G` of length at least `s` contains a
non-empty product-one subsequence whose length belongs to `L`, and `⊤` if there is no such `s`. -/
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

/-! ### Split metacyclic groups -/

/-- The relations `x^m = 1`, `y^n = 1`, `x⁻¹yx = y^λ` on the free generators `x = of 0`,
`y = of 1`. -/
def metacyclicRels (m n : ℕ) (lam : ℤ) : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.of 0 ^ m, FreeGroup.of 1 ^ n,
    (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1 ^ lam)⁻¹}

/-- The group `G(m,n,λ) = ⟨x, y ∣ x^m = y^n = 1, x⁻¹yx = y^λ⟩`. When `0 < m`, `0 < n` and
`λ^m ≡ 1 (mod n)` it is the split metacyclic group `C_m ⋉_λ C_n`, of order `m * n`. -/
abbrev MetacyclicGroup (m n : ℕ) (lam : ℤ) : Type :=
  PresentedGroup (metacyclicRels m n lam)

/-! ### The statements -/

/-- The supremum defining `𝖽ₖ(G)` is a maximum when `G` is finite and `k ≥ 1`. -/
theorem isGreatest_smallDavenport {G : Type*} [Group G] [Finite G] {k : ℕ} (hk : 1 ≤ k) :
    IsGreatest {n : ℕ | ∃ S : Multiset G, S.card = n ∧ ¬ HasDisjoint IsProductOne k S}
      (smallDavenport k G) := sorry

/-- The presentation defines a group of order `m * n`. -/
theorem card_metacyclicGroup {m n : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hlam : lam ^ m ≡ 1 [ZMOD n]) : Nat.card (MetacyclicGroup m n lam) = m * n := sorry

/-- **Theorem 1.1** (`thm:main`). If `ord_n(λ) = m`, then `𝖽ₖ(G(m,n,λ)) = kn + m - 2` for every
positive integer `k`. -/
theorem bass_multiwise {m n : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hlam : lam ^ m ≡ 1 [ZMOD n]) (hord : orderOf (lam : ZMod n) = m) {k : ℕ} (hk : 1 ≤ k) :
    smallDavenport k (MetacyclicGroup m n lam) = k * n + m - 2 := sorry

/-- **Theorem 1.1**, in the language of internal semidirect products: `G = NC`, where `N` is a
normal cyclic subgroup, `C` is a cyclic complement of `N` and `C` acts faithfully on `N` by
conjugation. -/
theorem bass_multiwise_internal {G : Type*} [Group G] [Finite G] (N C : Subgroup G) [N.Normal]
    [IsCyclic N] [IsCyclic C] (hNC : N.IsComplement' C)
    (hfaithful : ∀ c ∈ C, (∀ a ∈ N, c⁻¹ * a * c = a) → c = 1) {k : ℕ} (hk : 1 ≤ k) :
    smallDavenport k G = k * Nat.card N + Nat.card C - 2 := sorry

/-- **Theorem 1.2** (`thm:one-faithful-prime`). If `ord_q(λ) = m` for some prime divisor `q` of `n`,
then every sequence over `G(m,n,λ)` of length at least `kn + m - 1` contains `k` pairwise disjoint
non-empty product-one subsequences, each of length at most `n`. -/
theorem one_faithful_prime {m n : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hlam : lam ^ m ≡ 1 [ZMOD n]) {q : ℕ} (hq : q.Prime) (hqn : q ∣ n)
    (hord : orderOf (lam : ZMod q) = m) {k : ℕ} (hk : 1 ≤ k)
    (S : Multiset (MetacyclicGroup m n lam)) (hS : k * n + m - 1 ≤ S.card) :
    HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ n) k S := sorry

/-- **Theorem 1.2**, in the language of internal semidirect products: `C` acts faithfully on some
subgroup `P` of prime order of `N`. -/
theorem one_faithful_prime_internal {G : Type*} [Group G] [Finite G] (N C : Subgroup G) [N.Normal]
    [IsCyclic N] [IsCyclic C] (hNC : N.IsComplement' C) (P : Subgroup G) (hPN : P ≤ N)
    (hP : (Nat.card P).Prime) (hfaithful : ∀ c ∈ C, (∀ a ∈ P, c⁻¹ * a * c = a) → c = 1)
    {k : ℕ} (hk : 1 ≤ k) (S : Multiset G) (hS : k * Nat.card N + Nat.card C - 1 ≤ S.card) :
    HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ Nat.card N) k S := sorry

/-- **Corollary 1.3** (`cor:short-constants`). Under the hypothesis of Theorem 1.2, `f(G) = n` and
`𝗌_{≤n}(G) = n + m - 1`. -/
theorem short_constants {m n : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hlam : lam ^ m ≡ 1 [ZMOD n]) {q : ℕ} (hq : q.Prime) (hqn : q ∣ n)
    (hord : orderOf (lam : ZMod q) = m) :
    fInv (MetacyclicGroup m n lam) = n ∧
      sLE n (MetacyclicGroup m n lam) = (n + m - 1 : ℕ) := sorry

end Davenport

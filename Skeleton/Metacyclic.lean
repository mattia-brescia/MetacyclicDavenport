/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Frobenius.Class
public import Davenport.Invariants.Cyclic
public import Davenport.Metacyclic.Coordinate
public import Davenport.Transfer.ShortPacking
public import Mathlib

/-!
# Skeleton: split metacyclic groups and their coordinate subgroups (Section 3)

**Provisional**, see `AGENTS.md`, section "Skeletons". A group with `IsSplitMetacyclic m n lam x y` is said
to have *type* `(m, n, λ)`. The type determines the group up to isomorphism, and it is inherited by
the coordinate subgroups and by their quotients:

* `⟨x^t, y^s⟩` has type `(m/t, n/s, λ^t)`;
* it is normal if `s ∣ λ^t - 1`, and then the quotient has type `(t, s, λ)`.
-/

@[expose] public section

namespace Davenport

/-- The presented group has type `(m, n, λ)`. -/
theorem isSplitMetacyclic_metacyclicGroup {m n : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hlam : lam ^ m ≡ 1 [ZMOD n]) :
    IsSplitMetacyclic m n lam (PresentedGroup.of 0 : MetacyclicGroup m n lam)
      (PresentedGroup.of 1) := sorry

/-- An internal semidirect product of cyclic groups is split metacyclic. -/
theorem exists_isSplitMetacyclic {G : Type*} [Group G] [Finite G] (N C : Subgroup G) [N.Normal]
    [IsCyclic N] [IsCyclic C] (hNC : N.IsComplement' C) :
    ∃ (x y : G) (lam : ℤ), Subgroup.zpowers y = N ∧ Subgroup.zpowers x = C ∧
      IsSplitMetacyclic (Nat.card C) (Nat.card N) lam x y := sorry

namespace IsSplitMetacyclic

variable {G : Type*} [Group G] {m n : ℕ} {lam : ℤ} {x y : G}

theorem finite (h : IsSplitMetacyclic m n lam x y) : Finite G := sorry

theorem natCard_eq (h : IsSplitMetacyclic m n lam x y) : Nat.card G = m * n := sorry

theorem pow_modEq_one (h : IsSplitMetacyclic m n lam x y) : lam ^ m ≡ 1 [ZMOD n] := sorry

/-- The type determines the group up to isomorphism. -/
theorem nonempty_mulEquiv (h : IsSplitMetacyclic m n lam x y) :
    Nonempty (MetacyclicGroup m n lam ≃* G) := sorry

/-- The type depends only on the residue class of `λ` modulo `n`. -/
theorem congr_lam (h : IsSplitMetacyclic m n lam x y) {lam' : ℤ} (hl : lam ≡ lam' [ZMOD n]) :
    IsSplitMetacyclic m n lam' x y := sorry

/-- If `C` acts faithfully on the subgroup `⟨y^{n/r}⟩` of order `r` of `N`, then `ord_r(λ) = m`. -/
theorem orderOf_eq_of_faithful (h : IsSplitMetacyclic m n lam x y) {r : ℕ} (hr : r ∣ n)
    (hf : ∀ c ∈ Subgroup.zpowers x,
      (∀ a ∈ Subgroup.zpowers (y ^ (n / r)), c⁻¹ * a * c = a) → c = 1) :
    orderOf (lam : ZMod r) = m := sorry

/-! ### Coordinate subgroups and quotients -/

/-- The coordinate subgroup `⟨x^t, y^s⟩` has type `(m/t, n/s, λ^t)`. -/
theorem coordSubgroup_type (h : IsSplitMetacyclic m n lam x y) {t s : ℕ} (ht : t ∣ m)
    (hs : s ∣ n) :
    IsSplitMetacyclic (m / t) (n / s) (lam ^ t)
      (⟨x ^ t, pow_left_mem_coordSubgroup x y t s⟩ : coordSubgroup x y t s)
      ⟨y ^ s, pow_right_mem_coordSubgroup x y t s⟩ := sorry

/-- `⟨x^t, y^s⟩` is normal if `s ∣ λ^t - 1`. -/
theorem normal_coordSubgroup (h : IsSplitMetacyclic m n lam x y) {t s : ℕ} (ht : t ∣ m)
    (hs : s ∣ n) (hts : (s : ℤ) ∣ lam ^ t - 1) : (coordSubgroup x y t s).Normal := sorry

/-- The quotient by the normal coordinate subgroup `⟨x^t, y^s⟩` has type `(t, s, λ)`. -/
theorem quotient_type (h : IsSplitMetacyclic m n lam x y) {t s : ℕ} (ht : t ∣ m) (hs : s ∣ n)
    [(coordSubgroup x y t s).Normal] :
    IsSplitMetacyclic t s lam (QuotientGroup.mk' (coordSubgroup x y t s) x)
      (QuotientGroup.mk' (coordSubgroup x y t s) y) := sorry

/-- The centralizer of the subgroup `⟨y^{n/r}⟩` of order `r` is `⟨x^d, y⟩`, `d = ord_r(λ)`. -/
theorem centralizer_zpowers_pow (h : IsSplitMetacyclic m n lam x y) {r : ℕ} (hr : r ∣ n) :
    Subgroup.centralizer (Subgroup.zpowers (y ^ (n / r)) : Set G) =
      coordSubgroup x y (orderOf (lam : ZMod r)) 1 := sorry

/-- A group of type `(d, p, λ)`, with `p` prime and `ord_p(λ) = d`, is a Frobenius group with kernel
`⟨y⟩`. -/
theorem exists_frobeniusData {d p : ℕ} (h : IsSplitMetacyclic d p lam x y) (hp : p.Prime)
    (hd : orderOf (lam : ZMod p) = d) :
    ∃ F : FrobeniusData G d p, F.N = Subgroup.zpowers y := sorry

/-- For a prime divisor `p` of `n` and `d = ord_p(λ)`, the quotient by `W = ⟨x^d, y^p⟩` is a
Frobenius group `C_d ⋉ C_p` whose kernel is `L/W`, where `L = ⟨x^d, y⟩`. -/
theorem exists_frobeniusData_quotient (h : IsSplitMetacyclic m n lam x y) {p d : ℕ} (hp : p.Prime)
    (hpn : p ∣ n) (hd : orderOf (lam : ZMod p) = d) [(coordSubgroup x y d p).Normal] :
    ∃ F : FrobeniusData (G ⧸ coordSubgroup x y d p) d p,
      F.N.comap (QuotientGroup.mk' (coordSubgroup x y d p)) = coordSubgroup x y d 1 := sorry

/-! ### Davenport constants -/

theorem smallDavenport_eq (h : IsSplitMetacyclic m n lam x y) (k : ℕ) :
    smallDavenport k G = smallDavenport k (MetacyclicGroup m n lam) :=
  let ⟨e⟩ := h.nonempty_mulEquiv
  (smallDavenport_congr e k).symm

theorem sLE_eq (h : IsSplitMetacyclic m n lam x y) (ℓ : ℕ) :
    sLE ℓ G = sLE ℓ (MetacyclicGroup m n lam) :=
  let ⟨e⟩ := h.nonempty_mulEquiv
  (sLE_congr e ℓ).symm

/-- `eq:intro-lower`: `𝖽ₖ(G(m,n,λ)) ≥ kn + m - 2`, regardless of the action. -/
theorem le_smallDavenport (h : IsSplitMetacyclic m n lam x y) {k : ℕ} (hk : 1 ≤ k) :
    k * n + m - 2 ≤ smallDavenport k G := sorry

end IsSplitMetacyclic

end Davenport

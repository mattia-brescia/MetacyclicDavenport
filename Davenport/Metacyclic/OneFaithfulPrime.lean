/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Metacyclic.Coordinate
public import Davenport.Metacyclic.Formula
public import Mathlib.GroupTheory.Complement
import Davenport.Frobenius.ShortExtraction
import Davenport.Invariants.Basic
import Davenport.Invariants.Cyclic
import Davenport.Metacyclic.LowerBound
import Davenport.Metacyclic.Quotients
import Davenport.Transfer.KernelReduction
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Order.CompletePartialOrder

/-!
# Faithful action on a subgroup of prime order

Let `G` be a group of type `(m, n, λ)`. This file covers `prop:kernel-reduction`,
`thm:one-faithful-prime` and `cor:short-constants`.

If `r ∣ n`, the quotient of `G` by the cyclic subgroup `⟨y^r⟩` has type `(m, r, λ)`, and a bound
`𝗌_{≤r} ≤ m + r - 1` for this quotient gives `𝗌_{≤n}(G) ≤ n + m - 1`. When `r = q` is a prime with
`ord_q(λ) = m`, the quotient is a Frobenius group `C_m ⋉ C_q` and the bound is
`thm:prime-kernel-short-extraction-general`. All the other assertions follow from
`𝗌_{≤n}(G) ≤ n + m - 1` and from the lower bound `eq:intro-lower`.

Every result is proved for an arbitrary group with `IsSplitMetacyclic m n lam x y`; the theorems of
the introduction, for the presented groups and for internal semidirect products, are special cases.

## Main statements

* `Davenport.IsSplitMetacyclic.sLE_le_of_dvd_right` and
  `Davenport.IsSplitMetacyclic.kernel_reduction` : `prop:kernel-reduction`.
* `Davenport.IsSplitMetacyclic.hasDisjoint_short_of_one_faithful_prime` and
  `Davenport.one_faithful_prime`, `Davenport.one_faithful_prime_internal` :
  `thm:one-faithful-prime`.
* `Davenport.IsSplitMetacyclic.fInv_eq_of_one_faithful_prime`,
  `Davenport.IsSplitMetacyclic.sLE_eq_of_one_faithful_prime` and `Davenport.short_constants` :
  `cor:short-constants`.
* `Davenport.davenportFormula_of_one_faithful_prime` : the formula for `𝖽ₖ` in the same case.
-/

@[expose] public section

namespace Davenport

/-! ### Elements of prime order of a cyclic group -/

/-- If `q ∣ ord(y)`, the elements `a ∈ ⟨y⟩` with `a ^ q = 1` belong to `⟨y^{ord(y)/q}⟩`. -/
theorem mem_zpowers_pow_div_of_pow_eq_one {G : Type*} [Group G] {y a : G} {q : ℕ} (hq : 0 < q)
    (hqy : q ∣ orderOf y) (ha : a ∈ Subgroup.zpowers y) (h1 : a ^ q = 1) :
    a ∈ Subgroup.zpowers (y ^ (orderOf y / q)) := by
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 ha
  have h2 : (orderOf y : ℤ) ∣ i * q :=
    orderOf_dvd_iff_zpow_eq_one.2 (by rw [zpow_mul, zpow_natCast, h1])
  obtain ⟨c, hc⟩ := hqy
  rw [hc, Nat.cast_mul, mul_comm i, mul_dvd_mul_iff_left (by exact_mod_cast hq.ne')] at h2
  obtain ⟨j, rfl⟩ := h2
  rw [hc, Nat.mul_div_cancel_left c hq, zpow_mul, zpow_natCast]
  exact Subgroup.zpow_mem_zpowers _ j

namespace IsSplitMetacyclic

variable {G : Type*} [Group G] {m n : ℕ} {lam : ℤ} {x y : G}

/-! ### Consequences of the bound `𝗌_{≤n}(G) ≤ n + m - 1` -/

/-- If `𝗌_{≤n}(G) ≤ n + m - 1`, then `𝖽ₖ(G) = kn + m - 2` for every `k ≥ 1`. -/
theorem smallDavenport_eq_of_sLE_le (h : IsSplitMetacyclic m n lam x y)
    (hs : sLE n G ≤ (n + m - 1 : ℕ)) {k : ℕ} (hk : 1 ≤ k) :
    smallDavenport k G = k * n + m - 2 :=
  le_antisymm (smallDavenport_le_of_sLE_le_add h.pos_left h.pos_right hk hs)
    (h.le_smallDavenport hk)

/-- If `𝗌_{≤n}(G) ≤ n + m - 1`, then `𝖽(G) + 1 = n + m - 1`. -/
theorem smallDavenport_one_add_one_eq_of_sLE_le (h : IsSplitMetacyclic m n lam x y)
    (hs : sLE n G ≤ (n + m - 1 : ℕ)) : smallDavenport 1 G + 1 = n + m - 1 := by
  have h1 := h.pos_left
  have h2 := h.pos_right
  rw [h.smallDavenport_eq_of_sLE_le hs le_rfl]
  omega

/-- If `𝗌_{≤n}(G) ≤ n + m - 1`, then equality holds. -/
theorem sLE_eq_of_sLE_le (h : IsSplitMetacyclic m n lam x y)
    (hs : sLE n G ≤ (n + m - 1 : ℕ)) : sLE n G = (n + m - 1 : ℕ) := by
  have := h.finite
  refine le_antisymm hs ?_
  rw [← h.smallDavenport_one_add_one_eq_of_sLE_le hs]
  exact smallDavenport_add_one_le_sLE n G

/-- If `𝗌_{≤n}(G) ≤ n + m - 1`, then `f(G) = n`. For the lower bound consider the sequence
`y^{[n+m-1]}`, whose product-one subsequences have length at least `n`. -/
theorem fInv_eq_of_sLE_le (h : IsSplitMetacyclic m n lam x y)
    (hs : sLE n G ≤ (n + m - 1 : ℕ)) : fInv G = n := by
  have h1 := h.smallDavenport_one_add_one_eq_of_sLE_le hs
  have hn : n ∈ {t : ℕ | 1 ≤ t ∧ ∀ S : Multiset G, S.card = smallDavenport 1 G + 1 →
      ∃ T ≤ S, IsProductOne T ∧ T.card ≤ t} :=
    ⟨h.pos_right, fun S hS => sLE_le_natCast_iff.1 hs S (hS.trans h1).ge⟩
  refine le_antisymm (Nat.sInf_le hn) (le_csInf ⟨n, hn⟩ ?_)
  rintro t ⟨-, ht⟩
  obtain ⟨T, hTS, hT, hcard⟩ := ht (Multiset.replicate (n + m - 1) y)
    (by rw [Multiset.card_replicate, h1])
  calc n = orderOf y := h.orderOf_y.symm
    _ ≤ T.card := orderOf_le_card_of_isProductOne hT fun a ha =>
      Multiset.eq_of_mem_replicate (Multiset.mem_of_le hTS ha)
    _ ≤ t := hcard

/-! ### Reduction to a quotient by a subgroup of the normal factor -/

/-- Since `x^m = 1`, the coordinate subgroup `⟨x^m, y^r⟩` is `⟨y^r⟩`. -/
theorem coordSubgroup_left_eq_zpowers (h : IsSplitMetacyclic m n lam x y) (r : ℕ) :
    coordSubgroup x y m r = Subgroup.zpowers (y ^ r) := by
  rw [coordSubgroup, ← h.orderOf_x, pow_orderOf_eq_one, Subgroup.closure_insert_one,
    Subgroup.zpowers_eq_closure]

/-- The main step of `prop:kernel-reduction`: if `r ∣ n` and `𝗌_{≤r}(G(m,r,λ)) ≤ m + r - 1`, then
`𝗌_{≤n}(G) ≤ n + m - 1` for every group `G` of type `(m, n, λ)`. -/
theorem sLE_le_of_dvd_right (h : IsSplitMetacyclic m n lam x y) {r : ℕ} (hr : r ∣ n)
    (hQ : sLE r (MetacyclicGroup m r lam) ≤ (m + r - 1 : ℕ)) : sLE n G ≤ (n + m - 1 : ℕ) := by
  have := h.finite
  have hr0 : 0 < r := Nat.pos_of_dvd_of_pos hr h.pos_right
  have hA := h.coordSubgroup_left_eq_zpowers r
  have hcyc : IsCyclic (coordSubgroup x y m r) := by
    rw [hA]
    infer_instance
  have hcard : Nat.card (coordSubgroup x y m r) * r = n := by
    rw [hA, Nat.card_zpowers, orderOf_pow_of_dvd hr0.ne' (h.orderOf_y ▸ hr), h.orderOf_y,
      Nat.div_mul_cancel hr]
  have hnormal : (coordSubgroup x y m r).Normal := h.normal_coordSubgroup dvd_rfl hr
    ((Int.natCast_dvd_natCast.2 hr).trans h.pow_modEq_one.symm.dvd)
  refine sLE_le_of_isCyclic_of_quotient (coordSubgroup x y m r) h.pos_left hr0 hcard ?_
  rwa [(h.quotient_type dvd_rfl hr).sLE_eq r]

/-- `prop:kernel-reduction`, for every group `G` of type `(m, n, λ)`: if `r ∣ n` and
`𝗌_{≤r}(G(m,r,λ)) ≤ m + r - 1`, then for every `k ≥ 1` every sequence over `G` of length at least
`kn + m - 1` contains `k` pairwise disjoint product-one subsequences, each of length at most `n`,
and `𝖽ₖ(G) = kn + m - 2`. -/
theorem kernel_reduction (h : IsSplitMetacyclic m n lam x y) {r : ℕ} (hr : r ∣ n)
    (hQ : sLE r (MetacyclicGroup m r lam) ≤ (m + r - 1 : ℕ)) {k : ℕ} (hk : 1 ≤ k) :
    (∀ S : Multiset G, k * n + m - 1 ≤ S.card →
      HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ n) k S) ∧
      smallDavenport k G = k * n + m - 2 :=
  have hs := h.sLE_le_of_dvd_right hr hQ
  ⟨fun _ hS => hasDisjoint_short_of_sLE_le_add h.pos_left hs hS,
    h.smallDavenport_eq_of_sLE_le hs hk⟩

/-! ### One faithful prime -/

/-- `thm:prime-kernel-short-extraction-general` by type: if `q` is prime and `ord_q(λ) = m`, then
`𝗌_{≤q}(G) ≤ q + m - 1` for every group `G` of type `(m, q, λ)`. -/
theorem sLE_le_of_prime {q : ℕ} (h : IsSplitMetacyclic m q lam x y) (hq : q.Prime)
    (hord : orderOf (lam : ZMod q) = m) : sLE q G ≤ (q + m - 1 : ℕ) := by
  obtain ⟨F, -⟩ := h.exists_frobeniusData hq hord
  exact F.sLE_le h.pos_left hq

variable {q : ℕ}

/-- `thm:one-faithful-prime` in the form `𝗌_{≤n}(G) ≤ n + m - 1`, for every group `G` of type
`(m, n, λ)` such that `ord_q(λ) = m` for some prime divisor `q` of `n`. -/
theorem sLE_le_of_one_faithful_prime (h : IsSplitMetacyclic m n lam x y) (hq : q.Prime)
    (hqn : q ∣ n) (hord : orderOf (lam : ZMod q) = m) : sLE n G ≤ (n + m - 1 : ℕ) := by
  refine h.sLE_le_of_dvd_right hqn ?_
  have hlam : lam ^ m ≡ 1 [ZMOD q] := h.pow_modEq_one.of_dvd (Int.natCast_dvd_natCast.2 hqn)
  rw [add_comm m q]
  exact (isSplitMetacyclic_metacyclicGroup h.pos_left hq.pos hlam).sLE_le_of_prime hq hord

/-- `thm:one-faithful-prime`, for every group `G` of type `(m, n, λ)`: if `ord_q(λ) = m` for some
prime divisor `q` of `n`, every sequence over `G` of length at least `kn + m - 1` contains `k`
pairwise disjoint product-one subsequences, each of length at most `n`. -/
theorem hasDisjoint_short_of_one_faithful_prime (h : IsSplitMetacyclic m n lam x y)
    (hq : q.Prime) (hqn : q ∣ n) (hord : orderOf (lam : ZMod q) = m) {k : ℕ} {S : Multiset G}
    (hS : k * n + m - 1 ≤ S.card) : HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ n) k S :=
  hasDisjoint_short_of_sLE_le_add h.pos_left (h.sLE_le_of_one_faithful_prime hq hqn hord) hS

/-- If `ord_q(λ) = m` for some prime divisor `q` of `n`, then `𝖽ₖ(G) = kn + m - 2` for every group
`G` of type `(m, n, λ)` and every `k ≥ 1`. -/
theorem smallDavenport_eq_of_one_faithful_prime (h : IsSplitMetacyclic m n lam x y)
    (hq : q.Prime) (hqn : q ∣ n) (hord : orderOf (lam : ZMod q) = m) {k : ℕ} (hk : 1 ≤ k) :
    smallDavenport k G = k * n + m - 2 :=
  h.smallDavenport_eq_of_sLE_le (h.sLE_le_of_one_faithful_prime hq hqn hord) hk

/-- `cor:short-constants`, for every group `G` of type `(m, n, λ)`: `𝗌_{≤n}(G) = n + m - 1`. -/
theorem sLE_eq_of_one_faithful_prime (h : IsSplitMetacyclic m n lam x y) (hq : q.Prime)
    (hqn : q ∣ n) (hord : orderOf (lam : ZMod q) = m) : sLE n G = (n + m - 1 : ℕ) :=
  h.sLE_eq_of_sLE_le (h.sLE_le_of_one_faithful_prime hq hqn hord)

/-- `cor:short-constants`, for every group `G` of type `(m, n, λ)`: `f(G) = n`. -/
theorem fInv_eq_of_one_faithful_prime (h : IsSplitMetacyclic m n lam x y) (hq : q.Prime)
    (hqn : q ∣ n) (hord : orderOf (lam : ZMod q) = m) : fInv G = n :=
  h.fInv_eq_of_sLE_le (h.sLE_le_of_one_faithful_prime hq hqn hord)

end IsSplitMetacyclic

/-! ### The statements of the introduction -/

/-- If `ord_q(λ) = m` for some prime divisor `q` of `n`, the formula `𝖽ₖ(G(m,n,λ)) = kn + m - 2`
holds for every `k ≥ 1`. -/
theorem davenportFormula_of_one_faithful_prime {m n : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hlam : lam ^ m ≡ 1 [ZMOD n]) {q : ℕ} (hq : q.Prime) (hqn : q ∣ n)
    (hord : orderOf (lam : ZMod q) = m) : DavenportFormula m n lam := fun _ hk =>
  (isSplitMetacyclic_metacyclicGroup hm hn hlam).smallDavenport_eq_of_one_faithful_prime
    hq hqn hord hk

-- the hypothesis `1 ≤ k` of the paper is not needed: for `k = 0` the statement is trivial
set_option linter.unusedVariables false in
/-- **Theorem 1.2** (`thm:one-faithful-prime`). If `ord_q(λ) = m` for some prime divisor `q` of `n`,
then every sequence over `G(m,n,λ)` of length at least `kn + m - 1` contains `k` pairwise disjoint
non-empty product-one subsequences, each of length at most `n`. -/
theorem one_faithful_prime {m n : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hlam : lam ^ m ≡ 1 [ZMOD n]) {q : ℕ} (hq : q.Prime) (hqn : q ∣ n)
    (hord : orderOf (lam : ZMod q) = m) {k : ℕ} (hk : 1 ≤ k)
    (S : Multiset (MetacyclicGroup m n lam)) (hS : k * n + m - 1 ≤ S.card) :
    HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ n) k S :=
  (isSplitMetacyclic_metacyclicGroup hm hn hlam).hasDisjoint_short_of_one_faithful_prime
    hq hqn hord hS

set_option linter.unusedVariables false in
/-- **Theorem 1.2**, in the language of internal semidirect products: `C` acts faithfully on some
subgroup `P` of prime order of `N`. -/
theorem one_faithful_prime_internal {G : Type*} [Group G] [Finite G] (N C : Subgroup G) [N.Normal]
    [IsCyclic N] [IsCyclic C] (hNC : N.IsComplement' C) (P : Subgroup G) (hPN : P ≤ N)
    (hP : (Nat.card P).Prime) (hfaithful : ∀ c ∈ C, (∀ a ∈ P, c⁻¹ * a * c = a) → c = 1)
    {k : ℕ} (hk : 1 ≤ k) (S : Multiset G) (hS : k * Nat.card N + Nat.card C - 1 ≤ S.card) :
    HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ Nat.card N) k S := by
  obtain ⟨x, y, lam, hy, hx, h⟩ := exists_isSplitMetacyclic N C hNC
  have hdvd : Nat.card P ∣ Nat.card N := Subgroup.card_dvd_of_le hPN
  -- `P` is contained in the subgroup `⟨y^{n/q}⟩` of order `q = |P|` of `N`
  have hPle : ∀ a ∈ P, a ∈ Subgroup.zpowers (y ^ (Nat.card N / Nat.card P)) := by
    intro a ha
    rw [← h.orderOf_y]
    refine mem_zpowers_pow_div_of_pow_eq_one hP.pos (h.orderOf_y ▸ hdvd) (hy ▸ hPN ha) ?_
    exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨a, ha⟩ : P)))
  have hord : orderOf (lam : ZMod (Nat.card P)) = Nat.card C :=
    h.orderOf_eq_of_faithful hdvd fun c hc hfix =>
      hfaithful c (hx ▸ hc) fun a ha => hfix a (hPle a ha)
  exact h.hasDisjoint_short_of_one_faithful_prime hP hdvd hord hS

/-- **Corollary 1.3** (`cor:short-constants`). Under the hypothesis of Theorem 1.2, `f(G) = n` and
`𝗌_{≤n}(G) = n + m - 1`. -/
theorem short_constants {m n : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hlam : lam ^ m ≡ 1 [ZMOD n]) {q : ℕ} (hq : q.Prime) (hqn : q ∣ n)
    (hord : orderOf (lam : ZMod q) = m) :
    fInv (MetacyclicGroup m n lam) = n ∧
      sLE n (MetacyclicGroup m n lam) = (n + m - 1 : ℕ) :=
  have h := isSplitMetacyclic_metacyclicGroup hm hn hlam
  ⟨h.fInv_eq_of_one_faithful_prime hq hqn hord, h.sLE_eq_of_one_faithful_prime hq hqn hord⟩

end Davenport

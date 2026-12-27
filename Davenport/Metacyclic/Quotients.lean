/-
Copyright (c) 2026 Mattia Brescia. Released under the Apache 2.0 license (see the file LICENSE).
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Frobenius.Defs
public import Davenport.Metacyclic.Coordinate
public import Davenport.Metacyclic.Presentation
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Group

/-!
# Coordinate subgroups and their quotients

This file covers the first two paragraphs of Section 3 of the paper. Let `G = NC` be a group of type
`(m, n, λ)`, with `N = ⟨y⟩` and `C = ⟨x⟩`, let `t ∣ m` and `s ∣ n`, and put `A = ⟨y^s⟩`,
`B = ⟨x^t⟩`. The coordinate subgroup `AB = ⟨x^t, y^s⟩` consists of the elements `xⁱ yʲ` with `t ∣ i`
and `s ∣ j`, and everything else follows from this description.

## Main statements

* `Davenport.IsSplitMetacyclic.zpow_mul_zpow_mem_coordSubgroup_iff` : `xⁱ yʲ ∈ ⟨x^t, y^s⟩` if and
  only if `t ∣ i` and `s ∣ j`.
* `Davenport.IsSplitMetacyclic.coordSubgroup_type` : `⟨x^t, y^s⟩` has type `(m/t, n/s, λ^t)`.
* `Davenport.IsSplitMetacyclic.normal_coordSubgroup_iff` : it is normal in `G` if and only if
  `s ∣ λ^t - 1`.
* `Davenport.IsSplitMetacyclic.quotient_type` : in this case the quotient has type `(t, s, λ)`.
* `Davenport.IsSplitMetacyclic.quotient_subgroupOf_type` : if `t ∣ t' ∣ m` and `s ∣ s' ∣ n`, the
  quotient of `⟨x^t, y^s⟩` by `⟨x^{t'}, y^{s'}⟩` has type `(t'/t, s'/s, λ^t)`.
* `Davenport.IsSplitMetacyclic.centralizer_zpowers_pow` : the centralizer of the subgroup of order
  `r` of `N` is `⟨x^d, y⟩`, where `d = ord_r(λ)`.
* `Davenport.IsSplitMetacyclic.mem_coordSubgroup_orderOf_iff` : the centralizer of `N/N^r` is the
  same subgroup.
* `Davenport.IsSplitMetacyclic.normal_coordSubgroup_iff_commutator_le` : `AB` is normal if and only
  if `[N, B] ≤ A`.
* `Davenport.IsSplitMetacyclic.exists_frobeniusData` and
  `Davenport.IsSplitMetacyclic.exists_frobeniusData_quotient` : the Frobenius groups `C_d ⋉ C_p`
  which occur as quotients of `G`.
-/

@[expose] public section

open scoped commutatorElement

namespace Davenport

/-! ### General facts -/

/-- The coordinate subgroup `⟨x^t, y^s⟩` is `⟨x^t⟩⟨y^s⟩`. -/
theorem coordSubgroup_eq_sup {G : Type*} [Group G] (x y : G) (t s : ℕ) :
    coordSubgroup x y t s = Subgroup.zpowers (x ^ t) ⊔ Subgroup.zpowers (y ^ s) := by
  rw [coordSubgroup, Subgroup.zpowers_eq_closure, Subgroup.zpowers_eq_closure,
    ← Subgroup.closure_union, Set.singleton_union]

/-- The image of a coordinate subgroup under a homomorphism. -/
theorem map_coordSubgroup {G H : Type*} [Group G] [Group H] (f : G →* H) (x y : G) (t s : ℕ) :
    (coordSubgroup x y t s).map f = coordSubgroup (f x) (f y) t s := by
  rw [coordSubgroup, MonoidHom.map_closure, Set.image_pair, map_pow, map_pow, coordSubgroup]

/-- Let `t ∣ t'` and `s ∣ s'`. Inside the group `H = ⟨x^t, y^s⟩`, the subgroup `⟨x^{t'}, y^{s'}⟩` is
the coordinate subgroup with parameters `t'/t` and `s'/s` with respect to the generators `x^t` and
`y^s` of `H`. -/
theorem coordSubgroup_subgroupOf {G : Type*} [Group G] (x y : G) {t s t' s' : ℕ} (ht : t ∣ t')
    (hs : s ∣ s') :
    (coordSubgroup x y t' s').subgroupOf (coordSubgroup x y t s) =
      coordSubgroup (⟨x ^ t, pow_left_mem_coordSubgroup x y t s⟩ : coordSubgroup x y t s)
        ⟨y ^ s, pow_right_mem_coordSubgroup x y t s⟩ (t' / t) (s' / s) := by
  have hle : coordSubgroup x y t' s' ≤ coordSubgroup x y t s := by
    obtain ⟨a, rfl⟩ := ht
    obtain ⟨b, rfl⟩ := hs
    rw [coordSubgroup, Subgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff,
      pow_mul, pow_mul]
    exact ⟨pow_mem (pow_left_mem_coordSubgroup x y t s) a,
      pow_mem (pow_right_mem_coordSubgroup x y t s) b⟩
  refine Subgroup.map_injective (Subgroup.subtype_injective _) ?_
  rw [Subgroup.map_subgroupOf_eq_of_le hle, map_coordSubgroup]
  change Subgroup.closure {x ^ t', y ^ s'} =
    Subgroup.closure {(x ^ t) ^ (t' / t), (y ^ s) ^ (s' / s)}
  rw [← pow_mul, ← pow_mul, Nat.mul_div_cancel' ht, Nat.mul_div_cancel' hs]

/-- An element centralizes the cyclic subgroup `⟨z⟩` if and only if it commutes with `z`. -/
theorem mem_centralizer_zpowers_iff {G : Type*} [Group G] {g z : G} :
    g ∈ Subgroup.centralizer (Subgroup.zpowers z : Set G) ↔ Commute g z := by
  rw [Subgroup.mem_centralizer_iff]
  refine ⟨fun h => (h z (Subgroup.mem_zpowers z)).symm, ?_⟩
  rintro h _ ⟨k, rfl⟩
  exact (h.zpow_right k).symm

namespace IsSplitMetacyclic

variable {G : Type*} [Group G] {m n : ℕ} {lam : ℤ} {x y : G}

/-! ### The elements of a coordinate subgroup -/

/-- The elements of `⟨x^t, y^s⟩` are those of the form `x^{ti} y^{sj}`. -/
theorem mem_coordSubgroup_iff (h : IsSplitMetacyclic m n lam x y) {t s : ℕ} {g : G} :
    g ∈ coordSubgroup x y t s ↔ ∃ i j : ℤ, x ^ (t * i) * y ^ (s * j) = g := by
  have := h.normal_zpowers_pow_y s
  rw [coordSubgroup_eq_sup, Subgroup.mem_sup_of_normal_right]
  simp only [zpow_mul, zpow_natCast, Subgroup.mem_zpowers_iff, exists_exists_eq_and]

section Mem

variable (h : IsSplitMetacyclic m n lam x y) {t s : ℕ} (ht : t ∣ m) (hs : s ∣ n)
include h ht hs

/-- For `t ∣ m` and `s ∣ n`, the element `xⁱ yʲ` belongs to `⟨x^t, y^s⟩` if and only if `t ∣ i` and
`s ∣ j`. -/
theorem zpow_mul_zpow_mem_coordSubgroup_iff {i j : ℤ} :
    x ^ i * y ^ j ∈ coordSubgroup x y t s ↔ (t : ℤ) ∣ i ∧ (s : ℤ) ∣ j := by
  rw [h.mem_coordSubgroup_iff]
  constructor
  · rintro ⟨i', j', hij⟩
    rw [h.zpow_mul_zpow_eq_iff] at hij
    exact ⟨(Int.dvd_iff_dvd_of_dvd_sub ((Int.natCast_dvd_natCast.2 ht).trans hij.1.dvd)).2
      (dvd_mul_right _ _), (Int.dvd_iff_dvd_of_dvd_sub
        ((Int.natCast_dvd_natCast.2 hs).trans hij.2.dvd)).2 (dvd_mul_right _ _)⟩
  · rintro ⟨⟨i', rfl⟩, j', rfl⟩
    exact ⟨i', j', rfl⟩

theorem pow_mul_zpow_mem_coordSubgroup_iff {i : ℕ} {j : ℤ} :
    x ^ i * y ^ j ∈ coordSubgroup x y t s ↔ t ∣ i ∧ (s : ℤ) ∣ j := by
  rw [← zpow_natCast x i, h.zpow_mul_zpow_mem_coordSubgroup_iff ht hs, Int.natCast_dvd_natCast]

theorem zpow_x_mem_coordSubgroup_iff {i : ℤ} : x ^ i ∈ coordSubgroup x y t s ↔ (t : ℤ) ∣ i := by
  simpa using h.zpow_mul_zpow_mem_coordSubgroup_iff ht hs (i := i) (j := 0)

theorem zpow_y_mem_coordSubgroup_iff {j : ℤ} : y ^ j ∈ coordSubgroup x y t s ↔ (s : ℤ) ∣ j := by
  simpa using h.zpow_mul_zpow_mem_coordSubgroup_iff ht hs (i := 0) (j := j)

end Mem

/-- `⟨x, y⟩ = G`. -/
theorem coordSubgroup_one_one (h : IsSplitMetacyclic m n lam x y) : coordSubgroup x y 1 1 = ⊤ := by
  rw [coordSubgroup, pow_one, pow_one, h.closure_eq_top]

/-- `⟨x^m, y^s⟩ = ⟨y^s⟩`. -/
theorem coordSubgroup_left (h : IsSplitMetacyclic m n lam x y) (s : ℕ) :
    coordSubgroup x y m s = Subgroup.zpowers (y ^ s) := by
  rw [coordSubgroup_eq_sup, h.pow_x, Subgroup.zpowers_one_eq_bot, bot_sup_eq]

/-! ### The type of a coordinate subgroup -/

/-- The coordinate subgroup `⟨x^t, y^s⟩` has type `(m/t, n/s, λ^t)`. -/
theorem coordSubgroup_type (h : IsSplitMetacyclic m n lam x y) {t s : ℕ} (ht : t ∣ m)
    (hs : s ∣ n) :
    IsSplitMetacyclic (m / t) (n / s) (lam ^ t)
      (⟨x ^ t, pow_left_mem_coordSubgroup x y t s⟩ : coordSubgroup x y t s)
      ⟨y ^ s, pow_right_mem_coordSubgroup x y t s⟩ := by
  have ht0 : 0 < t := Nat.pos_of_dvd_of_pos ht h.pos_left
  have hs0 : 0 < s := Nat.pos_of_dvd_of_pos hs h.pos_right
  refine .of_closure_eq_top (Nat.div_pos (Nat.le_of_dvd h.pos_left ht) ht0)
    (Nat.div_pos (Nat.le_of_dvd h.pos_right hs) hs0) ?_ ?_ ?_ ?_ ?_
  · rw [Subgroup.orderOf_mk, orderOf_pow_of_dvd ht0.ne' (h.orderOf_x.symm ▸ ht), h.orderOf_x]
  · rw [Subgroup.orderOf_mk, orderOf_pow_of_dvd hs0.ne' (h.orderOf_y.symm ▸ hs), h.orderOf_y]
  · refine Subtype.ext ?_
    change (x ^ t)⁻¹ * y ^ s * x ^ t = (y ^ s) ^ (lam ^ t)
    rw [← zpow_natCast y s, h.conj_zpow_y, zpow_mul]
  · intro i j hij
    refine Subtype.ext ?_
    replace hij : (y ^ s) ^ j = (x ^ t) ^ i := congrArg Subtype.val hij
    change (x ^ t) ^ i = 1
    have h1 : (x ^ t) ^ i ∈ Subgroup.zpowers y ⊓ Subgroup.zpowers x :=
      ⟨hij ▸ Subgroup.zpow_mem _ (Subgroup.npow_mem_zpowers _ _) _,
        Subgroup.zpow_mem _ (Subgroup.npow_mem_zpowers _ _) _⟩
    rwa [h.inf_eq_bot, Subgroup.mem_bot] at h1
  · refine Eq.trans ?_ (Subgroup.closure_closure_coe_preimage (k := {x ^ t, y ^ s}))
    refine congrArg _ (Set.ext fun g => ?_)
    rw [Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff, Subtype.ext_iff]
    exact Iff.rfl

/-- `|⟨x^t, y^s⟩| = (m/t)(n/s)`. -/
theorem natCard_coordSubgroup (h : IsSplitMetacyclic m n lam x y) {t s : ℕ} (ht : t ∣ m)
    (hs : s ∣ n) : Nat.card (coordSubgroup x y t s) = m / t * (n / s) :=
  (h.coordSubgroup_type ht hs).natCard_eq

/-! ### Normal coordinate subgroups and their quotients -/

/-- `⟨x^t, y^s⟩` is normal if `s ∣ λ^t - 1`. -/
theorem normal_coordSubgroup (h : IsSplitMetacyclic m n lam x y) {t s : ℕ} (ht : t ∣ m)
    (hs : s ∣ n) (hts : (s : ℤ) ∣ lam ^ t - 1) : (coordSubgroup x y t s).Normal := by
  refine ⟨fun a ha g => ?_⟩
  obtain ⟨i, j, hij⟩ := h.exists_pow_mul_zpow_eq g⁻¹
  obtain ⟨u, v, rfl⟩ := h.exists_pow_mul_zpow_eq a
  rw [h.pow_mul_zpow_mem_coordSubgroup_iff ht hs] at ha
  obtain ⟨⟨u, rfl⟩, hv⟩ := ha
  -- `g a g⁻¹ = x^{tu} y^c`, where `s ∣ c`
  have h1 : g * (x ^ (t * u) * y ^ v) * g⁻¹ =
      x ^ (t * u) * y ^ (v * lam ^ i - j * (lam ^ (t * u) - 1)) := by
    rw [← inv_inv g, inv_inv g⁻¹, mul_assoc, inv_mul_eq_iff_eq_mul, ← hij, h.mul_normalForm,
      h.mul_normalForm, add_comm i]
    congr 2
    ring
  rw [h1, h.pow_mul_zpow_mem_coordSubgroup_iff ht hs]
  refine ⟨dvd_mul_right t u, dvd_sub (hv.mul_right _) (Dvd.dvd.mul_left ?_ _)⟩
  rw [pow_mul]
  exact hts.trans (sub_one_dvd_pow_sub_one _ u)

/-- For `t ∣ m` and `s ∣ n`, the subgroup `⟨x^t, y^s⟩` is normal if and only if `s ∣ λ^t - 1`. -/
theorem normal_coordSubgroup_iff (h : IsSplitMetacyclic m n lam x y) {t s : ℕ} (ht : t ∣ m)
    (hs : s ∣ n) : (coordSubgroup x y t s).Normal ↔ (s : ℤ) ∣ lam ^ t - 1 := by
  refine ⟨fun hN => ?_, h.normal_coordSubgroup ht hs⟩
  have h1 : y⁻¹ * x ^ t * y = x ^ t * y ^ (-1 * lam ^ t + 1) := by
    rw [← zpow_neg_one, h.zpow_y_mul_pow_x, mul_assoc, zpow_add_one]
  have h2 := hN.conj_mem' _ (pow_left_mem_coordSubgroup x y t s) y
  rw [h1, h.pow_mul_zpow_mem_coordSubgroup_iff ht hs] at h2
  rw [← dvd_neg]
  convert h2.2 using 1
  ring

/-- The quotient by the normal coordinate subgroup `⟨x^t, y^s⟩` has type `(t, s, λ)`. -/
theorem quotient_type (h : IsSplitMetacyclic m n lam x y) {t s : ℕ} (ht : t ∣ m) (hs : s ∣ n)
    [(coordSubgroup x y t s).Normal] :
    IsSplitMetacyclic t s lam (QuotientGroup.mk' (coordSubgroup x y t s) x)
      (QuotientGroup.mk' (coordSubgroup x y t s) y) := by
  set π := QuotientGroup.mk' (coordSubgroup x y t s) with hπ
  have hx : ∀ i : ℤ, π x ^ i = 1 ↔ (t : ℤ) ∣ i := fun i => by
    rw [← map_zpow, hπ, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
      h.zpow_x_mem_coordSubgroup_iff ht hs]
  have hy : ∀ j : ℤ, π y ^ j = 1 ↔ (s : ℤ) ∣ j := fun j => by
    rw [← map_zpow, hπ, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
      h.zpow_y_mem_coordSubgroup_iff ht hs]
  refine .of_closure_eq_top (Nat.pos_of_dvd_of_pos ht h.pos_left)
    (Nat.pos_of_dvd_of_pos hs h.pos_right) ?_ ?_ ?_ ?_ ?_
  · refine Nat.dvd_right_iff_eq.1 fun i => ?_
    rw [orderOf_dvd_iff_pow_eq_one, ← zpow_natCast, hx, Int.natCast_dvd_natCast]
  · refine Nat.dvd_right_iff_eq.1 fun j => ?_
    rw [orderOf_dvd_iff_pow_eq_one, ← zpow_natCast, hy, Int.natCast_dvd_natCast]
  · rw [← map_inv, ← map_mul, ← map_mul, h.conj_y, map_zpow]
  · intro i j hij
    have h1 : x ^ (-i) * y ^ j ∈ coordSubgroup x y t s := by
      rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, ← hπ, map_mul, map_zpow, map_zpow,
        hij, zpow_neg, inv_mul_cancel]
    rw [h.zpow_mul_zpow_mem_coordSubgroup_iff ht hs, dvd_neg] at h1
    exact (hx i).2 h1.1
  · have h1 := congrArg (Subgroup.map π) h.closure_eq_top
    rwa [MonoidHom.map_closure, Set.image_pair, Subgroup.map_top_of_surjective _
      (QuotientGroup.mk'_surjective _)] at h1

/-- `quotient_type` for a normal subgroup `K` which is only known to be equal to `⟨x^t, y^s⟩`. -/
theorem quotient_type_of_eq (h : IsSplitMetacyclic m n lam x y) {t s : ℕ} (ht : t ∣ m) (hs : s ∣ n)
    {K : Subgroup G} [K.Normal] (hK : K = coordSubgroup x y t s) :
    IsSplitMetacyclic t s lam (QuotientGroup.mk' K x) (QuotientGroup.mk' K y) := by
  subst hK
  exact h.quotient_type ht hs

/-- The quotient of a coordinate subgroup by a smaller one: let `t ∣ t' ∣ m` and `s ∣ s' ∣ n`, and
suppose that `K = ⟨x^{t'}, y^{s'}⟩` is normal in `H = ⟨x^t, y^s⟩`. Then `H/K` has type
`(t'/t, s'/s, λ^t)`. -/
theorem quotient_subgroupOf_type (h : IsSplitMetacyclic m n lam x y) {t s t' s' : ℕ} (ht : t ∣ t')
    (ht' : t' ∣ m) (hs : s ∣ s') (hs' : s' ∣ n)
    [((coordSubgroup x y t' s').subgroupOf (coordSubgroup x y t s)).Normal] :
    IsSplitMetacyclic (t' / t) (s' / s) (lam ^ t)
      (QuotientGroup.mk' ((coordSubgroup x y t' s').subgroupOf (coordSubgroup x y t s))
        ⟨x ^ t, pow_left_mem_coordSubgroup x y t s⟩)
      (QuotientGroup.mk' ((coordSubgroup x y t' s').subgroupOf (coordSubgroup x y t s))
        ⟨y ^ s, pow_right_mem_coordSubgroup x y t s⟩) :=
  (h.coordSubgroup_type (ht.trans ht') (hs.trans hs')).quotient_type_of_eq
    (Nat.div_dvd_div ht ht') (Nat.div_dvd_div hs hs') (coordSubgroup_subgroupOf x y ht hs)

/-! ### Centralizers and commutators with `⟨y⟩` -/

/-- The centralizer of the subgroup `⟨y^{n/r}⟩` of order `r` is `⟨x^d, y⟩`, `d = ord_r(λ)`. -/
theorem centralizer_zpowers_pow (h : IsSplitMetacyclic m n lam x y) {r : ℕ} (hr : r ∣ n) :
    Subgroup.centralizer (Subgroup.zpowers (y ^ (n / r)) : Set G) =
      coordSubgroup x y (orderOf (lam : ZMod r)) 1 := by
  ext g
  obtain ⟨i, j, rfl⟩ := h.exists_pow_mul_zpow_eq g
  have hy : Commute (y ^ j) (y ^ (n / r)) :=
    ((Commute.refl y).zpow_left j).pow_right (n / r)
  rw [mem_centralizer_zpowers_iff, h.pow_mul_zpow_mem_coordSubgroup_iff (h.orderOf_lam_dvd hr)
    (one_dvd n), ← h.commute_pow_pow_div_iff hr]
  refine ⟨fun hij => ⟨?_, by simp⟩, fun hi => hi.1.mul_left hy⟩
  simpa using hij.mul_left hy.inv_left

/-- `y^l ∈ ⟨y^s⟩` if and only if `s ∣ l`, for `s ∣ n`. -/
theorem zpow_y_mem_zpowers_iff (h : IsSplitMetacyclic m n lam x y) {s : ℕ} (hs : s ∣ n) {l : ℤ} :
    y ^ l ∈ Subgroup.zpowers (y ^ s) ↔ (s : ℤ) ∣ l := by
  rw [← h.coordSubgroup_left s]
  exact h.zpow_y_mem_coordSubgroup_iff dvd_rfl hs

/-- The centralizer of `N/N^r`, where `N = ⟨y⟩` and `r ∣ n`, is `⟨x^d, y⟩`, with `d = ord_r(λ)`: an
element `g` belongs to this subgroup if and only if `a^g ≡ a (mod N^r)` for every `a ∈ N`. For `r`
prime it is the subgroup `L_r = C_G(N/N^r)` of Sections 3 and 8 of the paper; by
`centralizer_zpowers_pow`, it is also the centralizer of the subgroup of order `r` of `N`. -/
theorem mem_coordSubgroup_orderOf_iff (h : IsSplitMetacyclic m n lam x y) {r : ℕ} (hr : r ∣ n)
    {g : G} : g ∈ coordSubgroup x y (orderOf (lam : ZMod r)) 1 ↔
      ∀ a ∈ Subgroup.zpowers y, g⁻¹ * a * g * a⁻¹ ∈ Subgroup.zpowers (y ^ r) := by
  obtain ⟨i, j, rfl⟩ := h.exists_pow_mul_zpow_eq g
  have hconj : ∀ k : ℤ, (x ^ i * y ^ j)⁻¹ * y ^ k * (x ^ i * y ^ j) * (y ^ k)⁻¹ =
      y ^ (k * (lam ^ i - 1)) := by
    intro k
    calc _ = (y ^ j)⁻¹ * ((x ^ i)⁻¹ * y ^ k * x ^ i) * y ^ j * (y ^ k)⁻¹ := by group
      _ = _ := by rw [h.conj_zpow_y i k]; group
  rw [h.pow_mul_zpow_mem_coordSubgroup_iff (h.orderOf_lam_dvd hr) (one_dvd n)]
  constructor
  · rintro ⟨h1, -⟩ _ ⟨k, rfl⟩
    change (x ^ i * y ^ j)⁻¹ * y ^ k * (x ^ i * y ^ j) * (y ^ k)⁻¹ ∈ _
    rw [hconj, h.zpow_y_mem_zpowers_iff hr]
    exact (natCast_dvd_pow_sub_one_iff.2 h1).mul_left k
  · intro H
    have h1 := H (y ^ (1 : ℤ)) ⟨1, rfl⟩
    rw [hconj, h.zpow_y_mem_zpowers_iff hr, one_mul, natCast_dvd_pow_sub_one_iff] at h1
    exact ⟨h1, by simp⟩

/-- `N^s (C ∩ L) = ⟨x^d, y^s⟩` for `L = ⟨x^d, y⟩`, `N = ⟨y⟩`, `C = ⟨x⟩` and `d ∣ m`. In the notation
of the paper, for `d = ord_p(λ)` the case `s = 1` is `L_p = N(C ∩ L_p)`, and the case `s = p` says
that the subgroup `W = N^p D` of `cl:lem:centralizer` is `⟨x^d, y^p⟩`. -/
theorem zpowers_sup_inf_coordSubgroup (h : IsSplitMetacyclic m n lam x y) {d : ℕ} (hd : d ∣ m)
    (s : ℕ) : Subgroup.zpowers (y ^ s) ⊔ (Subgroup.zpowers x ⊓ coordSubgroup x y d 1) =
      coordSubgroup x y d s := by
  have h1 : Subgroup.zpowers x ⊓ coordSubgroup x y d 1 = Subgroup.zpowers (x ^ d) := by
    apply le_antisymm
    · rintro _ ⟨⟨i, rfl⟩, hi⟩
      obtain ⟨j, rfl⟩ := (h.zpow_x_mem_coordSubgroup_iff hd (one_dvd n)).1 hi
      exact ⟨j, by simp [zpow_mul]⟩
    · rw [Subgroup.zpowers_le]
      exact ⟨Subgroup.pow_mem _ (Subgroup.mem_zpowers x) d, pow_left_mem_coordSubgroup x y d 1⟩
  rw [h1, coordSubgroup_eq_sup, sup_comm]

/-- Let `N = ⟨y⟩` and `s ∣ n`. Then `[N, ⟨x^t⟩] ≤ N^s` if and only if `s ∣ λ^t - 1`. -/
theorem commutator_le_iff (h : IsSplitMetacyclic m n lam x y) {t s : ℕ} (hs : s ∣ n) :
    ⁅Subgroup.zpowers y, Subgroup.zpowers (x ^ t)⁆ ≤ Subgroup.zpowers (y ^ s) ↔
      (s : ℤ) ∣ lam ^ t - 1 := by
  have : Finite G := h.finite
  have hcomm : ∀ (j : ℤ) (i : ℕ), ⁅y ^ j, (x ^ i)⁻¹⁆ = y ^ (j * (1 - lam ^ i)) := by
    intro j i
    rw [commutatorElement_def]
    calc y ^ j * (x ^ i)⁻¹ * (y ^ j)⁻¹ * ((x ^ i)⁻¹)⁻¹
        = y ^ j * ((x ^ i)⁻¹ * y ^ (-j) * x ^ i) := by group
      _ = _ := by rw [h.conj_zpow_y i (-j)]; group
  rw [Subgroup.commutator_le]
  constructor
  · intro H
    have h1 := H (y ^ (1 : ℤ)) ⟨1, rfl⟩ (x ^ t)⁻¹ (inv_mem (Subgroup.mem_zpowers _))
    rw [hcomm, h.zpow_y_mem_zpowers_iff hs, one_mul] at h1
    simpa using (dvd_neg.2 h1)
  · rintro hd _ ⟨j, rfl⟩ g hg
    obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.2 (inv_mem hg)
    have h3 : g = (x ^ (t * k))⁻¹ := by rw [pow_mul]; exact (inv_eq_iff_eq_inv.1 hk.symm)
    change ⁅y ^ j, g⁆ ∈ _
    rw [h3, hcomm, h.zpow_y_mem_zpowers_iff hs, pow_mul]
    refine Dvd.dvd.mul_left ?_ j
    simpa using dvd_neg.2 (hd.trans (sub_one_dvd_pow_sub_one _ k))

/-- The criterion of Section 3 of the paper: for `A = ⟨y^s⟩ ≤ N` and `B = ⟨x^t⟩ ≤ C`, the subgroup
`AB` is normal in `G` if and only if `[N, B] ≤ A`. -/
theorem normal_coordSubgroup_iff_commutator_le (h : IsSplitMetacyclic m n lam x y) {t s : ℕ}
    (ht : t ∣ m) (hs : s ∣ n) : (coordSubgroup x y t s).Normal ↔
      ⁅Subgroup.zpowers y, Subgroup.zpowers (x ^ t)⁆ ≤ Subgroup.zpowers (y ^ s) :=
  (h.normal_coordSubgroup_iff ht hs).trans (h.commutator_le_iff hs).symm

/-! ### Frobenius groups -/

/-- The structure of Frobenius group with kernel `⟨y⟩` of a group of type `(d, p, λ)`, where `p` is
prime and `ord_p(λ) = d`. -/
noncomputable def frobeniusData {d p : ℕ} (h : IsSplitMetacyclic d p lam x y) (hp : p.Prime)
    (hd : orderOf (lam : ZMod p) = d) : FrobeniusData G d p where
  cls := h.cls
  cls_surjective := h.cls_surjective
  card_ker := by rw [h.ker_cls, Nat.card_zpowers, h.orderOf_y]
  mem_ker_of_commute := by
    intro a ha ha1 g hg
    rw [h.ker_cls] at ha
    obtain ⟨k, rfl⟩ := ha
    obtain ⟨i, j, rfl⟩ := h.exists_pow_mul_zpow_eq g
    change y ^ k ≠ 1 at ha1
    change Commute (x ^ i * y ^ j) (y ^ k) at hg
    -- `xⁱ` commutes with `y^k ≠ 1`, and therefore `d ∣ i`
    have h1 : Commute (x ^ i) (y ^ k) := by
      simpa using hg.mul_left (((Commute.refl y).zpow_left j).zpow_right k).inv_left
    rw [h.commute_pow_zpow_iff] at h1
    rcases (Nat.prime_iff_prime_int.1 hp).dvd_or_dvd h1 with h2 | h2
    · exact absurd (h.zpow_y_eq_one_iff.2 h2) ha1
    · rw [natCast_dvd_pow_sub_one_iff, hd] at h2
      rw [← zpow_natCast, MonoidHom.mem_ker, h.cls_zpow_mul_zpow_eq_one_iff]
      exact Int.natCast_dvd_natCast.2 h2

/-- A group of type `(d, p, λ)`, with `p` prime and `ord_p(λ) = d`, is a Frobenius group with kernel
`⟨y⟩`. -/
theorem exists_frobeniusData {d p : ℕ} (h : IsSplitMetacyclic d p lam x y) (hp : p.Prime)
    (hd : orderOf (lam : ZMod p) = d) :
    ∃ F : FrobeniusData G d p, F.N = Subgroup.zpowers y :=
  ⟨h.frobeniusData hp hd, h.ker_cls⟩

/-- For a prime divisor `p` of `n` and `d = ord_p(λ)`, the quotient by `W = ⟨x^d, y^p⟩` is a
Frobenius group `C_d ⋉ C_p` whose kernel is `L/W`, where `L = ⟨x^d, y⟩`. -/
theorem exists_frobeniusData_quotient (h : IsSplitMetacyclic m n lam x y) {p d : ℕ} (hp : p.Prime)
    (hpn : p ∣ n) (hd : orderOf (lam : ZMod p) = d) [(coordSubgroup x y d p).Normal] :
    ∃ F : FrobeniusData (G ⧸ coordSubgroup x y d p) d p,
      F.N.comap (QuotientGroup.mk' (coordSubgroup x y d p)) = coordSubgroup x y d 1 := by
  have hdm : d ∣ m := hd ▸ h.orderOf_lam_dvd hpn
  have hQ := h.quotient_type hdm hpn
  refine ⟨hQ.frobeniusData hp hd, ?_⟩
  ext g
  obtain ⟨i, j, rfl⟩ := h.exists_pow_mul_zpow_eq g
  rw [h.pow_mul_zpow_mem_coordSubgroup_iff hdm (one_dvd n), Subgroup.mem_comap, MonoidHom.mem_ker,
    ← zpow_natCast, map_mul, map_zpow, map_zpow]
  refine (hQ.cls_zpow_mul_zpow_eq_one_iff).trans ?_
  simp [Int.natCast_dvd_natCast]

end IsSplitMetacyclic

end Davenport

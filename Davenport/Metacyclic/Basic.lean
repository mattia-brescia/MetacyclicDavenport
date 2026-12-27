/-
Copyright (c) 2026 Mattia Brescia. Released under the Apache 2.0 license (see the file LICENSE).
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Metacyclic.Defs
public import Mathlib.GroupTheory.Complement
import Mathlib.Algebra.Torsor.Defs
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Group

/-!
# Basic theory of split metacyclic groups

A group `G` with `IsSplitMetacyclic m n lam x y` is said to have *type* `(m, n, λ)`. This file
collects the elementary facts about such a group `G = NC`, where `N = ⟨y⟩` and `C = ⟨x⟩`, which the
paper uses freely from the introduction on. Every element of `G` can be written as `xⁱ yʲ`, where
`i` is unique modulo `m` and `j` is unique modulo `n`, and
`xⁱ yʲ · x^{i'} y^{j'} = x^{i+i'} y^{jλ^{i'}+j'}`.

## Main statements

* `Davenport.IsSplitMetacyclic.of_closure_eq_top` : a convenient constructor.
* `Davenport.IsSplitMetacyclic.conj_zpow_y` : `x⁻ⁱ yʲ xⁱ = y^{jλⁱ}`.
* `Davenport.IsSplitMetacyclic.normal_zpowers_zpow_y` : every subgroup `⟨y^k⟩` is normal in `G`.
* `Davenport.IsSplitMetacyclic.exists_pow_mul_zpow_eq` and
  `Davenport.IsSplitMetacyclic.zpow_mul_zpow_eq_iff` : existence and uniqueness of the normal form.
* `Davenport.IsSplitMetacyclic.finite`, `Davenport.IsSplitMetacyclic.natCard_eq` : `|G| = mn`.
* `Davenport.IsSplitMetacyclic.pow_modEq_one` : `λ^m ≡ 1 (mod n)`.
* `Davenport.IsSplitMetacyclic.congr_lam` : only the class of `λ` modulo `n` matters.
* `Davenport.IsSplitMetacyclic.eq_zpowers_pow_div_of_le` : the subgroups of `N` are the subgroups
  `⟨y^{n/r}⟩`, with `r ∣ n`.
* `Davenport.IsSplitMetacyclic.commute_pow_pow_div_iff` : for `r ∣ n`, the element `xⁱ` centralizes
  the subgroup `⟨y^{n/r}⟩` of order `r` if and only if `ord_r(λ) ∣ i`.
* `Davenport.IsSplitMetacyclic.orderOf_eq_of_faithful` : if `C` acts faithfully on `⟨y^{n/r}⟩`, then
  `ord_r(λ) = m`.
* `Davenport.IsSplitMetacyclic.faithful_iff` : `C` acts faithfully on `N` if and only if
  `ord_n(λ) = m`.
* `Davenport.exists_isSplitMetacyclic` : the internal semidirect products of cyclic groups are split
  metacyclic.
-/

@[expose] public section

namespace Davenport

/-! ### Two general facts -/

/-- `r ∣ λⁱ - 1` if and only if `ord_r(λ) ∣ i`. -/
theorem natCast_dvd_pow_sub_one_iff {r : ℕ} {lam : ℤ} {i : ℕ} :
    (r : ℤ) ∣ lam ^ i - 1 ↔ orderOf (lam : ZMod r) ∣ i := by
  rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, orderOf_dvd_iff_pow_eq_one, Int.cast_one, Int.cast_pow,
    eq_comm]

/-- If `x⁻¹ y x = y^λ`, then `x⁻ⁱ yʲ xⁱ = y^{jλⁱ}`. -/
theorem inv_pow_mul_zpow_mul_pow_of_conj {G : Type*} [Group G] {x y : G} {lam : ℤ}
    (hxy : x⁻¹ * y * x = y ^ lam) (i : ℕ) (j : ℤ) :
    (x ^ i)⁻¹ * y ^ j * x ^ i = y ^ (j * lam ^ i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 : ∀ k : ℤ, x⁻¹ * y ^ k * x = y ^ (lam * k) := fun k => by
      have h2 := conj_zpow (i := k) (a := x⁻¹) (b := y)
      rw [inv_inv, hxy] at h2
      rw [← h2, zpow_mul]
    calc (x ^ (i + 1))⁻¹ * y ^ j * x ^ (i + 1)
        = x⁻¹ * ((x ^ i)⁻¹ * y ^ j * x ^ i) * x := by rw [pow_succ]; group
      _ = y ^ (j * lam ^ (i + 1)) := by rw [ih, h1]; congr 1; ring

namespace IsSplitMetacyclic

variable {G : Type*} [Group G] {m n : ℕ} {lam : ℤ} {x y : G}

/-- A way to construct split metacyclic groups: it is enough to check that a power of `y` which is
also a power of `x` is trivial, and that `x` and `y` generate the group. -/
theorem of_closure_eq_top (hm : 0 < m) (hn : 0 < n) (hx : orderOf x = m) (hy : orderOf y = n)
    (hxy : x⁻¹ * y * x = y ^ lam) (hinf : ∀ i j : ℤ, y ^ j = x ^ i → x ^ i = 1)
    (hcl : Subgroup.closure {x, y} = ⊤) : IsSplitMetacyclic m n lam x y where
  pos_left := hm
  pos_right := hn
  orderOf_x := hx
  orderOf_y := hy
  conj_y := hxy
  inf_eq_bot := by
    rw [eq_bot_iff]
    rintro _ ⟨⟨j, rfl⟩, i, hi⟩
    exact Subgroup.mem_bot.2 (hi.symm.trans (hinf i j hi.symm))
  sup_eq_top := by
    rw [sup_comm, Subgroup.zpowers_eq_closure, Subgroup.zpowers_eq_closure,
      ← Subgroup.closure_union, Set.singleton_union, hcl]

section

variable (h : IsSplitMetacyclic m n lam x y)
include h

/-- `x` and `y` generate `G`. -/
theorem closure_eq_top : Subgroup.closure {x, y} = ⊤ := by
  rw [← h.sup_eq_top, sup_comm, Subgroup.zpowers_eq_closure, Subgroup.zpowers_eq_closure,
    ← Subgroup.closure_union, Set.singleton_union]

theorem pow_x : x ^ m = 1 := by rw [← h.orderOf_x, pow_orderOf_eq_one]

theorem pow_y : y ^ n = 1 := by rw [← h.orderOf_y, pow_orderOf_eq_one]

theorem zpow_x_eq_one_iff {i : ℤ} : x ^ i = 1 ↔ (m : ℤ) ∣ i := by
  rw [← h.orderOf_x, orderOf_dvd_iff_zpow_eq_one]

theorem zpow_y_eq_one_iff {j : ℤ} : y ^ j = 1 ↔ (n : ℤ) ∣ j := by
  rw [← h.orderOf_y, orderOf_dvd_iff_zpow_eq_one]

theorem zpow_x_eq_zpow_iff {i i' : ℤ} : x ^ i = x ^ i' ↔ i ≡ i' [ZMOD m] := by
  rw [zpow_eq_zpow_iff_modEq, h.orderOf_x]

theorem zpow_y_eq_zpow_iff {j j' : ℤ} : y ^ j = y ^ j' ↔ j ≡ j' [ZMOD n] := by
  rw [zpow_eq_zpow_iff_modEq, h.orderOf_y]

/-! ### The commutation rule -/

/-- `x⁻ⁱ yʲ xⁱ = y^{jλⁱ}`. -/
theorem conj_zpow_y (i : ℕ) (j : ℤ) : (x ^ i)⁻¹ * y ^ j * x ^ i = y ^ (j * lam ^ i) :=
  inv_pow_mul_zpow_mul_pow_of_conj h.conj_y i j

/-- `yʲ xⁱ = xⁱ y^{jλⁱ}`. -/
theorem zpow_y_mul_pow_x (i : ℕ) (j : ℤ) : y ^ j * x ^ i = x ^ i * y ^ (j * lam ^ i) := by
  rw [← h.conj_zpow_y i j]
  group

/-- The multiplication of `G` in normal form:
`xⁱ yʲ · x^{i'} y^{j'} = x^{i+i'} y^{jλ^{i'}+j'}`. -/
theorem mul_normalForm (i i' : ℕ) (j j' : ℤ) :
    x ^ i * y ^ j * (x ^ i' * y ^ j') = x ^ (i + i') * y ^ (j * lam ^ i' + j') := by
  rw [mul_assoc, ← mul_assoc (y ^ j), h.zpow_y_mul_pow_x, pow_add, zpow_add]
  simp only [mul_assoc]

/-- `λ^m ≡ 1 (mod n)`. -/
theorem pow_modEq_one : lam ^ m ≡ 1 [ZMOD n] := by
  have h1 := h.conj_zpow_y m 1
  rw [h.pow_x, inv_one, one_mul, mul_one, one_mul, h.zpow_y_eq_zpow_iff] at h1
  exact h1.symm

/-- Every integral power of `x` is a power of `x` with a natural exponent. -/
theorem exists_pow_x_eq (i : ℤ) : ∃ i' : ℕ, x ^ i' = x ^ i := by
  have h0 : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.2 h.pos_left.ne'
  refine ⟨(i % m).toNat, ?_⟩
  rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg i h0), h.zpow_x_eq_zpow_iff]
  exact Int.mod_modEq i m

/-! ### The normal subgroup `⟨y⟩` and the normal form -/

/-- The subgroup `N = ⟨y⟩` is normal in `G`. -/
theorem normal_zpowers_y : (Subgroup.zpowers y).Normal := by
  rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff, ← h.sup_eq_top, sup_le_iff]
  refine ⟨Subgroup.le_normalizer, Subgroup.zpowers_le.2 (Subgroup.mem_normalizer_iff.2
    fun g => ⟨?_, fun hg => ?_⟩)⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨i, hi⟩ := h.exists_pow_x_eq (-1)
    refine ⟨j * lam ^ i, ?_⟩
    change y ^ (j * lam ^ i) = x * y ^ j * x⁻¹
    rw [← h.conj_zpow_y, hi]
    simp
  · obtain ⟨j, hj⟩ := hg
    refine ⟨j * lam ^ 1, ?_⟩
    change y ^ j = x * g * x⁻¹ at hj
    change y ^ (j * lam ^ 1) = g
    rw [← h.conj_zpow_y, hj]
    group

/-- Every element of `G` can be written in the form `xⁱ yʲ`. -/
theorem exists_pow_mul_zpow_eq (g : G) : ∃ (i : ℕ) (j : ℤ), x ^ i * y ^ j = g := by
  have := h.normal_zpowers_y
  have hg : g ∈ Subgroup.zpowers x ⊔ Subgroup.zpowers y := by
    rw [sup_comm, h.sup_eq_top]
    exact Subgroup.mem_top g
  obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, hij⟩ := Subgroup.mem_sup_of_normal_right.1 hg
  obtain ⟨i', hi'⟩ := h.exists_pow_x_eq i
  exact ⟨i', j, by rw [hi']; exact hij⟩

/-- `xⁱ yʲ = 1` if and only if `m ∣ i` and `n ∣ j`. -/
theorem zpow_mul_zpow_eq_one_iff {i j : ℤ} : x ^ i * y ^ j = 1 ↔ (m : ℤ) ∣ i ∧ (n : ℤ) ∣ j := by
  rw [← h.zpow_x_eq_one_iff, ← h.zpow_y_eq_one_iff]
  refine ⟨fun hij => ?_, fun ⟨hi, hj⟩ => by rw [hi, hj, one_mul]⟩
  have h1 : y ^ j ∈ Subgroup.zpowers y ⊓ Subgroup.zpowers x := by
    refine ⟨⟨j, rfl⟩, -i, ?_⟩
    change x ^ (-i) = y ^ j
    rw [zpow_neg, inv_eq_iff_mul_eq_one, hij]
  rw [h.inf_eq_bot, Subgroup.mem_bot] at h1
  rw [h1, mul_one] at hij
  exact ⟨hij, h1⟩

/-- The normal form is unique: `xⁱ yʲ = x^{i'} y^{j'}` if and only if `i ≡ i' (mod m)` and
`j ≡ j' (mod n)`. -/
theorem zpow_mul_zpow_eq_iff {i i' j j' : ℤ} :
    x ^ i * y ^ j = x ^ i' * y ^ j' ↔ i ≡ i' [ZMOD m] ∧ j ≡ j' [ZMOD n] := by
  rw [← h.zpow_x_eq_zpow_iff, ← h.zpow_y_eq_zpow_iff]
  refine ⟨fun hij => ?_, fun ⟨hi, hj⟩ => by rw [hi, hj]⟩
  have h1 : x ^ (-i' + i) * y ^ (j + -j') = 1 := by
    rw [zpow_add, zpow_add, mul_assoc, ← mul_assoc (x ^ i), hij]
    group
  rw [h.zpow_mul_zpow_eq_one_iff, ← h.zpow_x_eq_one_iff, ← h.zpow_y_eq_one_iff, zpow_add, zpow_add,
    zpow_neg, zpow_neg, inv_mul_eq_one, mul_inv_eq_one] at h1
  exact ⟨h1.1.symm, h1.2⟩

/-- `C = ⟨x⟩` is a complement of `N = ⟨y⟩`. -/
theorem isComplement'_zpowers : (Subgroup.zpowers y).IsComplement' (Subgroup.zpowers x) := by
  have := h.normal_zpowers_y
  refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ (disjoint_iff.2 h.inf_eq_bot) ?_
  rw [← Subgroup.normal_mul, h.sup_eq_top, Subgroup.coe_top]

theorem natCard_eq : Nat.card G = m * n := by
  rw [← h.isComplement'_zpowers.card_mul_card, Nat.card_zpowers, Nat.card_zpowers, h.orderOf_x,
    h.orderOf_y, mul_comm]

theorem finite : Finite G :=
  Nat.finite_of_card_ne_zero (by
    rw [h.natCard_eq]
    exact (Nat.mul_pos h.pos_left h.pos_right).ne')

/-! ### The action of `⟨x⟩` on the subgroups of `⟨y⟩` -/

/-- Every element of `G` acts on `⟨y⟩` by conjugation as a power map. -/
theorem exists_conj_zpow_y (g : G) : ∃ c : ℤ, ∀ k : ℤ, g⁻¹ * y ^ k * g = y ^ (k * c) := by
  obtain ⟨i, j, rfl⟩ := h.exists_pow_mul_zpow_eq g
  refine ⟨lam ^ i, fun k => ?_⟩
  calc (x ^ i * y ^ j)⁻¹ * y ^ k * (x ^ i * y ^ j)
      = (y ^ j)⁻¹ * ((x ^ i)⁻¹ * y ^ k * x ^ i) * y ^ j := by group
    _ = y ^ (k * lam ^ i) := by
      rw [h.conj_zpow_y, ← zpow_neg, ← zpow_add, ← zpow_add]
      congr 1
      ring

/-- Every subgroup `⟨y^k⟩` of `N` is normal in `G`. -/
theorem normal_zpowers_zpow_y (k : ℤ) : (Subgroup.zpowers (y ^ k)).Normal := by
  refine ⟨?_⟩
  rintro _ ⟨j, rfl⟩ g
  obtain ⟨c, hc⟩ := h.exists_conj_zpow_y g⁻¹
  refine ⟨j * c, ?_⟩
  change (y ^ k) ^ (j * c) = g * (y ^ k) ^ j * g⁻¹
  rw [← zpow_mul, ← zpow_mul, ← mul_assoc, ← hc, inv_inv]

/-- Every subgroup `⟨y^s⟩` of `N` is normal in `G`. -/
theorem normal_zpowers_pow_y (s : ℕ) : (Subgroup.zpowers (y ^ s)).Normal := by
  have := h.normal_zpowers_zpow_y s
  rwa [zpow_natCast] at this

/-- For `r ∣ n`, the subgroup `⟨y^{n/r}⟩` has order `r`. -/
theorem natCard_zpowers_pow_div {r : ℕ} (hr : r ∣ n) :
    Nat.card (Subgroup.zpowers (y ^ (n / r))) = r := by
  have h1 := orderOf_pow_orderOf_div (x := y) (n := r) (h.orderOf_y.trans_ne h.pos_right.ne')
    (h.orderOf_y.symm ▸ hr)
  rwa [h.orderOf_y, ← Nat.card_zpowers] at h1

/-- Every subgroup `P` of `N = ⟨y⟩` is of the form `⟨y^{n/r}⟩`, where `r = |P|`. -/
theorem eq_zpowers_pow_div_of_le {P : Subgroup G} (hP : P ≤ Subgroup.zpowers y) :
    Nat.card P ∣ n ∧ P = Subgroup.zpowers (y ^ (n / Nat.card P)) := by
  have := h.finite
  have hr : Nat.card P ∣ n := by
    rw [← h.orderOf_y, ← Nat.card_zpowers]
    exact Subgroup.card_dvd_of_le hP
  refine ⟨hr, Subgroup.eq_of_le_of_card_ge (fun g hg => ?_) (h.natCard_zpowers_pow_div hr).le⟩
  obtain ⟨j, rfl⟩ := hP hg
  change y ^ j ∈ P at hg
  have h1 : y ^ (j * Nat.card P) = 1 := by
    rw [zpow_mul, zpow_natCast]
    exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨y ^ j, hg⟩ : P)))
  have h2 : ((n / Nat.card P : ℕ) : ℤ) ∣ j := by
    rw [h.zpow_y_eq_one_iff, ← Nat.div_mul_cancel hr, Nat.cast_mul] at h1
    exact Int.dvd_of_mul_dvd_mul_right (Int.natCast_ne_zero.2 (Nat.card_pos (α := P)).ne') h1
  obtain ⟨k, rfl⟩ := h2
  exact ⟨k, by simp only [zpow_mul, zpow_natCast]⟩

/-- `xⁱ` and `yʲ` commute if and only if `n ∣ j(λⁱ - 1)`. -/
theorem commute_pow_zpow_iff {i : ℕ} {j : ℤ} :
    Commute (x ^ i) (y ^ j) ↔ (n : ℤ) ∣ j * (lam ^ i - 1) := by
  rw [commute_iff_eq, h.zpow_y_mul_pow_x, mul_right_inj, h.zpow_y_eq_zpow_iff, Int.modEq_iff_dvd,
    mul_sub, mul_one]

/-- For `r ∣ n`, the element `xⁱ` centralizes the subgroup `⟨y^{n/r}⟩` of order `r` if and only if
`ord_r(λ) ∣ i`. -/
theorem commute_pow_pow_div_iff {r : ℕ} (hr : r ∣ n) {i : ℕ} :
    Commute (x ^ i) (y ^ (n / r)) ↔ orderOf (lam : ZMod r) ∣ i := by
  obtain ⟨s, rfl⟩ := hr
  have hr0 : 0 < r := Nat.pos_of_mul_pos_right h.pos_right
  have hs0 : (s : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (Nat.pos_of_mul_pos_left h.pos_right).ne'
  rw [Nat.mul_div_cancel_left s hr0, ← zpow_natCast y, h.commute_pow_zpow_iff, Nat.cast_mul,
    mul_comm (r : ℤ), mul_dvd_mul_iff_left hs0, natCast_dvd_pow_sub_one_iff]

/-- For every divisor `r` of `n`, the order of `λ` modulo `r` divides `m`. -/
theorem orderOf_lam_dvd {r : ℕ} (hr : r ∣ n) : orderOf (lam : ZMod r) ∣ m := by
  rw [← natCast_dvd_pow_sub_one_iff]
  exact (Int.natCast_dvd_natCast.2 hr).trans h.pow_modEq_one.symm.dvd

theorem orderOf_lam_pos {r : ℕ} (hr : r ∣ n) : 0 < orderOf (lam : ZMod r) :=
  Nat.pos_of_dvd_of_pos (h.orderOf_lam_dvd hr) h.pos_left

/-- If `C` acts faithfully on the subgroup `⟨y^{n/r}⟩` of order `r` of `N`, then `ord_r(λ) = m`. -/
theorem orderOf_eq_of_faithful {r : ℕ} (hr : r ∣ n)
    (hf : ∀ c ∈ Subgroup.zpowers x,
      (∀ a ∈ Subgroup.zpowers (y ^ (n / r)), c⁻¹ * a * c = a) → c = 1) :
    orderOf (lam : ZMod r) = m := by
  refine Nat.dvd_antisymm (h.orderOf_lam_dvd hr) ?_
  rw [← h.orderOf_x, orderOf_dvd_iff_pow_eq_one]
  refine hf _ (Subgroup.npow_mem_zpowers _ _) ?_
  rintro _ ⟨k, rfl⟩
  have h1 := ((h.commute_pow_pow_div_iff hr).2 dvd_rfl).zpow_right k
  change (x ^ orderOf (lam : ZMod r))⁻¹ * (y ^ (n / r)) ^ k * x ^ orderOf (lam : ZMod r) =
    (y ^ (n / r)) ^ k
  rw [mul_assoc, ← h1.eq, inv_mul_cancel_left]

/-- The complement `C = ⟨x⟩` acts faithfully on `N = ⟨y⟩` if and only if `ord_n(λ) = m`. -/
theorem faithful_iff :
    (∀ c ∈ Subgroup.zpowers x, (∀ a ∈ Subgroup.zpowers y, c⁻¹ * a * c = a) → c = 1) ↔
      orderOf (lam : ZMod n) = m := by
  constructor
  · intro hf
    refine h.orderOf_eq_of_faithful dvd_rfl fun c hc hfix => hf c hc fun a ha => hfix a ?_
    rwa [Nat.div_self h.pos_right, pow_one]
  · rintro hord _ ⟨i, rfl⟩ hfix
    obtain ⟨j, hj⟩ := h.exists_pow_x_eq i
    change x ^ i = 1
    rw [← hj, ← orderOf_dvd_iff_pow_eq_one, h.orderOf_x, ← hord,
      ← h.commute_pow_pow_div_iff dvd_rfl, Nat.div_self h.pos_right, pow_one]
    have h1 : (x ^ j)⁻¹ * y * x ^ j = y := by
      rw [hj]
      exact hfix y (Subgroup.mem_zpowers y)
    rw [mul_assoc, inv_mul_eq_iff_eq_mul] at h1
    exact h1.symm

/-- The type depends only on the residue class of `λ` modulo `n`. -/
theorem congr_lam {lam' : ℤ} (hl : lam ≡ lam' [ZMOD n]) : IsSplitMetacyclic m n lam' x y :=
  { h with conj_y := by rw [h.conj_y, h.zpow_y_eq_zpow_iff]; exact hl }

end

end IsSplitMetacyclic

/-! ### Internal semidirect products of cyclic groups -/

/-- An internal semidirect product of cyclic groups is split metacyclic. -/
theorem exists_isSplitMetacyclic {G : Type*} [Group G] [Finite G] (N C : Subgroup G) [N.Normal]
    [IsCyclic N] [IsCyclic C] (hNC : N.IsComplement' C) :
    ∃ (x y : G) (lam : ℤ), Subgroup.zpowers y = N ∧ Subgroup.zpowers x = C ∧
      IsSplitMetacyclic (Nat.card C) (Nat.card N) lam x y := by
  obtain ⟨y, rfl⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq N).1 inferInstance
  obtain ⟨x, rfl⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq C).1 inferInstance
  have hy : x⁻¹ * y * x ∈ Subgroup.zpowers y :=
    Subgroup.Normal.conj_mem' inferInstance y (Subgroup.mem_zpowers y) x
  obtain ⟨lam, hlam⟩ := hy
  exact ⟨x, y, lam, rfl, rfl,
    { pos_left := Nat.card_pos
      pos_right := Nat.card_pos
      orderOf_x := (Nat.card_zpowers x).symm
      orderOf_y := (Nat.card_zpowers y).symm
      conj_y := hlam.symm
      inf_eq_bot := hNC.disjoint.eq_bot
      sup_eq_top := hNC.sup_eq_top }⟩

end Davenport

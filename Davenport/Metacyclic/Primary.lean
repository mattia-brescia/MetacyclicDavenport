/-
Copyright (c) 2026 Mattia Brescia. Released under the Apache 2.0 license (see the file LICENSE).
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Frobenius.Defs
public import Davenport.Metacyclic.Coordinate
public import Davenport.Metacyclic.Formula
public import Mathlib.GroupTheory.PGroup
import Davenport.Frobenius.LocalInput
import Davenport.Frobenius.Reduced
import Davenport.Invariants.Basic
import Davenport.Metacyclic.LowerBound
import Davenport.Metacyclic.OneFaithfulPrime
import Davenport.Metacyclic.Quotients
import Davenport.Metacyclic.Reductions
import Davenport.Primary.OrderedDavenport
import Davenport.Sequences.Basic
import Davenport.Transfer.Colours
import Davenport.Transfer.LocalAlternative
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Normal cyclic subgroups of prime power order

This file covers `pp:thm:primary`: if `G = NC` is a split metacyclic group of type `(m, p^e, λ)`,
where `p` is a prime, `m ≤ p^e` and `C_C(N)` is a `p`-group, then `𝖽ₖ(G) = kp^e + m - 2` for every
`k ≥ 1`.

Put `r = ord_p(λ)`. The hypothesis on `C_C(N)` gives `m = r p^a`, and the theorem is proved for the
types `(r p^a, p^e, λ)`. As in the paper, the cases `r = 1` and `a = 0` are `pre:lem:divisible` and
`thm:one-faithful-prime`. In the other cases `p^a` divides `p^(e-1)`. Let `L = ⟨x^r, y⟩` and
`W = ⟨x^r, y^p⟩`, so that `G/W` is a Frobenius group `C_r ⋉ C_p` with kernel `L/W`; the constants of
`L` and `W` are given by `pre:lem:divisible`.

* If `r = p - 1`, the local alternative `LA(kp^(e-1), p^a)` holds in `G/W`, and `loc:int:transfer`
  applies.
* If `r < p - 1`, then `2r + 1 ≤ p`. We bound separately the number of the terms outside `L`, by
  `pre:lem:colours`, and of the terms in `L`, and obtain `𝗌_{≤p^e}(G) < 2p^e + m - 1`. The formula
  follows by induction on `k`, the case `k = 1` being `pp:thm:ordinary`.

## Main statements

* `Davenport.IsSplitMetacyclic.smallDavenport_eq_of_primary` : `pp:thm:primary` for every group of
  type `(r p^a, p^e, λ)` with `ord_p(λ) = r` and `r p^a ≤ p^e`.
* `Davenport.IsSplitMetacyclic.smallDavenport_eq_of_isPGroup` : `pp:thm:primary` in the words of the
  paper.
* `Davenport.davenportFormula_of_primary` : `pp:thm:primary` for the presented groups.
* `Davenport.davenportFormula_of_faithful_of_prime_pow` : the case of `thm:main` in which `n` is a
  power of a prime.
* `Davenport.one_faithful_prime_of_prime_pow` : the case of `thm:one-faithful-prime` in which `n` is
  a power of a prime.
-/

@[expose] public section

namespace Davenport

/-! ### Numerical inequalities

In the application `α = p^a` and `β = p^(e-1)`, so that `pβ = p^e` is the order of `N`. -/

section Numerical

/-- If `2 ≤ r` and `r p^a ≤ p^e`, then `p^a` divides `p^(e-1)`. -/
theorem pow_dvd_pow_sub_one_of_mul_le {p a e r : ℕ} (hp : 1 < p) (hr : 2 ≤ r)
    (hle : r * p ^ a ≤ p ^ e) : p ^ a ∣ p ^ (e - 1) := by
  have h0 : 0 < p ^ a := pow_pos (by omega) a
  have h1 : 2 * p ^ a ≤ r * p ^ a := Nat.mul_le_mul_right _ hr
  have h2 : a < e := (Nat.pow_lt_pow_iff_right hp).1 (by omega)
  exact pow_dvd_pow p (by omega)

/-- `r(β + α - 1) ≤ pβ`: the hypothesis of `pre:lem:colours` in the proof of `pp:thm:primary`. -/
theorem primary_mul_le {p r α β : ℕ} (hpr : 2 * r + 1 ≤ p) (hα : 1 ≤ α) (hαβ : α ≤ β) :
    r * (β + α - 2 + 1) ≤ p * β :=
  calc r * (β + α - 2 + 1) ≤ r * (2 * β) := Nat.mul_le_mul_left r (by omega)
    _ = 2 * r * β := by ring
    _ ≤ p * β := Nat.mul_le_mul_right β (by omega)

/-- `r(β + α - 2) + p(r - 1) + pβ + 2α - 3 ≤ 2pβ + rα - 2r - 3`: the bound for the length of a
short-free sequence in the proof of `pp:thm:primary`. -/
theorem primary_card_le {p r α β : ℕ} (hr : 1 ≤ r) (hpr : 2 * r + 1 ≤ p) (hpα : p ≤ α)
    (hαβ : α ≤ β) :
    r * (β + α - 2) + p * (r - 1) + (p * β + 2 * α - 3) + (2 * r + 3) ≤
      2 * (p * β) + r * α := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, β + α = d + 2 := ⟨β + α - 2, by omega⟩
  have h1 : (s + 1) * d + 2 * (s + 1) = (s + 1) * β + (s + 1) * α := by
    rw [← mul_add, hd]
    ring
  have h2 : p * s ≤ β * s := Nat.mul_le_mul_right s (hpα.trans hαβ)
  have h3 : (2 * s + 3) * β ≤ p * β := Nat.mul_le_mul_right β (by omega)
  have h4 : (2 * s + 3) * β = (s + 1) * β + β * s + 2 * β := by ring
  rw [hd, Nat.add_sub_cancel, Nat.add_sub_cancel]
  omega

end Numerical

/-! ### Orders modulo a prime power -/

/-- `n` divides `λ^{ord_n(λ)} - 1`. -/
theorem natCast_dvd_pow_orderOf_sub_one (n : ℕ) (lam : ℤ) :
    (n : ℤ) ∣ lam ^ orderOf (lam : ZMod n) - 1 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow, Int.cast_one,
    pow_orderOf_eq_one, sub_self]

/-- If `p` is a prime and `e ≥ 1`, then `ord_{p^e}(λ) = ord_p(λ) p^s` for some `s`. -/
theorem exists_orderOf_prime_pow_eq {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (lam : ℤ) :
    ∃ s, orderOf (lam : ZMod (p ^ e)) = orderOf (lam : ZMod p) * p ^ s := by
  have h1 : orderOf (lam : ZMod p) ∣ orderOf (lam : ZMod (p ^ e)) := by
    simpa using orderOf_map_dvd
      (ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p)).toMonoidHom (lam : ZMod (p ^ e))
  have h2 : orderOf (lam : ZMod (p ^ e)) ∣ orderOf (lam : ZMod p) * p ^ (e - 1) := by
    refine orderOf_dvd_of_pow_eq_one ?_
    have h3 := dvd_sub_pow_of_dvd_sub (natCast_dvd_pow_orderOf_sub_one p lam) (e - 1)
    rw [one_pow, ← pow_mul, Nat.sub_add_cancel he, ← Nat.cast_pow,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd] at h3
    exact sub_eq_zero.1 (by simpa using h3)
  obtain ⟨t, ht⟩ := h1
  rcases Nat.eq_zero_or_pos (orderOf (lam : ZMod p)) with h0 | h0
  · exact ⟨0, by rw [ht, h0, zero_mul, zero_mul]⟩
  · rw [ht, Nat.mul_dvd_mul_iff_left h0] at h2
    obtain ⟨s, -, rfl⟩ := (Nat.dvd_prime_pow hp).1 h2
    exact ⟨s, ht⟩

/-! ### Two general lemmas -/

section General

variable {G : Type*} [Group G]

open scoped Classical in
/-- If `𝗌_{≤u}(L) ≤ s`, a `u`-short-free sequence over `G` has less than `s` terms in `L`. -/
theorem IsShortFree.card_filter_mem_lt {L : Subgroup G} {u s : ℕ} {S : Multiset G}
    (hS : IsShortFree u S) (hs : sLE u L ≤ s) : (S.filter fun g => g ∈ L).card < s := by
  by_contra hcon
  obtain ⟨S', hS'⟩ : ∃ S' : Multiset L, S'.map L.subtype = S.filter fun g => g ∈ L :=
    CanLift.prf (S.filter fun g => g ∈ L) fun g hg => (Multiset.mem_filter.1 hg).2
  rw [not_lt, ← hS', Multiset.card_map] at hcon
  obtain ⟨T, hTS, hT, hcard⟩ := sLE_le_natCast_iff.1 hs S' hcon
  refine hS ⟨T.map L.subtype, ?_, hT.map L.subtype, by rwa [Multiset.card_map]⟩
  exact (Multiset.map_le_map hTS).trans (hS'.le.trans (Multiset.filter_le _ S))

/-- If `𝖽(G) ≤ n + m - 2` and `𝗌_{≤n}(G) ≤ 2n + m - 1`, then `𝖽ₖ(G) ≤ kn + m - 2` for every `k ≥ 1`:
for `k ≥ 2`, a sequence of length `kn + m - 1` contains a product-one subsequence of length at most
`n`, and at least `(k-1)n + m - 1` terms remain. -/
theorem smallDavenport_le_of_sLE_le_two_mul [Finite G] {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (h1 : smallDavenport 1 G ≤ n + m - 2) (h2 : sLE n G ≤ (2 * n + m - 1 : ℕ)) {k : ℕ}
    (hk : 1 ≤ k) : smallDavenport k G ≤ k * n + m - 2 := by
  induction k, hk using Nat.le_induction with
  | base => rwa [one_mul]
  | succ k hk ih =>
    refine smallDavenport_le_of_forall fun S hS => ?_
    have h3 : n ≤ k * n := Nat.le_mul_of_pos_left n hk
    rw [add_one_mul] at hS
    obtain ⟨T, hTS, hT, hcard⟩ := sLE_le_natCast_iff.1 h2 S (by omega)
    obtain ⟨U, rfl⟩ := Multiset.le_iff_exists_add.1 hTS
    rw [Multiset.card_add] at hS
    exact hasDisjoint_succ.2 ⟨T, U, rfl, hT, hasDisjoint_of_smallDavenport_lt (by omega)⟩

end General

namespace IsSplitMetacyclic

variable {G : Type*} [Group G] {m n : ℕ} {lam : ℤ} {x y : G}

/-! ### `pre:lem:divisible` for every group of a given type -/

/-- `pre:lem:divisible`, for every group of type `(m, n, λ)`: if `m ∣ n`, then
`𝖽ₖ(G) = kn + m - 2`. -/
theorem smallDavenport_eq_of_left_dvd_right (h : IsSplitMetacyclic m n lam x y) (hmn : m ∣ n)
    {k : ℕ} (hk : 1 ≤ k) : smallDavenport k G = k * n + m - 2 := by
  rw [h.smallDavenport_eq k]
  exact (davenportFormula_of_dvd h.pos_left h.pos_right h.pow_modEq_one hmn).1 k hk

/-- `pre:lem:divisible`, for every group of type `(m, n, λ)`: if `m ∣ n`, then
`𝗌_{≤n}(G) ≤ n + 2m - 2`. -/
theorem sLE_le_of_left_dvd_right (h : IsSplitMetacyclic m n lam x y) (hmn : m ∣ n) :
    sLE n G ≤ (n + 2 * m - 2 : ℕ) := by
  rw [h.sLE_eq n]
  exact (davenportFormula_of_dvd h.pos_left h.pos_right h.pow_modEq_one hmn).2

/-! ### The subgroups `L = ⟨x^r, y⟩` and `W = ⟨x^r, y^p⟩`

From here on `G` has type `(r p^a, p^e, λ)`, with `p` prime and `r = ord_p(λ)`. -/

variable {p a e r : ℕ}

/-- The subgroup `W = ⟨x^r, y^p⟩` has type `(p^a, p^(e-1), λ^r)`. If `p^a ∣ p^(e-1)`, then
`𝖽ⱼ(W) = jp^(e-1) + p^a - 2` by `pre:lem:divisible`. -/
theorem smallDavenport_coordSubgroup_prime (h : IsSplitMetacyclic (r * p ^ a) (p ^ e) lam x y)
    (hr : 0 < r) (hp : 0 < p) (he : 1 ≤ e) (hdvd : p ^ a ∣ p ^ (e - 1)) {j : ℕ} (hj : 1 ≤ j) :
    smallDavenport j (coordSubgroup x y r p) = j * p ^ (e - 1) + p ^ a - 2 := by
  have hW := h.coordSubgroup_type (dvd_mul_right r (p ^ a)) (dvd_pow_self p (by omega : e ≠ 0))
  have hpe : p ^ e / p = p ^ (e - 1) :=
    Nat.div_eq_of_eq_mul_left hp (pow_sub_one_mul (by omega) p).symm
  rw [Nat.mul_div_cancel_left _ hr, hpe] at hW
  exact hW.smallDavenport_eq_of_left_dvd_right hdvd hj

/-- The subgroup `L = ⟨x^r, y⟩` has type `(p^a, p^e, λ^r)`. If `p^a ∣ p^e`, then
`𝖽ⱼ(L) = jp^e + p^a - 2` and `𝗌_{≤p^e}(L) ≤ p^e + 2p^a - 2` by `pre:lem:divisible`. -/
theorem davenport_coordSubgroup_one (h : IsSplitMetacyclic (r * p ^ a) (p ^ e) lam x y)
    (hr : 0 < r) (hdvd : p ^ a ∣ p ^ e) :
    (∀ j, 1 ≤ j → smallDavenport j (coordSubgroup x y r 1) = j * p ^ e + p ^ a - 2) ∧
      sLE (p ^ e) (coordSubgroup x y r 1) ≤ (p ^ e + 2 * p ^ a - 2 : ℕ) := by
  have hL := h.coordSubgroup_type (dvd_mul_right r (p ^ a)) (one_dvd (p ^ e))
  rw [Nat.mul_div_cancel_left _ hr, Nat.div_one] at hL
  exact ⟨fun j hj => hL.smallDavenport_eq_of_left_dvd_right hdvd hj,
    hL.sLE_le_of_left_dvd_right hdvd⟩

/-- The subgroups `W` and `L` are normal, and `G/W` is a Frobenius group `C_r ⋉ C_p` with kernel
`L/W`. -/
theorem exists_frobeniusData_primary (h : IsSplitMetacyclic (r * p ^ a) (p ^ e) lam x y)
    (hp : p.Prime) (he : 1 ≤ e) (hr : orderOf (lam : ZMod p) = r) :
    ∃ (_ : (coordSubgroup x y r p).Normal) (_ : (coordSubgroup x y r 1).Normal)
      (F : FrobeniusData (G ⧸ coordSubgroup x y r p) r p),
      F.N.comap (QuotientGroup.mk' (coordSubgroup x y r p)) = coordSubgroup x y r 1 := by
  have hpn : p ∣ p ^ e := dvd_pow_self p (by omega)
  have hW := h.normal_coordSubgroup (dvd_mul_right r (p ^ a)) hpn
    (hr ▸ natCast_dvd_pow_orderOf_sub_one p lam)
  have hL := h.normal_coordSubgroup (dvd_mul_right r (p ^ a)) (one_dvd (p ^ e)) (by simp)
  exact ⟨hW, hL, h.exists_frobeniusData_quotient hp hpn hr⟩

/-! ### The two cases of the proof -/

/-- `pp:thm:primary`, the case `r = p - 1`: the local alternative `LA(kp^(e-1), p^a)` holds in `G/W`
by `tr:prop:local-input`, part (1) for `p = 3` and part (2) for `p ≥ 5`, and `loc:int:transfer`
applies. -/
theorem smallDavenport_le_of_primary_of_eq (h : IsSplitMetacyclic (r * p ^ a) (p ^ e) lam x y)
    (hp : p.Prime) (he : 1 ≤ e) (hr : orderOf (lam : ZMod p) = r) (hr2 : 2 ≤ r) (ha : 1 ≤ a)
    (hdvd : p ^ a ∣ p ^ (e - 1)) (hpr : p = r + 1) {k : ℕ} (hk : 1 ≤ k) :
    smallDavenport k G ≤ k * p ^ e + r * p ^ a - 2 := by
  have := h.finite
  obtain ⟨_, _, F, hF⟩ := h.exists_frobeniusData_primary hp he hr
  have hpa : p ≤ p ^ a := Nat.le_self_pow (by omega) p
  have hA : p ^ a ≤ k * p ^ (e - 1) :=
    (Nat.le_of_dvd (pow_pos hp.pos _) hdvd).trans (Nat.le_mul_of_pos_left _ hk)
  have hLA : F.LA (k * p ^ (e - 1)) (p ^ a) := by
    refine (F.local_input hr2 hp (c := 1) (by omega) (by omega) (by omega) ?_).LA
    have hr3 : r ≠ 3 := by
      rintro rfl
      exact absurd (hpr ▸ hp) (by norm_num)
    rcases eq_or_ne r 2 with h2 | h2
    · exact Or.inl (Or.inl h2)
    · exact Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)
  have hpe : k * p ^ (e - 1) * p = k * p ^ e := by rw [mul_assoc, pow_sub_one_mul (by omega)]
  have hdvd' : p ^ a ∣ p ^ e := hdvd.trans (pow_dvd_pow p (Nat.sub_le e 1))
  have := smallDavenport_le_of_LA _ _ F hF (by omega) (by omega) hk (by omega) hp.pos hLA
    (h.smallDavenport_coordSubgroup_prime (by omega) hp.pos he hdvd hk).le
    (by rw [hpe]; exact ((h.davenport_coordSubgroup_one (by omega) hdvd').1 k hk).le)
  rwa [hpe, mul_comm (p ^ a) r] at this

/-- `pp:thm:primary`, the case `r < p - 1`: `𝗌_{≤p^e}(G) < 2p^e + m - 1`, where `m = r p^a`. -/
theorem sLE_lt_of_primary (h : IsSplitMetacyclic (r * p ^ a) (p ^ e) lam x y)
    (hp : p.Prime) (he : 1 ≤ e) (hr : orderOf (lam : ZMod p) = r) (hr1 : 1 ≤ r) (ha : 1 ≤ a)
    (hdvd : p ^ a ∣ p ^ (e - 1)) (hpr : 2 * r + 1 ≤ p) :
    sLE (p ^ e) G < (2 * p ^ e + r * p ^ a - 1 : ℕ) := by
  classical
  have := h.finite
  obtain ⟨_, _, F, hF⟩ := h.exists_frobeniusData_primary hp he hr
  have hpa : p ≤ p ^ a := Nat.le_self_pow (by omega) p
  have hA : p ^ a ≤ p ^ (e - 1) := Nat.le_of_dvd (pow_pos hp.pos _) hdvd
  have hpe : p * p ^ (e - 1) = p ^ e := mul_pow_sub_one (by omega) p
  have hW := h.smallDavenport_coordSubgroup_prime hr1 hp.pos he hdvd le_rfl
  rw [one_mul] at hW
  have hL := (h.davenport_coordSubgroup_one hr1 (hdvd.trans (pow_dvd_pow p (Nat.sub_le e 1)))).2
  have hnum := primary_card_le hr1 hpr hpa hA
  rw [hpe] at hnum
  have hle : sLE (p ^ e) G ≤ (2 * p ^ e + r * p ^ a - 2 : ℕ) := by
    rw [sLE_le_natCast_iff]
    intro S hS
    by_contra hfree
    -- the terms outside `L`
    have h1 := card_filter_notMem_le _ F hr1 hp hF (S := S) hfree
      (by rw [hW, ← hpe]; exact primary_mul_le hpr (by omega) hA)
    rw [hW] at h1
    -- the terms in `L`
    have h2 := IsShortFree.card_filter_mem_lt hfree hL
    have h3 : (S.filter fun g => g ∈ coordSubgroup x y r 1).card +
        (S.filter fun g => g ∉ coordSubgroup x y r 1).card = S.card := by
      rw [← Multiset.card_add, Multiset.filter_add_not]
    omega
  refine hle.trans_lt (Nat.cast_lt.2 ?_)
  omega

/-! ### The theorem -/

/-- **`pp:thm:primary`**, for every group `G` of type `(r p^a, p^e, λ)`, where `p` is a prime,
`e ≥ 1` and `r = ord_p(λ)`: if `r p^a ≤ p^e`, then `𝖽ₖ(G) = kp^e + r p^a - 2` for every `k ≥ 1`. -/
theorem smallDavenport_eq_of_primary (h : IsSplitMetacyclic (r * p ^ a) (p ^ e) lam x y)
    (hp : p.Prime) (he : 1 ≤ e) (hr : orderOf (lam : ZMod p) = r) (hle : r * p ^ a ≤ p ^ e)
    {k : ℕ} (hk : 1 ≤ k) : smallDavenport k G = k * p ^ e + r * p ^ a - 2 := by
  have hr1 : 1 ≤ r := Nat.pos_of_mul_pos_right h.pos_left
  -- the case `r = 1`
  rcases hr1.eq_or_lt with hr1' | hr2
  · refine h.smallDavenport_eq_of_left_dvd_right ?_ hk
    rw [← hr1', one_mul] at hle ⊢
    exact pow_dvd_pow p ((Nat.pow_le_pow_iff_right hp.one_lt).1 hle)
  -- the case `a = 0`
  rcases Nat.eq_zero_or_pos a with ha0 | ha
  · refine h.smallDavenport_eq_of_one_faithful_prime hp (dvd_pow_self p (by omega)) ?_ hk
    rw [hr, ha0, pow_zero, mul_one]
  have hdvd := pow_dvd_pow_sub_one_of_mul_le hp.one_lt hr2 hle
  refine le_antisymm ?_ (h.le_smallDavenport hk)
  -- `r` divides `p - 1`
  have : Fact p.Prime := ⟨hp⟩
  have hlam : (lam : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, orderOf_zero] at hr
    omega
  obtain ⟨c, hc⟩ : r ∣ p - 1 := hr ▸ ZMod.orderOf_dvd_card_sub_one hlam
  have hp2 := hp.two_le
  rcases lt_trichotomy c 1 with hc1 | rfl | hc1
  · obtain rfl : c = 0 := by omega
    omega
  · exact h.smallDavenport_le_of_primary_of_eq hp he hr hr2 ha hdvd (by omega) hk
  · have := h.finite
    have h2 : r * 2 ≤ r * c := Nat.mul_le_mul_left r hc1
    exact smallDavenport_le_of_sLE_le_two_mul h.pos_left h.pos_right
      (h.smallDavenport_one_eq_of_primary hr).le
      (h.sLE_lt_of_primary hp he hr hr1 ha hdvd (by omega)).le hk

/-- If `G = NC` has type `(m, p^e, λ)`, where `p` is a prime and `e ≥ 1`, and `C_C(N)` is a
`p`-group, then `m = ord_p(λ) p^a` for some `a`. -/
theorem exists_eq_orderOf_mul_pow (h : IsSplitMetacyclic m (p ^ e) lam x y) (hp : p.Prime)
    (he : 1 ≤ e) (hC : IsPGroup p (Subgroup.zpowers x ⊓
      Subgroup.centralizer (Subgroup.zpowers y : Set G) : Subgroup G)) :
    ∃ a, m = orderOf (lam : ZMod p) * p ^ a := by
  obtain ⟨s, hs⟩ := exists_orderOf_prime_pow_eq hp he lam
  -- `x^d` belongs to `C_C(N)`, where `d = ord_{p^e}(λ)`
  have hcent := h.centralizer_zpowers_pow dvd_rfl
  rw [Nat.div_self h.pos_right, pow_one] at hcent
  obtain ⟨j, hj⟩ := hC ⟨x ^ orderOf (lam : ZMod (p ^ e)), Subgroup.npow_mem_zpowers x _,
    hcent ▸ pow_left_mem_coordSubgroup x y _ 1⟩
  have h1 : m ∣ orderOf (lam : ZMod (p ^ e)) * p ^ j := by
    rw [← h.orderOf_x]
    refine orderOf_dvd_of_pow_eq_one ?_
    rw [pow_mul]
    exact congrArg Subtype.val hj
  obtain ⟨t, ht⟩ : orderOf (lam : ZMod (p ^ e)) ∣ m := by
    refine orderOf_dvd_of_pow_eq_one ?_
    have := (ZMod.intCast_eq_intCast_iff _ _ _).2 h.pow_modEq_one
    simpa using this
  have hd : 0 < orderOf (lam : ZMod (p ^ e)) := Nat.pos_of_mul_pos_right (ht ▸ h.pos_left)
  rw [ht, Nat.mul_dvd_mul_iff_left hd] at h1
  obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow hp).1 h1
  exact ⟨s + i, by rw [ht, hs, pow_add, mul_assoc]⟩

/-- **`pp:thm:primary`**, in the words of the paper: let `G = NC` be a group of type `(m, p^e, λ)`,
where `p` is a prime and `e ≥ 1`. If `m ≤ p^e` and `C_C(N)` is a `p`-group, then
`𝖽ₖ(G) = kp^e + m - 2` for every `k ≥ 1`. -/
theorem smallDavenport_eq_of_isPGroup (h : IsSplitMetacyclic m (p ^ e) lam x y) (hp : p.Prime)
    (he : 1 ≤ e) (hle : m ≤ p ^ e) (hC : IsPGroup p (Subgroup.zpowers x ⊓
      Subgroup.centralizer (Subgroup.zpowers y : Set G) : Subgroup G)) {k : ℕ} (hk : 1 ≤ k) :
    smallDavenport k G = k * p ^ e + m - 2 := by
  obtain ⟨a, rfl⟩ := h.exists_eq_orderOf_mul_pow hp he hC
  exact h.smallDavenport_eq_of_primary hp he rfl hle hk

end IsSplitMetacyclic

/-! ### The formula for the presented groups -/

/-- The case `n = q^e` of `thm:one-faithful-prime`, which the paper states after its proof: if `q`
is a prime, `e ≥ 1`, `M ∣ q - 1` and `ord_{q^e}(λ) = M`, then also `ord_q(λ) = M`. Hence every
sequence over `C_M ⋉ C_{q^e}` of length `kq^e + M - 1` contains `k` disjoint product-one
subsequences of length at most `q^e`, and `𝖽ₖ = kq^e + M - 2`. -/
theorem one_faithful_prime_of_prime_pow {q e M : ℕ} {lam : ℤ} (hq : q.Prime) (he : 1 ≤ e)
    (hM : M ∣ q - 1) (hord : orderOf (lam : ZMod (q ^ e)) = M) :
    orderOf (lam : ZMod q) = M ∧ ∀ k, 1 ≤ k →
      (∀ S : Multiset (MetacyclicGroup M (q ^ e) lam), S.card = k * q ^ e + M - 1 →
        HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ q ^ e) k S) ∧
      smallDavenport k (MetacyclicGroup M (q ^ e) lam) = k * q ^ e + M - 2 := by
  have hq1 : 0 < q - 1 := Nat.sub_pos_of_lt hq.one_lt
  have hM0 : 0 < M := Nat.pos_of_dvd_of_pos hM hq1
  obtain ⟨s, hs⟩ := exists_orderOf_prime_pow_eq hq he lam
  have hs0 : s = 0 := by
    by_contra h0
    have h1 : q ∣ q - 1 :=
      ((dvd_pow_self q h0).trans (Dvd.intro_left _ (hs.symm.trans hord))).trans hM
    exact absurd (Nat.le_of_dvd hq1 h1) (by omega)
  have hord' : orderOf (lam : ZMod q) = M := by rw [← hord, hs, hs0, pow_zero, mul_one]
  have hqe := dvd_pow_self q (by omega : e ≠ 0)
  have hlam := pow_modEq_one_of_orderOf_eq hord
  exact ⟨hord', fun k hk =>
    ⟨fun S hS => one_faithful_prime hM0 (pow_pos hq.pos e) hlam hq hqe hord' hk S hS.ge,
      (isSplitMetacyclic_metacyclicGroup hM0 (pow_pos hq.pos e)
        hlam).smallDavenport_eq_of_one_faithful_prime hq hqe hord' hk⟩⟩

/-- **`pp:thm:primary`** for the type `(r p^a, p^e, λ)`, with `ord_p(λ) = r` and `r p^a ≤ p^e`.

The hypothesis `0 < r`, i.e. `p ∤ λ`, cannot be omitted. If `r = 0`, the other hypotheses hold when
`p ∣ λ`, but in this case the relations give `y = 1` and `G(0, p^e, λ) = ⟨x⟩` is infinite cyclic. -/
theorem davenportFormula_of_primary {p a e r : ℕ} {lam : ℤ} (hp : p.Prime) (he : 1 ≤ e)
    (hr0 : 0 < r) (hlam : lam ^ (r * p ^ a) ≡ 1 [ZMOD (p ^ e : ℕ)])
    (hr : orderOf (lam : ZMod p) = r) (hle : r * p ^ a ≤ p ^ e) :
    DavenportFormula (r * p ^ a) (p ^ e) lam := fun _ hk =>
  (isSplitMetacyclic_metacyclicGroup (Nat.mul_pos hr0 (pow_pos hp.pos a)) (pow_pos hp.pos e)
    hlam).smallDavenport_eq_of_primary hp he hr hle hk

/-- The case of `thm:main` in which `n = p^e` is a power of a prime: the action is faithful, so that
`m = ord_p(λ) p^a` and `m ≤ p^e`. -/
theorem davenportFormula_of_faithful_of_prime_pow {m p e : ℕ} {lam : ℤ} (hm : 0 < m)
    (hp : p.Prime) (he : 1 ≤ e) (hord : orderOf (lam : ZMod (p ^ e)) = m) :
    DavenportFormula m (p ^ e) lam := by
  obtain ⟨a, ha⟩ := exists_orderOf_prime_pow_eq hp he lam
  have hle : m ≤ p ^ e := by
    have : NeZero (p ^ e) := ⟨(pow_pos hp.pos e).ne'⟩
    rw [← hord]
    simpa using orderOf_le_card (G := ZMod (p ^ e)) (x := (lam : ZMod (p ^ e)))
  have hlam : lam ^ m ≡ 1 [ZMOD (p ^ e : ℕ)] :=
    (Int.modEq_iff_dvd.2 (hord ▸ natCast_dvd_pow_orderOf_sub_one (p ^ e) lam)).symm
  rw [hord] at ha
  subst ha
  exact davenportFormula_of_primary hp he (Nat.pos_of_mul_pos_right hm) hlam rfl hle

end Davenport

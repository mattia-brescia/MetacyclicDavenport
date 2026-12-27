/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Invariants.Defs
public import Davenport.Metacyclic.Defs
import Davenport.Invariants.Basic
import Davenport.Invariants.Cyclic
import Davenport.Metacyclic.Final
import Davenport.Metacyclic.Main
import Davenport.Metacyclic.NonSplit
import Davenport.Metacyclic.Quotients
import Davenport.Metacyclic.Reductions
import Davenport.Sequences.Basic
import Davenport.Transfer.ShortPacking
import Mathlib.Algebra.Torsor.Defs
import Mathlib.GroupTheory.SpecificGroups.ZGroup

/-!
# Product-one subsequences whose length is divisible by a given integer

This file proves `cor:congruence` (Section 9 of arXiv:2612.37532v1). Let `G = G(m,n,λ) = NC`, where
`C` acts faithfully on `N`, let `r` be a positive integer, `h = gcd(n, r)` and `ℓ = lcm(n, r)`. If
`gcd(m, h) = 1` and `λ ≡ 1 (mod h)`, then the least length of a sequence over `G` which guarantees
`k` pairwise disjoint product-one subsequences, each of length divisible by `r`, is `kℓ + mh - 1`.

## The argument

* *Upper bound*, as in the paper. Let `z` generate the cyclic group `C_r` and put `X = G × C_r`. If
  each term `g` of a sequence over `G` is replaced by `(g, z)`, the product-one subsequences of the
  resulting sequence over `X` come from product-one subsequences whose length is divisible by `r`.
  Thus it is enough to prove that `𝖽ₖ(X) ≤ kℓ + mh - 2`. Put `H = N^h C × ⟨z ^ h⟩`. Then
  `H = C ⋉ (N^h × ⟨z ^ h⟩)`, where `C` acts faithfully on the cyclic group `N^h × ⟨z ^ h⟩` of order
  `ℓ/h`, so that `𝖽ₖ(H) = kℓ/h + m - 2` by `thm:main`. Since `X/H ≃ C_h ^ 2`, the bound follows from
  part (3) of `lem:inductive-short-packing`.
* *Lower bound*, by the sequence `x^{[mh-1]} y^{[kℓ-1]}`, as in the paper. The paper considers the
  corresponding sequence over `X/⟨(y, z)⟩`; here we use instead its images over `G/N ≃ C_m` and
  `G/(N^h C) ≃ C_h`. If `x^{[a]} y^{[b]}` is product-one, then `m ∣ a` and `h ∣ b`. If moreover
  `r ∣ a + b`, then `h ∣ a`, so that `mh ∣ a`. For `a < mh` we obtain `a = 0`, and then `b` is a
  multiple of `ℓ`.

## Main results

* `Davenport.isLeast_dvd_card_of_faithful` : `cor:congruence`.
* `Davenport.sInv_dvd_card_of_faithful` : the formula for `𝗌_{rℕ}(G)`.
* `Davenport.isLeast_dvd_card_of_coprime` : the case `gcd(n, r) = 1`, in the remark which follows
  the corollary.
* `Davenport.IsSplitMetacyclic.isLeast_dvd_card` : the same corollary for a group of type
  `(m, n, λ)`.
* `Davenport.IsSplitMetacyclic.smallDavenport_prod` : `𝖽ₖ(G × K)`, where `K` is a cyclic group of
  order coprime to `n`.
-/

@[expose] public section

namespace Davenport

/-! ### The action on `N ^ h` -/

/-- Let `h` be a divisor of `n` which is coprime to `m = ord_n(λ)`, with `λ ≡ 1 (mod h)`. Then
`λ` has order `m` modulo `n / h` too, i.e. `C` acts faithfully on `N ^ h`. -/
theorem orderOf_div_eq_of_coprime {m n h : ℕ} {lam : ℤ} (hh : h ∣ n)
    (hord : orderOf (lam : ZMod n) = m) (hmh : Nat.Coprime m h) (hlam : lam ≡ 1 [ZMOD h]) :
    orderOf (lam : ZMod (n / h)) = m := by
  refine Nat.dvd_antisymm (hord ▸ orderOf_dvd_of_dvd (Nat.div_dvd_of_dvd hh)) ?_
  set d := orderOf (lam : ZMod (n / h)) with hd
  have h1 : ((n / h : ℕ) : ℤ) ∣ lam ^ d - 1 :=
    modEq_one_iff_dvd_sub_one.1 (pow_modEq_one_of_orderOf_eq rfl)
  have h2 : (h : ℤ) ∣ lam ^ d - 1 := modEq_one_iff_dvd_sub_one.1 (by simpa using hlam.pow d)
  have h3 := mul_dvd_pow_sub_one h1 h2
  rw [Nat.div_mul_cancel hh, ← pow_mul] at h3
  have h4 : m ∣ d * h :=
    hord ▸ pow_modEq_one_iff_orderOf_dvd.1 (modEq_one_iff_dvd_sub_one.2 h3)
  exact hmh.dvd_of_dvd_mul_right h4

/-! ### Direct products with a cyclic group -/

section Prod

variable {G K : Type*} [Group G] {m n : ℕ} {lam : ℤ} {x y : G}

/-- Let `G = C ⋉ N` be a split metacyclic group of type `(m, n, λ)`, where `C` acts faithfully on
`N`, and let `K` be a finite cyclic group whose order is coprime to `n`. Then
`G × K = C ⋉ (N × K)`, where `N × K` is cyclic and `C` acts faithfully on it, and `thm:main` gives
`𝖽ₖ(G × K) = kn|K| + m - 2`. -/
theorem IsSplitMetacyclic.smallDavenport_prod [Group K] [Finite K] [IsCyclic K]
    (H : IsSplitMetacyclic m n lam x y) (hord : orderOf (lam : ZMod n) = m)
    (hK : Nat.Coprime n (Nat.card K)) {k : ℕ} (hk : 1 ≤ k) :
    smallDavenport k (G × K) = k * (n * Nat.card K) + m - 2 := by
  have := H.finite
  have hN : (Subgroup.zpowers y).Normal := by simpa using H.normal_zpowers_pow (one_dvd n)
  have hcard : Nat.card ((Subgroup.zpowers y).prod (⊤ : Subgroup K)) = n * Nat.card K := by
    rw [Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod, Nat.card_zpowers,
      H.orderOf_y, Subgroup.card_top]
  have hxo : orderOf ((x, 1) : G × K) = m := by
    rw [Prod.orderOf_mk, orderOf_one, H.orderOf_x, Nat.lcm_one_right]
  have hcyc : IsCyclic ((Subgroup.zpowers y).prod (⊤ : Subgroup K)) := by
    refine (Subgroup.prodEquiv _ _).isCyclic.2
      (Group.isCyclic_prod_iff.2 ⟨inferInstance, inferInstance, ?_⟩)
    rwa [Nat.card_zpowers, H.orderOf_y, Subgroup.card_top]
  have hcompl : ((Subgroup.zpowers y).prod (⊤ : Subgroup K)).IsComplement'
      (Subgroup.zpowers ((x, 1) : G × K)) := by
    refine Subgroup.isComplement'_of_card_mul_and_disjoint ?_ ?_
    · rw [hcard, Nat.card_zpowers, hxo, Nat.card_prod, H.natCard_eq]; ring
    · rw [Subgroup.disjoint_def]
      rintro ⟨a, b⟩ hab hc
      obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 hc
      rw [Prod.ext_iff] at hi
      have ha : a ∈ Subgroup.zpowers y ⊓ Subgroup.zpowers x :=
        ⟨hab.1, Subgroup.mem_zpowers_iff.2 ⟨i, hi.1⟩⟩
      rw [H.inf_eq_bot, Subgroup.mem_bot] at ha
      exact Prod.ext ha (by simpa using hi.2.symm)
  rw [bass_multiwise_internal _ _ hcompl (fun c hc hca => ?_) hk, hcard, Nat.card_zpowers, hxo]
  -- if `x ^ i` centralizes `y`, then `λ ^ i ≡ 1 (mod n)`, so that `m ∣ i`
  obtain ⟨i, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.1 (mem_powers_iff_mem_zpowers.2 hc)
  have h1 := congrArg Prod.fst (hca (y, 1) ⟨Subgroup.mem_zpowers y, Subgroup.mem_top _⟩)
  have h2 : y ^ lam ^ i = y ^ (1 : ℤ) := by
    rw [← conj_pow_eq_zpow_pow H.conj_y i, zpow_one]
    exact h1
  rw [zpow_eq_zpow_iff_modEq, H.orderOf_y, pow_modEq_one_iff_orderOf_dvd, hord, ← hxo] at h2
  exact orderOf_dvd_iff_pow_eq_one.1 h2

/-- `𝖽ⱼ(Q₁ × Q₂) = j|Q₁| + |Q₂| - 2` for finite cyclic groups `Q₁` and `Q₂` with `|Q₂| ∣ |Q₁|`. This
is the case of a trivial action in `pre:lem:divisible`. -/
theorem smallDavenport_prod_of_isCyclic {Q₁ Q₂ : Type*} [Group Q₁] [Group Q₂] [Finite Q₁]
    [Finite Q₂] [IsCyclic Q₁] [IsCyclic Q₂] (hdvd : Nat.card Q₂ ∣ Nat.card Q₁) {j : ℕ}
    (hj : 1 ≤ j) : smallDavenport j (Q₁ × Q₂) = j * Nat.card Q₁ + Nat.card Q₂ - 2 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Q₂)
  have hcard : Nat.card ((⊤ : Subgroup Q₁).prod (⊥ : Subgroup Q₂)) = Nat.card Q₁ := by
    rw [Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod, Subgroup.card_top,
      Subgroup.card_bot, mul_one]
  have hindex : ((⊤ : Subgroup Q₁).prod (⊥ : Subgroup Q₂)).index = Nat.card Q₂ := by
    rw [Subgroup.index_prod, Subgroup.index_top, Subgroup.index_bot, one_mul]
  have hcyc : IsCyclic ((⊤ : Subgroup Q₁).prod (⊥ : Subgroup Q₂)) :=
    (Subgroup.prodEquiv _ _).isCyclic.2
      (Group.isCyclic_prod_iff.2 ⟨inferInstance, inferInstance, by simp⟩)
  have h := smallDavenport_of_nonsplit ((⊤ : Subgroup Q₁).prod (⊥ : Subgroup Q₂)) (x := (1, g)) ?_
    (by rwa [hcard, hindex]) ⟨1, one_mem _, ?_⟩ hj
  · rwa [hcard, hindex] at h
  · rw [eq_top_iff]
    rintro ⟨a, b⟩ -
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg b)
    have : ((a, g ^ i) : Q₁ × Q₂) = (a, 1) * (1, g) ^ i := by simp
    rw [this]
    exact Subgroup.mul_mem_sup ⟨Subgroup.mem_top _, one_mem _⟩
      (Subgroup.zpow_mem_zpowers _ _)
  · rw [hindex, one_pow, Prod.pow_mk, one_pow, pow_card_eq_one']
    rfl

/-- The numerical part of the upper bound for `cor:congruence`: if `h = gcd(n, r)` and
`ℓ = lcm(n, r)`, then `h (k (n/h) (r/h) + m - 1) + h - 2 = kℓ + mh - 2`. -/
private theorem mul_gcd_add_eq {k m n r : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    (k * (n / Nat.gcd n r * (r / Nat.gcd n r)) + m - 2 + 1) * Nat.gcd n r + Nat.gcd n r - 2 =
      k * Nat.lcm n r + m * Nat.gcd n r - 2 := by
  have hlcm := Nat.gcd_mul_lcm n r
  have hh : 0 < Nat.gcd n r := Nat.gcd_pos_of_pos_left r hn
  obtain ⟨n₁, hn₁⟩ := Nat.gcd_dvd_left n r
  obtain ⟨r₁, hr₁⟩ := Nat.gcd_dvd_right n r
  generalize Nat.gcd n r = h at *
  subst hn₁ hr₁
  rw [Nat.mul_div_cancel_left _ hh, Nat.mul_div_cancel_left _ hh]
  replace hlcm : Nat.lcm (h * n₁) (h * r₁) = n₁ * r₁ * h :=
    Nat.eq_of_mul_eq_mul_left hh (by rw [hlcm]; ring)
  have hpos : 1 ≤ k * (n₁ * r₁) := Nat.mul_pos hk
    (Nat.mul_pos (Nat.pos_of_mul_pos_left hn) (Nat.pos_of_mul_pos_left hr))
  obtain ⟨t, ht⟩ : ∃ t, k * (n₁ * r₁) + m = t + 2 := ⟨k * (n₁ * r₁) + m - 2, by omega⟩
  have hle : (t + 1) * h + h = k * (n₁ * r₁ * h) + m * h := by
    calc (t + 1) * h + h = (t + 2) * h := by ring
      _ = (k * (n₁ * r₁) + m) * h := by rw [ht]
      _ = k * (n₁ * r₁ * h) + m * h := by ring
  rw [ht, hlcm, Nat.add_sub_cancel, hle]

/-- The upper bound in the proof of `cor:congruence`. Let `C_r` be a cyclic group of order `r`, let
`h = gcd(n, r)` and `ℓ = lcm(n, r)`, and suppose that `gcd(m, h) = 1` and `λ ≡ 1 (mod h)`. Then
`𝖽ₖ(G × C_r) ≤ kℓ + mh - 2`. For the proof we take `H = N^h C × ⟨z ^ h⟩`, where `z` generates `C_r`:
we have `𝖽ₖ(H) = kℓ/h + m - 2` and `(G × C_r) / H ≃ C_h ^ 2`. -/
theorem IsSplitMetacyclic.smallDavenport_prod_le [CommGroup K] [Finite K] [IsCyclic K]
    (H : IsSplitMetacyclic m n lam x y) (hord : orderOf (lam : ZMod n) = m) {r : ℕ}
    (hK : Nat.card K = r) (hmh : Nat.Coprime m (Nat.gcd n r))
    (hlam : lam ≡ 1 [ZMOD (Nat.gcd n r : ℕ)]) {k : ℕ} (hk : 1 ≤ k) :
    smallDavenport k (G × K) ≤ k * Nat.lcm n r + m * Nat.gcd n r - 2 := by
  have := H.finite
  have hr : 0 < r := hK ▸ Nat.card_pos
  rw [← mul_gcd_add_eq hk H.pos_left H.pos_right hr]
  have hcop := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left r H.pos_right)
  have hhn := Nat.gcd_dvd_left n r
  have hhr := Nat.gcd_dvd_right n r
  generalize Nat.gcd n r = h at *
  -- the subgroup `H = A₁ × A₂`, where `A₁ = N^h C` and `A₂ = ⟨z ^ h⟩`
  have hA₁ : (coordSubgroup x y 1 h).Normal := H.normal_coordSubgroup (one_dvd m) hhn
    (by simpa using modEq_one_iff_dvd_sub_one.1 hlam)
  have hT₁ := H.coordSubgroup_type (one_dvd m) hhn
  rw [Nat.div_one, pow_one] at hT₁
  have hQ₁ := H.quotient_type (one_dvd m) hhn
  set A₁ := coordSubgroup x y 1 h
  set A₂ : Subgroup K := (powMonoidHom h : K →* K).range
  have hcA₂ : Nat.card A₂ = r / h := by
    rw [IsCyclic.card_powMonoidHom_range, hK, Nat.gcd_eq_right hhr]
  have hiA₂ : A₂.index = h := by
    rw [IsCyclic.index_powMonoidHom_range, hK, Nat.gcd_eq_right hhr]
  -- `𝖽ₖ(H) = kℓ/h + m - 2`
  have h1 : smallDavenport k (A₁.prod A₂) = k * (n / h * (r / h)) + m - 2 := by
    rw [smallDavenport_congr (Subgroup.prodEquiv A₁ A₂), hT₁.smallDavenport_prod
      (orderOf_div_eq_of_coprime hhn hord hmh hlam) (by rwa [hcA₂]) hk, hcA₂]
  -- `(G × C_r) / H ≃ C_h ^ 2`
  have h2 {j : ℕ} (hj : 1 ≤ j) : smallDavenport j ((G × K) ⧸ A₁.prod A₂) = j * h + h - 2 := by
    have hc₁ : Nat.card (G ⧸ A₁) = h := by rw [hQ₁.natCard_eq, one_mul]
    have hc₂ : Nat.card (K ⧸ A₂) = h := hiA₂
    have : IsCyclic (G ⧸ A₁) := by
      have hsup := hQ₁.sup_eq_top
      rw [orderOf_eq_one_iff.1 hQ₁.orderOf_x, Subgroup.zpowers_one_eq_bot, sup_bot_eq] at hsup
      exact isCyclic_iff_exists_zpowers_eq_top.2 ⟨_, hsup⟩
    rw [smallDavenport_congr (QuotientGroup.prodMulEquiv A₁ A₂),
      smallDavenport_prod_of_isCyclic (by rw [hc₁, hc₂]) hj, hc₁, hc₂]
  -- `lem:inductive-short-packing`, part (3)
  have h3 := smallDavenport_le_smallDavenport_quotient (A₁.prod A₂) k
  rwa [h2 (Nat.le_add_left _ _), h1] at h3

end Prod

/-! ### Sequences over `G` -/

section Sequences

variable {G : Type*} [Group G] {m n r : ℕ} {lam : ℤ} {x y : G}

/-- Replace each term `g` of a sequence `T` over `G` by `(g, z)`, where `z` generates `C_r`. If the
resulting sequence is product-one, then `T` is product-one and its length is divisible by `r`. -/
theorem isProductOne_and_dvd_card_of_map_prod {T : Multiset G}
    (hT : IsProductOne (T.map fun g => (g, Multiplicative.ofAdd (1 : ZMod r)))) :
    IsProductOne T ∧ r ∣ T.card := by
  constructor
  · simpa [Multiset.map_map, Function.comp_def] using hT.map (MonoidHom.fst G _)
  · have h := (isProductOne_iff_prod_eq_one.1 (hT.map (MonoidHom.snd G _))).2
    rw [Multiset.map_map] at h
    simp only [Function.comp_def, MonoidHom.coe_snd, Multiset.map_const', Multiset.prod_replicate,
      ← ofAdd_nsmul, ofAdd_eq_one, nsmul_one] at h
    exact (ZMod.natCast_eq_zero_iff _ _).1 h

/-- `cor:congruence`, upper bound: every sequence over `G` of length at least `kℓ + mh - 1` has `k`
pairwise disjoint product-one subsequences, each of length divisible by `r`. -/
theorem IsSplitMetacyclic.hasDisjoint_dvd_card (H : IsSplitMetacyclic m n lam x y)
    (hord : orderOf (lam : ZMod n) = m) (hr : 0 < r) (hmh : Nat.Coprime m (Nat.gcd n r))
    (hlam : lam ≡ 1 [ZMOD (Nat.gcd n r : ℕ)]) {k : ℕ} (hk : 1 ≤ k) {S : Multiset G}
    (hS : k * Nat.lcm n r + m * Nat.gcd n r - 1 ≤ S.card) :
    HasDisjoint (fun T => IsProductOne T ∧ r ∣ T.card) k S := by
  have := H.finite
  have : NeZero r := ⟨hr.ne'⟩
  have hle := H.smallDavenport_prod_le (K := Multiplicative (ZMod r)) hord
    ((Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod r)) hmh hlam hk
  have hℓ : 1 ≤ k * Nat.lcm n r := Nat.mul_pos hk (Nat.lcm_pos H.pos_right hr)
  have hmh0 : 1 ≤ m * Nat.gcd n r :=
    Nat.mul_pos H.pos_left (Nat.gcd_pos_of_pos_left r H.pos_right)
  have h := hasDisjoint_of_smallDavenport_lt (k := k)
    (S := S.map fun g => (g, Multiplicative.ofAdd (1 : ZMod r)))
    (by rw [Multiset.card_map]; omega)
  exact (hasDisjoint_map_iff.1 h).mono fun T _ hT => isProductOne_and_dvd_card_of_map_prod hT

/-- Let `h` be a divisor of `n` with `λ ≡ 1 (mod h)`. If the sequence `x^{[a]} y^{[b]}` is
product-one, then `m ∣ a` and `h ∣ b`: consider its images over `G/N ≃ C_m` and over
`G/(N^h C) ≃ C_h`. -/
theorem IsSplitMetacyclic.dvd_of_isProductOne_replicate (H : IsSplitMetacyclic m n lam x y) {h : ℕ}
    (hhn : h ∣ n) (hlam : lam ≡ 1 [ZMOD h]) {a b : ℕ}
    (hT : IsProductOne (Multiset.replicate a x + Multiset.replicate b y)) : m ∣ a ∧ h ∣ b := by
  constructor
  · have hA : (coordSubgroup x y m 1).Normal :=
      H.normal_coordSubgroup dvd_rfl (one_dvd n) (by simp)
    have hQ := H.quotient_type dvd_rfl (one_dvd n)
    have h1 := (hT.map (QuotientGroup.mk' (coordSubgroup x y m 1))).one_mem
    rw [Multiset.map_add, Multiset.map_replicate, Multiset.map_replicate,
      orderOf_eq_one_iff.1 hQ.orderOf_y, prodSet_add_of_forall_eq_one _
        (fun g hg => Multiset.eq_of_mem_replicate hg), prodSet_replicate] at h1
    rw [← hQ.orderOf_x]
    exact orderOf_dvd_of_pow_eq_one (Set.mem_singleton_iff.1 h1).symm
  · have hA : (coordSubgroup x y 1 h).Normal := H.normal_coordSubgroup (one_dvd m) hhn
      (by simpa using modEq_one_iff_dvd_sub_one.1 hlam)
    have hQ := H.quotient_type (one_dvd m) hhn
    have h1 := (hT.map (QuotientGroup.mk' (coordSubgroup x y 1 h))).one_mem
    rw [Multiset.map_add, Multiset.map_replicate, Multiset.map_replicate,
      orderOf_eq_one_iff.1 hQ.orderOf_x, add_comm, prodSet_add_of_forall_eq_one _
        (fun g hg => Multiset.eq_of_mem_replicate hg), prodSet_replicate] at h1
    rw [← hQ.orderOf_y]
    exact orderOf_dvd_of_pow_eq_one (Set.mem_singleton_iff.1 h1).symm

/-- Let `h = gcd(n, r)`, `ℓ = lcm(n, r)`, `gcd(m, h) = 1` and `λ ≡ 1 (mod h)`. If the sequence
`x^{[a]} y^{[b]}`, with `a < mh`, is product-one and its length is divisible by `r`, then `a = 0`
and `ℓ ∣ b`. -/
theorem IsSplitMetacyclic.eq_zero_and_lcm_dvd (H : IsSplitMetacyclic m n lam x y)
    (hmh : Nat.Coprime m (Nat.gcd n r)) (hlam : lam ≡ 1 [ZMOD (Nat.gcd n r : ℕ)]) {a b : ℕ}
    (ha : a < m * Nat.gcd n r)
    (hT : IsProductOne (Multiset.replicate a x + Multiset.replicate b y)) (hr : r ∣ a + b) :
    a = 0 ∧ Nat.lcm n r ∣ b := by
  obtain ⟨hma, hhb⟩ := H.dvd_of_isProductOne_replicate (Nat.gcd_dvd_left n r) hlam hT
  have hha : Nat.gcd n r ∣ a := (Nat.dvd_add_left hhb).1 ((Nat.gcd_dvd_right n r).trans hr)
  obtain rfl : a = 0 := Nat.eq_zero_of_dvd_of_lt (hmh.mul_dvd_of_dvd_of_dvd hma hha) ha
  refine ⟨rfl, Nat.lcm_dvd ?_ (by simpa using hr)⟩
  have h1 := hT.one_mem
  rw [Multiset.replicate_zero, zero_add, prodSet_replicate] at h1
  rw [← H.orderOf_y]
  exact orderOf_dvd_of_pow_eq_one (Set.mem_singleton_iff.1 h1).symm

/-- A sequence of labels is determined by the number of its terms equal to `true` and to `false`. -/
private theorem eq_replicate_add_replicate (T : Multiset Bool) :
    T = Multiset.replicate (T.count true) true + Multiset.replicate (T.count false) false := by
  ext b
  cases b <;> simp [Multiset.count_replicate]

/-- `cor:congruence`, lower bound: the sequence `x^{[mh-1]} y^{[kℓ-1]}` does not have `k` pairwise
disjoint product-one subsequences, each of length divisible by `r`. -/
theorem IsSplitMetacyclic.not_hasDisjoint_dvd_card (H : IsSplitMetacyclic m n lam x y) (hr : 0 < r)
    (hmh : Nat.Coprime m (Nat.gcd n r)) (hlam : lam ≡ 1 [ZMOD (Nat.gcd n r : ℕ)]) {k : ℕ}
    (hk : 1 ≤ k) :
    ¬ HasDisjoint (fun T => IsProductOne T ∧ r ∣ T.card) k
      (Multiset.replicate (m * Nat.gcd n r - 1) x +
        Multiset.replicate (k * Nat.lcm n r - 1) y) := by
  intro hcon
  have hℓ : 1 ≤ k * Nat.lcm n r := Nat.mul_pos hk (Nat.lcm_pos H.pos_right hr)
  have hmh0 : 1 ≤ m * Nat.gcd n r :=
    Nat.mul_pos H.pos_left (Nat.gcd_pos_of_pos_left r H.pos_right)
  -- to tell the terms `x` from the terms `y`, we write the sequence as the image of a sequence `S`
  -- of labels, where `true` stands for `x` and `false` for `y`
  set S : Multiset Bool := Multiset.replicate (m * Nat.gcd n r - 1) true +
    Multiset.replicate (k * Nat.lcm n r - 1) false with hS
  let c : Bool → G := fun b => bif b then x else y
  have hSc : S.map c = Multiset.replicate (m * Nat.gcd n r - 1) x +
      Multiset.replicate (k * Nat.lcm n r - 1) y := by
    simp [hS, c, Multiset.map_replicate]
  rw [← hSc, hasDisjoint_map_iff] at hcon
  -- every member of the family has the form `y^{[b]}`, with `ℓ ∣ b`
  have key : ∀ T ≤ S, IsProductOne (T.map c) ∧ r ∣ (T.map c).card →
      T.count true = 0 ∧ Nat.lcm n r ∣ T.count false := by
    rintro T hT ⟨h1, h2⟩
    have hTc : T.map c =
        Multiset.replicate (T.count true) x + Multiset.replicate (T.count false) y := by
      conv_lhs => rw [eq_replicate_add_replicate T]
      simp [c, Multiset.map_replicate]
    have hcount : T.count true ≤ m * Nat.gcd n r - 1 := by
      simpa [hS, Multiset.count_replicate] using Multiset.count_le_of_le true hT
    rw [hTc] at h1 h2
    exact H.eq_zero_and_lcm_dvd hmh hlam (by omega) h1 (by simpa using h2)
  have hfilter := hcon.filter (p := fun b => b = false) fun T hT hP b hb => by
    cases b with
    | false => rfl
    | true => exact absurd (key T hT hP).1 (Multiset.count_pos.2 hb).ne'
  have hle := hfilter.mul_le_card (c := Nat.lcm n r) fun T hT hP => by
    obtain ⟨h1, h2⟩ := key T (hT.trans (Multiset.filter_le _ _)) hP
    have hcard : T.card = T.count false := by
      conv_lhs => rw [eq_replicate_add_replicate T]
      simp [h1]
    rw [hcard]
    exact Nat.le_of_dvd (hcard ▸ by simpa using hP.1.card_pos) h2
  have hSf : (S.filter fun b => b = false).card = k * Nat.lcm n r - 1 := by
    rw [Multiset.filter_eq', Multiset.card_replicate]
    simp [hS, Multiset.count_replicate]
  omega

/-- **`cor:congruence`**, for a split metacyclic group `G = NC` in which `C` acts faithfully on `N`.
Let `h = gcd(n, r)` and `ℓ = lcm(n, r)`, and suppose that `gcd(m, h) = 1` and `λ ≡ 1 (mod h)`. For
every `k ≥ 1`, the least length of a sequence over `G` which guarantees `k` pairwise disjoint
product-one subsequences, each of length divisible by `r`, is `kℓ + mh - 1`. -/
theorem IsSplitMetacyclic.isLeast_dvd_card (H : IsSplitMetacyclic m n lam x y)
    (hord : orderOf (lam : ZMod n) = m) (hr : 0 < r) (hmh : Nat.Coprime m (Nat.gcd n r))
    (hlam : lam ≡ 1 [ZMOD (Nat.gcd n r : ℕ)]) {k : ℕ} (hk : 1 ≤ k) :
    IsLeast {s : ℕ | ∀ S : Multiset G, s ≤ S.card →
      HasDisjoint (fun T => IsProductOne T ∧ r ∣ T.card) k S}
      (k * Nat.lcm n r + m * Nat.gcd n r - 1) := by
  refine ⟨fun S hS => H.hasDisjoint_dvd_card hord hr hmh hlam hk hS, fun s hs => ?_⟩
  by_contra! hlt
  refine H.not_hasDisjoint_dvd_card hr hmh hlam hk (hs _ ?_)
  rw [Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate]
  omega

end Sequences

/-- If `s₀` is the least length of a sequence over `G` which guarantees a product-one subsequence
whose length belongs to `L`, then `𝗌_L(G) = s₀`. -/
theorem sInv_eq_of_isLeast {G : Type*} [Monoid G] {L : Set ℕ} {s₀ : ℕ}
    (h : IsLeast {s : ℕ | ∀ S : Multiset G, s ≤ S.card →
      ∃ T ≤ S, IsProductOne T ∧ T.card ∈ L} s₀) : sInv L G = s₀ := by
  refine le_antisymm (sInv_le_natCast_iff.2 h.1) (not_lt.1 fun hlt => ?_)
  obtain ⟨s, hs⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt hlt)
  have h1 : s₀ ≤ s := h.2 (sInv_le_natCast_iff.1 hs.ge)
  rw [← hs, Nat.cast_lt] at hlt
  omega

/-! ### The groups `G(m, n, λ)` -/

section MetacyclicGroup

variable {m n r : ℕ} {lam : ℤ}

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
      (k * Nat.lcm n r + m * Nat.gcd n r - 1) :=
  (isSplitMetacyclic_metacyclicGroup hm hn hlam).isLeast_dvd_card hord hr hmh hlamh hk

/-- **`cor:congruence`**, last formula: `𝗌_{rℕ}(G) = lcm(n, r) + m gcd(n, r) - 1`. -/
theorem sInv_dvd_card_of_faithful (hm : 0 < m) (hn : 0 < n) (hlam : lam ^ m ≡ 1 [ZMOD n])
    (hord : orderOf (lam : ZMod n) = m) (hr : 0 < r) (hmh : Nat.Coprime m (Nat.gcd n r))
    (hlamh : lam ≡ 1 [ZMOD (Nat.gcd n r : ℕ)]) :
    sInv {j : ℕ | 0 < j ∧ r ∣ j} (MetacyclicGroup m n lam) =
      (Nat.lcm n r + m * Nat.gcd n r - 1 : ℕ) := by
  refine sInv_eq_of_isLeast ?_
  have h := isLeast_dvd_card_of_faithful hm hn hlam hord hr hmh hlamh (k := 1) le_rfl
  rw [one_mul] at h
  convert h using 5 with s S
  rw [hasDisjoint_one]
  refine exists_congr fun T => and_congr_right fun _ => and_congr_right fun hT => ?_
  exact ⟨fun h => h.2, fun h => ⟨hT.card_pos, h⟩⟩

/-- The remark after `cor:congruence`: if `gcd(n, r) = 1`, the hypotheses on `h = gcd(n, r)` are
satisfied, and the least length is `krn + m - 1`. -/
theorem isLeast_dvd_card_of_coprime (hm : 0 < m) (hn : 0 < n) (hlam : lam ^ m ≡ 1 [ZMOD n])
    (hord : orderOf (lam : ZMod n) = m) (hr : 0 < r) (hnr : Nat.Coprime n r) {k : ℕ}
    (hk : 1 ≤ k) :
    IsLeast {s : ℕ | ∀ S : Multiset (MetacyclicGroup m n lam), s ≤ S.card →
      HasDisjoint (fun T => IsProductOne T ∧ r ∣ T.card) k S} (k * r * n + m - 1) := by
  have h := isLeast_dvd_card_of_faithful hm hn hlam hord hr (by simp [hnr.gcd_eq_one])
    (by simp [hnr.gcd_eq_one, Int.modEq_one]) hk
  rwa [hnr.gcd_eq_one, hnr.lcm_eq_mul, mul_one, mul_comm n r, ← mul_assoc] at h

end MetacyclicGroup

end Davenport

/-
Copyright (c) 2026 Mattia Brescia. Released under the Apache 2.0 license (see the file LICENSE).
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Metacyclic.Coordinate
public import Davenport.Metacyclic.Formula
public import Mathlib.Data.Nat.PadicValNat
import Davenport.Invariants.Basic
import Davenport.Invariants.Cyclic
import Davenport.Metacyclic.Final
import Davenport.Metacyclic.Quotients
import Davenport.Metacyclic.Reductions
import Davenport.Sequences.Basic
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Actions which are not faithful

This file covers `app:prop:nonfaithful` (Section 9 of arXiv:2612.37532v1). Let `G = G(m,n,λ) = NC`
and let `K = C_C(N)` be the kernel of the action, which in Lean is
`Subgroup.zpowers x ⊓ Subgroup.centralizer (Subgroup.zpowers y)`. If `v_p(m) ≤ v_p(n)` and
`λ ≡ 1 (mod p)` for every prime divisor `p` of `|K|`, then `𝖽ₖ(G) = kn + m - 2` for every `k ≥ 1`.

The file also contains two facts which are used for the corollaries of the proposition:
`K = ⟨x^d⟩` has order `m/d`, where `d = ord_n(λ)`, and `𝖽ₖ(G) ≥ km + n - 2` for every action.

The proof is the one of the paper, with a simplification. The paper considers the product `M` of the
orders of the Sylow `p`-subgroups of `C` for the prime divisors `p` of `|K|`, a series from `G` to
`N^M C^M` with factors `C_p²`, and shows that `C^M` acts faithfully on `N^M`. We make one step of
the series at a time: `⟨x^p, y^p⟩` has type `(m/p, n/p, λ^p)` and inherits the hypotheses, since the
order of the kernel of its action has no prime divisors other than those of `|K|`. The induction
stops as soon as the action is faithful, so that the action of `C^M` on `N^M` is not needed.

## Main statements

* `Davenport.smallDavenport_one_add_smallDavenport_quotient_le` : `𝖽(A) + 𝖽ₖ(G/A) ≤ 𝖽ₖ(G)` for
  every normal subgroup `A` of a finite group `G`.
* `Davenport.IsSplitMetacyclic.mul_left_add_le_smallDavenport` : `𝖽ₖ(G) ≥ km + n - 2`.
* `Davenport.IsSplitMetacyclic.natCard_zpowers_inf_centralizer` : `|K| = m / ord_n(λ)`.
* `Davenport.davenportFormula_of_nonfaithful` : `app:prop:nonfaithful` in terms of types.
* `Davenport.IsSplitMetacyclic.smallDavenport_eq_of_nonfaithful` and
  `Davenport.bass_multiwise_nonfaithful` : `app:prop:nonfaithful`.
-/

@[expose] public section

namespace Davenport

/-! ### A second lower bound -/

section LowerBound

/-- Let `S + T` contain `k` disjoint subsequences satisfying `P`. If the part in `T` of every such
subsequence satisfies `Q`, then `T` contains `k` disjoint subsequences satisfying `Q`. -/
theorem HasDisjoint.of_add_left {α : Type*} {P Q : Multiset α → Prop} {k : ℕ} {S T : Multiset α}
    (h : HasDisjoint P k (S + T)) (hPQ : ∀ U ≤ S, ∀ V ≤ T, P (U + V) → Q V) :
    HasDisjoint Q k T := by
  classical
  induction k generalizing S T with
  | zero => exact hasDisjoint_zero
  | succ k ih =>
    obtain ⟨W, R, hWR, hW, hR⟩ := hasDisjoint_succ.1 h
    -- `W = U + V`, where `U = W ∩ S` and `V = W - S` are subsequences of `S` and `T`
    have hUV : W ∩ S + (W - S) = W := by rw [add_comm, Multiset.sub_add_inter]
    obtain ⟨S', hS'⟩ := Multiset.le_iff_exists_add.1 (Multiset.inter_le_right : W ∩ S ≤ S)
    obtain ⟨T', hT'⟩ := Multiset.le_iff_exists_add.1
      (tsub_le_iff_left.2 (hWR ▸ Multiset.le_add_right W R) : W - S ≤ T)
    have hR' : R = S' + T' := by
      refine add_left_cancel (a := W) ?_
      rw [hWR]
      conv_lhs => rw [hS', hT', add_add_add_comm, hUV]
    refine hasDisjoint_succ.2 ⟨W - S, T', hT'.symm, hPQ (W ∩ S) Multiset.inter_le_right _ ?_ ?_, ?_⟩
    · exact hT' ▸ Multiset.le_add_right _ T'
    · rwa [hUV]
    · refine ih (hR' ▸ hR) fun U' hU' V' hV' => hPQ U' (hU'.trans ?_) V' (hV'.trans ?_)
      · exact hS' ▸ Multiset.le_add_left S' _
      · exact hT' ▸ Multiset.le_add_left T' _

/-- `𝖽(A) + 𝖽ₖ(G/A) ≤ 𝖽ₖ(G)` for every normal subgroup `A` of a finite group `G` and every `k ≥ 1`.
Compare with `smallDavenport_add_smallDavenport_quotient_le`, where `𝖽ₖ` and `𝖽` are exchanged. -/
theorem smallDavenport_one_add_smallDavenport_quotient_le {G : Type*} [Group G] [Finite G]
    (A : Subgroup G) [A.Normal] {k : ℕ} (hk : 1 ≤ k) :
    smallDavenport 1 A + smallDavenport k (G ⧸ A) ≤ smallDavenport k G := by
  obtain ⟨S, hS, hS1⟩ := exists_card_eq_smallDavenport (G := A) le_rfl
  obtain ⟨T, hT, hT1⟩ := exists_card_eq_smallDavenport (G := G ⧸ A) hk
  obtain ⟨T', rfl⟩ : ∃ T' : Multiset G, T'.map (QuotientGroup.mk' A) = T :=
    ⟨T.map (Function.surjInv (QuotientGroup.mk'_surjective A)), by
      simp only [Multiset.map_map, Function.comp_apply,
        Function.surjInv_eq (QuotientGroup.mk'_surjective A), Multiset.map_id']⟩
  rw [← hS, ← hT, Multiset.card_map, ← Multiset.card_map A.subtype S, ← Multiset.card_add]
  refine card_le_smallDavenport fun h => hT1 (hasDisjoint_map_iff.2 (h.of_add_left ?_))
  -- a product-one sequence `U + V`, with `U` over `A` and `V ≤ T'`, gives `V ≠ 0` and `1 ∈ π(V)`
  -- modulo `A`
  intro U hU V _ hUV
  obtain ⟨U', hU', rfl⟩ := exists_le_map_eq _ hU
  refine ⟨fun hV0 => hS1 (hasDisjoint_one.2 ⟨U', hU', ?_⟩), ?_⟩
  · rw [Multiset.map_eq_zero] at hV0
    rwa [hV0, add_zero, isProductOne_map_iff_of_injective A.subtype_injective] at hUV
  · have h1 := map_mem_prodSet_map (QuotientGroup.mk' A) hUV.2
    rwa [map_one, Multiset.map_add, add_comm, prodSet_add_of_forall_eq_one] at h1
    intro b hb
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hb
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hc
    exact (QuotientGroup.eq_one_iff _).2 a.property

end LowerBound

namespace IsSplitMetacyclic

variable {G : Type*} [Group G] {m n : ℕ} {lam : ℤ} {x y : G}

/-- `𝖽ₖ(G) ≥ km + n - 2` for every action. This is the lower bound given by the sequence
`x^{[km-1]}y^{[n-1]}` in the proofs of `app:cor:primary-nonfaithful` and `cor:eta`. -/
theorem mul_left_add_le_smallDavenport (h : IsSplitMetacyclic m n lam x y) {k : ℕ} (hk : 1 ≤ k) :
    k * m + n - 2 ≤ smallDavenport k G := by
  have := h.finite
  have := h.normal_coordSubgroup dvd_rfl (one_dvd n) (by simp)
  have h1 := mul_orderOf_sub_one_le_smallDavenport le_rfl
    (⟨y ^ 1, pow_right_mem_coordSubgroup x y m 1⟩ : coordSubgroup x y m 1)
  have h2 := mul_orderOf_sub_one_le_smallDavenport hk (QuotientGroup.mk' (coordSubgroup x y m 1) x)
  rw [(h.coordSubgroup_type dvd_rfl (one_dvd n)).orderOf_y, Nat.div_one, one_mul] at h1
  rw [(h.quotient_type dvd_rfl (one_dvd n)).orderOf_x] at h2
  have h3 := smallDavenport_one_add_smallDavenport_quotient_le (coordSubgroup x y m 1) hk
  have := h.pos_right
  have : 0 < k * m := Nat.mul_pos hk h.pos_left
  omega

/-- If the formula holds for `k = 2`, then `m ≤ n`. -/
theorem le_of_smallDavenport_two_eq (h : IsSplitMetacyclic m n lam x y)
    (h2 : smallDavenport 2 G = 2 * n + m - 2) : m ≤ n := by
  have := h.mul_left_add_le_smallDavenport one_le_two
  have := h.pos_left
  have := h.pos_right
  omega

/-! ### The kernel of the action -/

/-- `C_C(N) = ⟨x^d⟩`, where `d = ord_n(λ)`. -/
theorem zpowers_inf_centralizer (h : IsSplitMetacyclic m n lam x y) :
    Subgroup.zpowers x ⊓ Subgroup.centralizer (Subgroup.zpowers y : Set G) =
      Subgroup.zpowers (x ^ orderOf (lam : ZMod n)) := by
  have hd : orderOf (lam : ZMod n) ∣ m := pow_modEq_one_iff_orderOf_dvd.1 h.pow_modEq_one
  have hC := h.centralizer_zpowers_pow dvd_rfl
  rw [Nat.div_self h.pos_right, pow_one] at hC
  have := h.normal_coordSubgroup hd (one_dvd n) (by simp)
  have hx := (h.quotient_type hd (one_dvd n)).orderOf_x
  rw [hC]
  refine le_antisymm ?_ (le_inf ?_ ?_)
  · rintro g ⟨hg, hg'⟩
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
    -- the image of `x` in the quotient by `C_G(N) = ⟨x^d, y⟩` has order `d`
    have h1 : QuotientGroup.mk' (coordSubgroup x y (orderOf (lam : ZMod n)) 1) x ^ i = 1 := by
      rw [← map_zpow]
      exact (QuotientGroup.eq_one_iff _).2 hg'
    obtain ⟨j, rfl⟩ := hx ▸ orderOf_dvd_iff_zpow_eq_one.2 h1
    rw [zpow_mul, zpow_natCast]
    exact Subgroup.zpow_mem_zpowers _ j
  · rw [Subgroup.zpowers_le]
    exact Subgroup.npow_mem_zpowers x _
  · rw [Subgroup.zpowers_le]
    exact pow_left_mem_coordSubgroup x y _ 1

/-- `|C_C(N)| = m / ord_n(λ)`. -/
theorem natCard_zpowers_inf_centralizer (h : IsSplitMetacyclic m n lam x y) :
    Nat.card (Subgroup.zpowers x ⊓ Subgroup.centralizer (Subgroup.zpowers y : Set G) :
      Subgroup G) = m / orderOf (lam : ZMod n) := by
  have hd : orderOf (lam : ZMod n) ∣ m := pow_modEq_one_iff_orderOf_dvd.1 h.pow_modEq_one
  rw [h.zpowers_inf_centralizer, Nat.card_zpowers, orderOf_pow_of_dvd
    (Nat.pos_of_dvd_of_pos hd h.pos_left).ne' (h.orderOf_x ▸ hd), h.orderOf_x]

end IsSplitMetacyclic

/-! ### The proposition -/

/-- The kernel of the action of `⟨x^p⟩` on `⟨y^p⟩`. Let `λ ≡ 1 (mod p)`, let `|C| = pm` and
`|N| = pn`. The kernels of the actions of `C` on `N` and of `C^p` on `N^p` have orders
`pm / ord_{pn}(λ)` and `m / ord_n(λ^p)`. Every prime divisor of the second one, different from `p`,
divides the first one. -/
theorem prime_dvd_div_orderOf {p q m n : ℕ} {lam : ℤ} (hp : p.Prime) (hq : q.Prime) (hqp : q ≠ p)
    (hm : 0 < m) (hl : lam ≡ 1 [ZMOD p]) (hlam : lam ^ (p * m) ≡ 1 [ZMOD (p * n : ℕ)])
    (h : q ∣ m / orderOf ((lam ^ p : ℤ) : ZMod n)) :
    q ∣ p * m / orderOf (lam : ZMod (p * n)) := by
  obtain ⟨c, hc⟩ : orderOf ((lam ^ p : ℤ) : ZMod n) ∣ m := by
    rw [← pow_modEq_one_iff_orderOf_dvd, ← pow_mul]
    exact hlam.of_dvd (Int.natCast_dvd_natCast.2 (Nat.dvd_mul_left n p))
  obtain ⟨e, he⟩ := pow_modEq_one_iff_orderOf_dvd.1 hlam
  obtain ⟨d', hd'⟩ : ∃ d', orderOf ((lam ^ p : ℤ) : ZMod n) = d' := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, orderOf (lam : ZMod (p * n)) = d := ⟨_, rfl⟩
  rw [hd'] at h hc
  rw [hd] at he ⊢
  have hd'0 : 0 < d' := Nat.pos_of_mul_pos_right (hc ▸ hm)
  have hd0 : 0 < d := Nat.pos_of_mul_pos_right (he ▸ Nat.mul_pos hp.pos hm)
  -- `λ^{pd'} ≡ 1` modulo `n` and modulo `p`, hence `λ^{pd'p} ≡ 1` modulo `pn`
  obtain ⟨u, hu⟩ : d ∣ p * d' * p := by
    rw [← hd, ← pow_modEq_one_iff_orderOf_dvd, pow_mul, modEq_one_iff_dvd_sub_one, mul_comm p n]
    refine mul_dvd_pow_sub_one ?_
      ((modEq_one_iff_dvd_sub_one.1 hl).trans (sub_one_dvd_pow_sub_one lam _))
    rw [pow_mul]
    exact modEq_one_iff_dvd_sub_one.1 (pow_modEq_one_of_orderOf_eq hd')
  rw [hc, Nat.mul_div_cancel_left _ hd'0] at h
  rw [he, Nat.mul_div_cancel_left _ hd0]
  have h1 : p * e = u * c := Nat.eq_of_mul_eq_mul_left hd0 <|
    calc d * (p * e) = p * (d * e) := by ring
      _ = p * d' * p * c := by rw [← he, hc]; ring
      _ = d * (u * c) := by rw [hu]; ring
  have h2 : q ∣ p * e := h1 ▸ h.mul_left u
  exact (hq.dvd_mul.1 h2).resolve_left fun h3 => hqp ((Nat.prime_dvd_prime_iff_eq hq hp).1 h3)

/-- `app:prop:nonfaithful`, in terms of types: the kernel of the action has order `m / ord_n(λ)`. If
`p` is one of the prime divisors of this number, `⟨x^p, y^p⟩` is a normal subgroup of type
`(m/p, n/p, λ^p)` with quotient `C_p²`, and it inherits the hypotheses. -/
theorem davenportFormula_of_nonfaithful {m n : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hlam : lam ^ m ≡ 1 [ZMOD n])
    (hK : ∀ p : ℕ, p.Prime → p ∣ m / orderOf (lam : ZMod n) →
      padicValNat p m ≤ padicValNat p n ∧ lam ≡ 1 [ZMOD p]) : DavenportFormula m n lam := by
  induction m using Nat.strong_induction_on generalizing n lam with
  | _ m ih =>
  have hdm : orderOf (lam : ZMod n) ∣ m := pow_modEq_one_iff_orderOf_dvd.1 hlam
  rcases eq_or_ne (m / orderOf (lam : ZMod n)) 1 with h1 | h1
  · -- the action is faithful
    exact davenportFormula_of_faithful hm hn (Nat.eq_of_dvd_of_div_eq_one hdm h1)
  -- `p` is a prime divisor of the order of the kernel
  obtain ⟨p, hp, hpK⟩ := Nat.exists_prime_and_dvd h1
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hv, hl⟩ := hK p hp hpK
  have hpm : p ∣ m := hpK.trans (Nat.div_dvd_of_dvd hdm)
  have hpn : p ∣ n := by
    rw [Nat.padicValNat_def, Nat.padicValNat_def] at hv
    exact dvd_of_one_le_multiplicity ((one_le_multiplicity_of_dvd hm.ne' hpm).trans hv)
  obtain ⟨m', rfl⟩ := hpm
  obtain ⟨n', rfl⟩ := hpn
  have hm' : 0 < m' := Nat.pos_of_mul_pos_left hm
  have hn' : 0 < n' := Nat.pos_of_mul_pos_left hn
  refine davenportFormula_of_normal (t := p) (s := p) hm hn hlam (Nat.dvd_mul_right p m')
    (Nat.dvd_mul_right p n')
    ((modEq_one_iff_dvd_sub_one.1 hl).trans (sub_one_dvd_pow_sub_one lam p)) (Or.inl le_rfl) ?_
    (davenportFormula_prime_prime hp hl).1
  rw [Nat.mul_div_cancel_left _ hp.pos, Nat.mul_div_cancel_left _ hp.pos]
  -- the hypotheses are inherited by `⟨x^p, y^p⟩`
  refine ih m' (lt_mul_of_one_lt_left hm' hp.one_lt) hm' hn'
    (by rw [← pow_mul]; exact hlam.of_dvd (Int.natCast_dvd_natCast.2 (Nat.dvd_mul_left n' p)))
    fun q hq hqK => ?_
  obtain ⟨hvq, hlq⟩ : padicValNat q (p * m') ≤ padicValNat q (p * n') ∧ lam ≡ 1 [ZMOD q] := by
    rcases eq_or_ne q p with rfl | hqp
    · exact ⟨hv, hl⟩
    · exact hK q hq (prime_dvd_div_orderOf hp hq hqp hm' hl hlam hqK)
  have : Fact q.Prime := ⟨hq⟩
  rw [Nat.padicValNat_def, Nat.padicValNat_def, Nat.multiplicity_mul hp.ne_zero hm'.ne',
    Nat.multiplicity_mul hp.ne_zero hn'.ne', Nat.add_le_add_iff_left] at hvq
  exact ⟨by rwa [Nat.padicValNat_def, Nat.padicValNat_def], by simpa using hlq.pow p⟩

/-- **`app:prop:nonfaithful`**, for every group `G = NC` of type `(m, n, λ)`. Let `K = C_C(N)` and
suppose that `v_p(m) ≤ v_p(n)` and `λ ≡ 1 (mod p)` for every prime divisor `p` of `|K|`. Then
`𝖽ₖ(G) = kn + m - 2` for every `k ≥ 1`. -/
theorem IsSplitMetacyclic.smallDavenport_eq_of_nonfaithful {G : Type*} [Group G] {m n : ℕ}
    {lam : ℤ} {x y : G} (h : IsSplitMetacyclic m n lam x y)
    (hK : ∀ p : ℕ, p.Prime →
      p ∣ Nat.card (Subgroup.zpowers x ⊓ Subgroup.centralizer (Subgroup.zpowers y : Set G) :
        Subgroup G) →
      padicValNat p m ≤ padicValNat p n ∧ lam ≡ 1 [ZMOD p]) {k : ℕ} (hk : 1 ≤ k) :
    smallDavenport k G = k * n + m - 2 := by
  rw [h.natCard_zpowers_inf_centralizer] at hK
  rw [h.smallDavenport_eq]
  exact davenportFormula_of_nonfaithful h.pos_left h.pos_right h.pow_modEq_one hK k hk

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
    smallDavenport k (MetacyclicGroup m n lam) = k * n + m - 2 :=
  (isSplitMetacyclic_metacyclicGroup hm hn hlam).smallDavenport_eq_of_nonfaithful hK hk

end Davenport

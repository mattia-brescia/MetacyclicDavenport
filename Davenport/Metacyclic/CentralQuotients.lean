/-
Copyright (c) 2026 Mattia Brescia. Released under the Apache 2.0 license (see the file LICENSE).
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Invariants.Defs
public import Davenport.Metacyclic.Defs
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.GroupTheory.Complement
import Davenport.Metacyclic.Final
import Davenport.Metacyclic.NonFaithful
import Davenport.Metacyclic.OneFaithfulPrime
import Davenport.Metacyclic.Quotients
import Davenport.Metacyclic.Reductions
import Mathlib.Algebra.Torsor.Defs
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Central quotients of split metacyclic groups with faithful action

This file covers `app:cor:central-quotients` (Section 9 of arXiv:2612.37532v1): if
`G = G(m,n,λ) = NC`, where `C` acts faithfully on `N`, and `Z` is a subgroup of the centre of `G`,
then `𝖽ₖ(G/Z) = kn/|Z| + m - 2` for every `k ≥ 1`.

Put `z = |Z|`. Since the action is faithful, `Z` is contained in `N`. Hence `z ∣ n`,
`Z = ⟨y^{n/z}⟩` and `λ ≡ 1 (mod z)`, so that `G/Z` has type `(m, n/z, λ)`, and it is enough to
verify the hypotheses of `app:prop:nonfaithful` for this type. As in the paper, this is done by
considering, for a prime divisor `p` of the order of the kernel of the action of `C` on `N/Z`, the
subgroup `H = ⟨x^{m/p}⟩` of order `p` of `C`. The argument of the paper on the Sylow subgroups of
`N` becomes the following remark on congruences: if `n = sr` and `λ^{m/p} ≡ 1` modulo `s` and modulo
`r`, then `p ∣ gcd(s,r)`, because `λ^{m/p} ≢ 1 (mod n)`.

## Main statements

* `Davenport.padicValNat_le_and_modEq_one_of_dvd_div` : the arithmetic of the proof.
* `Davenport.IsSplitMetacyclic.quotient_type_of_le_center` : `G/Z` has type `(m, n/|Z|, λ)`.
* `Davenport.IsSplitMetacyclic.smallDavenport_quotient_of_le_center`,
  `Davenport.bass_multiwise_quotient_center` and
  `Davenport.bass_multiwise_quotient_center_internal` : `app:cor:central-quotients`.
-/

@[expose] public section

namespace Davenport

/-! ### Arithmetic -/

/-- If `p ∣ z` and `λ ≡ 1 (mod z)`, then `λ^{p^e} ≡ 1 (mod zp^e)`. -/
theorem mul_pow_dvd_pow_pow_sub_one {z p : ℕ} {mu : ℤ} (hz : (z : ℤ) ∣ mu - 1) (hpz : p ∣ z)
    (e : ℕ) : ((z * p ^ e : ℕ) : ℤ) ∣ mu ^ p ^ e - 1 := by
  induction e with
  | zero => simpa using hz
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, pow_mul]
    exact mul_dvd_pow_sub_one ih
      (((Int.natCast_dvd_natCast.2 hpz).trans hz).trans (sub_one_dvd_pow_sub_one mu _))

/-- The arithmetic of `app:cor:central-quotients`. Let `ord_{nz}(λ) = m` and `λ ≡ 1 (mod z)`; here
`z` is the order of the central subgroup `Z` and `nz` is the order of `N`. If a prime `p` divides
the order `m / ord_n(λ)` of the kernel of the action of `C` on `N/Z`, then `v_p(m) ≤ v_p(n)` and
`λ ≡ 1 (mod p)`. -/
theorem padicValNat_le_and_modEq_one_of_dvd_div {m n z p : ℕ} {lam : ℤ} (hm : 0 < m)
    (hord : orderOf (lam : ZMod (n * z)) = m) (hz : lam ≡ 1 [ZMOD z]) (hn : 0 < n) (hp : p.Prime)
    (hpK : p ∣ m / orderOf (lam : ZMod n)) :
    padicValNat p m ≤ padicValNat p n ∧ lam ≡ 1 [ZMOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  -- `m = m'p`, and `H = ⟨x^{m'}⟩` centralizes `N/Z`
  obtain ⟨c, hc⟩ : orderOf (lam : ZMod n) ∣ m :=
    (orderOf_dvd_of_dvd (Nat.dvd_mul_right n z)).trans hord.dvd
  rw [hc, Nat.mul_div_cancel_left _ (Nat.pos_of_mul_pos_right (hc ▸ hm))] at hpK
  obtain ⟨e, rfl⟩ := hpK
  obtain ⟨m', hm'⟩ : ∃ m', orderOf (lam : ZMod n) * e = m' := ⟨_, rfl⟩
  have hmp : m = m' * p := by rw [hc, ← hm']; ring
  have h1 : (n : ℤ) ∣ lam ^ m' - 1 := modEq_one_iff_dvd_sub_one.1
    (pow_modEq_one_iff_orderOf_dvd.2 (hm' ▸ Nat.dvd_mul_right _ e))
  have h2 : (z : ℤ) ∣ lam ^ m' - 1 :=
    (modEq_one_iff_dvd_sub_one.1 hz).trans (sub_one_dvd_pow_sub_one lam m')
  -- the order of `λ^{m'}` modulo `nz` is `p`
  have key : ∀ s r : ℕ, s * r = n * z → (s : ℤ) ∣ lam ^ m' - 1 → (r : ℤ) ∣ lam ^ m' - 1 →
      p ∣ Nat.gcd s r := fun s r hsr hs hr =>
    dvd_gcd_of_orderOf_eq (t := m') (d := 1)
      (by rw [mul_one]; exact Nat.pos_of_mul_pos_right (hmp ▸ hm))
      (by rw [hsr, hord, hmp, mul_one]) hs (by rwa [pow_one])
  have hpz : p ∣ z := (key n z rfl h1 h2).trans (Nat.gcd_dvd_right n z)
  refine ⟨?_, hz.of_dvd (Int.natCast_dvd_natCast.2 hpz)⟩
  rw [Nat.padicValNat_def, Nat.padicValNat_def]
  by_contra! hlt
  -- `n = p^a u`, with `p ∤ u` and `p^a ∣ m'`; then `λ^{m'} ≡ 1` modulo `zp^a` and modulo `u`
  obtain ⟨a, ha⟩ : ∃ a, multiplicity p n = a := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : p ^ a ∣ n := ha ▸ pow_multiplicity_dvd p n
  have hpu : ¬ p ∣ u := by
    rintro ⟨w, rfl⟩
    refine pow_succ_multiplicity_not_dvd (p := p) hn.ne' ?_
    rw [ha]
    exact ⟨w, by rw [hu]; ring⟩
  have h3 : p ^ a ∣ m' := by
    have h4 : p ^ (a + 1) ∣ m := (multiplicity_dvd_iff_le hm.ne').2 (ha ▸ hlt)
    rw [hmp, pow_succ] at h4
    exact Nat.dvd_of_mul_dvd_mul_right hp.pos h4
  have h4 : ((z * p ^ a : ℕ) : ℤ) ∣ lam ^ m' - 1 := by
    obtain ⟨w, hw⟩ := h3
    rw [hw, pow_mul]
    exact (mul_pow_dvd_pow_pow_sub_one (modEq_one_iff_dvd_sub_one.1 hz) hpz a).trans
      (sub_one_dvd_pow_sub_one _ w)
  have h5 : (u : ℤ) ∣ lam ^ m' - 1 :=
    (Int.natCast_dvd_natCast.2 (hu ▸ Nat.dvd_mul_left u (p ^ a))).trans h1
  exact hpu ((key (z * p ^ a) u (by rw [hu]; ring) h4 h5).trans (Nat.gcd_dvd_right _ _))

/-! ### Central subgroups -/

namespace IsSplitMetacyclic

variable {G : Type*} [Group G] {m n : ℕ} {lam : ℤ} {x y : G} {Z : Subgroup G}

/-- If `C` acts faithfully on `N`, the centre of `G` is contained in `N`. -/
theorem center_le (h : IsSplitMetacyclic m n lam x y) (hord : orderOf (lam : ZMod n) = m) :
    Subgroup.center G ≤ Subgroup.zpowers y := by
  have hx : x ^ m = 1 := by rw [← h.orderOf_x, pow_orderOf_eq_one]
  have h1 := h.centralizer_zpowers_pow dvd_rfl
  rw [hord, coordSubgroup_eq_zpowers y 1 hx, Nat.div_self h.pos_right, pow_one] at h1
  exact (Subgroup.center_le_centralizer _).trans h1.le

/-- If `C` acts faithfully on `N`, the order of a subgroup of the centre divides `n = |N|`. -/
theorem natCard_dvd_of_le_center (h : IsSplitMetacyclic m n lam x y)
    (hord : orderOf (lam : ZMod n) = m) (hZ : Z ≤ Subgroup.center G) : Nat.card Z ∣ n := by
  have h1 := Subgroup.card_dvd_of_le (hZ.trans (h.center_le hord))
  rwa [Nat.card_zpowers, h.orderOf_y] at h1

/-- If `C` acts faithfully on `N`, a subgroup `Z` of the centre is the subgroup `⟨y^{n/|Z|}⟩` of
order `|Z|` of `N`. -/
theorem eq_zpowers_of_le_center (h : IsSplitMetacyclic m n lam x y)
    (hord : orderOf (lam : ZMod n) = m) (hZ : Z ≤ Subgroup.center G) :
    Z = Subgroup.zpowers (y ^ (n / Nat.card Z)) := by
  have := h.finite
  have hdvd := h.natCard_dvd_of_le_center hord hZ
  refine Subgroup.eq_of_le_of_card_ge (fun a ha => ?_) ?_
  · have h1 := mem_zpowers_pow_div_of_pow_eq_one Nat.card_pos (h.orderOf_y.symm ▸ hdvd)
      (h.center_le hord (hZ ha)) (congrArg Subtype.val (pow_card_eq_one' (x := (⟨a, ha⟩ : Z))))
    rwa [h.orderOf_y] at h1
  · rw [Nat.card_zpowers, orderOf_pow_of_dvd
      (Nat.div_pos (Nat.le_of_dvd h.pos_right hdvd) Nat.card_pos).ne'
      (by rw [h.orderOf_y]; exact Nat.div_dvd_of_dvd hdvd), h.orderOf_y,
      Nat.div_div_self hdvd h.pos_right.ne']

/-- If `C` acts faithfully on `N` and `Z` is a subgroup of the centre, then `λ ≡ 1 (mod |Z|)`, since
`C` centralizes the subgroup of order `|Z|` of `N`. -/
theorem modEq_one_of_le_center (h : IsSplitMetacyclic m n lam x y)
    (hord : orderOf (lam : ZMod n) = m) (hZ : Z ≤ Subgroup.center G) :
    lam ≡ 1 [ZMOD Nat.card Z] := by
  have := h.finite
  have hdvd := h.natCard_dvd_of_le_center hord hZ
  have hr : 0 < n / Nat.card Z := Nat.div_pos (Nat.le_of_dvd h.pos_right hdvd) Nat.card_pos
  -- `y^{n/|Z|}` commutes with `x`
  have h1 : y ^ (n / Nat.card Z) ∈ Subgroup.center G :=
    hZ ((h.eq_zpowers_of_le_center hord hZ).ge (Subgroup.mem_zpowers _))
  have h2 : (y ^ lam) ^ (n / Nat.card Z) = y ^ (n / Nat.card Z) := by
    have h3 : (x⁻¹ * y * x⁻¹⁻¹) ^ (n / Nat.card Z) = x⁻¹ * y ^ (n / Nat.card Z) * x⁻¹⁻¹ := conj_pow
    rw [inv_inv, h.conj_y] at h3
    rw [h3, mul_assoc, ← Subgroup.mem_center_iff.1 h1 x, inv_mul_cancel_left]
  have h3 : y ^ ((lam - 1) * (n / Nat.card Z : ℕ)) = 1 := by
    rw [sub_mul, one_mul, zpow_sub, zpow_mul, zpow_natCast, zpow_natCast, h2, mul_inv_cancel]
  have h4 : (n : ℤ) ∣ (lam - 1) * (n / Nat.card Z : ℕ) := by
    have h5 := orderOf_dvd_iff_zpow_eq_one.2 h3
    rwa [h.orderOf_y] at h5
  conv_lhs at h4 => rw [← Nat.mul_div_cancel' hdvd, Nat.cast_mul]
  exact modEq_one_iff_dvd_sub_one.2
    ((mul_dvd_mul_iff_right (Nat.cast_ne_zero.2 hr.ne')).1 h4)

/-- If `C` acts faithfully on `N` and `Z` is a subgroup of the centre, then `G/Z` has type
`(m, n/|Z|, λ)`. -/
theorem quotient_type_of_le_center (h : IsSplitMetacyclic m n lam x y)
    (hord : orderOf (lam : ZMod n) = m) [Z.Normal] (hZ : Z ≤ Subgroup.center G) :
    IsSplitMetacyclic m (n / Nat.card Z) lam (QuotientGroup.mk' Z x) (QuotientGroup.mk' Z y) := by
  have hx : x ^ m = 1 := by rw [← h.orderOf_x, pow_orderOf_eq_one]
  have h1 := h.eq_zpowers_of_le_center hord hZ
  have h2 := Nat.div_dvd_of_dvd (h.natCard_dvd_of_le_center hord hZ)
  generalize n / Nat.card Z = s at h1 h2 ⊢
  rw [← coordSubgroup_eq_zpowers y s hx] at h1
  subst h1
  exact h.quotient_type dvd_rfl h2

/-- **`app:cor:central-quotients`**, for every group `G = NC` of type `(m, n, λ)` such that `C` acts
faithfully on `N`: if `Z` is a subgroup of the centre of `G`, then `𝖽ₖ(G/Z) = kn/|Z| + m - 2` for
every `k ≥ 1`. The division is exact by `IsSplitMetacyclic.natCard_dvd_of_le_center`. -/
theorem smallDavenport_quotient_of_le_center (h : IsSplitMetacyclic m n lam x y)
    (hord : orderOf (lam : ZMod n) = m) [Z.Normal] (hZ : Z ≤ Subgroup.center G) {k : ℕ}
    (hk : 1 ≤ k) : smallDavenport k (G ⧸ Z) = k * (n / Nat.card Z) + m - 2 := by
  have h1 := h.quotient_type_of_le_center hord hZ
  have hdvd := h.natCard_dvd_of_le_center hord hZ
  rw [h1.smallDavenport_eq]
  refine davenportFormula_of_nonfaithful h1.pos_left h1.pos_right h1.pow_modEq_one
    (fun p hp hpK => ?_) k hk
  exact padicValNat_le_and_modEq_one_of_dvd_div h.pos_left
    (by rwa [Nat.div_mul_cancel hdvd]) (h.modEq_one_of_le_center hord hZ) h1.pos_right hp hpK

end IsSplitMetacyclic

/-! ### The corollary -/

-- `hlam` follows from `hord`; it is the condition under which the paper defines `G(m,n,λ)`.
set_option linter.unusedVariables false in
/-- **`app:cor:central-quotients`**. Let `G = G(m,n,λ)`, where `ord_n(λ) = m`, i.e. the action is
faithful, and let `Z` be a subgroup of the centre of `G`. Then `𝖽ₖ(G/Z) = kn/|Z| + m - 2` for every
`k ≥ 1`. Here `|Z|` divides `n`, by `IsSplitMetacyclic.natCard_dvd_of_le_center`, and `Z` is always
normal, by `Subgroup.normal_of_le_center`. -/
theorem bass_multiwise_quotient_center {m n : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hlam : lam ^ m ≡ 1 [ZMOD n]) (hord : orderOf (lam : ZMod n) = m)
    (Z : Subgroup (MetacyclicGroup m n lam)) [Z.Normal]
    (hZ : Z ≤ Subgroup.center (MetacyclicGroup m n lam)) {k : ℕ} (hk : 1 ≤ k) :
    smallDavenport k (MetacyclicGroup m n lam ⧸ Z) = k * (n / Nat.card Z) + m - 2 :=
  (isSplitMetacyclic_metacyclicGroup hm hn hlam).smallDavenport_quotient_of_le_center hord hZ hk

/-- **`app:cor:central-quotients`**, in the language of internal semidirect products: `G = NC`,
where `N` is a normal cyclic subgroup, `C` is a cyclic complement of `N` and `C` acts faithfully on
`N` by conjugation, and `Z` is a subgroup of the centre of `G`. Here `|Z|` divides `|N|`, because
`Z ≤ N`, and `Z` is always normal, by `Subgroup.normal_of_le_center`. -/
theorem bass_multiwise_quotient_center_internal {G : Type*} [Group G] [Finite G]
    (N C : Subgroup G) [N.Normal] [IsCyclic N] [IsCyclic C] (hNC : N.IsComplement' C)
    (hfaithful : ∀ c ∈ C, (∀ a ∈ N, c⁻¹ * a * c = a) → c = 1) (Z : Subgroup G) [Z.Normal]
    (hZ : Z ≤ Subgroup.center G) {k : ℕ} (hk : 1 ≤ k) :
    smallDavenport k (G ⧸ Z) = k * (Nat.card N / Nat.card Z) + Nat.card C - 2 := by
  obtain ⟨x, y, lam, hy, hx, h⟩ := exists_isSplitMetacyclic N C hNC
  have hord : orderOf (lam : ZMod (Nat.card N)) = Nat.card C := by
    refine h.orderOf_eq_of_faithful dvd_rfl fun c hc hca => hfaithful c (hx ▸ hc) fun a ha => ?_
    exact hca a (by rwa [Nat.div_self h.pos_right, pow_one, hy])
  exact h.smallDavenport_quotient_of_le_center hord hZ hk

end Davenport

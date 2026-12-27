/-
Copyright (c) 2026 Mattia Brescia. Released under the Apache 2.0 license (see the file LICENSE).
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Invariants.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.Frattini
import Davenport.Primary.LoewyLength
import Davenport.Primary.OrderedDavenport
import Mathlib.FieldTheory.Finite.Basic

/-!
# Olson's theorem on abelian `p`-groups

If `A` is a finite abelian `p`-group of type `(p ^ b₁, …, p ^ b_s)`, then
`𝖽(A) = ∑ᵢ (p ^ bᵢ - 1)`. This is Olson's theorem, and it is the case `C = 1` of `pp:thm:ordinary`
of arXiv:2612.37532v1. We use it to write `pp:thm:ordinary` as in the introduction of the paper: if
`C` is a cyclic group acting on a finite abelian `p`-group `A`, with kernel of `p`-power order and
inducing scalar automorphisms on `A / Φ(A)`, then `D_ord(C ⋉ A) = 𝖽(C ⋉ A) + 1 = |C| + 𝖽(A)`.

## Main statements

* `Davenport.smallDavenport_one_of_primary` : Olson's theorem.
* `Davenport.exists_orderOf_eq_mul_pow` : under the hypotheses above, `|C| = r p ^ a` with
  `r ∣ p - 1`, as in the statement of `pp:thm:ordinary`.
* `Davenport.exists_orderOf_eq_mul_pow_iff` : if `A ≠ 1` and `x` acts on `A / Φ(A)` as a scalar of
  order `r`, then `ord(x)` is `r` times a power of `p` if and only if the kernel of the action of
  `⟨x⟩` on `A` is a `p`-group.
* `Davenport.orderedDavenport_eq_card_add_smallDavenport` : the formula
  `D_ord(X) = 𝖽(X) + 1 = |C| + 𝖽(A)`.
-/

@[expose] public section

open scoped IsMulCommutative

namespace Davenport

variable {p : ℕ} [Fact p.Prime]

/-- **Olson's theorem**: `𝖽(A) = ∑ᵢ (p ^ bᵢ - 1)` for a finite abelian `p`-group of type
`(p ^ b₁, …, p ^ b_s)`. -/
theorem smallDavenport_one_of_primary {A : Type*} [CommGroup A] {ι : Type*} [Fintype ι] {b : ι → ℕ}
    (e : A ≃* Multiplicative (∀ i, ZMod (p ^ b i))) :
    smallDavenport 1 A = ∑ i, (p ^ b i - 1) := by
  have h := (orderedDavenport_eq_and_smallDavenport_eq (p := p) (⊤ : Subgroup A)
    (Subgroup.topEquiv.trans e) (x := 1) (r := 1) (a := 0) (one_dvd _) (by simp) (by simp) (by simp)
    (ξ := 1) (by simp) fun v _ => ⟨1, Subgroup.mem_top _, by simp⟩).2
  rw [pow_zero, one_mul] at h
  omega

/-! ### Automorphisms which act trivially on `A / Φ(A)` -/

section Automorphisms

variable {A : Type*} [CommGroup A]

/-- If `σ(v) ∈ v A^{q^k}` for every `v`, with `k ≥ 1`, then `σ^q(v) ∈ v A^{q^{k+1}}` for every
`v`. -/
theorem exists_iterate_eq_mul_pow_succ {q : ℕ} {σ : A →* A} {k : ℕ} (hk : 1 ≤ k)
    (h : ∀ v, ∃ w, σ v = v * w ^ q ^ k) (v : A) : ∃ w, σ^[q] v = v * w ^ q ^ (k + 1) := by
  -- `σ^i(v) = v u^{i q^k} z^{q^{k+1}}`, where `σ(v) = v u^{q^k}`
  obtain ⟨u, hu⟩ := h v
  have key : ∀ i : ℕ, ∃ z, σ^[i] v = v * (u ^ q ^ k) ^ i * z ^ q ^ (k + 1) := by
    intro i
    induction i with
    | zero => exact ⟨1, by simp⟩
    | succ i ih =>
      obtain ⟨z, hz⟩ := ih
      obtain ⟨u', hu'⟩ := h u
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      refine ⟨σ z * u' ^ (i * q ^ k'), ?_⟩
      have h1 : i * q ^ k' * q ^ (k' + 1 + 1) = q ^ (k' + 1) * q ^ (k' + 1) * i := by ring
      rw [Function.iterate_succ_apply', hz, map_mul, map_mul, map_pow, map_pow, map_pow, hu, hu',
        mul_pow (σ z), ← pow_mul u', h1, mul_pow u, mul_pow (u ^ _), ← pow_mul u', ← pow_mul u',
        pow_succ' (u ^ _) i]
      simp only [mul_assoc, mul_left_comm, mul_comm]
  obtain ⟨z, hz⟩ := key q
  refine ⟨u * z, ?_⟩
  rw [hz, mul_pow, ← pow_mul, ← pow_succ, mul_assoc]

/-- An endomorphism of an abelian group of exponent dividing `q ^ e` which acts trivially modulo the
`q`-th powers has order dividing `q ^ e`. -/
theorem iterate_pow_eq_self {q e : ℕ} {σ : A →* A} (hA : ∀ v : A, v ^ q ^ e = 1)
    (h : ∀ v, ∃ w, σ v = v * w ^ q) (v : A) : σ^[q ^ e] v = v := by
  have key : ∀ k : ℕ, ∀ v, ∃ w, σ^[q ^ k] v = v * w ^ q ^ (k + 1) := by
    intro k
    induction k with
    | zero => simpa using h
    | succ k ih =>
      intro v
      let τ : A →* A := MonoidHom.mk' (σ^[q ^ k]) fun a b => iterate_map_mul σ _ a b
      obtain ⟨w, hw⟩ := exists_iterate_eq_mul_pow_succ (σ := τ) (k := k + 1) (by omega) ih v
      refine ⟨w, ?_⟩
      rw [pow_succ, Function.iterate_mul]
      exact hw
  obtain ⟨w, hw⟩ := key e v
  rw [hw, pow_succ, pow_mul, hA, one_pow, mul_one]

end Automorphisms

/-! ### The ordered Davenport constant in terms of `𝖽(A)` -/

section Semidirect

variable {X : Type*} [Group X]

omit [Fact p.Prime] in
/-- `x⁻ᵏ v xᵏ = v ^ ξᵏ w ^ p` if `x⁻¹ v x = v ^ ξ w ^ p` for every `v`. -/
theorem exists_conj_pow_eq {A : Subgroup X} [IsMulCommutative A] {x : X} {ξ : ℤ}
    (hact : ∀ v ∈ A, ∃ w ∈ A, x⁻¹ * v * x = v ^ ξ * w ^ p) (k : ℕ) :
    ∀ v ∈ A, ∃ w ∈ A, (x ^ k)⁻¹ * v * x ^ k = v ^ ξ ^ k * w ^ p := by
  induction k with
  | zero => exact fun v _ => ⟨1, A.one_mem, by simp⟩
  | succ k ih =>
    intro v hv
    obtain ⟨w, hw, h1⟩ := ih v hv
    obtain ⟨u, hu, h2⟩ := hact v hv
    obtain ⟨u', hu', h3⟩ := hact w hw
    have hcomm : ∀ {a b : X}, a ∈ A → b ∈ A → Commute a b := fun ha hb =>
      congrArg Subtype.val (mul_comm' (⟨_, ha⟩ : A) ⟨_, hb⟩)
    refine ⟨u ^ ξ ^ k * (w ^ ξ * u' ^ p), A.mul_mem (A.zpow_mem hu _)
      (A.mul_mem (A.zpow_mem hw _) (A.pow_mem hu' _)), ?_⟩
    have h4 : (x ^ (k + 1))⁻¹ * v * x ^ (k + 1) = x⁻¹ * ((x ^ k)⁻¹ * v * x ^ k) * x := by
      rw [pow_succ]
      group
    have h5 : x⁻¹ * (v ^ ξ ^ k * w ^ p) * x = (x⁻¹ * v * x) ^ ξ ^ k * (x⁻¹ * w * x) ^ p := by
      have h6 : ∀ g : X, x⁻¹ * g * x = MulAut.conj x⁻¹ g := fun g => by simp
      rw [h6, h6, h6, map_mul, map_zpow, map_pow]
    rw [h4, h1, h5, h2, h3, (hcomm (A.zpow_mem hv _) (A.pow_mem hu _)).mul_zpow, ← zpow_mul,
      ← pow_succ',
      (hcomm (A.zpow_mem hu _) (A.mul_mem (A.zpow_mem hw _) (A.pow_mem hu' _))).mul_pow,
      ← zpow_natCast (u ^ ξ ^ k), ← zpow_mul, mul_comm (ξ ^ k) (p : ℤ), zpow_mul, zpow_natCast,
      mul_assoc]

omit [Fact p.Prime] in
/-- A subgroup of exponent dividing `p ^ E` in which every element is a `p`-th power is trivial. -/
theorem eq_one_of_forall_exists_eq_pow {A : Subgroup X} {E : ℕ} (hexp : ∀ v ∈ A, v ^ p ^ E = 1)
    (hP : ∀ v ∈ A, ∃ w ∈ A, v = w ^ p) : ∀ v ∈ A, v = 1 := by
  have key : ∀ k : ℕ, ∀ v ∈ A, ∃ w ∈ A, v = w ^ p ^ k := by
    intro k
    induction k with
    | zero => exact fun v hv => ⟨v, hv, by simp⟩
    | succ k ih =>
      intro v hv
      obtain ⟨w, hw, rfl⟩ := ih v hv
      obtain ⟨u, hu, rfl⟩ := hP w hw
      exact ⟨u, hu, by rw [← pow_mul, pow_succ']⟩
  intro v hv
  obtain ⟨w, hw, rfl⟩ := key E v hv
  exact hexp w hw

/-- If `x` acts on `A / A^p` as the power of exponent `ξ`, if `ξ ^ r ≡ 1 (mod p)` and if `A` has
exponent dividing `p ^ E`, then `x ^ (r p ^ E)` centralizes `A`. -/
theorem pow_mem_centralizer_of_pow_eq_one {A : Subgroup X} [A.Normal] [IsMulCommutative A] {x : X}
    {ξ : ℤ} (hact : ∀ v ∈ A, ∃ w ∈ A, x⁻¹ * v * x = v ^ ξ * w ^ p) {E r : ℕ}
    (hexp : ∀ v ∈ A, v ^ p ^ E = 1) (hr : (ξ : ZMod p) ^ r = 1) :
    x ^ (r * p ^ E) ∈ Subgroup.centralizer (A : Set X) := by
  have hcomm : ∀ {a b : X}, a ∈ A → b ∈ A → Commute a b := fun ha hb =>
    congrArg Subtype.val (mul_comm' (⟨_, ha⟩ : A) ⟨_, hb⟩)
  obtain ⟨c, hc⟩ : (p : ℤ) ∣ ξ ^ r - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hr, sub_self]
  let σ : A →* A := (MulAut.conjNormal (x ^ r)⁻¹ : MulAut A).toMonoidHom
  have hσ : ∀ v : A, ((σ v : A) : X) = (x ^ r)⁻¹ * v * x ^ r := fun v => by
    change ((MulAut.conjNormal (x ^ r)⁻¹ v : A) : X) = _
    rw [MulAut.conjNormal_apply, inv_inv]
  have hσp : ∀ v : A, ∃ w, σ v = v * w ^ p := by
    intro v
    obtain ⟨w, hw, h1⟩ := exists_conj_pow_eq hact r v v.property
    refine ⟨v ^ c * ⟨w, hw⟩, Subtype.ext ?_⟩
    change ((σ v : A) : X) = v * ((v : X) ^ c * w) ^ p
    rw [hσ, h1, (hcomm (A.zpow_mem v.property c) hw).mul_pow, ← zpow_natCast ((v : X) ^ c),
      ← zpow_mul, mul_comm c, ← hc, ← mul_assoc, ← zpow_one_add, add_sub_cancel]
  have hiter : ∀ (k : ℕ) (v : A), ((σ^[k] v : A) : X) = (x ^ (r * k))⁻¹ * v * x ^ (r * k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro v
      rw [Function.iterate_succ_apply', hσ, ih, mul_add_one, pow_add]
      group
  refine Subgroup.mem_centralizer_iff.2 fun v hv => ?_
  have h1 : σ^[p ^ E] ⟨v, hv⟩ = ⟨v, hv⟩ :=
    iterate_pow_eq_self (fun u : A => Subtype.ext (hexp u u.property)) hσp _
  have h2 : v = (x ^ (r * p ^ E))⁻¹ * v * x ^ (r * p ^ E) := by
    have h3 := hiter (p ^ E) ⟨v, hv⟩
    rwa [h1] at h3
  rw [mul_assoc, eq_inv_mul_iff_mul_eq] at h2
  exact h2.symm

/-- Let `x` act on `A / A^p` as the power of exponent `ξ`, where `A` has an element which is not a
`p`-th power. Then the order of `ξ` modulo `p` divides `ord(x)`. -/
theorem orderOf_dvd_orderOf_of_not_exists_pow {A : Subgroup X} [A.Normal] [IsMulCommutative A]
    {x : X} {ξ : ℤ} (hact : ∀ v ∈ A, ∃ w ∈ A, x⁻¹ * v * x = v ^ ξ * w ^ p) {v₀ : X}
    (hv₀ : v₀ ∈ A) (hv₀p : ∀ w ∈ A, v₀ ≠ w ^ p) : orderOf (ξ : ZMod p) ∣ orderOf x := by
  have hcomm : ∀ {a b : X}, a ∈ A → b ∈ A → Commute a b := fun ha hb =>
    congrArg Subtype.val (mul_comm' (⟨_, ha⟩ : A) ⟨_, hb⟩)
  -- if a power of `v₀` is a `p`-th power, the exponent is divisible by `p`
  have hdvd : ∀ j : ℤ, (∃ w ∈ A, v₀ ^ j = w ^ p) → (p : ℤ) ∣ j := by
    rintro j ⟨w, hw, hj⟩
    by_contra hpj
    obtain ⟨s, t, hst⟩ :=
      (Nat.prime_iff_prime_int.1 (Fact.out : p.Prime)).irreducible.coprime_iff_not_dvd.2 hpj
    refine hv₀p _ (A.mul_mem (A.zpow_mem hv₀ s) (A.zpow_mem hw t)) ?_
    rw [(hcomm (A.zpow_mem hv₀ s) (A.zpow_mem hw t)).mul_pow, ← zpow_natCast (v₀ ^ s),
      ← zpow_natCast (w ^ t), ← zpow_mul, ← zpow_mul, mul_comm t, zpow_mul w, zpow_natCast, ← hj,
      ← zpow_mul, mul_comm j, ← zpow_add, hst, zpow_one]
  obtain ⟨w, hw, h1⟩ := exists_conj_pow_eq hact (orderOf x) v₀ hv₀
  rw [pow_orderOf_eq_one, inv_one, one_mul, mul_one] at h1
  have h2 := hdvd (1 - ξ ^ orderOf x) ⟨w, hw, by
    rw [zpow_sub, zpow_one]
    nth_rewrite 1 [h1]
    rw [(hcomm (A.zpow_mem hv₀ _) (A.pow_mem hw _)).eq, mul_inv_cancel_right]⟩
  refine orderOf_dvd_of_pow_eq_one ?_
  have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 h2
  push_cast at h3
  exact (sub_eq_zero.1 h3).symm

/-- Let `x` act on `A / A^p` as the power of exponent `ξ`, where `A ≠ 1` is an abelian normal
`p`-subgroup, and let `r` be the order of `ξ` modulo `p`. Then `ord(x) = r p^a` for some `a` if and
only if the kernel of the action of `⟨x⟩` on `A` is a `p`-group. This is the comment which follows
the proof of `pp:thm:ordinary` in the paper. -/
theorem exists_orderOf_eq_mul_pow_iff [Finite X] {A : Subgroup X} [A.Normal] [IsMulCommutative A]
    (hA : IsPGroup p A) (hA1 : A ≠ ⊥) {x : X} {ξ : ℤ}
    (hact : ∀ v ∈ A, ∃ w ∈ A, x⁻¹ * v * x = v ^ ξ * w ^ p) :
    (∃ a, orderOf x = orderOf (ξ : ZMod p) * p ^ a) ↔
      IsPGroup p (Subgroup.zpowers x ⊓ Subgroup.centralizer (A : Set X) : Subgroup X) := by
  obtain ⟨E, hE⟩ := IsPGroup.iff_card.1 hA
  have hexp : ∀ v ∈ A, v ^ p ^ E = 1 := fun v hv => by
    rw [← hE]
    exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨v, hv⟩ : A)))
  obtain ⟨v₀, hv₀, hv₀p⟩ : ∃ v₀ ∈ A, ∀ w ∈ A, v₀ ≠ w ^ p := by
    by_contra! h
    exact hA1 ((Subgroup.eq_bot_iff_forall A).2 (eq_one_of_forall_exists_eq_pow hexp h))
  constructor
  · rintro ⟨a, hx⟩ ⟨z, hz, hzA⟩
    obtain ⟨j, rfl⟩ := mem_powers_iff_mem_zpowers.2 hz
    -- `x ^ j` centralizes `A`, hence `ξ ^ j = 1` modulo `p`
    have h1 : orderOf ((ξ ^ j : ℤ) : ZMod p) ∣ orderOf (1 : X) :=
      orderOf_dvd_orderOf_of_not_exists_pow (x := 1) (fun v hv => by
        obtain ⟨w, hw, h⟩ := exists_conj_pow_eq hact j v hv
        refine ⟨w, hw, ?_⟩
        rw [← h, inv_one, one_mul, mul_one, mul_assoc, Subgroup.mem_centralizer_iff.1 hzA v hv,
          inv_mul_cancel_left]) hv₀ hv₀p
    rw [orderOf_one, Nat.dvd_one, orderOf_eq_one_iff, Int.cast_pow] at h1
    obtain ⟨i, hi⟩ := orderOf_dvd_of_pow_eq_one h1
    refine ⟨a, Subtype.ext ?_⟩
    change (x ^ j) ^ p ^ a = 1
    rw [← pow_mul, hi, mul_right_comm, ← hx, pow_mul, pow_orderOf_eq_one, one_pow]
  · intro hker
    have hr := orderOf_dvd_orderOf_of_not_exists_pow hact hv₀ hv₀p
    have hr0 : 0 < orderOf (ξ : ZMod p) := Nat.pos_of_dvd_of_pos hr (orderOf_pos x)
    obtain ⟨j, hj⟩ := hker ⟨_, Subgroup.mem_inf.2 ⟨Subgroup.npow_mem_zpowers x _,
      pow_mem_centralizer_of_pow_eq_one hact hexp (pow_orderOf_eq_one (ξ : ZMod p))⟩⟩
    obtain ⟨t, ht⟩ := hr
    have h1 : orderOf (ξ : ZMod p) * t ∣ orderOf (ξ : ZMod p) * p ^ (E + j) := by
      rw [← ht, pow_add, ← mul_assoc]
      refine orderOf_dvd_of_pow_eq_one ?_
      rw [pow_mul]
      exact congrArg Subtype.val hj
    obtain ⟨a, -, rfl⟩ := (Nat.dvd_prime_pow Fact.out).1 (Nat.dvd_of_mul_dvd_mul_left hr0 h1)
    exact ⟨a, ht⟩

/-- Let `C = ⟨x⟩` act on the finite abelian `p`-group `A`, with kernel of `p`-power order, and let
`x` act on `A / A^p` as the power of exponent `ξ`. Then `|C| = r p^a`, where `r ∣ p - 1`, and `x`
acts on `A / A^p` as the power of an exponent which has order `r` modulo `p`. -/
theorem exists_orderOf_eq_mul_pow [Finite X] {A : Subgroup X} [A.Normal] [IsMulCommutative A]
    (hA : IsPGroup p A) {x : X} {ξ : ℤ}
    (hker : IsPGroup p (Subgroup.zpowers x ⊓ Subgroup.centralizer (A : Set X) : Subgroup X))
    (hact : ∀ v ∈ A, ∃ w ∈ A, x⁻¹ * v * x = v ^ ξ * w ^ p) :
    ∃ (r a : ℕ) (ζ : ℤ), r ∣ p - 1 ∧ orderOf x = r * p ^ a ∧ orderOf (ζ : ZMod p) = r ∧
      ∀ v ∈ A, ∃ w ∈ A, x⁻¹ * v * x = v ^ ζ * w ^ p := by
  by_cases hA1 : A = ⊥
  · -- the kernel of the action is `C`
    rw [Subgroup.eq_bot_iff_forall] at hA1
    obtain ⟨a, ha⟩ := IsPGroup.iff_orderOf.1 hker ⟨x, Subgroup.mem_inf.2 ⟨Subgroup.mem_zpowers x,
      Subgroup.mem_centralizer_iff.2 fun v hv => by rw [hA1 v hv, one_mul, mul_one]⟩⟩
    rw [Subgroup.orderOf_mk] at ha
    exact ⟨1, a, 1, one_dvd _, by rw [ha, one_mul], by simp,
      fun v hv => ⟨1, A.one_mem, by simp [hA1 v hv]⟩⟩
  · obtain ⟨a, ha⟩ := (exists_orderOf_eq_mul_pow_iff hA hA1 hact).2 hker
    have hr0 : 0 < orderOf (ξ : ZMod p) := Nat.pos_of_mul_pos_right (ha ▸ orderOf_pos x)
    have hξ0 : (ξ : ZMod p) ≠ 0 := by
      intro h0
      rw [h0, orderOf_pos_iff, isOfFinOrder_iff_pow_eq_one] at hr0
      obtain ⟨k, hk, h1⟩ := hr0
      rw [zero_pow hk.ne'] at h1
      exact zero_ne_one h1
    exact ⟨_, a, ξ, ZMod.orderOf_dvd_card_sub_one hξ0, ha, rfl, hact⟩

end Semidirect

/-- `pp:thm:ordinary` as it is stated in the introduction. Let `X = C ⋉ A`, where `A` is a finite
abelian `p`-group and `C` is cyclic. If the kernel of the action of `C` on `A` is a `p`-group and
`C` induces a group of scalar automorphisms on `A / Φ(A)`, then
`D_ord(X) = 𝖽(X) + 1 = |C| + 𝖽(A)`. -/
theorem orderedDavenport_eq_card_add_smallDavenport {X : Type*} [Group X] [Finite X]
    (A C : Subgroup X) [A.Normal] [IsMulCommutative A] [IsCyclic C] (hA : IsPGroup p A)
    (hinf : A ⊓ C = ⊥) (hsup : A ⊔ C = ⊤)
    (hker : IsPGroup p (C ⊓ Subgroup.centralizer (A : Set X) : Subgroup X))
    (hact : ∀ c ∈ C, ∃ ξ : ℤ, ∀ v : A, ∃ w ∈ frattini A, (c⁻¹ * v * c : X) = (v : X) ^ ξ * w) :
    orderedDavenport X = Nat.card C + smallDavenport 1 A ∧
      smallDavenport 1 X + 1 = Nat.card C + smallDavenport 1 A := by
  obtain ⟨x, rfl⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq C).1 inferInstance
  obtain ⟨ι, _, b, ⟨e⟩⟩ := exists_mulEquiv_pi_zmod_of_isPGroup (A := A) hA
  obtain ⟨ξ, hξ⟩ := hact x (Subgroup.mem_zpowers x)
  obtain ⟨r, a, ζ, hr, hx, hζ, hactζ⟩ := exists_orderOf_eq_mul_pow hA hker (ξ := ξ) fun v hv => by
    obtain ⟨w, hw, h⟩ := hξ ⟨v, hv⟩
    obtain ⟨u, rfl⟩ := exists_pow_eq_of_mem_frattini e hw
    exact ⟨u, u.property, by simpa using h⟩
  rw [Nat.card_zpowers, hx, smallDavenport_one_of_primary e]
  exact orderedDavenport_eq_and_smallDavenport_eq A e hr hx hinf hsup hζ hactζ

end Davenport

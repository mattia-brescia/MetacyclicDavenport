/-
Copyright (c) 2026 Mattia Brescia. Released under the Apache 2.0 license (see the file LICENSE).
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Span
import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.NoncommRing


/-!
# Ordered product-one subsequences from a filtration of the group algebra

This file proves the upper bound of `pp:thm:ordinary` (Section 7 of arXiv:2612.37532v1): if `X` is
an extension of a finite abelian `p`-group `A`, of type `(p ^ b₁, …, p ^ b_s)`, by a cyclic group
`⟨x⟩` of order `r p ^ a`, where `r ∣ p - 1` and `x` acts on `A / Φ(A)` as multiplication by an
element of order `r` of `𝔽_pˣ`, then every ordered sequence of length
`r p ^ a + ∑ᵢ (p ^ bᵢ - 1)` over `X` has a non-empty ordered subsequence with product `1`.

## The argument

Let `m = r p ^ a`, `δ = ∑ᵢ (p ^ bᵢ - 1)`, let `I` be the augmentation ideal of `𝔽_p[A]` and
`P_j(Z) = ∏_{h < j} (Z - ξ ^ h)`. As in the paper we consider the filtration
`V_t = ∑_{i + j ≥ t} P_j(x) I ^ i` of `𝔽_p[X]`. Every `g = x ^ u v`, with `v ∈ A`, acts on
`V_t / V_{t + 1}` as multiplication by `ξ ^ (t u)`, and `V_{m + δ} = 0`.

The paper describes `V_t` by means of a basis of `𝔽_p[X]`. Here `V_t` is defined as a span, and only
the following facts are used, so that no basis is needed:

* `1 ∈ V_0`;
* `V_t (1 - ξ ^ (-t u) g) ⊆ V_{t + 1}` for `g = x ^ u v`;
* `V_{m + δ} = 0`, since `P_m(x) = x ^ m - 1 = 0` and `I ^ (δ + 1) = 0`.

## Main results

* `Davenport.exists_sublist_prod_eq_one_of_filtration` : the filtration principle, for any monoid.
* `Davenport.augIdeal_pow_eq_bot` : `I ^ (δ + 1) = 0`.
* `Davenport.mapDomain_sub_smul_mem` : an endomorphism of `A` which acts on `A / A ^ p` as the power
  of exponent `c` acts on `I ^ i / I ^ (i + 1)` as multiplication by `c ^ i`.
* `Davenport.mixedFiltration` and `Davenport.ActsAsScalar` : the filtration `V_t`, for an algebra
  over a commutative algebra with an ideal `I`, and the action of the elements on it.
* `Davenport.groupFiltration` and `Davenport.mul_one_sub_single_mem_groupFiltration` : the
  filtration `V_t` of `𝔽_p[X]` and `eq:scalar-filtration`.
* `Davenport.groupFiltration_eq_bot` : `V_{m + δ} = 0`.
* `Davenport.exists_sublist_prod_eq_one_of_primary` : the upper bound of `pp:thm:ordinary`.
-/

@[expose] public section

open Polynomial

namespace Davenport

/-! ### The filtration principle -/

section FiltrationPrinciple

variable {k X : Type*} [CommRing k] [Monoid X]

/-- Let `V 0, V 1, …` be submodules of `k[X]` such that for every `t` and every `g ∈ X` there is a
scalar `c` with `V t (1 - c g) ⊆ V (t + 1)`. Multiplying one such factor for each term of the
ordered sequence `l = g₁ ⋯ g_ℓ` and expanding, one gets an element `1 + q`, where `q` is a linear
combination of products of non-empty ordered subsequences of `l`, with
`V t (1 + q) ⊆ V (t + ℓ)`. -/
theorem exists_mul_one_add_mem (V : ℕ → Submodule k (MonoidAlgebra k X))
    (hV : ∀ (t : ℕ) (g : X), ∃ c : k, ∀ w ∈ V t, w * (1 - MonoidAlgebra.single g c) ∈ V (t + 1))
    (l : List X) (t : ℕ) :
    ∃ q ∈ Submodule.span k
        {f | ∃ s : List X, s.Sublist l ∧ s ≠ [] ∧ f = MonoidAlgebra.single s.prod (1 : k)},
      ∀ w ∈ V t, w * (1 + q) ∈ V (t + l.length) := by
  induction l generalizing t with
  | nil => exact ⟨0, zero_mem _, fun w hw => by simpa using hw⟩
  | cons g l ih =>
    obtain ⟨c, hc⟩ := hV t g
    obtain ⟨q, hq, hqV⟩ := ih (t + 1)
    have hsingle (h : X) : MonoidAlgebra.single h c = c • MonoidAlgebra.single h (1 : k) := by
      simp
    refine ⟨q - MonoidAlgebra.single g c - MonoidAlgebra.single g c * q,
      sub_mem (sub_mem ?_ ?_) ?_, fun w hw => ?_⟩
    · refine Submodule.span_mono ?_ hq
      rintro f ⟨s, hs, hne, rfl⟩
      exact ⟨s, hs.cons g, hne, rfl⟩
    · rw [hsingle]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨[g], ?_, by simp, by simp⟩)
      simp
    · rw [hsingle, smul_mul_assoc]
      refine Submodule.smul_mem _ _ ?_
      clear hqV
      induction hq using Submodule.span_induction with
      | mem f hf =>
        obtain ⟨s, hs, hne, rfl⟩ := hf
        exact Submodule.subset_span ⟨g :: s, hs.cons_cons g, by simp, by simp⟩
      | zero => simp
      | add f₁ f₂ _ _ h₁ h₂ => rw [mul_add]; exact add_mem h₁ h₂
      | smul a f _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h
    · have heq : w * (1 + (q - MonoidAlgebra.single g c - MonoidAlgebra.single g c * q)) =
          w * (1 - MonoidAlgebra.single g c) * (1 + q) := by noncomm_ring
      rw [heq, List.length_cons, add_comm l.length 1, ← add_assoc]
      exact hqV _ (hc w hw)

/-- **The filtration principle.** Let `V 0, V 1, …` be submodules of the monoid algebra `k[X]` with
`1 ∈ V 0` and `V L = 0`, and suppose that for every `t` and every `g ∈ X` there is a scalar `c` such
that `V t (1 - c g) ⊆ V (t + 1)`. Then every ordered sequence of length `L` over `X` has a non-empty
ordered subsequence with product `1`.

When `V t` is the `t`-th power of the augmentation ideal (and `c = 1`) this is Dimitrov's bound by
the Loewy length. -/
theorem exists_sublist_prod_eq_one_of_filtration [Nontrivial k]
    (V : ℕ → Submodule k (MonoidAlgebra k X)) (h0 : 1 ∈ V 0)
    (hV : ∀ (t : ℕ) (g : X), ∃ c : k, ∀ w ∈ V t, w * (1 - MonoidAlgebra.single g c) ∈ V (t + 1))
    {L : ℕ} (hL : V L = ⊥) (l : List X) (hl : l.length = L) :
    ∃ s : List X, s.Sublist l ∧ s ≠ [] ∧ s.prod = 1 := by
  subst hl
  obtain ⟨q, hq, hqV⟩ := exists_mul_one_add_mem V hV l 0
  have h1 : 1 + q = 0 := by
    have := hqV 1 h0
    rwa [one_mul, zero_add, hL, Submodule.mem_bot] at this
  by_contra! hcon
  have hcoeff : q.coeff 1 = 0 := by
    clear hqV h1
    induction hq using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨s, hs, hne, rfl⟩ := hf
      simp [hcon s hs hne]
    | zero => simp
    | add f₁ f₂ _ _ h₁ h₂ => simp [h₁, h₂]
    | smul a f _ h => simp [h]
  have := congrArg (fun f => f.coeff 1) h1
  simp [hcoeff] at this

end FiltrationPrinciple

/-! ### The augmentation ideal of the group algebra of an abelian `p`-group -/

section Augmentation

/-- The sharp form of `Ideal.sup_pow_add_le_pow_sup_pow`. -/
theorem sup_pow_add_add_one_le {R : Type*} [CommRing R] (I J : Ideal R) (n m : ℕ) :
    (I ⊔ J) ^ (n + m + 1) ≤ I ^ (n + 1) ⊔ J ^ (m + 1) := by
  rw [← Ideal.add_eq_sup, ← Ideal.add_eq_sup, add_pow, Ideal.sum_eq_sup]
  refine Finset.sup_le fun i hi => ?_
  by_cases hn : n + 1 ≤ i
  · exact Ideal.mul_le_left.trans (Ideal.mul_le_left.trans
      ((Ideal.pow_le_pow_right hn).trans le_sup_left))
  · exact Ideal.mul_le_left.trans (Ideal.mul_le_right.trans
      ((Ideal.pow_le_pow_right (by omega)).trans le_sup_right))

/-- The pigeonhole principle for powers of a finite sum of ideals. -/
theorem finset_sup_pow_le {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι) (J : ι → Ideal R)
    (d : ι → ℕ) : s.sup J ^ (∑ i ∈ s, d i + 1) ≤ s.sup fun i => J i ^ (d i + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sup_insert, Finset.sum_insert ha]
    exact (sup_pow_add_add_one_le _ _ _ _).trans (sup_le_sup_left ih _)

variable (k A : Type*) [CommRing k] [CommGroup A]

/-- The augmentation ideal of the group algebra `k[A]` of an abelian group `A`: the ideal generated
by the elements `v - 1`, with `v ∈ A`. -/
noncomputable def augIdeal : Ideal (MonoidAlgebra k A) :=
  Ideal.span (Set.range fun v : A => MonoidAlgebra.single v 1 - 1)

variable {k A}

/-- The generators `v - 1` of the augmentation ideal. -/
theorem single_sub_one_mem_augIdeal (v : A) :
    MonoidAlgebra.single v (1 : k) - 1 ∈ augIdeal k A :=
  Ideal.subset_span ⟨v, rfl⟩

/-- If `A` is generated by the elements `y i`, its augmentation ideal is generated by the elements
`y i - 1`. -/
theorem augIdeal_eq_sup {ι : Type*} [Fintype ι] {y : ι → A}
    (hy : Subgroup.closure (Set.range y) = ⊤) :
    augIdeal k A = Finset.univ.sup fun i => Ideal.span {MonoidAlgebra.single (y i) 1 - 1} := by
  apply le_antisymm
  · rw [augIdeal, Ideal.span_le]
    rintro _ ⟨v, rfl⟩
    have hv : v ∈ Subgroup.closure (Set.range y) := hy ▸ Subgroup.mem_top v
    simp only [SetLike.mem_coe]
    induction hv using Subgroup.closure_induction with
    | mem v hv =>
      obtain ⟨i, rfl⟩ := hv
      exact Finset.le_sup (f := fun i => Ideal.span {MonoidAlgebra.single (y i) (1 : k) - 1})
        (Finset.mem_univ i) (Ideal.subset_span rfl)
    | one => simp [MonoidAlgebra.one_def]
    | mul v w _ _ hv hw =>
      have : MonoidAlgebra.single (v * w) (1 : k) - 1 =
          MonoidAlgebra.single v 1 * (MonoidAlgebra.single w 1 - 1) +
            (MonoidAlgebra.single v 1 - 1) := by
        rw [mul_sub, MonoidAlgebra.single_mul_single]; simp
      rw [this]
      exact add_mem (Ideal.mul_mem_left _ _ hw) hv
    | inv v _ hv =>
      have : MonoidAlgebra.single v⁻¹ (1 : k) - 1 =
          -(MonoidAlgebra.single v⁻¹ 1 * (MonoidAlgebra.single v 1 - 1)) := by
        rw [mul_sub, MonoidAlgebra.single_mul_single]; simp [MonoidAlgebra.one_def]
      rw [this]
      exact neg_mem (Ideal.mul_mem_left _ _ hv)
  · refine Finset.sup_le fun i _ => ?_
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact single_sub_one_mem_augIdeal _

/-- If the abelian group `A` is generated by elements `y i` with `(y i) ^ (p ^ b i) = 1`, and `k`
has characteristic `p`, the power of exponent `1 + ∑ i, (p ^ b i - 1)` of the augmentation ideal of
`k[A]` is zero. -/
theorem augIdeal_pow_eq_bot {p : ℕ} [Fact p.Prime] [CharP k p] {ι : Type*} [Fintype ι] {y : ι → A}
    (hy : Subgroup.closure (Set.range y) = ⊤) {b : ι → ℕ} (hb : ∀ i, y i ^ p ^ b i = 1) :
    augIdeal k A ^ (∑ i, (p ^ b i - 1) + 1) = ⊥ := by
  have : CharP (MonoidAlgebra k A) p :=
    charP_of_injective_algebraMap (R := k) (MonoidAlgebra.single_right_injective (m := (1 : A))) p
  rw [augIdeal_eq_sup hy, eq_bot_iff]
  refine (finset_sup_pow_le _ _ _).trans (Finset.sup_le fun i _ => ?_)
  rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos), Ideal.span_singleton_pow,
    sub_pow_char_pow, MonoidAlgebra.single_pow, hb, one_pow, one_pow, ← MonoidAlgebra.one_def,
    sub_self, Ideal.span_singleton_eq_bot.mpr rfl]

/-- The class of `v - 1` modulo the square of the augmentation ideal, as a homomorphism. -/
noncomputable def augClass : A →* Multiplicative (MonoidAlgebra k A ⧸ augIdeal k A ^ 2) :=
  MonoidHom.mk' (fun v => .ofAdd (Ideal.Quotient.mk _ (MonoidAlgebra.single v 1 - 1))) <| by
    intro v w
    rw [← ofAdd_add, ← map_add]
    congr 1
    rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    have : MonoidAlgebra.single (v * w) (1 : k) - 1 -
        (MonoidAlgebra.single v 1 - 1 + (MonoidAlgebra.single w 1 - 1)) =
          (MonoidAlgebra.single v 1 - 1) * (MonoidAlgebra.single w 1 - 1) := by
      have h : MonoidAlgebra.single (v * w) (1 : k) =
          MonoidAlgebra.single v 1 * MonoidAlgebra.single w 1 := by
        rw [MonoidAlgebra.single_mul_single, one_mul]
      rw [h]; ring
    rw [this, pow_two]
    exact Ideal.mul_mem_mul (single_sub_one_mem_augIdeal v) (single_sub_one_mem_augIdeal w)

/-- The homomorphism `augClass` maps `v` to the class of `v - 1`. -/
theorem toAdd_augClass (v : A) : (augClass (k := k) v).toAdd =
    Ideal.Quotient.mk (augIdeal k A ^ 2) (MonoidAlgebra.single v 1 - 1) := rfl

/-- In characteristic `p`, `v ^ c w ^ p - 1 ≡ c (v - 1)` modulo the square of the augmentation
ideal. -/
theorem single_zpow_mul_pow_sub_mem {p : ℕ} [CharP k p] (c : ℤ) (v w : A) :
    MonoidAlgebra.single (v ^ c * w ^ p) (1 : k) - 1 -
      (c : k) • (MonoidAlgebra.single v 1 - 1) ∈ augIdeal k A ^ 2 := by
  have h : (augClass (k := k) (v ^ c * w ^ p)).toAdd =
      c • (augClass (k := k) v).toAdd + p • (augClass (k := k) w).toAdd := by
    rw [map_mul, map_zpow, map_pow, toAdd_mul, toAdd_zpow, toAdd_pow]
  have hp (z : MonoidAlgebra k A ⧸ augIdeal k A ^ 2) : p • z = 0 := by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero, zero_smul, map_zero]
  rw [hp, add_zero, toAdd_augClass, toAdd_augClass, ← map_zsmul,
    Ideal.Quotient.mk_eq_mk_iff_sub_mem, ← Int.cast_smul_eq_zsmul k] at h
  exact h

variable (σ : A →* A)

/-- The algebra endomorphism induced by `σ` maps `v - 1` to `σ v - 1`. -/
theorem mapDomain_single_sub_one (v : A) :
    MonoidAlgebra.mapDomainAlgHom k k σ (MonoidAlgebra.single v 1 - 1) =
      MonoidAlgebra.single (σ v) 1 - 1 := by
  rw [map_sub, map_one, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]

/-- An endomorphism of `A` induces the identity modulo the augmentation ideal. -/
theorem mapDomain_sub_self_mem (z : MonoidAlgebra k A) :
    MonoidAlgebra.mapDomainAlgHom k k σ z - z ∈ augIdeal k A := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add z₁ z₂ h₁ h₂ => rw [map_add, add_sub_add_comm]; exact add_mem h₁ h₂
  | single v c =>
    have : MonoidAlgebra.mapDomainAlgHom k k σ (MonoidAlgebra.single v c) -
        MonoidAlgebra.single v c = MonoidAlgebra.single 1 c *
          ((MonoidAlgebra.single (σ v) 1 - 1) - (MonoidAlgebra.single v 1 - 1)) := by
      rw [sub_sub_sub_cancel_right, mul_sub, MonoidAlgebra.single_mul_single,
        MonoidAlgebra.single_mul_single]
      simp
    rw [this]
    exact Ideal.mul_mem_left _ _
      (sub_mem (single_sub_one_mem_augIdeal _) (single_sub_one_mem_augIdeal _))

/-- An endomorphism of `A` maps the augmentation ideal to itself. -/
theorem mapDomain_mem_augIdeal {z : MonoidAlgebra k A} (hz : z ∈ augIdeal k A) :
    MonoidAlgebra.mapDomainAlgHom k k σ z ∈ augIdeal k A := by
  simpa using add_mem (mapDomain_sub_self_mem σ z) hz

/-- If the endomorphism `σ` acts on `A / A ^ p` as the power of exponent `c`, it acts on
`I / I ^ 2` as multiplication by `c`, where `I` is the augmentation ideal. -/
theorem mapDomain_sub_smul_mem_sq {p : ℕ} [CharP k p] {c : ℤ}
    (hσ : ∀ v, ∃ w, σ v = v ^ c * w ^ p) {z : MonoidAlgebra k A} (hz : z ∈ augIdeal k A) :
    MonoidAlgebra.mapDomainAlgHom k k σ z - (c : k) • z ∈ augIdeal k A ^ 2 := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨v, rfl⟩ := hz
    obtain ⟨w, hw⟩ := hσ v
    rw [mapDomain_single_sub_one, hw]
    exact single_zpow_mul_pow_sub_mem c v w
  | zero => simp
  | add z₁ z₂ _ _ h₁ h₂ => rw [map_add, smul_add, add_sub_add_comm]; exact add_mem h₁ h₂
  | smul a z hz h =>
    have : MonoidAlgebra.mapDomainAlgHom k k σ (a • z) - (c : k) • a • z =
        (MonoidAlgebra.mapDomainAlgHom k k σ a - a) * MonoidAlgebra.mapDomainAlgHom k k σ z +
          a * (MonoidAlgebra.mapDomainAlgHom k k σ z - (c : k) • z) := by
      rw [smul_eq_mul, map_mul, ← mul_smul_comm]; ring
    rw [this]
    refine add_mem ?_ (Ideal.mul_mem_left _ _ h)
    rw [pow_two]
    exact Ideal.mul_mem_mul (mapDomain_sub_self_mem σ a) (mapDomain_mem_augIdeal σ hz)

/-- If the endomorphism `σ` acts on `A / A ^ p` as the power of exponent `c`, it acts on
`I ^ i / I ^ (i + 1)` as multiplication by `c ^ i`, where `I` is the augmentation ideal. -/
theorem mapDomain_sub_smul_mem {p : ℕ} [CharP k p] {c : ℤ}
    (hσ : ∀ v, ∃ w, σ v = v ^ c * w ^ p) (i : ℕ) {z : MonoidAlgebra k A}
    (hz : z ∈ augIdeal k A ^ i) :
    MonoidAlgebra.mapDomainAlgHom k k σ z - (c : k) ^ i • z ∈ augIdeal k A ^ (i + 1) := by
  induction i generalizing z with
  | zero => simpa using mapDomain_sub_self_mem σ z
  | succ i ih =>
    rw [pow_succ] at hz
    refine Submodule.mul_induction_on hz (fun z₁ h₁ z₂ h₂ => ?_) fun z₁ z₂ h₁ h₂ => ?_
    · have : MonoidAlgebra.mapDomainAlgHom k k σ (z₁ * z₂) - (c : k) ^ (i + 1) • (z₁ * z₂) =
          (MonoidAlgebra.mapDomainAlgHom k k σ z₁ - (c : k) ^ i • z₁) *
              MonoidAlgebra.mapDomainAlgHom k k σ z₂ +
            (c : k) ^ i • z₁ * (MonoidAlgebra.mapDomainAlgHom k k σ z₂ - (c : k) • z₂) := by
        rw [map_mul, sub_mul, mul_sub, smul_mul_smul_comm, ← pow_succ]; ring
      rw [this]
      refine add_mem ?_ ?_
      · rw [pow_succ _ (i + 1)]
        exact Ideal.mul_mem_mul (ih h₁) (mapDomain_mem_augIdeal σ h₂)
      · rw [add_assoc, pow_add]
        exact Ideal.mul_mem_mul (Submodule.smul_of_tower_mem _ _ h₁)
          (mapDomain_sub_smul_mem_sq σ hσ h₂)
    · rw [map_add, smul_add, add_sub_add_comm]
      exact add_mem h₁ h₂

end Augmentation

/-! ### The polynomials `P_j` -/

section ScalarPoly

variable {k : Type*} [CommRing k]

/-- The polynomial `P_j(Z) = ∏_{h < j} (Z - ξ ^ h)`. -/
noncomputable def scalarPoly (ξ : k) (j : ℕ) : k[X] :=
  ∏ h ∈ Finset.range j, (X - C (ξ ^ h))

/-- `P_0 = 1`. -/
theorem scalarPoly_zero (ξ : k) : scalarPoly ξ 0 = 1 := by simp [scalarPoly]

/-- `P_{j+1}(Z) = P_j(Z) (Z - ξ ^ j)`. -/
theorem scalarPoly_succ (ξ : k) (j : ℕ) :
    scalarPoly ξ (j + 1) = scalarPoly ξ j * (X - C (ξ ^ j)) :=
  Finset.prod_range_succ _ _

/-- `P_i` divides `P_j` for `i ≤ j`. -/
theorem scalarPoly_dvd (ξ : k) {i j : ℕ} (h : i ≤ j) : scalarPoly ξ i ∣ scalarPoly ξ j :=
  Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_mono h)

/-- `P_j(x) x = P_{j+1}(x) + ξ ^ j P_j(x)`. -/
theorem aeval_scalarPoly_mul {R : Type*} [Ring R] [Algebra k R] (ξ : k) (x : R) (j : ℕ) :
    aeval x (scalarPoly ξ j) * x =
      aeval x (scalarPoly ξ (j + 1)) + ξ ^ j • aeval x (scalarPoly ξ j) := by
  rw [scalarPoly_succ, map_mul, map_sub, aeval_X, aeval_C, mul_sub, ← Algebra.commutes,
    ← Algebra.smul_def, sub_add_cancel]

/-- Since the powers of `ξ` have period `r`, `P_{rN} = P_r ^ N`. -/
theorem scalarPoly_mul {ξ : k} {r : ℕ} (hξ : ξ ^ r = 1) (N : ℕ) :
    scalarPoly ξ (r * N) = scalarPoly ξ r ^ N := by
  induction N with
  | zero => simp [scalarPoly]
  | succ N ih =>
    rw [mul_add_one, pow_succ, ← ih, scalarPoly, Finset.prod_range_add]
    simp only [pow_add, pow_mul, hξ, one_pow, one_mul]
    rfl

/-- If `ξ` has order `r` and the characteristic is `p`, then `P_m = Z ^ m - 1` for
`m = r p ^ a`. -/
theorem scalarPoly_eq [IsDomain k] {p : ℕ} [Fact p.Prime] [CharP k p] {ξ : k} {r : ℕ}
    (hr : 0 < r) (hξ : orderOf ξ = r) (a : ℕ) :
    scalarPoly ξ (r * p ^ a) = X ^ (r * p ^ a) - 1 := by
  have h : scalarPoly ξ r = X ^ r - 1 := by
    have := X_pow_sub_C_eq_prod (hξ ▸ IsPrimitiveRoot.orderOf ξ) hr (one_pow r)
    simpa [scalarPoly] using this.symm
  rw [scalarPoly_mul (hξ ▸ pow_orderOf_eq_one ξ), h, sub_pow_char_pow, one_pow, pow_mul]

end ScalarPoly

/-! ### Elements which act as scalars on a filtration -/

section ActsAsScalar

variable {k R : Type*} [CommRing k] [Ring R] [Algebra k R]

/-- Right multiplication by `g` maps `V t` to itself modulo `V (t + 1)`, and acts there as
multiplication by `c ^ t`, for every `t`. -/
def ActsAsScalar (V : ℕ → Submodule k R) (g : R) (c : k) : Prop :=
  ∀ t, ∀ w ∈ V t, w * g - c ^ t • w ∈ V (t + 1)

namespace ActsAsScalar

variable {V : ℕ → Submodule k R} {g h : R} {c d : k}

/-- The identity acts as the scalar `1`. -/
theorem one (V : ℕ → Submodule k R) : ActsAsScalar V 1 1 := fun t w _ => by simp

/-- The terms of the filtration are stable under an element which acts as a scalar. -/
theorem mul_mem (hV : Antitone V) (hg : ActsAsScalar V g c) {t : ℕ} {w : R} (hw : w ∈ V t) :
    w * g ∈ V t := by
  simpa using add_mem (hV (Nat.le_succ t) (hg t w hw)) (Submodule.smul_mem _ (c ^ t) hw)

/-- If `g` acts as `c` and `h` acts as `d`, then `g h` acts as `c d`. -/
theorem mul (hV : Antitone V) (hg : ActsAsScalar V g c) (hh : ActsAsScalar V h d) :
    ActsAsScalar V (g * h) (c * d) := fun t w hw => by
  have : w * (g * h) - (c * d) ^ t • w =
      (w * g - c ^ t • w) * h + c ^ t • (w * h - d ^ t • w) := by
    rw [sub_mul, smul_sub, smul_smul, mul_pow, smul_mul_assoc, mul_assoc]; abel
  rw [this]
  exact add_mem (hh.mul_mem hV (hg t w hw)) (Submodule.smul_mem _ _ (hh t w hw))

/-- If `g` acts as `c`, then `g ^ u` acts as `c ^ u`. -/
theorem pow (hV : Antitone V) (hg : ActsAsScalar V g c) (u : ℕ) :
    ActsAsScalar V (g ^ u) (c ^ u) := by
  induction u with
  | zero => simpa using one V
  | succ u ih => rw [pow_succ, pow_succ]; exact ih.mul hV hg

/-- If the element `g` of `X` acts on a filtration of the monoid algebra `k[X]` as a scalar `c ≠ 0`,
then `V_t (1 - c ^ (-t) g) ⊆ V_{t + 1}`. -/
theorem mul_one_sub_single_mem {k X : Type*} [Field k] [Monoid X]
    {V : ℕ → Submodule k (MonoidAlgebra k X)} {g : X} {c : k} (hc : c ≠ 0)
    (hg : ActsAsScalar V (MonoidAlgebra.single g 1) c) {t : ℕ} {w : MonoidAlgebra k X}
    (hw : w ∈ V t) : w * (1 - MonoidAlgebra.single g (c ^ t)⁻¹) ∈ V (t + 1) := by
  have : w * (1 - MonoidAlgebra.single g (c ^ t)⁻¹) =
      -(c ^ t)⁻¹ • (w * MonoidAlgebra.single g 1 - c ^ t • w) := by
    rw [neg_smul, smul_sub, smul_smul, inv_mul_cancel₀ (pow_ne_zero t hc), one_smul,
      ← mul_smul_comm, MonoidAlgebra.smul_single, smul_eq_mul, mul_one, mul_sub, mul_one, neg_sub]
  rw [this]
  exact Submodule.smul_mem _ _ (hg t w hw)

end ActsAsScalar

end ActsAsScalar

/-! ### The filtration of the group algebra -/

section MixedFiltration

variable {k B R : Type*} [CommRing k] [CommRing B] [Algebra k B] [Ring R] [Algebra k R]
  (I : Ideal B) (φ : B →ₐ[k] R) (ξ : k) (x : R)

/-- The filtration `V_t = ∑_{i + j ≥ t} P_j(x) I ^ i` of the algebra `R`, where `I` is an ideal of a
commutative algebra `B` with a homomorphism `φ : B → R`, and `x` is an element of `R`. In
`pp:thm:ordinary`, `R = 𝔽_p[X]`, `B = 𝔽_p[A]` and `I` is the augmentation ideal of `B`. -/
noncomputable def mixedFiltration (t : ℕ) : Submodule k R :=
  Submodule.span k {w | ∃ i j : ℕ, t ≤ i + j ∧ ∃ a ∈ I ^ i, w = aeval x (scalarPoly ξ j) * φ a}

variable {I φ ξ x}

/-- `P_j(x) I ^ i ⊆ V_t` for `t ≤ i + j`. -/
theorem mem_mixedFiltration {t i j : ℕ} (h : t ≤ i + j) {a : B} (ha : a ∈ I ^ i) :
    aeval x (scalarPoly ξ j) * φ a ∈ mixedFiltration I φ ξ x t :=
  Submodule.subset_span ⟨i, j, h, a, ha, rfl⟩

/-- `V_t ⊆ V_s` for `s ≤ t`. -/
theorem mixedFiltration_antitone : Antitone (mixedFiltration I φ ξ x) := fun _ _ hst =>
  Submodule.span_mono fun _ ⟨i, j, h, hw⟩ => ⟨i, j, hst.trans h, hw⟩

/-- `1 ∈ V_0`. -/
theorem one_mem_mixedFiltration : 1 ∈ mixedFiltration I φ ξ x 0 := by
  have := mem_mixedFiltration (I := I) (φ := φ) (ξ := ξ) (x := x) (t := 0) (i := 0) (j := 0)
    le_rfl (a := 1) (by simp)
  simpa [scalarPoly_zero] using this

/-- If `P_m(x) = 0` and `I ^ (d + 1) = 0`, then `V_{m + d} = 0`. -/
theorem mixedFiltration_eq_bot {m d : ℕ} (hm : aeval x (scalarPoly ξ m) = 0)
    (hd : I ^ (d + 1) = ⊥) : mixedFiltration I φ ξ x (m + d) = ⊥ := by
  rw [mixedFiltration, Submodule.span_eq_bot]
  rintro w ⟨i, j, h, a, ha, rfl⟩
  by_cases hj : m ≤ j
  · obtain ⟨q, hq⟩ := scalarPoly_dvd ξ hj
    rw [hq, map_mul, hm, zero_mul, zero_mul]
  · have : a ∈ I ^ (d + 1) := Ideal.pow_le_pow_right (by omega) ha
    rw [hd, Ideal.mem_bot] at this
    rw [this, map_zero, mul_zero]

/-- If `b ≡ 1` modulo `I`, then `V_t (φ b - 1) ⊆ V_{t + 1}`. -/
theorem actsAsScalar_of_sub_one_mem {b : B} (hb : b - 1 ∈ I) :
    ActsAsScalar (mixedFiltration I φ ξ x) (φ b) 1 := by
  intro t w hw
  rw [one_pow, one_smul]
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨i, j, h, a, ha, rfl⟩ := hw
    have : aeval x (scalarPoly ξ j) * φ a * φ b - aeval x (scalarPoly ξ j) * φ a =
        aeval x (scalarPoly ξ j) * φ (a * (b - 1)) := by
      rw [map_mul, map_sub, map_one]; noncomm_ring
    rw [this]
    refine mem_mixedFiltration (i := i + 1) (by omega) ?_
    rw [pow_succ]
    exact Ideal.mul_mem_mul ha hb
  | zero => simp
  | add w₁ w₂ _ _ h₁ h₂ => rw [add_mul, add_sub_add_comm]; exact add_mem h₁ h₂
  | smul c w _ h => rw [smul_mul_assoc, ← smul_sub]; exact Submodule.smul_mem _ _ h

/-- If `φ a x = x φ (σ a)`, where the endomorphism `σ` of `B` acts on `I ^ i / I ^ (i + 1)` as
multiplication by `ξ ^ i`, then `V_t (x - ξ ^ t) ⊆ V_{t + 1}`. -/
theorem actsAsScalar_self {σ : B → B} (hσ : ∀ a, φ a * x = x * φ (σ a))
    (hσI : ∀ i, ∀ a ∈ I ^ i, σ a - ξ ^ i • a ∈ I ^ (i + 1)) :
    ActsAsScalar (mixedFiltration I φ ξ x) x ξ := by
  intro t w hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨i, j, h, a, ha, rfl⟩ := hw
    have hσa : σ a ∈ I ^ i := by
      simpa using add_mem (Ideal.pow_le_pow_right (Nat.le_succ i) (hσI i a ha))
        (Submodule.smul_of_tower_mem _ (ξ ^ i) ha)
    have key : aeval x (scalarPoly ξ j) * φ a * x - ξ ^ (i + j) • (aeval x (scalarPoly ξ j) * φ a) =
        aeval x (scalarPoly ξ (j + 1)) * φ (σ a) +
          ξ ^ j • (aeval x (scalarPoly ξ j) * φ (σ a - ξ ^ i • a)) := by
      rw [mul_assoc, hσ, ← mul_assoc, aeval_scalarPoly_mul, map_sub, map_smul, mul_sub, add_mul,
        mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul, ← pow_add, add_comm j i]
      abel
    have hmem : aeval x (scalarPoly ξ j) * φ a * x -
        ξ ^ (i + j) • (aeval x (scalarPoly ξ j) * φ a) ∈ mixedFiltration I φ ξ x (t + 1) := by
      rw [key]
      exact add_mem (mem_mixedFiltration (by omega) hσa)
        (Submodule.smul_mem _ _ (mem_mixedFiltration (i := i + 1) (by omega) (hσI i a ha)))
    rcases h.eq_or_lt with rfl | hlt
    · exact hmem
    · have h' : aeval x (scalarPoly ξ j) * φ a ∈ mixedFiltration I φ ξ x (t + 1) :=
        mem_mixedFiltration hlt ha
      simpa using sub_mem (add_mem hmem (Submodule.smul_mem _ (ξ ^ (i + j)) h'))
        (Submodule.smul_mem _ (ξ ^ t) h')
  | zero => simp
  | add w₁ w₂ _ _ h₁ h₂ => rw [add_mul, smul_add, add_sub_add_comm]; exact add_mem h₁ h₂
  | smul c w _ h =>
    rw [smul_mul_assoc, smul_comm, ← smul_sub]; exact Submodule.smul_mem _ _ h

end MixedFiltration

/-! ### Extensions of an abelian `p`-group by a cyclic group -/

section Group

variable {p : ℕ} [Fact p.Prime]

variable (p) in
/-- The filtration `V_t = ∑_{i + j ≥ t} P_j(x) I ^ i` of `𝔽_p[X]` of Section 7 of the paper, where
`I` is the augmentation ideal of `𝔽_p[A]`. Here `A` is an abelian group with a homomorphism
`j : A → X`, which need not be injective, and `ξ` is the element of `𝔽_p` which occurs in the
polynomials `P_j`. -/
noncomputable abbrev groupFiltration {A X : Type*} [CommGroup A] [Group X] (j : A →* X)
    (ξ : ZMod p) (x : X) : ℕ → Submodule (ZMod p) (MonoidAlgebra (ZMod p) X) :=
  mixedFiltration (augIdeal (ZMod p) A) (MonoidAlgebra.mapDomainAlgHom (ZMod p) (ZMod p) j) ξ
    (MonoidAlgebra.single x 1)

section GroupFiltration

variable {A X : Type*} [CommGroup A] [Group X] (j : A →* X) {x : X} {ξ : ℤ} (σ : A →* A)
  (hσ : ∀ v, j v * x = x * j (σ v)) (hσp : ∀ v, ∃ w, σ v = v ^ ξ * w ^ p)

include hσ hσp

/-- Let `σ` be the endomorphism `v ↦ v ^ x` of `A`, and suppose that it acts on `A / A ^ p` as the
power of exponent `ξ`. Then `x ^ u j(v)` acts on `V_t / V_{t + 1}` as multiplication by
`ξ ^ (t u)`. -/
theorem actsAsScalar_groupFiltration (u : ℕ) (v : A) :
    ActsAsScalar (groupFiltration p j ξ x) (MonoidAlgebra.single (x ^ u * j v) 1)
      ((ξ : ZMod p) ^ u) := by
  set φ : MonoidAlgebra (ZMod p) A →ₐ[ZMod p] MonoidAlgebra (ZMod p) X :=
    MonoidAlgebra.mapDomainAlgHom (ZMod p) (ZMod p) j with hφ
  have hφsingle (v : A) (c : ZMod p) :
      φ (MonoidAlgebra.single v c) = MonoidAlgebra.single (j v) c := by
    simp [hφ]
  -- the generator `x`
  have hact_x : ActsAsScalar (groupFiltration p j ξ x) (MonoidAlgebra.single x 1) (ξ : ZMod p) := by
    refine actsAsScalar_self (σ := MonoidAlgebra.mapDomainAlgHom (ZMod p) (ZMod p) σ)
      (fun a => ?_) fun i a ha => mapDomain_sub_smul_mem σ hσp i ha
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a₁ a₂ h₁ h₂ => simp only [map_add, add_mul, mul_add, h₁, h₂]
    | single v c =>
      have hσsingle : MonoidAlgebra.mapDomainAlgHom (ZMod p) (ZMod p) σ (MonoidAlgebra.single v c) =
          MonoidAlgebra.single (σ v) c := by simp
      rw [hσsingle, hφsingle, hφsingle, MonoidAlgebra.single_mul_single,
        MonoidAlgebra.single_mul_single, hσ, mul_one, one_mul]
  -- the elements of `A`
  have hact_A : ActsAsScalar (groupFiltration p j ξ x) (MonoidAlgebra.single (j v) 1) 1 := by
    rw [← hφsingle]
    exact actsAsScalar_of_sub_one_mem (single_sub_one_mem_augIdeal v)
  have := (hact_x.pow mixedFiltration_antitone u).mul mixedFiltration_antitone hact_A
  rwa [MonoidAlgebra.single_pow, one_pow, MonoidAlgebra.single_mul_single, mul_one, mul_one] at this

/-- `eq:scalar-filtration`: `V_t (1 - ξ ^ (-t u) g) ⊆ V_{t + 1}` for every `t` and every
`g = x ^ u j(v)`, with `v ∈ A`. -/
theorem mul_one_sub_single_mem_groupFiltration (hξ : (ξ : ZMod p) ≠ 0) (t u : ℕ) (v : A)
    {w : MonoidAlgebra (ZMod p) X} (hw : w ∈ groupFiltration p j ξ x t) :
    w * (1 - MonoidAlgebra.single (x ^ u * j v) ((ξ : ZMod p) ^ (t * u))⁻¹) ∈
      groupFiltration p j ξ x (t + 1) := by
  have h := (actsAsScalar_groupFiltration j σ hσ hσp u v).mul_one_sub_single_mem
    (pow_ne_zero u hξ) hw
  rwa [← pow_mul, mul_comm u t] at h

end GroupFiltration

/-- `V_{m + δ} = 0`, where `m = r p ^ a` and `δ = ∑ᵢ (p ^ bᵢ - 1)`: here `A` is generated by
elements `y i` with `(y i) ^ (p ^ b i) = 1`, `x ^ (r p ^ a) = 1` and `ξ` has order `r`. -/
theorem groupFiltration_eq_bot {A X : Type*} [CommGroup A] [Group X] {ι : Type*} [Fintype ι]
    {y : ι → A} (hy : Subgroup.closure (Set.range y) = ⊤) {b : ι → ℕ}
    (hb : ∀ i, y i ^ p ^ b i = 1) (j : A →* X) {x : X} {r a : ℕ} (hr : 0 < r)
    (hx : x ^ (r * p ^ a) = 1) {ξ : ZMod p} (hξ : orderOf ξ = r) :
    groupFiltration p j ξ x (r * p ^ a + ∑ i, (p ^ b i - 1)) = ⊥ := by
  refine mixedFiltration_eq_bot ?_ (augIdeal_pow_eq_bot hy hb)
  rw [scalarPoly_eq hr hξ, map_sub, map_pow, aeval_X, map_one, MonoidAlgebra.single_pow, hx,
    one_pow, MonoidAlgebra.one_def, sub_self]

/-- `pp:thm:ordinary`, upper bound, in terms of a homomorphism `j : A → X` from an abelian group `A`
generated by elements `y i` with `(y i) ^ (p ^ b i) = 1`. Every element of `X` has the form
`x ^ u j(v)`, and `σ` is the endomorphism `v ↦ v ^ x` of `A`. -/
theorem exists_sublist_prod_eq_one_of_hom {A X : Type*} [CommGroup A] [Group X]
    {ι : Type*} [Fintype ι] {y : ι → A} (hy : Subgroup.closure (Set.range y) = ⊤) {b : ι → ℕ}
    (hb : ∀ i, y i ^ p ^ b i = 1) (j : A →* X) {x : X} {r a : ℕ} (hr : 0 < r)
    (hx : x ^ (r * p ^ a) = 1) (hcov : ∀ g : X, ∃ (u : ℕ) (v : A), g = x ^ u * j v) {ξ : ℤ}
    (hξ : orderOf (ξ : ZMod p) = r) (σ : A →* A) (hσ : ∀ v, j v * x = x * j (σ v))
    (hσp : ∀ v, ∃ w, σ v = v ^ ξ * w ^ p) (l : List X)
    (hl : l.length = r * p ^ a + ∑ i, (p ^ b i - 1)) :
    ∃ s : List X, s.Sublist l ∧ s ≠ [] ∧ s.prod = 1 := by
  have hξ0 : (ξ : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, orderOf_zero] at hξ
    omega
  refine exists_sublist_prod_eq_one_of_filtration (groupFiltration p j ξ x)
    one_mem_mixedFiltration (fun t g => ?_) (groupFiltration_eq_bot hy hb j hr hx hξ) l hl
  obtain ⟨u, v, rfl⟩ := hcov g
  exact ⟨_, fun w hw => mul_one_sub_single_mem_groupFiltration j σ hσ hσp hξ0 t u v hw⟩

/-- The group `∏ i, C_{n i}` is generated by its standard generators. -/
theorem closure_range_ofAdd_single {ι : Type*} [Finite ι] [DecidableEq ι] (n : ι → ℕ) :
    Subgroup.closure (Set.range fun i : ι =>
      Multiplicative.ofAdd (Pi.single i 1 : ∀ i, ZMod (n i))) = ⊤ := by
  cases nonempty_fintype ι
  rw [eq_top_iff]
  intro v _
  have hv : v = ∏ i, Multiplicative.ofAdd (Pi.single i 1 : ∀ i, ZMod (n i)) ^
      ((v.toAdd i).cast : ℤ) := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_prod, ← Finset.univ_sum_single v.toAdd]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [toAdd_zpow, toAdd_ofAdd, ← Pi.single_zsmul, zsmul_one, Finset.univ_sum_single,
      ZMod.intCast_zmod_cast]
  rw [hv]
  exact Subgroup.prod_mem _ fun i _ =>
    Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_range_self i)) _

/-- **`pp:thm:ordinary`, upper bound.** Let `A` be a normal abelian subgroup of `X`, direct product
of cyclic groups of orders `p ^ b i`, let `X = A⟨x⟩` with `x ^ (r p ^ a) = 1`, `r ∣ p - 1`, and
suppose that `x` acts on `A / A ^ p` as multiplication by an element `ξ` of order `r` of `𝔽_pˣ`,
represented here by an integer. Then every ordered sequence over `X` of length
`r p ^ a + ∑ i, (p ^ b i - 1)` has a non-empty ordered subsequence with product `1`. -/
theorem exists_sublist_prod_eq_one_of_primary {X : Type*} [Group X] {ι : Type*} [Fintype ι]
    {b : ι → ℕ} (A : Subgroup X) [A.Normal] (e : A ≃* Multiplicative (∀ i, ZMod (p ^ b i)))
    {x : X} {r a : ℕ} (hr : r ∣ p - 1) (hx : x ^ (r * p ^ a) = 1)
    (hsup : A ⊔ Subgroup.zpowers x = ⊤) {ξ : ℤ} (hξ : orderOf (ξ : ZMod p) = r)
    (hact : ∀ v ∈ A, ∃ w ∈ A, x⁻¹ * v * x = v ^ ξ * w ^ p)
    (l : List X) (hl : l.length = r * p ^ a + ∑ i, (p ^ b i - 1)) :
    ∃ s : List X, s.Sublist l ∧ s ≠ [] ∧ s.prod = 1 := by
  classical
  have hp : p.Prime := Fact.out
  have hr0 : 0 < r := Nat.pos_of_dvd_of_pos hr (Nat.sub_pos_of_lt hp.one_lt)
  have hfin : IsOfFinOrder x :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨_, Nat.mul_pos hr0 (pow_pos hp.pos a), hx⟩
  refine exists_sublist_prod_eq_one_of_hom (closure_range_ofAdd_single fun i => p ^ b i)
    (fun i => ?_) (A.subtype.comp e.symm.toMonoidHom) hr0 hx (fun g => ?_) hξ
    (e.toMonoidHom.comp ((MulAut.conjNormal x⁻¹ : MulAut A).toMonoidHom.comp e.symm.toMonoidHom))
    (fun v => ?_) (fun v => ?_) l hl
  · rw [← ofAdd_nsmul, ← Pi.single_nsmul, nsmul_one, CharP.cast_eq_zero, Pi.single_zero, ofAdd_zero]
  · have hg : g ∈ A ⊔ Subgroup.zpowers x := hsup ▸ Subgroup.mem_top g
    rw [sup_comm, Subgroup.mem_sup_of_normal_right] at hg
    obtain ⟨c, hc, v, hv, rfl⟩ := hg
    obtain ⟨u, rfl⟩ := hfin.mem_powers_iff_mem_zpowers.2 hc
    exact ⟨u, e ⟨v, hv⟩, by simp⟩
  · simp [mul_assoc]
  · obtain ⟨w, hw, h⟩ := hact (e.symm v) (e.symm v).property
    refine ⟨e ⟨w, hw⟩, e.symm.injective (Subtype.ext ?_)⟩
    simpa using h

end Group

end Davenport

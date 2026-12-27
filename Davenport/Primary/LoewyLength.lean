/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Invariants.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.GroupTheory.Frattini
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.RingTheory.Nilpotent.Defs
public import Mathlib.RingTheory.SimpleModule.Basic
import Davenport.Primary.GroupAlgebraFiltration
import Davenport.Primary.OrderedDavenport
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.FiniteLength
import Mathlib.RingTheory.HopfAlgebra.Basic


/-!
# The Loewy length of the group algebra of a finite `p`-group

This file proves `app:cor:dimitrov` (Section 9 of arXiv:2612.37532v1): if a finite `p`-group `G` is
the semidirect product of an abelian normal subgroup `A` by a cyclic subgroup `C` which acts
trivially on `A / Φ(A)`, then `D_ord(G) = 𝖽(G) + 1 = L(G)`. Here `L(G)` is the Loewy length of
`𝔽_p[G]`, i.e. the least positive integer `ℓ` with `J ^ ℓ = 0`, where `J` is the Jacobson radical.

## The argument

* The inequality `D_ord(G) ≤ L(G)`, which holds for every finite `p`-group, is quoted in the paper
  from Dimitrov; here it is proved. It is the filtration principle
  `Davenport.exists_sublist_prod_eq_one_of_filtration` for the filtration `J ^ t`, since `1 - g`
  belongs to `J` for every `g ∈ G`.
* For the upper bound we use, as in the paper, the filtration `V_t` of the proof of
  `pp:thm:ordinary` with `ξ = 1`. We have `V_t (1 - g) ⊆ V_{t + 1}` for every `g ∈ G`, and `J` is
  contained in the augmentation ideal, so that `V_t J ⊆ V_{t + 1}` and `J ^ t ⊆ V_t`. If `m = |C|`
  and `δ = ∑ᵢ (p ^ bᵢ - 1)`, where `A` has type `(p ^ b₁, …, p ^ b_s)`, then `V_{m + δ} = 0` and
  `L(G) ≤ m + δ`.
* By `pp:thm:ordinary`, `m + δ = 𝖽(G) + 1 = D_ord(G)`.

## Main results

* `Davenport.loewyLength` : the Loewy length of a ring; it is the nilpotency class of the Jacobson
  radical, by `Davenport.loewyLength_eq_nilpotencyClass`.
* `Davenport.mem_jacobson_iff_lift_one_eq_zero` : if `G` is a finite `p`-group, the Jacobson radical
  of `𝔽_p[G]` is the augmentation ideal.
* `Davenport.orderedDavenport_le_loewyLength` : Dimitrov's inequality `D_ord(G) ≤ L(G)`.
* `Davenport.loewyLength_le_of_primary` : the upper bound for `L(G)`.
* `Davenport.orderedDavenport_eq_loewyLength` : `app:cor:dimitrov`.
-/

@[expose] public section

namespace Davenport

/-! ### The Loewy length of a ring -/

section LoewyLength

variable {R : Type*} [Ring R]

variable (R) in
/-- The *Loewy length* of a ring `R` with nilpotent Jacobson radical: the least positive integer `ℓ`
such that the `ℓ`-th power of the Jacobson radical of `R` is zero. -/
noncomputable def loewyLength : ℕ :=
  sInf {ℓ : ℕ | 1 ≤ ℓ ∧ Ring.jacobson R ^ ℓ = ⊥}

/-- If the Jacobson radical is nilpotent, the infimum in the definition of the Loewy length is a
minimum. -/
theorem isLeast_loewyLength (h : IsNilpotent (Ring.jacobson R)) :
    IsLeast {ℓ : ℕ | 1 ≤ ℓ ∧ Ring.jacobson R ^ ℓ = ⊥} (loewyLength R) := by
  refine ⟨Nat.sInf_mem ?_, fun ℓ hℓ => Nat.sInf_le hℓ⟩
  obtain ⟨n, hn⟩ := h
  refine ⟨n + 1, Nat.le_add_left 1 n, ?_⟩
  rw [Submodule.pow_succ, hn]
  exact Submodule.bot_mul _

/-- The Loewy length of a non-trivial ring is the nilpotency class of its Jacobson radical, in the
sense of Mathlib. -/
theorem loewyLength_eq_nilpotencyClass [Nontrivial R] :
    loewyLength R = nilpotencyClass (Ring.jacobson R) := by
  unfold loewyLength nilpotencyClass
  congr 1
  ext ℓ
  simp only [Set.mem_ofPred_eq, Submodule.zero_eq_bot, and_iff_right_iff_imp]
  intro h
  by_contra h0
  obtain rfl : ℓ = 0 := by omega
  rw [Submodule.pow_zero, Ideal.one_eq_top] at h
  exact top_ne_bot h

end LoewyLength

/-! ### The Jacobson radical of the group algebra of a finite `p`-group -/

section PGroup

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

/-- A `p`-group `G` acts trivially on every finite simple module over `𝔽_p[G]`. -/
theorem single_smul_eq_of_isSimpleModule (hG : IsPGroup p G) {M : Type*} [AddCommGroup M]
    [Module (MonoidAlgebra (ZMod p) G) M] [IsSimpleModule (MonoidAlgebra (ZMod p) G) M] [Finite M]
    (g : G) (v : M) : MonoidAlgebra.single g (1 : ZMod p) • v = v := by
  -- the group `G` acts on `M`, and `p` divides the order of `M`
  let _ : MulAction G M := MulAction.compHom M (MonoidAlgebra.of (ZMod p) G)
  have hsmul (h : G) (w : M) : h • w = MonoidAlgebra.single h (1 : ZMod p) • w := rfl
  have hpM : p ∣ Nat.card M := by
    have hM : IsPGroup p (Multiplicative M) := fun w => ⟨1, by
      apply Multiplicative.toAdd.injective
      rw [pow_one, toAdd_pow, toAdd_one, ← Nat.cast_smul_eq_nsmul (MonoidAlgebra (ZMod p) G),
        ← map_natCast (algebraMap (ZMod p) (MonoidAlgebra (ZMod p) G)), CharP.cast_eq_zero,
        map_zero, zero_smul]⟩
    have := IsSimpleModule.nontrivial (MonoidAlgebra (ZMod p) G) M
    exact hM.card_eq_or_dvd.resolve_left (Finite.one_lt_card (α := M)).ne'
  -- hence there is a non-zero fixed point `b`, and `M = 𝔽_p[G] b`
  obtain ⟨b, hb, hb0⟩ := hG.exists_fixed_point_of_prime_dvd_card_of_fixed_point M hpM (a := 0)
    (fun h => by rw [hsmul, smul_zero])
  obtain ⟨r, rfl⟩ :=
    IsSimpleModule.toSpanSingleton_surjective (MonoidAlgebra (ZMod p) G) hb0.symm v
  -- all the multiples of `b` are fixed points
  rw [LinearMap.toSpanSingleton_apply]
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add r₁ r₂ h₁ h₂ => rw [add_smul, smul_add, h₁, h₂]
  | single h c =>
    have h1 (u : G) : MonoidAlgebra.single u c • b = MonoidAlgebra.single (1 : G) c • b := by
      calc MonoidAlgebra.single u c • b
          = MonoidAlgebra.single (1 : G) c • MonoidAlgebra.single u (1 : ZMod p) • b := by
            rw [smul_smul, MonoidAlgebra.single_mul_single, one_mul, mul_one]
        _ = MonoidAlgebra.single (1 : G) c • b := by rw [← hsmul, hb u]
    rw [smul_smul, MonoidAlgebra.single_mul_single, one_mul, h1, h1 h]

/-- If `G` is a finite `p`-group, the elements `1 - g`, with `g ∈ G`, belong to the Jacobson radical
of `𝔽_p[G]`. -/
theorem one_sub_single_mem_jacobson [Finite G] (hG : IsPGroup p G) (g : G) :
    1 - MonoidAlgebra.single g (1 : ZMod p) ∈ Ring.jacobson (MonoidAlgebra (ZMod p) G) := by
  rw [Ring.jacobson, Module.jacobson, Submodule.mem_sInf]
  intro I hI
  have := isSimpleModule_iff_isCoatom.2 hI
  have : Finite (MonoidAlgebra (ZMod p) G) := Module.finite_of_finite (ZMod p)
  have : Finite (MonoidAlgebra (ZMod p) G ⧸ I) :=
    .of_surjective _ (Submodule.Quotient.mk_surjective I)
  have h := single_smul_eq_of_isSimpleModule hG g (Submodule.Quotient.mk (p := I) 1)
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one] at h
  exact (Submodule.Quotient.eq I).1 h.symm

end PGroup

section Augmentation

variable {k G : Type*} [Field k] [Monoid G]

/-- Every element `q` of the monoid algebra `k[G]` differs from its augmentation by a linear
combination of the elements `1 - g`, with `g ∈ G`. -/
theorem sub_algebraMap_lift_one_mem_span (q : MonoidAlgebra k G) :
    q - algebraMap k (MonoidAlgebra k G) (MonoidAlgebra.lift k k G 1 q) ∈
      Submodule.span k (Set.range fun g : G => 1 - MonoidAlgebra.single g (1 : k)) := by
  induction q using MonoidAlgebra.induction_linear with
  | zero => simp
  | add q₁ q₂ h₁ h₂ => rw [map_add, map_add, add_sub_add_comm]; exact add_mem h₁ h₂
  | single g c =>
    have h : MonoidAlgebra.single g c - algebraMap k (MonoidAlgebra k G)
        (MonoidAlgebra.lift k k G 1 (MonoidAlgebra.single g c)) =
          -c • (1 - MonoidAlgebra.single g (1 : k)) := by
      rw [MonoidAlgebra.lift_single, MonoidHom.one_apply, smul_eq_mul, mul_one,
        Algebra.algebraMap_eq_smul_one, neg_smul, smul_sub, neg_sub, MonoidAlgebra.smul_single,
        smul_eq_mul, mul_one]
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)

/-- The Jacobson radical of `k[G]` is contained in the kernel of the augmentation, which is a
homomorphism onto a field. -/
theorem lift_one_eq_zero_of_mem_jacobson {q : MonoidAlgebra k G}
    (hq : q ∈ Ring.jacobson (MonoidAlgebra k G)) : MonoidAlgebra.lift k k G 1 q = 0 := by
  let ε : MonoidAlgebra k G →+* k := (MonoidAlgebra.lift k k G 1).toRingHom
  have : RingHomSurjective ε := ⟨fun c => ⟨MonoidAlgebra.single 1 c, by simp [ε]⟩⟩
  have h := Ring.le_comap_jacobson ε hq
  rwa [IsSemisimpleRing.jacobson_eq_bot, Ideal.mem_comap, Ideal.mem_bot] at h

/-- The Jacobson radical of `k[G]` is contained in the subspace spanned by the elements `1 - g`,
with `g ∈ G`. -/
theorem mem_span_one_sub_single_of_mem_jacobson {q : MonoidAlgebra k G}
    (hq : q ∈ Ring.jacobson (MonoidAlgebra k G)) :
    q ∈ Submodule.span k (Set.range fun g : G => 1 - MonoidAlgebra.single g (1 : k)) := by
  have h := sub_algebraMap_lift_one_mem_span q
  rwa [lift_one_eq_zero_of_mem_jacobson hq, map_zero, sub_zero] at h

/-- Let `V 0 ⊇ V 1 ⊇ …` be subspaces of `k[G]` such that `1 ∈ V 0` and `V t (1 - g) ⊆ V (t + 1)` for
every `t` and every `g ∈ G`. Then `J ^ t ⊆ V t` for every `t`, where `J` is the Jacobson radical of
`k[G]`. -/
theorem mem_of_mem_jacobson_pow {V : ℕ → Submodule k (MonoidAlgebra k G)} (hV : Antitone V)
    (h0 : 1 ∈ V 0)
    (hVg : ∀ (t : ℕ) (g : G), ∀ w ∈ V t, w * (1 - MonoidAlgebra.single g 1) ∈ V (t + 1))
    (t : ℕ) {q : MonoidAlgebra k G} (hq : q ∈ Ring.jacobson (MonoidAlgebra k G) ^ t) : q ∈ V t := by
  -- `V t J ⊆ V (t + 1)`
  have hVJ (t : ℕ) (w : MonoidAlgebra k G) (hw : w ∈ V t) (q : MonoidAlgebra k G)
      (hq : q ∈ Ring.jacobson (MonoidAlgebra k G)) : w * q ∈ V (t + 1) := by
    have h := mem_span_one_sub_single_of_mem_jacobson hq
    clear hq
    induction h using Submodule.span_induction with
    | mem q hq => obtain ⟨g, rfl⟩ := hq; exact hVg t g w hw
    | zero => simp
    | add q₁ q₂ _ _ h₁ h₂ => rw [mul_add]; exact add_mem h₁ h₂
    | smul c q _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h
  induction t generalizing q with
  | zero =>
    -- `V 0` is the whole algebra
    clear hq
    induction q using MonoidAlgebra.induction_linear with
    | zero => exact zero_mem _
    | add q₁ q₂ h₁ h₂ => exact add_mem h₁ h₂
    | single g c =>
      have h := Submodule.smul_mem _ c (sub_mem h0 (hV zero_le_one (hVg 0 g 1 h0)))
      simpa using h
  | succ t ih =>
    rw [Submodule.pow_succ] at hq
    exact Submodule.mul_induction_on hq (fun w hw q hq => hVJ t w (ih hw) q hq)
      fun _ _ h₁ h₂ => add_mem h₁ h₂

end Augmentation

/-! ### Dimitrov's inequality -/

section Dimitrov

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]

/-- If `G` is a finite `p`-group, the Jacobson radical of `𝔽_p[G]` is the augmentation ideal, i.e.
the kernel of the homomorphism `𝔽_p[G] → 𝔽_p` which maps every element of `G` to `1`. -/
theorem mem_jacobson_iff_lift_one_eq_zero (hG : IsPGroup p G) {q : MonoidAlgebra (ZMod p) G} :
    q ∈ Ring.jacobson (MonoidAlgebra (ZMod p) G) ↔
      MonoidAlgebra.lift (ZMod p) (ZMod p) G 1 q = 0 := by
  refine ⟨lift_one_eq_zero_of_mem_jacobson, fun h => ?_⟩
  have h1 := sub_algebraMap_lift_one_mem_span q
  rw [h, map_zero, sub_zero] at h1
  have h2 : Submodule.span (ZMod p)
      (Set.range fun g : G => 1 - MonoidAlgebra.single g (1 : ZMod p)) ≤
        (Ring.jacobson (MonoidAlgebra (ZMod p) G)).restrictScalars (ZMod p) := by
    rw [Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    exact one_sub_single_mem_jacobson hG g
  exact h2 h1

variable (p G) in
/-- The Jacobson radical of `𝔽_p[G]` is nilpotent, for every finite group `G`. -/
theorem isNilpotent_jacobson_monoidAlgebra :
    IsNilpotent (Ring.jacobson (MonoidAlgebra (ZMod p) G)) := by
  have : IsArtinianRing (MonoidAlgebra (ZMod p) G) := .of_finite (ZMod p) _
  exact IsSemiprimaryRing.isNilpotent

/-- **Dimitrov's inequality** `D_ord(G) ≤ L(G)`, for every finite `p`-group `G`, where `L(G)` is the
Loewy length of `𝔽_p[G]`. If the ordered sequence `g₁ ⋯ g_ℓ` has no non-empty subsequence with
product `1`, then the coefficient of `1` in the element `(1 - g₁) ⋯ (1 - g_ℓ)` of `J ^ ℓ` is `1`, so
that `J ^ ℓ ≠ 0`. The paper quotes this inequality from Dimitrov. -/
theorem orderedDavenport_le_loewyLength (hG : IsPGroup p G) :
    orderedDavenport G ≤ loewyLength (MonoidAlgebra (ZMod p) G) := by
  obtain ⟨h1, hL⟩ := (isLeast_loewyLength (isNilpotent_jacobson_monoidAlgebra p G)).1
  refine Nat.sInf_le ⟨h1, exists_sublist_prod_eq_one_of_filtration
    (fun t => (Ring.jacobson (MonoidAlgebra (ZMod p) G) ^ t).restrictScalars (ZMod p)) ?_
    (fun t g => ⟨1, fun w hw => ?_⟩) ?_⟩
  · rw [Submodule.restrictScalars_mem, Submodule.pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  · exact Ideal.mul_mem_mul hw (one_sub_single_mem_jacobson hG g)
  · rw [hL, Submodule.restrictScalars_bot]

end Dimitrov

/-! ### The upper bound for the Loewy length -/

section UpperBound

variable {p : ℕ} [Fact p.Prime]

/-- `app:cor:dimitrov`, upper bound, in terms of a homomorphism `j : A → G` from an abelian group
`A` generated by elements `y i` with `(y i) ^ (p ^ b i) = 1`. Every element of `G` has the form
`x ^ u j(v)`, and `σ` is the endomorphism `v ↦ v ^ x` of `A`, which is trivial on `A / A ^ p`. The
filtration is the one of `Davenport.exists_sublist_prod_eq_one_of_hom`, with `ξ = 1`. -/
theorem loewyLength_le_of_hom {A G : Type*} [CommGroup A] [Group G]
    {ι : Type*} [Fintype ι] {y : ι → A} (hy : Subgroup.closure (Set.range y) = ⊤) {b : ι → ℕ}
    (hb : ∀ i, y i ^ p ^ b i = 1) (j : A →* G) {x : G} {a : ℕ} (hx : x ^ p ^ a = 1)
    (hcov : ∀ g : G, ∃ (u : ℕ) (v : A), g = x ^ u * j v) (σ : A →* A)
    (hσ : ∀ v, j v * x = x * j (σ v)) (hσp : ∀ v, ∃ w, σ v = v * w ^ p) :
    loewyLength (MonoidAlgebra (ZMod p) G) ≤ p ^ a + ∑ i, (p ^ b i - 1) := by
  set φ : MonoidAlgebra (ZMod p) A →ₐ[ZMod p] MonoidAlgebra (ZMod p) G :=
    MonoidAlgebra.mapDomainAlgHom (ZMod p) (ZMod p) j with hφ
  set z : MonoidAlgebra (ZMod p) G := MonoidAlgebra.single x 1 with hz
  set V := mixedFiltration (augIdeal (ZMod p) A) φ (1 : ZMod p) z with hVdef
  have hV : Antitone V := mixedFiltration_antitone
  have hφsingle (v : A) (c : ZMod p) :
      φ (MonoidAlgebra.single v c) = MonoidAlgebra.single (j v) c := by
    simp [hφ]
  -- the generator `x`
  have hact_x : ActsAsScalar V z (1 : ZMod p) := by
    refine actsAsScalar_self (σ := MonoidAlgebra.mapDomainAlgHom (ZMod p) (ZMod p) σ)
      (fun q => ?_) fun i q hq => ?_
    · induction q using MonoidAlgebra.induction_linear with
      | zero => simp
      | add q₁ q₂ h₁ h₂ => simp only [map_add, add_mul, mul_add, h₁, h₂]
      | single v c =>
        have hσsingle : MonoidAlgebra.mapDomainAlgHom (ZMod p) (ZMod p) σ
            (MonoidAlgebra.single v c) = MonoidAlgebra.single (σ v) c := by simp
        rw [hσsingle, hφsingle, hφsingle, hz, MonoidAlgebra.single_mul_single,
          MonoidAlgebra.single_mul_single, hσ, mul_one, one_mul]
    · simpa using mapDomain_sub_smul_mem (k := ZMod p) (c := 1) σ (by simpa using hσp) i hq
  -- the elements of `A`
  have hact_A (v : A) : ActsAsScalar V (MonoidAlgebra.single (j v) 1) 1 := by
    rw [← hφsingle]
    exact actsAsScalar_of_sub_one_mem (single_sub_one_mem_augIdeal v)
  -- `eq:scalar-filtration`, with `ξ = 1`
  have hVg (t : ℕ) (g : G) (w : MonoidAlgebra (ZMod p) G) (hw : w ∈ V t) :
      w * (1 - MonoidAlgebra.single g 1) ∈ V (t + 1) := by
    obtain ⟨u, v, rfl⟩ := hcov g
    have hg : ActsAsScalar V (MonoidAlgebra.single (x ^ u * j v) 1) (1 : ZMod p) := by
      have := (hact_x.pow hV u).mul hV (hact_A v)
      rwa [hz, MonoidAlgebra.single_pow, one_pow, MonoidAlgebra.single_mul_single, mul_one] at this
    simpa using hg.mul_one_sub_single_mem one_ne_zero hw
  have hbot : V (p ^ a + ∑ i, (p ^ b i - 1)) = ⊥ := by
    refine mixedFiltration_eq_bot ?_ (augIdeal_pow_eq_bot hy hb)
    have h := scalarPoly_eq (k := ZMod p) (p := p) one_pos (orderOf_one) a
    rw [one_mul] at h
    rw [h, map_sub, map_pow, Polynomial.aeval_X, map_one, hz, MonoidAlgebra.single_pow, hx,
      one_pow, MonoidAlgebra.one_def, sub_self]
  refine Nat.sInf_le ⟨?_, eq_bot_iff.2 fun q hq => ?_⟩
  · have := Nat.one_le_pow a p (Fact.out : p.Prime).pos
    omega
  · have := mem_of_mem_jacobson_pow hV one_mem_mixedFiltration hVg _ hq
    rwa [hbot] at this

/-- **`app:cor:dimitrov`, upper bound.** Let `A` be a normal subgroup of `G`, direct product of
cyclic groups of orders `p ^ b i`, and let `G = A⟨x⟩` with `x ^ (p ^ a) = 1`. If `x` acts trivially
on `A / A ^ p`, then `L(G) ≤ p ^ a + ∑ i, (p ^ b i - 1)`. -/
theorem loewyLength_le_of_primary {G : Type*} [Group G] {ι : Type*} [Fintype ι] {b : ι → ℕ}
    (A : Subgroup G) [A.Normal] (e : A ≃* Multiplicative (∀ i, ZMod (p ^ b i))) {x : G} {a : ℕ}
    (hx : x ^ p ^ a = 1) (hsup : A ⊔ Subgroup.zpowers x = ⊤)
    (hact : ∀ v ∈ A, ∃ w ∈ A, x⁻¹ * v * x = v * w ^ p) :
    loewyLength (MonoidAlgebra (ZMod p) G) ≤ p ^ a + ∑ i, (p ^ b i - 1) := by
  classical
  have hfin : IsOfFinOrder x :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨_, pow_pos (Fact.out : p.Prime).pos a, hx⟩
  refine loewyLength_le_of_hom (closure_range_ofAdd_single fun i => p ^ b i)
    (fun i => ?_) (A.subtype.comp e.symm.toMonoidHom) hx (fun g => ?_)
    (e.toMonoidHom.comp ((MulAut.conjNormal x⁻¹ : MulAut A).toMonoidHom.comp e.symm.toMonoidHom))
    (fun v => ?_) (fun v => ?_)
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

end UpperBound

/-! ### The corollary -/

section Corollary

open scoped IsMulCommutative

variable {p : ℕ} [Fact p.Prime]

/-- A finite abelian `p`-group is a direct product of cyclic groups whose orders are powers of
`p`. -/
theorem exists_mulEquiv_pi_zmod_of_isPGroup {A : Type*} [CommGroup A] [Finite A]
    (hA : IsPGroup p A) : ∃ (ι : Type) (_ : Fintype ι) (b : ι → ℕ),
      Nonempty (A ≃* Multiplicative (∀ i, ZMod (p ^ b i))) := by
  obtain ⟨ι, _, n, hn, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite A
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 hA
  have hcard : ∏ i, n i = p ^ k := by
    rw [← hk, Nat.card_congr e.toEquiv, Nat.card_pi]
    exact Finset.prod_congr rfl fun i _ => (Nat.card_zmod (n i)).symm
  have hb (i : ι) : ∃ b : ℕ, n i = p ^ b := by
    obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow Fact.out).1
      (hcard ▸ Finset.dvd_prod_of_mem n (Finset.mem_univ i))
    exact ⟨b, hb⟩
  choose b hb using hb
  obtain rfl : n = fun i => p ^ b i := funext hb
  exact ⟨ι, inferInstance, b, ⟨e.trans (MulEquiv.piMultiplicative _).symm⟩⟩

/-- **`app:cor:dimitrov`.** Let `G` be a finite `p`-group which is the semidirect product of an
abelian normal subgroup `A` by a cyclic subgroup `C`. If `C` acts trivially on `A / Φ(A)`, then
`D_ord(G) = 𝖽(G) + 1 = L(G)`, where `L(G)` is the Loewy length of `𝔽_p[G]`.

Unlike in the paper, the case `A = 1` need not be treated separately. -/
theorem orderedDavenport_eq_loewyLength {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G)
    (A C : Subgroup G) [A.Normal] [IsMulCommutative A] [IsCyclic C] (hinf : A ⊓ C = ⊥)
    (hsup : A ⊔ C = ⊤) (hact : ∀ c ∈ C, ∀ v : A, ∃ w ∈ frattini A, (c⁻¹ * v * c : G) = v * w) :
    orderedDavenport G = smallDavenport 1 G + 1 ∧
      orderedDavenport G = loewyLength (MonoidAlgebra (ZMod p) G) := by
  obtain ⟨x, rfl⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq C).1 inferInstance
  obtain ⟨a, ha⟩ := IsPGroup.iff_orderOf.1 hG x
  obtain ⟨ι, _, b, ⟨e⟩⟩ := exists_mulEquiv_pi_zmod_of_isPGroup (A := A) (hG.to_subgroup A)
  have hactx := hact x (Subgroup.mem_zpowers x)
  -- `D_ord(G) = 𝖽(G) + 1 = m + δ`
  obtain ⟨h₁, h₂⟩ := orderedDavenport_eq_and_smallDavenport_eq_of_frattini A e (one_dvd _)
    (x := x) (a := a) (by rw [ha, one_mul]) hinf hsup (ξ := 1) (by simp) (by simpa using hactx)
  -- `D_ord(G) ≤ L(G) ≤ m + δ`
  have h₃ := orderedDavenport_le_loewyLength hG
  have h₄ : loewyLength (MonoidAlgebra (ZMod p) G) ≤ p ^ a + ∑ i, (p ^ b i - 1) := by
    refine loewyLength_le_of_primary A e (by rw [← ha, pow_orderOf_eq_one]) hsup fun v hv => ?_
    obtain ⟨w, hw, h⟩ := hactx ⟨v, hv⟩
    obtain ⟨u, rfl⟩ := exists_pow_eq_of_mem_frattini e hw
    exact ⟨u, u.property, by simpa using h⟩
  rw [one_mul] at h₁ h₂
  omega

end Corollary

end Davenport

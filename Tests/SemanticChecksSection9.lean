/-
Copyright (c) 2026 Mattia Brescia. Released under the Apache 2.0 license (see the file LICENSE).
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport
public import Mathlib

/-!
# Semantic checks: Section 9 and the introduction

Statements of Section 9 and of the introduction of arXiv:2612.37532v1, written as closely as
possible to the words of the paper and deduced from the statements of the library, together with a
few degenerate cases and examples. Nothing in the library depends on this file. The report is
`Audit/reports/2026-12-27_semantic_review_section9.md`.
-/

@[expose] public section

namespace Davenport.Tests

/-! ## Sequences as functions on positions -/

section Words

variable {G : Type*} [Group G]

/-- The sequence `g₁ ⋯ g_s` contains `k` pairwise disjoint non-empty product-one subsequences whose
lengths satisfy `P`: there are `k` pairwise disjoint non-empty sets of positions, each with a number
of elements satisfying `P`, and the positions of each set can be ordered in such a way that the
product of the corresponding terms is `1`. No definition of the library is used here. -/
def Contains {s : ℕ} (k : ℕ) (P : ℕ → Prop) (g : Fin s → G) : Prop :=
  ∃ I : Fin k → Finset (Fin s), Pairwise (fun i j => Disjoint (I i) (I j)) ∧
    ∀ i, (I i).Nonempty ∧ P (I i).card ∧
      ∃ l : List (Fin s), l.Nodup ∧ (∀ a, a ∈ l ↔ a ∈ I i) ∧ (l.map g).prod = 1

theorem isProductOne_map_iff {ι : Type*} (I : Finset ι) (g : ι → G) :
    IsProductOne (I.val.map g) ↔
      I.Nonempty ∧ ∃ l : List ι, l.Nodup ∧ (∀ a, a ∈ l ↔ a ∈ I) ∧ (l.map g).prod = 1 := by
  unfold IsProductOne prodSet
  rw [ne_eq, Multiset.map_eq_zero, Finset.val_eq_zero, ← ne_eq, Finset.ne_empty_iff_nonempty]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨w, hw, hw1⟩
    obtain ⟨l, hl, rfl⟩ := exists_list_map_eq g hw
    refine ⟨l, ?_, fun a => ?_, hw1⟩
    · rw [← Multiset.coe_nodup, hl]
      exact I.nodup
    · rw [← Multiset.mem_coe, hl, Finset.mem_val]
  · rintro ⟨l, hl, hmem, h1⟩
    refine ⟨l.map g, ?_, h1⟩
    rw [← Multiset.map_coe]
    congr 1
    refine (Multiset.Nodup.ext (Multiset.coe_nodup.2 hl) I.nodup).2 fun a => ?_
    simpa using hmem a

theorem contains_iff {s k : ℕ} {P : ℕ → Prop} {g : Fin s → G} :
    Contains k P g ↔
      HasDisjoint (fun T => IsProductOne T ∧ P T.card) k (Finset.univ.val.map g) := by
  rw [hasDisjoint_iff_indexed]
  refine exists_congr fun I => and_congr_right fun _ => forall_congr' fun i => ?_
  rw [isProductOne_map_iff, Multiset.card_map, Finset.card_val]
  tauto

/-- "The least length of a sequence which guarantees …": the set of the thresholds `s` such that
every sequence of length at least `s` has the property, used by the library in `cor:congruence` and
`cor:eta`, coincides with the set of the `s` such that every sequence of length exactly `s` has
it. -/
theorem setOf_guarantee (k : ℕ) (P : ℕ → Prop) :
    {s : ℕ | ∀ S : Multiset G, s ≤ S.card →
      HasDisjoint (fun T => IsProductOne T ∧ P T.card) k S} =
      {s : ℕ | ∀ g : Fin s → G, Contains k P g} := by
  ext s
  refine ⟨fun h g => contains_iff.2 (h _ (by simp)), fun h S hS => ?_⟩
  obtain ⟨T, hTS, hT⟩ := exists_le_card_eq hS
  induction T using Quotient.inductionOn with | h l =>
  obtain rfl : l.length = s := hT
  have h1 := contains_iff.1 (h l.get)
  rw [Fin.univ_val_map, List.ofFn_get] at h1
  exact h1.mono_seq hTS

theorem sLE_le_iff {ℓ s : ℕ} :
    sLE ℓ G ≤ s ↔ ∀ g : Fin s → G, Contains 1 (· ≤ ℓ) g := by
  have h := Set.ext_iff.1 (setOf_guarantee (G := G) 1 (· ≤ ℓ)) s
  simp only [Set.mem_ofPred_eq, hasDisjoint_one] at h
  rw [sLE_le_natCast_iff, h]

end Words

/-! ## The groups `G(m, n, λ)` -/

section Presented

variable {m n : ℕ} {lam : ℤ}

/-- The subgroup `C = ⟨x⟩` of `G(m,n,λ) = ⟨x, y ∣ x^m = y^n = 1, y^x = y^λ⟩`. -/
abbrev C (m n : ℕ) (lam : ℤ) : Subgroup (MetacyclicGroup m n lam) :=
  Subgroup.zpowers (PresentedGroup.of 0)

/-- The subgroup `N = ⟨y⟩` of `G(m,n,λ)`. -/
abbrev N (m n : ℕ) (lam : ℤ) : Subgroup (MetacyclicGroup m n lam) :=
  Subgroup.zpowers (PresentedGroup.of 1)

/-- `C` acts faithfully on `N` by conjugation. -/
def Faithful (m n : ℕ) (lam : ℤ) : Prop :=
  ∀ c ∈ C m n lam, (∀ a ∈ N m n lam, c⁻¹ * a * c = a) → c = 1

/-- `v_p(t)`, for a prime `p`, is the exponent of `p` in the prime factorization of `t`; in
`app:prop:nonfaithful` and `cor:eta` the library writes `padicValNat p t`. -/
theorem padicValNat_eq {p : ℕ} (hp : p.Prime) (t : ℕ) :
    padicValNat p t = t.primeFactorsList.count p := by
  rw [Nat.primeFactorsList_count_eq, Nat.factorization_def _ hp, Nat.padicValNat_def]

/-- `app:cor:central-quotients` in the words of the paper: normality of `Z` is not a hypothesis. -/
theorem central_quotients_literal (hm : 0 < m) (hn : 0 < n) (hlam : lam ^ m ≡ 1 [ZMOD n])
    (hf : Faithful m n lam) (Z : Subgroup (MetacyclicGroup m n lam))
    (hZ : Z ≤ Subgroup.center (MetacyclicGroup m n lam)) {k : ℕ} (hk : 1 ≤ k) :
    have : Z.Normal := Subgroup.normal_of_le_center hZ
    Nat.card Z ∣ k * n ∧
      smallDavenport k (MetacyclicGroup m n lam ⧸ Z) = k * n / Nat.card Z + m - 2 := by
  intro _
  have h := isSplitMetacyclic_metacyclicGroup hm hn hlam
  have hord := h.faithful_iff.1 hf
  have hdvd := h.natCard_dvd_of_le_center hord hZ
  refine ⟨hdvd.mul_left k, ?_⟩
  rw [bass_multiwise_quotient_center hm hn hlam hord Z hZ hk, Nat.mul_div_assoc k hdvd]

/-- `cor:congruence` in the words of the paper. -/
theorem congruence_literal (hm : 0 < m) (hn : 0 < n) (hlam : lam ^ m ≡ 1 [ZMOD n])
    (hf : Faithful m n lam) {r h ℓ : ℕ} (hr : 0 < r) (hh : h = Nat.gcd n r) (hℓ : ℓ = Nat.lcm n r)
    (hmh : Nat.gcd m h = 1) (hlamh : lam ≡ 1 [ZMOD h]) :
    (∀ k : ℕ, 1 ≤ k →
      IsLeast {s : ℕ | ∀ g : Fin s → MetacyclicGroup m n lam, Contains k (r ∣ ·) g}
        (k * ℓ + m * h - 1)) ∧
      sInv {j : ℕ | 0 < j ∧ r ∣ j} (MetacyclicGroup m n lam) = (ℓ + m * h - 1 : ℕ) := by
  subst hh hℓ
  have hord := (isSplitMetacyclic_metacyclicGroup hm hn hlam).faithful_iff.1 hf
  refine ⟨fun k hk => ?_, sInv_dvd_card_of_faithful hm hn hlam hord hr hmh hlamh⟩
  rw [← setOf_guarantee]
  exact isLeast_dvd_card_of_faithful hm hn hlam hord hr hmh hlamh hk

/-- `G(4,4,-1)`: the hypotheses of `app:prop:nonfaithful` can hold for a non-faithful action. -/
theorem nonfaithful_example : ¬ Faithful 4 4 (-1) ∧
    ∀ k : ℕ, 1 ≤ k → smallDavenport k (MetacyclicGroup 4 4 (-1)) = 4 * k + 2 := by
  have h := isSplitMetacyclic_metacyclicGroup (m := 4) (n := 4) (lam := -1) (by norm_num)
    (by norm_num) (by decide)
  have hord : orderOf ((-1 : ℤ) : ZMod 4) = 2 := orderOf_eq_prime (by decide) (by decide)
  refine ⟨fun hf => ?_, fun k hk => ?_⟩
  · have := h.faithful_iff.1 hf
    omega
  · rw [h.smallDavenport_eq_of_nonfaithful (fun p hp hpK => ?_) hk]
    · omega
    · rw [h.natCard_zpowers_inf_centralizer, hord] at hpK
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hpK
      exact ⟨le_rfl, by decide⟩

/-- Faithfulness cannot be dropped: the formula fails for `G(2,3,1) ≃ C₆`. -/
theorem faithfulness_needed : smallDavenport 1 (MetacyclicGroup 2 3 1) ≠ 1 * 3 + 2 - 2 := by
  have h := isSplitMetacyclic_metacyclicGroup (m := 2) (n := 3) (lam := 1) (by norm_num)
    (by norm_num) (by decide)
  have h1 := h.mul_add_div_le_smallDavenport_one Nat.prime_two (by
    rw [h.natCard_zpowers_inf_centralizer]; simp) (by norm_num)
  exact ne_of_gt (lt_of_lt_of_le (by norm_num) h1)

end Presented

/-! ## `app:prop:nonsplit` -/

section NonSplit

variable {G : Type*} [Group G]

/-- If `N` is cyclic, the subgroup `N^m` generated by the `m`-th powers of the elements of `N`
consists of `m`-th powers. -/
theorem exists_pow_eq_of_mem_closure {N : Subgroup G} (hN : IsCyclic N) {m : ℕ} {z : G}
    (hz : z ∈ Subgroup.closure {b : G | ∃ a ∈ N, b = a ^ m}) : ∃ a ∈ N, a ^ m = z := by
  obtain ⟨y, rfl⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq N).1 hN
  induction hz using Subgroup.closure_induction with
  | mem b hb =>
    obtain ⟨a, ha, rfl⟩ := hb
    exact ⟨a, ha, rfl⟩
  | one => exact ⟨1, one_mem _, one_pow m⟩
  | mul b c _ _ hb hc =>
    obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := hb
    obtain ⟨_, ⟨j, rfl⟩, rfl⟩ := hc
    exact ⟨y ^ i * y ^ j, mul_mem ⟨i, rfl⟩ ⟨j, rfl⟩, ((Commute.refl y).zpow_zpow i j).mul_pow m⟩
  | inv b _ hb =>
    obtain ⟨a, ha, rfl⟩ := hb
    exact ⟨a⁻¹, inv_mem ha, inv_pow a m⟩

/-- `app:prop:nonsplit` in the words of the paper. -/
theorem nonsplit_literal [Finite G] {m n : ℕ} (N : Subgroup G) [N.Normal] (hN : IsCyclic N)
    (hn : Nat.card N = n) (_hQ : IsCyclic (G ⧸ N)) (hm : Nat.card (G ⧸ N) = m) (hmn : m ∣ n) (x : G)
    (hx : ∀ g : G, ∃ a ∈ N, ∃ i : ℤ, g = a * x ^ i)
    (hxm : x ^ m ∈ Subgroup.closure {b : G | ∃ a ∈ N, b = a ^ m}) :
    (∀ k : ℕ, 1 ≤ k → smallDavenport k G = k * n + m - 2) ∧
      sLE n G ≤ (n + 2 * m - 2 : ℕ) ∧ ∀ g : Fin (n + 2 * m - 2) → G, Contains 1 (· ≤ n) g := by
  subst hn hm
  have hsup : N ⊔ Subgroup.zpowers x = ⊤ := by
    refine (Subgroup.eq_top_iff' _).2 fun g => ?_
    obtain ⟨a, ha, i, rfl⟩ := hx g
    exact Subgroup.mul_mem_sup ha (Subgroup.zpow_mem_zpowers x i)
  rw [← Subgroup.index_eq_card] at hmn hxm ⊢
  have hpow := exists_pow_eq_of_mem_closure hN hxm
  have h := sLE_le_of_nonsplit N hsup hmn hpow
  exact ⟨fun k hk => smallDavenport_of_nonsplit N hsup hmn hpow hk, h, sLE_le_iff.1 h⟩

/-- A group which is not a split extension: `𝖽ₖ(Q₈) = 4k`. -/
theorem nonsplit_example {k : ℕ} (hk : 1 ≤ k) : smallDavenport k (QuaternionGroup 2) = 4 * k := by
  set N : Subgroup (QuaternionGroup 2) := Subgroup.zpowers (QuaternionGroup.a 1)
  have hN : Nat.card N = 4 := by rw [Nat.card_zpowers, QuaternionGroup.orderOf_a_one]
  have hi : N.index = 2 := by
    have h := N.card_mul_index
    rw [hN, Nat.card_eq_fintype_card, QuaternionGroup.card] at h
    omega
  have := Subgroup.normal_of_index_eq_two hi
  have : IsCyclic (QuaternionGroup 2 ⧸ N) :=
    isCyclic_of_prime_card (p := 2) (by rw [← Subgroup.index_eq_card, hi])
  have hexp : Nat.card N = Monoid.exponent (QuaternionGroup 2) := by
    rw [hN, QuaternionGroup.exponent]
    decide
  rw [smallDavenport_of_natCard_eq_exponent N hexp hk, ← hexp, hN, hi]
  omega

end NonSplit

/-! ## The Loewy length and `app:cor:dimitrov` -/

section Loewy

variable {R : Type*} [Ring R]

theorem jacobson_pow_mul_iff (ℓ : ℕ) (x : R) :
    (∀ u ∈ Ring.jacobson R ^ ℓ, u * x = 0) ↔
      ∀ l : List R, l.length = ℓ → (∀ a ∈ l, a ∈ Ring.jacobson R) → l.prod * x = 0 := by
  induction ℓ generalizing x with
  | zero =>
    rw [Submodule.pow_zero, Ideal.one_eq_top]
    refine ⟨fun h l _ _ => h _ Submodule.mem_top, fun h u _ => ?_⟩
    have h1 : x = 0 := by simpa using h [] rfl (by simp)
    rw [h1, mul_zero]
  | succ ℓ ih =>
    constructor
    · intro h l hl hmem
      obtain rfl | ⟨l, v, rfl⟩ := l.eq_nil_or_concat
      · simp at hl
      rw [List.concat_eq_append] at hl hmem ⊢
      rw [List.prod_append, List.prod_singleton, mul_assoc]
      refine (ih (v * x)).1 (fun u hu => ?_) l (by simpa using hl) fun a ha => hmem a (by simp [ha])
      rw [← mul_assoc]
      exact h _ (Submodule.mul_mem_mul hu (hmem v (by simp)))
    · intro h
      have h1 : Ring.jacobson R ^ (ℓ + 1) ≤ LinearMap.ker (LinearMap.toSpanSingleton R R x) := by
        rw [Submodule.pow_succ, Submodule.mul_le]
        intro u hu v hv
        rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul, mul_assoc]
        refine (ih (v * x)).2 (fun l hl hmem => ?_) u hu
        have h2 := h (l ++ [v]) (by simp [hl]) fun a ha => by
          rcases List.mem_append.1 ha with ha | ha
          · exact hmem a ha
          · rwa [List.mem_singleton.1 ha]
        rwa [List.prod_append, List.prod_singleton, mul_assoc] at h2
      exact fun u hu => h1 hu

/-- The condition `J^ℓ = 0` in the definition of `loewyLength`: every product of `ℓ` elements of the
Jacobson radical `J` is zero. The ring need not be commutative. -/
theorem jacobson_pow_eq_bot_iff {ℓ : ℕ} : Ring.jacobson R ^ ℓ = ⊥ ↔
    ∀ l : List R, l.length = ℓ → (∀ a ∈ l, a ∈ Ring.jacobson R) → l.prod = 0 := by
  simpa [Submodule.eq_bot_iff] using jacobson_pow_mul_iff ℓ (1 : R)

/-- If the Jacobson radical is zero, the Loewy length is `1`, not `0`. This is the case of the zero
ring and of the semisimple rings. -/
theorem loewyLength_eq_one (h : Ring.jacobson R = ⊥) : loewyLength R = 1 :=
  le_antisymm (Nat.sInf_le ⟨le_rfl, by rw [Submodule.pow_one, h]⟩)
    (Nat.sInf_mem (s := {ℓ : ℕ | 1 ≤ ℓ ∧ Ring.jacobson R ^ ℓ = ⊥})
      ⟨1, le_rfl, by rw [Submodule.pow_one, h]⟩).1

theorem loewyLength_zero_ring [Subsingleton R] : loewyLength R = 1 :=
  loewyLength_eq_one (Subsingleton.elim _ _)

theorem loewyLength_semisimple {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (h : ¬ p ∣ Nat.card G) : loewyLength (MonoidAlgebra (ZMod p) G) = 1 := by
  have : NeZero (Nat.card G : ZMod p) := ⟨by rwa [Ne, ZMod.natCast_eq_zero_iff]⟩
  exact loewyLength_eq_one (IsSemisimpleRing.jacobson_eq_bot _)

/-- `app:cor:dimitrov` in the words of the paper. The trivial action on `A/Φ(A)` is a statement on
the quotient, and `L(G)` is described by products of elements of the radical. -/
theorem dimitrov_literal {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G] {e : ℕ}
    (hG : Nat.card G = p ^ e) (A C : Subgroup G) [A.Normal] (hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (hC : IsCyclic C) (hinf : ∀ g ∈ A, g ∈ C → g = 1) (hsup : ∀ g : G, ∃ c ∈ C, ∃ a ∈ A, g = a * c)
    (hact : ∀ c ∈ C, ∀ v : A,
      (QuotientGroup.mk (MulAut.conjNormal c⁻¹ v) : A ⧸ frattini A) = QuotientGroup.mk v) :
    orderedDavenport G = smallDavenport 1 G + 1 ∧
      IsLeast {ℓ : ℕ | 1 ≤ ℓ ∧ ∀ l : List (MonoidAlgebra (ZMod p) G), l.length = ℓ →
        (∀ a ∈ l, a ∈ Ring.jacobson (MonoidAlgebra (ZMod p) G)) → l.prod = 0}
        (smallDavenport 1 G + 1) := by
  have : IsMulCommutative A := ⟨⟨fun a b => Subtype.ext (hA a a.property b b.property)⟩⟩
  obtain ⟨h1, h2⟩ := orderedDavenport_eq_loewyLength (p := p) (IsPGroup.of_card hG) A C
    ((Subgroup.eq_bot_iff_forall _).2 fun g hg => hinf g hg.1 hg.2)
    ((Subgroup.eq_top_iff' _).2 fun g => by
      obtain ⟨c, hc, a, ha, rfl⟩ := hsup g
      exact Subgroup.mul_mem_sup ha hc)
    fun c hc v => ⟨v⁻¹ * MulAut.conjNormal c⁻¹ v, QuotientGroup.eq.1 (hact c hc v).symm, by simp⟩
  refine ⟨h1, ?_⟩
  simp only [← jacobson_pow_eq_bot_iff]
  rw [← h1, h2]
  exact isLeast_loewyLength (isNilpotent_jacobson_monoidAlgebra p G)

/-- The case `A = 1`: for a cyclic `p`-group, `D_ord(G) = L(G) = |G|`. -/
theorem dimitrov_cyclic {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G] [IsCyclic G]
    (hG : IsPGroup p G) :
    orderedDavenport G = Nat.card G ∧ loewyLength (MonoidAlgebra (ZMod p) G) = Nat.card G := by
  have h := orderedDavenport_eq_loewyLength hG ⊥ ⊤ (by simp) (by simp)
    fun c _ v => ⟨1, one_mem _, by
      obtain rfl : v = 1 := Subsingleton.elim _ _
      simp⟩
  have h1 := smallDavenport_of_isCyclic (G := G) le_rfl
  have h2 : 0 < Nat.card G := Nat.card_pos
  omega

end Loewy

/-! ## The introduction -/

section Introduction

open SemidirectProduct

/-- The equivalence for the conjecture `f(G) = n` of Babu et al., in the words of the paper. -/
theorem conjecture_iff :
    (∀ (m n : ℕ) (lam : ℤ), 0 < m → 0 < n → lam ^ m ≡ 1 [ZMOD n] → Faithful m n lam →
      fInv (MetacyclicGroup m n lam) = n) ↔
    ∀ (m n : ℕ) (lam : ℤ), 0 < m → 0 < n → lam ^ m ≡ 1 [ZMOD n] → Faithful m n lam →
      ∀ k : ℕ, 1 ≤ k → ∀ s : ℕ, k * n + m - 1 ≤ s →
        ∀ g : Fin s → MetacyclicGroup m n lam, Contains k (· ≤ n) g := by
  refine forall₃_congr fun m n lam => forall₄_congr fun hm hn hlam hf => ?_
  have h := isSplitMetacyclic_metacyclicGroup hm hn hlam
  rw [h.fInv_eq_iff (h.faithful_iff.1 hf)]
  refine forall₂_congr fun k _ => ⟨fun H s hs g => contains_iff.2 (H _ (by simpa using hs)),
    fun H => ?_⟩
  have h1 : k * n + m - 1 ∈ {s : ℕ | ∀ g : Fin s → MetacyclicGroup m n lam,
    Contains k (· ≤ n) g} := H _ le_rfl
  rwa [← setOf_guarantee] at h1

/-- The conventions for the holomorph. In the paper automorphisms act on the right: the product `αβ`
is "first `α`, then `β`", i.e. the product of `β` and `α` in `MulAut C`, and `a^α = α⁻¹aα` is the
image of `a` under `α`. The group used in `fInv_holomorph` is the internal semidirect product, in
this sense, of `C` and of the group of its automorphisms. -/
theorem holomorph_convention {C : Type*} [Group C] :
    ∃ j : (MulAut C)ᵐᵒᵖ →* C ⋊[MonoidHom.id (MulAut C)] MulAut C, Function.Injective j ∧
      (inl : C →* C ⋊[MonoidHom.id (MulAut C)] MulAut C).range.IsComplement' j.range ∧
      ∀ (α : MulAut C) (a : C), (j (.op α))⁻¹ * inl a * j (.op α) = inl (α a) := by
  let j : (MulAut C)ᵐᵒᵖ →* C ⋊[MonoidHom.id (MulAut C)] MulAut C :=
    inr.comp (MulEquiv.inv' (MulAut C)).symm.toMonoidHom
  have hj : j.range = inr.range := by
    refine le_antisymm (by rintro _ ⟨α, rfl⟩; exact ⟨_, rfl⟩) ?_
    rintro _ ⟨α, rfl⟩
    exact ⟨.op α⁻¹, congrArg inr (inv_inv α)⟩
  refine ⟨j, inr_injective.comp (MulEquiv.injective _),
    hj ▸ isComplement'_range_inl_range_inr _, fun α a => ?_⟩
  have h := inl_aut (φ := MonoidHom.id (MulAut C)) α a
  change (inr α⁻¹)⁻¹ * inl a * inr α⁻¹ = inl (α a)
  rw [map_inv] at h ⊢
  rw [inv_inv]
  exact h.symm

/-- `G(6,14,3)` is not a Frobenius group: its centre is not trivial. -/
theorem center_six_fourteen : Subgroup.center (MetacyclicGroup 6 14 3) ≠ ⊥ := by
  obtain ⟨e⟩ := nonempty_metacyclicGroup_six_fourteen_mulEquiv
  intro h
  have h1 : e.symm (.ofAdd 1, 1) ∈ Subgroup.center (MetacyclicGroup 6 14 3) :=
    Subgroup.mem_center_iff.2 fun g => e.injective (by
      rw [map_mul, map_mul, e.apply_symm_apply]
      exact Prod.ext (mul_comm _ _) (by simp))
  rw [h, Subgroup.mem_bot, MulEquiv.map_eq_one_iff] at h1
  exact absurd (congrArg Prod.fst h1) (by decide)

/-- The description of the zero-sum sequences of `thm:phase-lemma` given in the introduction: the
sequences `V` such that `∑ⱼ |𝒫(Z) - 𝒫(Wⱼ)| < M` for every family `(Z; W₁, …, W_ℓ)` are those whose
terms are all equal and those which contain at least `M - 2` copies of a generator. -/
theorem phase_lemma_introduction {M : ℕ} (hM : 2 ≤ M) (V : Multiset (ZMod M))
    (h0 : (0 : ZMod M) ∉ V) (hcard : V.card = M) (hsum : V.sum = 0) :
    (∀ Z W, IsInsertionConfiguration V Z W → insertionWeight Z W < M) ↔
      (∀ a ∈ V, ∀ b ∈ V, a = b) ∨ ∃ g, addOrderOf g = M ∧ M - 2 ≤ V.count g := by
  have h1 : (∀ Z W, IsInsertionConfiguration V Z W → insertionWeight Z W < M) ↔
      ¬ ∃ Z W, IsInsertionConfiguration V Z W ∧ M ≤ insertionWeight Z W := by
    push Not
    rfl
  rw [h1, phase_lemma hM V h0 hsum hcard]
  constructor
  · rintro (⟨b, hb⟩ | ⟨g, w₁, w₂, hg, -, -, hV⟩)
    · refine .inl fun a ha c hc => ?_
      rw [hb] at ha hc
      rw [Multiset.eq_of_mem_replicate ha, Multiset.eq_of_mem_replicate hc]
    · refine .inr ⟨g, hg, ?_⟩
      rw [Multiset.le_count_iff_replicate_le, hV]
      exact Multiset.le_add_right _ _
  · rintro (hb | ⟨g, hg, hle⟩)
    · obtain ⟨b, hbV⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < V.card)
      exact .inl ⟨b, Multiset.eq_replicate.2 ⟨hcard, fun a ha => hb a ha b hbV⟩⟩
    · obtain ⟨U, rfl⟩ := Multiset.le_iff_exists_add.1 (Multiset.le_count_iff_replicate_le.1 hle)
      have hU : U.card = 2 := by
        rw [Multiset.card_add, Multiset.card_replicate] at hcard
        omega
      obtain ⟨w₁, w₂, rfl⟩ := Multiset.card_eq_two.1 hU
      -- the sum of `V` is zero and `M g = 0`, so that `w₁ + w₂ = 2g`
      have hs : w₁ + w₂ = g + g := by
        have h2 : (M - 2) • g + (g + g) = 0 := by
          rw [← two_nsmul, ← add_nsmul, Nat.sub_add_cancel hM]
          exact addOrderOf_dvd_iff_nsmul_eq_zero.1 hg.dvd
        rw [Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_pair] at hsum
        exact add_left_cancel (hsum.trans h2.symm)
      by_cases h₁ : w₁ = g
      · subst h₁
        obtain rfl := add_left_cancel hs
        refine .inl ⟨w₂, ?_⟩
        change _ + Multiset.replicate 2 w₂ = _
        rw [← Multiset.replicate_add, Nat.sub_add_cancel hM]
      · refine .inr ⟨g, w₁, w₂, hg, h₁, fun h₂ => h₁ ?_, rfl⟩
        subst h₂
        exact add_right_cancel hs

/-- The paragraph of the introduction on `D_ord`, for an abstract action `φ` of a cyclic group `C`
on a finite abelian `p`-group `A`. The cases `A = 1` and `C = 1` are included. -/
theorem ordinary_introduction {p : ℕ} [Fact p.Prime] {A C : Type*} [CommGroup A] [Finite A]
    [Group C] [Finite C] [IsCyclic C] (φ : C →* MulAut A) {a b : ℕ} (hA : Nat.card A = p ^ a)
    (hker : Nat.card φ.ker = p ^ b) (hact : ∀ c : C, ∃ ξ : ℤ, ∀ v : A,
      (QuotientGroup.mk (φ c v) : A ⧸ frattini A) = QuotientGroup.mk v ^ ξ) :
    orderedDavenport (A ⋊[φ] C) = smallDavenport 1 (A ⋊[φ] C) + 1 ∧
      smallDavenport 1 (A ⋊[φ] C) + 1 = Nat.card C + smallDavenport 1 A := by
  have : Finite (A ⋊[φ] C) := Finite.of_equiv _ equivProd.symm
  have : (inl : A →* A ⋊[φ] C).range.Normal := by
    rw [range_inl_eq_ker_rightHom]
    infer_instance
  have : IsCyclic (inr : C →* A ⋊[φ] C).range :=
    isCyclic_of_surjective _ (MonoidHom.rangeRestrict_surjective _)
  have : IsMulCommutative (inl : A →* A ⋊[φ] C).range := ⟨⟨by
    rintro ⟨_, v, rfl⟩ ⟨_, w, rfl⟩
    exact Subtype.ext (by simp [← map_mul, mul_comm])⟩⟩
  have hcompl := isComplement'_range_inl_range_inr φ
  let e : A ≃* (inl : A →* A ⋊[φ] C).range := MonoidHom.ofInjective inl_injective
  have h := orderedDavenport_eq_card_add_smallDavenport (p := p) (inl : A →* A ⋊[φ] C).range
    (inr : C →* A ⋊[φ] C).range ((IsPGroup.of_card hA).of_equiv e) hcompl.disjoint.eq_bot
    hcompl.sup_eq_top ?_ ?_
  · rw [← smallDavenport_congr e 1,
      ← Nat.card_congr (MonoidHom.ofInjective (inr_injective (φ := φ))).toEquiv] at h
    exact ⟨h.1.trans h.2.symm, h.2⟩
  · rintro ⟨_, ⟨c, rfl⟩, hc⟩
    have hc' : c ∈ φ.ker := by
      rw [MonoidHom.mem_ker]
      ext v
      simpa using (congrArg left (Subgroup.mem_centralizer_iff.1 hc (inl v) ⟨v, rfl⟩)).symm
    obtain ⟨k, hk⟩ := IsPGroup.of_card hker ⟨c, hc'⟩
    refine ⟨k, Subtype.ext ?_⟩
    change inr c ^ p ^ k = 1
    rw [← map_pow, show c ^ p ^ k = 1 from congrArg Subtype.val hk, map_one]
  · rintro _ ⟨c, rfl⟩
    obtain ⟨ξ, hξ⟩ := hact c⁻¹
    refine ⟨ξ, ?_⟩
    rintro ⟨_, v, rfl⟩
    refine ⟨e ((v ^ ξ)⁻¹ * φ c⁻¹ v), frattini_le_comap_frattini_of_surjective
      (φ := e.toMonoidHom) e.surjective (QuotientGroup.eq.1 (hξ v).symm), ?_⟩
    change (inr c)⁻¹ * inl v * inr c = inl v ^ ξ * inl ((v ^ ξ)⁻¹ * φ c⁻¹ v)
    rw [← map_zpow, ← map_mul, mul_inv_cancel_left, map_inv φ, inl_aut_inv, map_inv]

end Introduction

/-! ## Claims of Section 9 on `e(G)` and `Hol(C_p)`, missing in the library at the first review -/

section Missing

open SemidirectProduct

/-- `𝖽ₖ(Hol(C_p)) = kp + p - 3`; in particular `𝖽(Hol(C_p)) + 1 = 2p - 2`. -/
theorem smallDavenport_holomorph {C : Type*} [Group C] (hp : (Nat.card C).Prime) {k : ℕ}
    (hk : 1 ≤ k) : smallDavenport k (C ⋊[MonoidHom.id (MulAut C)] MulAut C) =
      k * Nat.card C + Nat.card C - 3 := by
  have : Fact (Nat.card C).Prime := ⟨hp⟩
  have : Finite C := Nat.finite_of_card_ne_zero hp.ne_zero
  have : IsCyclic C := isCyclic_of_prime_card rfl
  have : IsCyclic (MulAut C) := (IsCyclic.mulAutMulEquiv C).isCyclic.2 inferInstance
  have : Finite (MulAut C) := Finite.of_equiv _ (IsCyclic.mulAutMulEquiv C).symm.toEquiv
  have : Finite (C ⋊[MonoidHom.id (MulAut C)] MulAut C) := Finite.of_equiv _ equivProd.symm
  have : (inl : C →* C ⋊[MonoidHom.id (MulAut C)] MulAut C).range.Normal := by
    rw [range_inl_eq_ker_rightHom]
    infer_instance
  have : IsCyclic (inl : C →* C ⋊[MonoidHom.id (MulAut C)] MulAut C).range :=
    isCyclic_of_surjective _ (MonoidHom.rangeRestrict_surjective _)
  have : IsCyclic (inr : MulAut C →* C ⋊[MonoidHom.id (MulAut C)] MulAut C).range :=
    isCyclic_of_surjective _ (MonoidHom.rangeRestrict_surjective _)
  rw [bass_multiwise_internal _ _ (isComplement'_range_inl_range_inr _) ?_ hk,
    ← Nat.card_congr (MonoidHom.ofInjective inl_injective).toEquiv,
    ← Nat.card_congr (MonoidHom.ofInjective inr_injective).toEquiv, IsCyclic.card_mulAut,
    Nat.totient_prime hp]
  · have := hp.two_le
    omega
  · rintro _ ⟨σ, rfl⟩ hσ
    have h3 : σ⁻¹ = 1 := by
      ext a
      simpa using congrArg left (hσ (inl a) ⟨a, rfl⟩)
    rw [inv_eq_one.1 h3, map_one]

/-- The invariant `e(G)` of Babu et al.: the largest length of a product-one sequence containing no
proper non-empty product-one subsequence. -/
noncomputable def eInv (G : Type*) [Group G] : ℕ :=
  sSup {n : ℕ | ∃ S : Multiset G, S.card = n ∧ IsProductOne S ∧ ∀ T < S, ¬ IsProductOne T}

/-- "Clearly, `f(G) ≤ e(G) ≤ 𝖽(G) + 1`." -/
theorem fInv_le_eInv_and_le {G : Type*} [Group G] [Finite G] :
    fInv G ≤ eInv G ∧ eInv G ≤ smallDavenport 1 G + 1 := by
  have h1 : ∀ S : Multiset G, (∀ T < S, ¬ IsProductOne T) → S.card ≤ smallDavenport 1 G + 1 := by
    intro S hS
    rcases S.empty_or_exists_mem with rfl | ⟨g, hg⟩
    · simp
    · obtain ⟨U, rfl⟩ := Multiset.exists_cons_of_mem hg
      rw [Multiset.card_cons]
      refine Nat.succ_le_succ (card_le_smallDavenport fun h => ?_)
      obtain ⟨T, hT, hT1⟩ := hasDisjoint_one.1 h
      exact hS T (hT.trans_lt (Multiset.lt_cons_self U g)) hT1
  have hbdd : BddAbove
      {n : ℕ | ∃ S : Multiset G, S.card = n ∧ IsProductOne S ∧ ∀ T < S, ¬ IsProductOne T} :=
    ⟨_, by rintro _ ⟨S, rfl, -, hS⟩; exact h1 S hS⟩
  have hone : 1 ∈
      {n : ℕ | ∃ S : Multiset G, S.card = n ∧ IsProductOne S ∧ ∀ T < S, ¬ IsProductOne T} :=
    ⟨{1}, rfl, ⟨by simp, by simp⟩, fun T hT hT1 =>
      hT1.1 (Multiset.card_eq_zero.1 (by simpa using Multiset.card_lt_card hT))⟩
  refine ⟨Nat.sInf_le ⟨le_csSup hbdd hone, fun S hS => ?_⟩, csSup_le ⟨1, hone⟩ ?_⟩
  · obtain ⟨T, hTS, hT⟩ := exists_isProductOne_of_smallDavenport_lt (S := S) (by omega)
    obtain ⟨U, hU, hmin⟩ := (wellFounded_lt (α := Multiset G)).has_min
      {T | T ≤ S ∧ IsProductOne T} ⟨T, hTS, hT⟩
    exact ⟨U, hU.1, hU.2, le_csSup hbdd
      ⟨U, rfl, hU.2, fun T hT hT1 => hmin T ⟨hT.le.trans hU.1, hT1⟩ hT⟩⟩
  · rintro _ ⟨S, rfl, -, hS⟩
    exact h1 S hS

/-- `f(Hol(C_p)) < e(Hol(C_p)) < 𝖽(Hol(C_p)) + 1` for `p ≥ 5`, from the two results of Babu et al.
which the paper quotes: the three invariants are pairwise distinct for `p = 5`, and
`p + 1 ≤ e(Hol(C_p)) ≤ (3p - 3)/2` for `p > 5`. -/
theorem fInv_lt_eInv_lt {C : Type*} [Group C] (hp : (Nat.card C).Prime) (h5 : 5 ≤ Nat.card C)
    {f e d : ℕ} (hf : f = fInv (C ⋊[MonoidHom.id (MulAut C)] MulAut C))
    (he : e = eInv (C ⋊[MonoidHom.id (MulAut C)] MulAut C))
    (hd : d = smallDavenport 1 (C ⋊[MonoidHom.id (MulAut C)] MulAut C))
    (H₁ : Nat.card C = 5 → f ≠ e ∧ e ≠ d + 1)
    (H₂ : 5 < Nat.card C → Nat.card C + 1 ≤ e ∧ 2 * e ≤ 3 * Nat.card C - 3) :
    d + 1 = 2 * Nat.card C - 2 ∧ f = Nat.card C ∧ f < e ∧ e < d + 1 := by
  have : Finite C := Nat.finite_of_card_ne_zero hp.ne_zero
  have : Finite (MulAut C) := Finite.of_injective _ (DFunLike.coe_injective (F := MulAut C))
  have : Finite (C ⋊[MonoidHom.id (MulAut C)] MulAut C) := Finite.of_equiv _ equivProd.symm
  have h := fInv_le_eInv_and_le (G := C ⋊[MonoidHom.id (MulAut C)] MulAut C)
  rw [← hf, ← he, ← hd] at h
  rw [fInv_holomorph hp] at hf
  rw [smallDavenport_holomorph hp le_rfl] at hd
  omega

end Missing

/-! ## Second round (commit `41cf334`) -/

section SecondRound

/-- The definition of `e(G)` in the library, given for monoids, is the one above. -/
theorem eInv_eq (G : Type*) [Group G] : eInv G = Davenport.eInv G := rfl

/-- Lines 1332–1336: if `p ≥ 5` is prime, then `𝖽(Hol(C_p)) + 1 = 2p - 2`, `f(Hol(C_p)) = p` and
`f(Hol(C_p)) < e(Hol(C_p)) < 𝖽(Hol(C_p)) + 1`. Nothing is assumed on `e(Hol(C_p))`. -/
theorem holomorph_literal {C : Type*} [Group C] {p : ℕ} (hC : Nat.card C = p) (hp : p.Prime)
    (h5 : 5 ≤ p) {f e d : ℕ} (hf : f = fInv (C ⋊[MonoidHom.id (MulAut C)] MulAut C))
    (he : e = eInv (C ⋊[MonoidHom.id (MulAut C)] MulAut C))
    (hd : d = smallDavenport 1 (C ⋊[MonoidHom.id (MulAut C)] MulAut C)) :
    d + 1 = 2 * p - 2 ∧ f = p ∧ f < e ∧ e < d + 1 := by
  subst hC
  have h1 := Davenport.smallDavenport_holomorph hp le_rfl
  have h2 := Davenport.fInv_lt_eInv_lt_holomorph hp h5
  rw [← hd] at h1
  rw [← hf, ← hd, ← eInv_eq, ← he] at h2
  exact ⟨by omega, hf.trans (fInv_holomorph hp), h2⟩

/-- A Frobenius group: a subgroup `1 < H < G` satisfies `H ∩ H^g = 1` for every `g ∉ H`. -/
def IsFrobeniusGroup (G : Type*) [Group G] : Prop :=
  ∃ H : Subgroup G, H ≠ ⊥ ∧ H ≠ ⊤ ∧ ∀ g ∉ H, ∀ h ∈ H, g⁻¹ * h * g ∈ H → h = 1

/-- The definition includes the groups `C_M ⋉ C_q` of the paper, with `M ≥ 2`. -/
theorem isFrobeniusGroup_of_frobeniusData {Q : Type*} [Group Q] {M q : ℕ}
    (F : FrobeniusData Q M q) (hq : q.Prime) (hM : 2 ≤ M) : IsFrobeniusGroup Q := by
  obtain ⟨x, -, hxM, hC⟩ := F.exists_isComplement'
  refine ⟨Subgroup.zpowers x, ?_, ?_, fun g hg h hh hgh => ?_⟩
  · rw [Ne, Subgroup.zpowers_eq_bot]
    rintro rfl
    rw [orderOf_one] at hxM
    omega
  · intro h
    have h1 := F.natCard_eq
    rw [← Subgroup.card_top, ← h, Nat.card_zpowers, hxM] at h1
    have := (Nat.mul_eq_left (by omega)).1 h1.symm
    exact hq.one_lt.ne' this
  · by_contra hne
    have h1 : g⁻¹ * h * g * h⁻¹ = 1 := Subgroup.disjoint_def.1 hC.disjoint
      (F.mem_N_iff.2 (by simp)) (mul_mem hgh (inv_mem hh))
    refine hg (FrobeniusData.centralizer_eq_of_isComplement' hC hh hne ▸
      Subgroup.mem_centralizer_singleton_iff.2 ?_)
    rwa [mul_inv_eq_one, mul_assoc, inv_mul_eq_iff_eq_mul, eq_comm] at h1

/-- The centre of a Frobenius group is trivial. -/
theorem center_eq_bot_of_isFrobeniusGroup {G : Type*} [Group G] (h : IsFrobeniusGroup G) :
    Subgroup.center G = ⊥ := by
  obtain ⟨H, h1, h2, h3⟩ := h
  refine (Subgroup.eq_bot_iff_forall _).2 fun z hz => ?_
  rw [Subgroup.mem_center_iff] at hz
  by_cases hzH : z ∈ H
  · obtain ⟨g, hg⟩ : ∃ g, g ∉ H := by
      by_contra! h
      exact h2 ((Subgroup.eq_top_iff' H).2 h)
    exact h3 g hg z hzH (by rwa [mul_assoc, ← hz g, inv_mul_cancel_left])
  · refine absurd ((Subgroup.eq_bot_iff_forall H).2 fun h hh => h3 z hzH h hh ?_) h1
    rwa [mul_assoc, hz h, inv_mul_cancel_left]

/-- Line 107: `G(6,14,3)` is not a Frobenius group. -/
theorem not_isFrobeniusGroup_six_fourteen : ¬ IsFrobeniusGroup (MetacyclicGroup 6 14 3) :=
  fun h => center_metacyclicGroup_six_fourteen_ne_bot (center_eq_bot_of_isFrobeniusGroup h)

/-- The remark `metamn` (line 441), with its proof: if `|S| = q + M - 1` and `W` is a maximal
`N`-block of `S`, then `|SW⁻¹| ≤ M - 1`, `|W| ≥ q` and `W` contains a product-one subsequence;
moreover `𝖽(Q) = q + M - 2`. -/
theorem metamn_literal {Q : Type*} [Group Q] {M q : ℕ} (F : FrobeniusData Q M q) (hq : q.Prime)
    (hM : 0 < M) :
    (∀ S W : Multiset Q, S.card = q + M - 1 → W ≤ S → IsBlock F.N W →
      (∀ W' ≤ S, IsBlock F.N W' → W ≤ W' → W' = W) →
        S.card - W.card ≤ M - 1 ∧ q ≤ W.card ∧ ∃ T ≤ W, IsProductOne T) ∧
      smallDavenport 1 Q = q + M - 2 := by
  refine ⟨fun S W hS hW hWN hmax => ?_, by simpa using F.smallDavenport_eq hM hq le_rfl⟩
  have : Finite Q := F.finite hM hq.pos
  have : NeZero M := ⟨hM.ne'⟩
  have := F.isMulCommutative_N hq
  obtain ⟨R, rfl⟩ := Multiset.le_iff_exists_add.1 hW
  have hR : R.card ≤ M - 1 := by
    by_contra! hlt
    have h1 : smallDavenport 1 (Multiplicative (ZMod M)) < (R.map F.cls).card := by
      rw [smallDavenport_of_isCyclic le_rfl, Multiset.card_map,
        Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
      omega
    obtain ⟨T, hT, hT1⟩ := exists_isProductOne_of_smallDavenport_lt h1
    obtain ⟨U, hU, rfl⟩ := exists_le_map_eq F.cls hT
    have hUb : IsBlock F.N U := (isBlock_ker_iff_isProductOne_map F.cls).2 hT1
    have hWU : IsBlock F.N (W + U) := by
      rw [F.isBlock_N_iff] at hWN hUb ⊢
      refine ⟨fun h => hWN.1 (add_eq_zero.1 h).1, ?_⟩
      rw [Multiset.map_add, Multiset.sum_add, hWN.2, hUb.2, add_zero]
    have h2 := hmax (W + U) (by gcongr) hWU (Multiset.le_add_right _ _)
    exact hUb.1 (by simpa using h2)
  rw [Multiset.card_add] at hS ⊢
  have hWq : q ≤ W.card := by omega
  exact ⟨by omega, hWq, exists_isProductOne_le_of_isBlock F.commutator_le_N F.mem_ker_of_commute
    hWN (by rwa [F.natCard_N])⟩

/-! ### Claims without a label in Sections 2, 5 and 7

At `41cf334` the library did not state them. It does now, after this review:
`Davenport.isLeast_fInv`, `Davenport.smallDavenport_le_add_mul_fInv`,
`Davenport.sLE_fInv_mul_fInv_le`, `Davenport.fInv_le_fInv_mul_fInv`,
`Davenport.card_partialSums_replicate`, `Davenport.one_faithful_prime_of_prime_pow`,
`Davenport.exists_orderOf_eq_mul_pow_iff`. -/

/-- Lines 164–167: `𝗌_{≤f(G)}(G) = 𝖽(G) + 1`. -/
theorem sLE_fInv (G : Type*) [Group G] [Finite G] :
    sLE (fInv G) G = (smallDavenport 1 G + 1 : ℕ) :=
  le_antisymm (sLE_le_natCast_iff.2 fun _ hS => exists_isProductOne_card_le_fInv hS)
    (smallDavenport_add_one_le_sLE _ G)

theorem fInv_pos (G : Type*) [Group G] [Finite G] : 1 ≤ fInv G := by
  obtain ⟨T, -, hT, h⟩ := exists_isProductOne_card_le_fInv (G := G)
    (S := Multiset.replicate (smallDavenport 1 G + 1) 1) (by simp)
  exact hT.card_pos.trans_le h

/-- Lines 164–167: if `ℓ ≥ 1` and `𝗌_{≤ℓ}(G) ≤ 𝖽(G) + 1`, then `f(G) ≤ ℓ`. -/
theorem fInv_le_of_sLE_le {G : Type*} [Group G] [Finite G] {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (h : sLE ℓ G ≤ (smallDavenport 1 G + 1 : ℕ)) : fInv G ≤ ℓ :=
  Nat.sInf_le ⟨hℓ, fun S hS => sLE_le_natCast_iff.1 h S hS.ge⟩

/-- Line 193: `𝖽ₖ(G) ≤ 𝖽(G) + (k-1)f(G)`. -/
theorem smallDavenport_le_add_mul_fInv (G : Type*) [Group G] [Finite G] (k : ℕ) :
    smallDavenport k G ≤ smallDavenport 1 G + (k - 1) * fInv G :=
  smallDavenport_le_of_forall fun S hS =>
    (hasDisjoint_of_forall_exists (n := smallDavenport 1 G + 1)
      (fun _ hU => exists_isProductOne_card_le_fInv hU) k (by omega)).mono fun _ _ hT => hT.1

/-- Line 193: `𝖽(G) + 1 ≤ 𝗌_{≤f(A)f(G/A)}(G) ≤ f(G/A)𝖽(A) + 𝖽(G/A) + 1` if `A` is normal in `G`. In
particular `𝖽(G) ≤ f(G/A)𝖽(A) + 𝖽(G/A)`, and equality implies `f(G) ≤ f(A)f(G/A)`. -/
theorem sLE_fInv_mul_fInv_le {G : Type*} [Group G] [Finite G] (A : Subgroup G) [A.Normal] :
    (smallDavenport 1 G + 1 : ℕ) ≤ sLE (fInv A * fInv (G ⧸ A)) G ∧
      sLE (fInv A * fInv (G ⧸ A)) G ≤
        (fInv (G ⧸ A) * smallDavenport 1 A + smallDavenport 1 (G ⧸ A) + 1 : ℕ) ∧
      smallDavenport 1 G ≤ fInv (G ⧸ A) * smallDavenport 1 A + smallDavenport 1 (G ⧸ A) ∧
      (smallDavenport 1 G = fInv (G ⧸ A) * smallDavenport 1 A + smallDavenport 1 (G ⧸ A) →
        fInv G ≤ fInv A * fInv (G ⧸ A)) := by
  have h1 := smallDavenport_add_one_le_sLE (fInv A * fInv (G ⧸ A)) G
  have h2 : sLE (fInv A * fInv (G ⧸ A)) G ≤
      (fInv (G ⧸ A) * smallDavenport 1 A + smallDavenport 1 (G ⧸ A) + 1 : ℕ) := by
    have h := sLE_mul_le A (ℓ' := fInv A) (fInv_pos (G ⧸ A))
    rw [sLE_fInv A, sLE_fInv (G ⧸ A), mul_comm (fInv (G ⧸ A)) (fInv A)] at h
    refine h.trans (le_of_eq ?_)
    norm_cast
  have h3 := Nat.cast_le.1 (h1.trans h2)
  exact ⟨h1, h2, by omega, fun he => fInv_le_of_sLE_le
    (Nat.mul_pos (fInv_pos A) (fInv_pos (G ⧸ A))) (by rwa [he])⟩

/-- Line 586: `|𝒫(W)| = ord(b)` if `W` is a non-empty zero-sum sequence whose terms are all equal
to `b`. -/
theorem card_partialSums_replicate {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ] {b : Γ} {k : ℕ}
    (hk : 0 < k) (h : k • b = 0) : (partialSums (List.replicate k b)).card = addOrderOf b := by
  have hb : 0 < addOrderOf b :=
    addOrderOf_pos_iff.2 (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨k, hk, h⟩)
  have h1 : partialSums (List.replicate k b) = (Finset.range (addOrderOf b)).image (· • b) := by
    ext x
    rw [mem_partialSums, Finset.mem_image, List.dropLast_replicate]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨-, hp⟩ := List.prefix_replicate_iff.1 hp
      refine ⟨p.length % addOrderOf b, Finset.mem_range.2 (Nat.mod_lt _ hb), ?_⟩
      rw [hp, List.sum_replicate, List.length_replicate]
      exact mod_addOrderOf_nsmul b _
    · rintro ⟨i, hi, rfl⟩
      have := Nat.le_of_dvd hk (addOrderOf_dvd_of_nsmul_eq_zero h)
      have := Finset.mem_range.1 hi
      exact ⟨List.replicate i b, List.prefix_replicate_iff.2 ⟨by simp; omega, by simp⟩,
        List.sum_replicate _ _⟩
  rw [h1, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  exact nsmul_injOn_Iio_addOrderOf (by simpa using hi) (by simpa using hj) hij

/-- Line 706: if `q` is prime, `e ≥ 1`, `M ∣ q - 1` and `ord_{q^e}(λ) = M`, then the action is
faithful also on the subgroup of order `q`, every sequence over `C_M ⋉ C_{q^e}` of length
`kq^e + M - 1` contains `k` disjoint product-one subsequences of length at most `q^e`, and
`𝖽ₖ = kq^e + M - 2`. -/
theorem one_faithful_prime_pow {q e M : ℕ} {lam : ℤ} (hq : q.Prime) (he : 1 ≤ e) (hM : M ∣ q - 1)
    (hord : orderOf (lam : ZMod (q ^ e)) = M) :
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
      davenportFormula_of_one_faithful_prime hM0 (pow_pos hq.pos e) hlam hq hqe hord' k hk⟩⟩

/-- Line 1020, the implication which is not in `Davenport.exists_orderOf_eq_mul_pow`. Let `x` act
on `A/A^p` as the power of exponent `ξ`, let `r` be the order of `ξ` modulo `p`, and let `v₀ ∈ A` be
not a `p`-th power. If `ord(x) = r p^a`, then the kernel of the action of `⟨x⟩` on `A` is a
`p`-group. -/
theorem isPGroup_kernel {X : Type*} [Group X] [Finite X] {p : ℕ} [Fact p.Prime] {A : Subgroup X}
    [A.Normal] [IsMulCommutative A] {x : X} {ξ : ℤ} {a : ℕ}
    (hact : ∀ v ∈ A, ∃ w ∈ A, x⁻¹ * v * x = v ^ ξ * w ^ p) {v₀ : X} (hv₀ : v₀ ∈ A)
    (hv₀p : ∀ w ∈ A, v₀ ≠ w ^ p) (hx : orderOf x = orderOf (ξ : ZMod p) * p ^ a) :
    IsPGroup p (Subgroup.zpowers x ⊓ Subgroup.centralizer (A : Set X) : Subgroup X) := by
  rintro ⟨z, hz, hzA⟩
  obtain ⟨j, rfl⟩ := mem_powers_iff_mem_zpowers.2 hz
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

end SecondRound

end Davenport.Tests

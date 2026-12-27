/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport
public import Mathlib

/-!
# Semantic checks: the labelled statements of Sections 1-8

Statements of Sections 1-8 of arXiv:2612.37532v1, written as closely as possible to the words of
the paper and deduced from the statements of the library; the filtration `V_t` of Section 7 compared
with its definition in the paper; counterexamples which show that some hypotheses cannot be omitted.
Nothing in the library depends on this file. The report is
`Audit/reports/2026-12-27_semantic_review_labels.md`, second and third round.
-/

@[expose] public section

namespace Davenport.SemanticChecksLabels

section

open scoped Pointwise commutatorElement

/-! ## metacyclic-groups, in the words of the paper -/
section
variable {m n : ℕ} {lam : ℤ}

/-- `L_p = C_G(N/N^p)` as a set of elements centralizing `N/N^p`; then `L_p = N (C ∩ L_p)`. -/
example (hm : 0 < m) (hn : 0 < n) (hl : lam ^ m ≡ 1 [ZMOD n]) {p : ℕ} (hpn : p ∣ n)
    (L : Subgroup (MetacyclicGroup m n lam))
    (hL : ∀ g, g ∈ L ↔ ∀ a ∈ Subgroup.zpowers (PresentedGroup.of 1 : MetacyclicGroup m n lam),
      g⁻¹ * a * g * a⁻¹ ∈ Subgroup.zpowers ((PresentedGroup.of 1 : MetacyclicGroup m n lam) ^ p)) :
    Subgroup.zpowers (PresentedGroup.of 1 : MetacyclicGroup m n lam) ⊔
      (Subgroup.zpowers (PresentedGroup.of 0) ⊓ L) = L := by
  have h := isSplitMetacyclic_metacyclicGroup hm hn hl
  have : L = coordSubgroup (PresentedGroup.of 0) (PresentedGroup.of 1)
      (orderOf (lam : ZMod p)) 1 := by
    ext g; rw [hL, h.mem_coordSubgroup_orderOf_iff hpn]
  subst this
  have := h.zpowers_sup_inf_coordSubgroup (h.orderOf_lam_dvd hpn) 1
  simpa using this

/-- normality of `AB`, both criteria, and the type of the quotient, for `G(m,n,λ)`. -/
example (hm : 0 < m) (hn : 0 < n) (hl : lam ^ m ≡ 1 [ZMOD n]) {t s : ℕ} (ht : t ∣ m) (hs : s ∣ n) :
    ((coordSubgroup (PresentedGroup.of 0 : MetacyclicGroup m n lam)
        (PresentedGroup.of 1) t s).Normal ↔
      (s : ℤ) ∣ lam ^ t - 1) ∧
    ((coordSubgroup (PresentedGroup.of 0 : MetacyclicGroup m n lam)
        (PresentedGroup.of 1) t s).Normal ↔
      ⁅Subgroup.zpowers (PresentedGroup.of 1 : MetacyclicGroup m n lam),
        Subgroup.zpowers ((PresentedGroup.of 0 : MetacyclicGroup m n lam) ^ t)⁆ ≤
          Subgroup.zpowers ((PresentedGroup.of 1 : MetacyclicGroup m n lam) ^ s)) :=
  have h := isSplitMetacyclic_metacyclicGroup hm hn hl
  ⟨h.normal_coordSubgroup_iff ht hs, h.normal_coordSubgroup_iff_commutator_le ht hs⟩

/-- every subgroup of `⟨y⟩` is `⟨y^s⟩` with `s ∣ n`: the paper's "writing `A = N^s`". -/
example {G : Type*} [Group G] {x y : G} (h : IsSplitMetacyclic m n lam x y) (A : Subgroup G)
    (hA : A ≤ Subgroup.zpowers y) : ∃ s, s ∣ n ∧ A = Subgroup.zpowers (y ^ s) := by
  have := h.finite
  have hc : Nat.card A ∣ n := by
    rw [← h.orderOf_y, ← Nat.card_zpowers]; exact Subgroup.card_dvd_of_le hA
  have hc0 : 0 < Nat.card A := Nat.card_pos
  refine ⟨n / Nat.card A, Nat.div_dvd_of_dvd hc, Subgroup.eq_of_le_of_card_ge ?_ ?_⟩
  · intro g hg
    obtain ⟨k, rfl⟩ := hA hg
    have h1 : (y ^ k) ^ Nat.card A = 1 := by
      have := pow_card_eq_one' (x := (⟨y ^ k, hg⟩ : A)); exact congrArg Subtype.val this
    rw [← zpow_natCast, ← zpow_mul, ← orderOf_dvd_iff_zpow_eq_one, h.orderOf_y] at h1
    obtain ⟨u, hu⟩ := hc
    have h2 : ((u : ℕ) : ℤ) ∣ k := by
      rw [hu, Nat.cast_mul, mul_comm] at h1
      exact Int.dvd_of_mul_dvd_mul_right (by exact_mod_cast hc0.ne') h1
    rw [show n / Nat.card A = u by rw [hu, Nat.mul_div_cancel_left _ hc0]]
    obtain ⟨v, rfl⟩ := h2
    exact ⟨v, by simp [zpow_mul]⟩
  · rw [Nat.card_zpowers, orderOf_pow_of_dvd (Nat.div_pos (Nat.le_of_dvd h.pos_right hc) hc0).ne'
      (by rw [h.orderOf_y]; exact Nat.div_dvd_of_dvd hc), h.orderOf_y,
      Nat.div_div_self hc h.pos_right.ne']
end

end

section

open scoped Pointwise

variable {Q : Type*} [Group Q] {M q : ℕ}

/-! ## frobenius-structure -/

/-- In the words of the paper: `Q = NC`, `N = ⟨y⟩` of order `q`, `C = ⟨x⟩` of order `M` acting
faithfully. There is a `FrobeniusData` whose kernel is `N`, and `C` is a complement of it. -/
example {x y : Q} {lam : ℤ} (hq : q.Prime) (h : IsSplitMetacyclic M q lam x y)
    (hord : orderOf (lam : ZMod q) = M) :
    ∃ F : FrobeniusData Q M q,
      F.N = Subgroup.zpowers y ∧ F.N.IsComplement' (Subgroup.zpowers x) := by
  obtain ⟨F⟩ := (nonempty_frobeniusData_iff hq).2 ⟨x, y, lam, h, hord⟩
  have := h.finite
  -- `⟨y⟩` is normal of order `q`, `gcd(q, M) = 1`: it is the kernel
  have hM : 0 < M := h.pos_left
  have hcop : Nat.Coprime q M := by
    refine (Nat.Prime.coprime_iff_not_dvd hq).2 fun hd => ?_
    have h1 := F.dvd_sub_one hM hq
    have h2 := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) h1
    have h3 := Nat.le_of_dvd hM hd
    have := hq.pos
    omega
  have hle : Subgroup.zpowers y ≤ F.N := by
    rw [Subgroup.zpowers_le, F.mem_N_iff, ← AddMonoid.addOrderOf_eq_one_iff]
    refine Nat.eq_one_of_dvd_coprimes hcop (addOrderOf_dvd_of_nsmul_eq_zero ?_)
      (by simpa using addOrderOf_dvd_natCard (F.cl y))
    have hyq : y ^ q = 1 := by have := pow_orderOf_eq_one y; rwa [h.orderOf_y] at this
    rw [← F.cl_pow, hyq, F.cl_one]
  have hN : F.N = Subgroup.zpowers y := by
    symm
    refine Subgroup.eq_of_le_of_card_ge hle ?_
    rw [Nat.card_zpowers, h.orderOf_y, F.natCard_N]
  refine ⟨F, hN, ?_⟩
  rw [hN]
  refine Subgroup.isComplement'_of_card_mul_and_disjoint ?_ (disjoint_iff.2 h.inf_eq_bot)
  rw [Nat.card_zpowers, Nat.card_zpowers, h.orderOf_x, h.orderOf_y, F.natCard_eq, mul_comm]

/-- "every element `g ∈ Q ∖ N` belongs to a unique conjugate of `C`, which is also its
centralizer". -/
example (F : FrobeniusData Q M q) (hq : q.Prime) {C : Subgroup Q} (hC : F.N.IsComplement' C) {g : Q}
    (hg : g ∉ F.N) : (∃! D : Subgroup Q, (∃ h : Q, MulAut.conj h • C = D) ∧ g ∈ D) ∧
      ∀ D : Subgroup Q, (∃ h : Q, MulAut.conj h • C = D) → g ∈ D → D = Subgroup.centralizer {g} :=
  ⟨F.existsUnique_mem_conj_smul hC hq.pos hg, by
    rintro _ ⟨h, rfl⟩ hgD; exact F.conj_smul_eq_centralizer hC hg hgD⟩

/-! ## loc:pre:completion, with `c_ℓ = ⌈(q-1)/ℓ⌉` -/
example (F : FrobeniusData Q M q) (hq : q.Prime) {B R' : Multiset Q} (hB : IsMinimalBlock F.N B)
    (h2 : 2 ≤ B.card) (hR : ∀ r ∈ R', r ∈ F.N ∧ r ≠ 1) (hc : (q - 1) ⌈/⌉ B.card ≤ R'.card) :
    ∃ U ≤ R', U.card ≤ (q - 1) ⌈/⌉ B.card ∧ IsProductOne (B + U) ∧
      (B + U).card ≤ B.card + (q - 1) ⌈/⌉ B.card := by
  have h1 : q - 1 ≤ ((q - 1) ⌈/⌉ B.card) * B.card := by
    have := (ceilDiv_le_iff_le_smul (b := q - 1) (c := (q - 1) ⌈/⌉ B.card)
      (show 0 < B.card by omega)).1 le_rfl
    simpa [mul_comm] using this
  obtain ⟨U, hU, hUc, hp⟩ := F.exists_completion hq hB h1 hR hc
  exact ⟨U, hU, hUc, hp, by rw [Multiset.card_add]; omega⟩

/-- the value of `⌈/⌉` on natural numbers is the ceiling of the quotient -/
example (a b : ℕ) (hb : 0 < b) : ((a ⌈/⌉ b : ℕ) : ℤ) = ⌈(a : ℚ) / b⌉ := by
  rw [Nat.ceilDiv_eq_add_pred_div]
  have h1 := Nat.div_add_mod (a + b - 1) b
  have h2 := Nat.mod_lt (a + b - 1) hb
  generalize (a + b - 1) / b = c at *
  generalize (a + b - 1) % b = r at *
  have h3 : a ≤ b * c := by omega
  have h4 : b * c < a + b := by omega
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  have h3' : (a : ℚ) ≤ b * c := by exact_mod_cast h3
  have h4' : (b : ℚ) * c < a + b := by exact_mod_cast h4
  symm
  rw [Int.ceil_eq_iff]
  constructor
  · rw [lt_div_iff₀ hb']; push_cast; linarith
  · rw [div_le_iff₀ hb']; push_cast; linarith

/-! ## loc:lem:moves (2) and (4), literally -/
example (F : FrobeniusData Q M q) (hM : 2 ≤ M) (hq : q.Prime) {A : ℕ} {S : Multiset Q}
    (hS : S.card = A * q + 1 * M - 1) :
    HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ q) (A + 1 - 1) S :=
  F.hasDisjoint_short (by omega) hq (by simp [hS])

example (F : FrobeniusData Q M q) (hM : 2 ≤ M) (hq : q.Prime) {A b : ℕ} (hA : 1 ≤ A) (hb : 1 ≤ b)
    {S : Multiset Q} (hS : S.card = A * q + b * M - 1)
    (h : ¬ HasDisjoint (IsBlock F.N) (A * q + b - 1) S) :
    b * M + 1 ≤ (F.external S).card ∧ (F.normal S).card ≤ A * q - 2 := by
  have h1 : b * M + 1 ≤ (F.external S).card := by
    by_contra hc
    exact h (F.hasDisjoint_isBlock_of_card_external_le hM hb hS (by omega))
  refine ⟨h1, ?_⟩
  have := F.card_external_add_card_normal S
  have h2 : 1 * q ≤ A * q := Nat.mul_le_mul_right q hA
  have := hq.two_le
  omega

end

section

open scoped Pointwise

/-! ## cl:lem:centralizer in the words of the paper -/
example {G : Type*} [Group G] {x y : G} {m n p : ℕ} {lam : ℤ} (h : IsSplitMetacyclic m n lam x y)
    (hord : orderOf (lam : ZMod n) = m) (hind : InductiveHypothesis m n) (hp : p.Prime)
    (hpn : p ∣ n)
    (hpp : ¬ IsPrimePow n) (hd : 1 < orderOf (lam : ZMod p))
    (L D W : Subgroup G)
    -- `L = C_G(N/N^p)`, `D = C ∩ L`, `W = N^p D`
    (hL : ∀ g, g ∈ L ↔ ∀ a ∈ Subgroup.zpowers y, g⁻¹ * a * g * a⁻¹ ∈ Subgroup.zpowers (y ^ p))
    (hD : D = Subgroup.zpowers x ⊓ L) (hW : W = Subgroup.zpowers (y ^ p) ⊔ D)
    [(Subgroup.zpowers (y ^ (n / p))).Normal] {j : ℕ} (hj : 1 ≤ j) :
    m / orderOf (lam : ZMod p) < n / p ∧
    smallDavenport j W = j * (n / p) + m / orderOf (lam : ZMod p) - 2 ∧
    smallDavenport j L = j * n + m / orderOf (lam : ZMod p) - 2 ∧
    smallDavenport j (L ⧸ (Subgroup.zpowers (y ^ (n / p))).subgroupOf L) =
      j * (n / p) + m / orderOf (lam : ZMod p) - 2 := by
  have hdm := h.orderOf_lam_dvd hpn
  have hLc : L = coordSubgroup x y (orderOf (lam : ZMod p)) 1 := by
    ext g; rw [hL, h.mem_coordSubgroup_orderOf_iff hpn]
  subst hLc hD hW
  have hdvd : (p : ℤ) ∣ lam ^ orderOf (lam : ZMod p) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [pow_orderOf_eq_one, sub_self]
  refine ⟨div_orderOf_lt_div h.pos_left h.pos_right hord hp hpn hpp, ?_, ?_,
    smallDavenport_quotient_zpowers h hord hind hp hpn rfl hj⟩
  · rw [h.zpowers_sup_inf_coordSubgroup hdm p]
    exact smallDavenport_coordSubgroup h hord hind hdm hpn (by nlinarith [hp.two_le]) hdvd hj
  · have := smallDavenport_coordSubgroup h hord hind hdm (one_dvd n) (by omega) (by simp) hj
    simpa using this

/-! ## pp:thm:primary, for `G(m,p^b,λ)` with `C_C(N)` a `p`-group -/
example {m p b : ℕ} {lam : ℤ} (hm : 0 < m) (hp : p.Prime) (hb : 1 ≤ b)
    (hl : lam ^ m ≡ 1 [ZMOD (p ^ b : ℕ)]) (hmb : m ≤ p ^ b)
    (hC : IsPGroup p ↥(Subgroup.zpowers (PresentedGroup.of 0 : MetacyclicGroup m (p ^ b) lam) ⊓
      Subgroup.centralizer
        (Subgroup.zpowers (PresentedGroup.of 1 : MetacyclicGroup m (p ^ b) lam))))
    {k : ℕ} (hk : 1 ≤ k) : smallDavenport k (MetacyclicGroup m (p ^ b) lam) = k * p ^ b + m - 2 :=
  (isSplitMetacyclic_metacyclicGroup hm (pow_pos hp.pos b) hl).smallDavenport_eq_of_isPGroup
    hp hb hmb hC hk

/-! ## prop:kernel-reduction for `G(m,n,λ)` -/
example {m n r : ℕ} {lam : ℤ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hl : lam ^ m ≡ 1 [ZMOD n]) (hr : r ∣ n)
    (hs : sLE r (MetacyclicGroup m r lam) ≤ (m + r - 1 : ℕ)) :
    smallDavenport 1 (MetacyclicGroup m n lam) = n + m - 2 ∧
    (∀ k : ℕ, 1 ≤ k → ∀ S : Multiset (MetacyclicGroup m n lam), k * n + m - 1 ≤ S.card →
      HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ n) k S) ∧
    ∀ k : ℕ, 1 ≤ k → smallDavenport k (MetacyclicGroup m n lam) = k * n + m - 2 := by
  have h := isSplitMetacyclic_metacyclicGroup hm hn hl
  refine ⟨?_, fun k hk => (h.kernel_reduction hr hs hk).1,
    fun k hk => (h.kernel_reduction hr hs hk).2⟩
  simpa using (h.kernel_reduction hr hs le_rfl).2

/-! ## lem:prefix-sets in the words of the paper -/
example {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ] :
    (∀ l : List Γ, IsMinimalZeroSum (l : Multiset Γ) → (partialSums l).card = l.length) ∧
    (∀ l : List Γ, l.sum = 0 → AddSubgroup.closure (partialSums l : Set Γ) =
      AddSubgroup.closure {x | x ∈ l}) ∧
    (∀ X : Multiset Γ, IsMinimalZeroSum X →
      X.card ≤ Nat.card (AddSubgroup.closure {x | x ∈ X}) ∧
      (X.card = Nat.card (AddSubgroup.closure {x | x ∈ X}) ↔ ∀ x ∈ X, ∀ y ∈ X, x = y)) ∧
    (∀ A B : Finset Γ, Fintype.card Γ < A.card + B.card → A - B = Finset.univ) ∧
    ∀ A B : Finset Γ, A.card + B.card = Fintype.card Γ →
      (A - B ≠ Finset.univ ↔ ∃ g : Γ, B.image (· + g) = Finset.univ \ A) := by
  refine ⟨fun l hl => ?_, fun l hl => closure_partialSums hl,
    fun X hX => ⟨hX.card_le_card_closure, hX.card_eq_card_closure_iff⟩,
    fun A B h => sub_eq_univ_of_card_lt h, fun A B h => ?_⟩
  · simpa using hl.card_partialSums rfl
  · rw [sub_ne_univ_iff_of_card_eq h]
    refine exists_congr fun g => ?_
    rw [← Finset.compl_eq_univ_sdiff]
    have : g +ᵥ B = B.image (· + g) := by
      ext a
      simp only [Finset.mem_vadd_finset, Finset.mem_image, vadd_eq_add]
      exact exists_congr fun c => and_congr_right fun _ => by rw [add_comm]
    rw [this]

end

section

open scoped Pointwise

/-! Counterexamples to some statements of the paper without the hypothesis that the action is
faithful, or without another hypothesis. In each case the inductive hypothesis holds, by
`thm:main`. -/

theorem ih (m n : ℕ) (hn : 0 < n) : InductiveHypothesis m n := fun _ _ _ hm' hn' _ hord =>
  davenportFormula_of_faithful hm' (Nat.pos_of_dvd_of_pos hn' hn) hord

/-- `tr:lem:normal`: in `G(2,9,1)` the subgroup `⟨x, y³⟩` has type `(2,3,1)`; it is proper and
normal. -/
example : InductiveHypothesis 2 9 ∧ (3 : ℤ) ∣ 1 ^ 1 - 1 ∧
    ¬ DavenportFormula (2 / 1) (9 / 3) (1 ^ 1) := by
  refine ⟨ih 2 9 (by norm_num), by norm_num, fun h => ?_⟩
  have hG := isSplitMetacyclic_metacyclicGroup (m := 2) (n := 3) (lam := 1) (by norm_num)
    (by norm_num) (by norm_num)
  have := hG.finite
  have hc : Commute (PresentedGroup.of 0 : MetacyclicGroup 2 3 1) (PresentedGroup.of 1) := by
    have := hG.conj_y
    rw [zpow_one, mul_assoc, inv_mul_eq_iff_eq_mul] at this
    exact this.symm
  have ho := hc.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hG.orderOf_x, hG.orderOf_y]; norm_num)
  rw [hG.orderOf_x, hG.orderOf_y] at ho
  have h1 := mul_orderOf_sub_one_le_smallDavenport le_rfl
    ((PresentedGroup.of 0 : MetacyclicGroup 2 3 1) * PresentedGroup.of 1)
  have h' : DavenportFormula 2 3 1 := h
  rw [ho] at h1
  have := h1.trans (h' 1 le_rfl).le
  omega

/-- `tr:prop:transfer` (1): `G(6,2,1)` and `p = 2`. -/
example : InductiveHypothesis 6 2 ∧ 2 ∣ 6 ∧ (1 : ℤ) ≡ 1 [ZMOD 2] ∧ ¬ DavenportFormula 6 2 1 := by
  refine ⟨ih 6 2 (by norm_num), by norm_num, rfl, fun h => ?_⟩
  have hG := isSplitMetacyclic_metacyclicGroup (m := 6) (n := 2) (lam := 1) (by norm_num)
    (by norm_num) (by norm_num)
  have := hG.finite
  have h1 := mul_orderOf_sub_one_le_smallDavenport (k := 2) (by norm_num)
    (PresentedGroup.of 0 : MetacyclicGroup 6 2 1)
  rw [hG.orderOf_x] at h1
  have := h1.trans (h 2 (by norm_num)).le
  omega

/-- `cl:lem:large-cofactor`: `G(6,143,-1)`, `p = 11`, `d = 2`. -/
example : InductiveHypothesis 6 143 ∧ ¬ IsPrimePow 143 ∧ (∀ q : ℕ, q.Prime → q ∣ 143 → 11 ≤ q) ∧
    orderOf ((-1 : ℤ) : ZMod 11) = 2 ∧ 4 * 2 + 1 ≤ 11 ∧ ¬ DavenportFormula 6 143 (-1) := by
  have h11 : ∀ q : ℕ, q.Prime → q ∣ 143 → q = 11 ∨ q = 13 := by
    intro q hq hd
    rw [show 143 = 11 * 13 by norm_num] at hd
    rcases (Nat.Prime.dvd_mul hq).1 hd with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 h)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 h)
  refine ⟨ih 6 143 (by norm_num), ?_, ?_, ?_, by norm_num, fun h => ?_⟩
  · intro hpp
    have h1 := (isPrimePow_iff_unique_prime_dvd.1 hpp).unique
      (show Nat.Prime 11 ∧ 11 ∣ 143 by norm_num) (show Nat.Prime 13 ∧ 13 ∣ 143 by norm_num)
    omega
  · intro q hq hd; rcases h11 q hq hd with rfl | rfl <;> norm_num
  · exact orderOf_eq_prime (by decide) (by decide)
  · have hG := isSplitMetacyclic_metacyclicGroup (m := 6) (n := 143) (lam := -1) (by norm_num)
      (by norm_num) (by norm_num)
    have := hG.finite
    have hc : Commute ((PresentedGroup.of 0 : MetacyclicGroup 6 143 (-1)) ^ 2)
        (PresentedGroup.of 1) := by
      have := hG.conj_zpow_y 2 1
      norm_num at this
      rw [mul_assoc, inv_mul_eq_iff_eq_mul] at this
      exact this.symm
    have hx2 : orderOf ((PresentedGroup.of 0 : MetacyclicGroup 6 143 (-1)) ^ 2) = 3 := by
      rw [orderOf_pow, hG.orderOf_x]; norm_num
    have ho := hc.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hx2, hG.orderOf_y]; norm_num)
    rw [hx2, hG.orderOf_y] at ho
    have h1 := mul_orderOf_sub_one_le_smallDavenport le_rfl
      ((PresentedGroup.of 0 : MetacyclicGroup 6 143 (-1)) ^ 2 * PresentedGroup.of 1)
    rw [ho] at h1
    have := h1.trans (h 1 le_rfl).le
    omega

/-- `cl:lem:centralizer`, `b < A`: `G(6,9,2)`, `p = 3`: `d = 2` and `b = A = 3`. -/
example : orderOf ((2 : ℤ) : ZMod 9) = 6 ∧ orderOf ((2 : ℤ) : ZMod 3) = 2 ∧ ¬ 6 / 2 < 9 / 3 := by
  refine ⟨?_, orderOf_eq_prime (by decide) (by decide), by norm_num⟩
  exact (orderOf_eq_iff (by norm_num)).2 ⟨by decide, by decide⟩

/-- `loc:pre:completion`, last assertion, for `ℓ = 1` and `q ≥ 5`. -/
example {q : ℕ} (hq : 5 ≤ q) : ¬ 1 + (q - 1) ⌈/⌉ 1 ≤ (q - 1) / 2 + 2 := by
  rw [Nat.ceilDiv_eq_add_pred_div]; simp; omega

/-- `lem:block-insertion` (2) without `w_j ≠ 1`: `N = G = C₂`, `Z = (g)`, `W₁ = (1)`. -/
example : (∀ I : Finset (Fin 1), ¬ IsProductOne
      ((([Multiplicative.ofAdd (1 : ZMod 2)] : List (Multiplicative (ZMod 2))) : Multiset _) +
        ∑ _i ∈ I, (([1] : List (Multiplicative (ZMod 2))) : Multiset (Multiplicative (ZMod 2))))) ∧
    2 - 1 ≤ ∑ _i : Fin 1,
      ((Omega (⊤ : Subgroup (Multiplicative (ZMod 2))) [Multiplicative.ofAdd 1])⁻¹ *
        Omega (⊤ : Subgroup (Multiplicative (ZMod 2))) [1]).ncard := by
  constructor
  · intro I
    rw [isProductOne_iff_prod_eq_one]
    rintro ⟨-, h⟩
    rw [Multiset.prod_add, Multiset.prod_sum] at h
    simp at h
  · simp only [Finset.univ_unique, Finset.sum_const, Finset.card_singleton, smul_eq_mul, one_mul]
    refine Nat.one_le_iff_ne_zero.2 fun h => ?_
    rw [Set.ncard_eq_zero (Set.toFinite _)] at h
    have h1 : (1 : MulAut (⊤ : Subgroup (Multiplicative (ZMod 2)))) ∈
        Omega (⊤ : Subgroup (Multiplicative (ZMod 2))) [Multiplicative.ofAdd (1 : ZMod 2)] := by
      simp [Omega]
    have h2 : (1 : MulAut (⊤ : Subgroup (Multiplicative (ZMod 2)))) ∈
        Omega (⊤ : Subgroup (Multiplicative (ZMod 2))) [1] := by
      simp [Omega]
    have := Set.mul_mem_mul (Set.inv_mem_inv.2 h1) h2
    rw [h] at this
    exact this

end

section

open Polynomial

namespace Filtration
variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommGroup A] {ι : Type*} [Fintype ι]

/-- `T_ν = y_ν - 1`. -/
noncomputable def T (y : ι → A) (i : ι) : MonoidAlgebra (ZMod p) A :=
  MonoidAlgebra.single (y i) 1 - 1

/-- the span of the monomials `T^e`, with `0 ≤ e_ν < p^{b_ν}` and `|e| ≥ k`. -/
noncomputable def W (y : ι → A) (b : ι → ℕ) (k : ℕ) :
    Submodule (ZMod p) (MonoidAlgebra (ZMod p) A) :=
  Submodule.span (ZMod p)
    {w | ∃ e : ι → ℕ, (∀ i, e i < p ^ b i) ∧ k ≤ ∑ i, e i ∧ w = ∏ i, T y i ^ e i}

variable {y : ι → A} {b : ι → ℕ}

omit [Fintype ι] in
theorem T_pow (hb : ∀ i, y i ^ p ^ b i = 1) (i : ι) :
    (T y i : MonoidAlgebra (ZMod p) A) ^ p ^ b i = 0 := by
  have : CharP (MonoidAlgebra (ZMod p) A) p :=
    charP_of_injective_algebraMap (R := ZMod p)
      (MonoidAlgebra.single_right_injective (m := (1 : A))) p
  rw [T, sub_pow_char_pow, MonoidAlgebra.single_pow, hb, one_pow, one_pow, ← MonoidAlgebra.one_def,
    sub_self]

theorem mono_mem (hb : ∀ i, y i ^ p ^ b i = 1) (e : ι → ℕ) {k : ℕ} (hk : k ≤ ∑ i, e i) :
    (∏ i, T y i ^ e i : MonoidAlgebra (ZMod p) A) ∈ W y b k := by
  by_cases h : ∀ i, e i < p ^ b i
  · exact Submodule.subset_span ⟨e, h, hk, rfl⟩
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have h0 : (∏ i, T y i ^ e i : MonoidAlgebra (ZMod p) A) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (pow_eq_zero_of_le hi (T_pow hb i))
    rw [h0]
    exact zero_mem _

theorem mul_mem (hb : ∀ i, y i ^ p ^ b i = 1) {k l : ℕ} {u v : MonoidAlgebra (ZMod p) A}
    (hu : u ∈ W y b k) (hv : v ∈ W y b l) : u * v ∈ W y b (k + l) := by
  have h : (W y b k : Submodule (ZMod p) (MonoidAlgebra (ZMod p) A)) * W y b l ≤ W y b (k + l) := by
    rw [W, W, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨e, -, he, rfl⟩, _, ⟨f, -, hf, rfl⟩, rfl⟩
    have : (∏ i, T y i ^ e i) * ∏ i, T y i ^ f i =
        (∏ i, T y i ^ (e i + f i) : MonoidAlgebra (ZMod p) A) := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => (pow_add _ _ _).symm
    change (∏ i, T y i ^ e i) * ∏ i, T y i ^ f i ∈ W y b (k + l)
    rw [this]
    exact mono_mem hb _ (by rw [Finset.sum_add_distrib]; omega)
  exact h (Submodule.mul_mem_mul hu hv)

theorem one_mem (hb : ∀ i, y i ^ p ^ b i = 1) : (1 : MonoidAlgebra (ZMod p) A) ∈ W y b 0 := by
  simpa using mono_mem (p := p) hb (fun _ => 0) (k := 0) (Nat.zero_le _)

theorem T_mem (hb : ∀ i, y i ^ p ^ b i = 1) (i : ι) {k : ℕ} (hk : k ≤ 1) :
    (T y i : MonoidAlgebra (ZMod p) A) ∈ W y b k := by
  classical
  have h := mono_mem (p := p) hb (Pi.single i 1) (k := k) (by simpa using hk)
  rwa [Fintype.prod_eq_single i (by intro j hj; simp [hj]), Pi.single_eq_same, pow_one] at h

theorem single_mem (hy : Subgroup.closure (Set.range y) = ⊤) (hb : ∀ i, y i ^ p ^ b i = 1) (v : A) :
    MonoidAlgebra.single v (1 : ZMod p) ∈ W y b 0 := by
  have hpow : ∀ (u : A), MonoidAlgebra.single u (1 : ZMod p) ∈ W y b 0 → ∀ n : ℕ,
      MonoidAlgebra.single (u ^ n) (1 : ZMod p) ∈ W y b 0 := by
    intro u hu n
    induction n with
    | zero => simpa [← MonoidAlgebra.one_def] using one_mem hb
    | succ n ih =>
      have := mul_mem hb ih hu
      rwa [MonoidAlgebra.single_mul_single, one_mul, ← pow_succ] at this
  have key : MonoidAlgebra.single v (1 : ZMod p) ∈ W y b 0 ∧
      MonoidAlgebra.single v⁻¹ (1 : ZMod p) ∈ W y b 0 := by
    have hv : v ∈ Subgroup.closure (Set.range y) := hy ▸ Subgroup.mem_top v
    induction hv using Subgroup.closure_induction with
    | mem v hv =>
      obtain ⟨i, rfl⟩ := hv
      have h1 : MonoidAlgebra.single (y i) (1 : ZMod p) ∈ W y b 0 := by
        have := add_mem (T_mem (p := p) hb i (Nat.zero_le 1)) (one_mem hb)
        simpa [T] using this
      refine ⟨h1, ?_⟩
      have h2 : (y i)⁻¹ = y i ^ (p ^ b i - 1) := by
        rw [inv_eq_iff_mul_eq_one, ← pow_succ',
          Nat.sub_add_cancel (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos), hb]
      rw [h2]; exact hpow _ h1 _
    | one => simpa [← MonoidAlgebra.one_def] using one_mem hb
    | mul v w _ _ hv hw =>
      constructor
      · have := mul_mem hb hv.1 hw.1
        rwa [MonoidAlgebra.single_mul_single, one_mul] at this
      · have := mul_mem hb hw.2 hv.2
        rwa [MonoidAlgebra.single_mul_single, one_mul, ← mul_inv_rev] at this
    | inv v _ hv => exact ⟨hv.2, by simpa using hv.1⟩
  exact key.1

theorem mem_zero (hy : Subgroup.closure (Set.range y) = ⊤) (hb : ∀ i, y i ^ p ^ b i = 1)
    (f : MonoidAlgebra (ZMod p) A) : f ∈ W y b 0 := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => exact zero_mem _
  | add f g hf hg => exact add_mem hf hg
  | single v c =>
    have : MonoidAlgebra.single v c = c • MonoidAlgebra.single v (1 : ZMod p) := by simp
    rw [this]; exact Submodule.smul_mem _ _ (single_mem hy hb v)

theorem mem_one (hy : Subgroup.closure (Set.range y) = ⊤) (hb : ∀ i, y i ^ p ^ b i = 1)
    {f : MonoidAlgebra (ZMod p) A} (hf : f ∈ augIdeal (ZMod p) A) : f ∈ W y b 1 := by
  rw [augIdeal_eq_sup hy] at hf
  have h : (Finset.univ.sup fun i => Ideal.span {MonoidAlgebra.single (y i) (1 : ZMod p) - 1}) =
      Ideal.span (Set.range fun i => (T y i : MonoidAlgebra (ZMod p) A)) := by
    rw [Finset.sup_univ_eq_iSup, ← Ideal.span_iUnion]; congr 1; ext; simp [T, eq_comm]
  rw [h] at hf
  induction hf using Submodule.span_induction with
  | mem f hf => obtain ⟨i, rfl⟩ := hf; exact T_mem hb i le_rfl
  | zero => exact zero_mem _
  | add f g _ _ hf hg => exact add_mem hf hg
  | smul r f _ hf => simpa using mul_mem hb (mem_zero hy hb r) hf

/-- `I^k` is spanned by the monomials `T^e` with `|e| ≥ k`. -/
theorem mem_pow_iff (hy : Subgroup.closure (Set.range y) = ⊤) (hb : ∀ i, y i ^ p ^ b i = 1) (k : ℕ)
    (f : MonoidAlgebra (ZMod p) A) : f ∈ augIdeal (ZMod p) A ^ k ↔ f ∈ W y b k := by
  constructor
  · intro hf
    induction k generalizing f with
    | zero => exact mem_zero hy hb f
    | succ k ih =>
      rw [pow_succ] at hf
      exact Submodule.mul_induction_on hf (fun r hr s hs => mul_mem hb (ih r hr) (mem_one hy hb hs))
        fun _ _ => add_mem
  · intro hf
    have h : (W y b k : Submodule (ZMod p) (MonoidAlgebra (ZMod p) A)) ≤
        (augIdeal (ZMod p) A ^ k).restrictScalars (ZMod p) := by
      rw [W, Submodule.span_le]
      rintro _ ⟨e, -, he, rfl⟩
      refine Ideal.pow_le_pow_right he ?_
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (single_sub_one_mem_augIdeal _) _
    exact h hf

/-- The `V_t` of the paper: `groupFiltration` is the span of the elements `P_k(x) T^e`, with
`0 ≤ k < m`, `0 ≤ e_ν < p^{b_ν}` and `|e| + k ≥ t`. -/
theorem groupFiltration_eq {X : Type*} [Group X] (hy : Subgroup.closure (Set.range y) = ⊤)
    (hb : ∀ i, y i ^ p ^ b i = 1) (j : A →* X) {x : X} {r a : ℕ} (hr : 0 < r)
    (hx : x ^ (r * p ^ a) = 1) {ξ : ZMod p} (hξ : orderOf ξ = r) (t : ℕ) :
    groupFiltration p j ξ x t = Submodule.span (ZMod p)
      {w | ∃ (e : ι → ℕ) (k : ℕ), (∀ i, e i < p ^ b i) ∧ k < r * p ^ a ∧ t ≤ ∑ i, e i + k ∧
        w = aeval (MonoidAlgebra.single x 1) (scalarPoly ξ k) *
          MonoidAlgebra.mapDomainAlgHom (ZMod p) (ZMod p) j (∏ i, T y i ^ e i)} := by
  apply le_antisymm
  · rw [groupFiltration, mixedFiltration, Submodule.span_le]
    rintro _ ⟨i, k, hik, f, hf, rfl⟩
    rcases lt_or_ge k (r * p ^ a) with hk | hk
    · -- `f` is a combination of monomials
      rw [mem_pow_iff hy hb] at hf
      simp only [SetLike.mem_coe]
      induction hf using Submodule.span_induction with
      | mem f hf =>
        obtain ⟨e, he, hie, rfl⟩ := hf
        exact Submodule.subset_span ⟨e, k, he, hk, by omega, rfl⟩
      | zero => simp
      | add f g _ _ hf hg => rw [map_add, mul_add]; exact add_mem hf hg
      | smul c f _ hf => rw [map_smul, mul_smul_comm]; exact Submodule.smul_mem _ _ hf
    · -- `P_k(x) = 0` for `k ≥ m`
      have h0 : aeval (MonoidAlgebra.single x (1 : ZMod p)) (scalarPoly ξ k) = 0 := by
        have h1 : scalarPoly ξ (r * p ^ a) ∣ scalarPoly ξ k :=
          Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_subset_range.2 hk)
        obtain ⟨u, hu⟩ := h1
        rw [hu, map_mul, scalarPoly_eq hr hξ, map_sub, map_pow, aeval_X, map_one,
          MonoidAlgebra.single_pow, hx, one_pow, MonoidAlgebra.one_def, sub_self, zero_mul]
      simp only [h0, zero_mul]
      exact zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨e, k, he, -, ht, rfl⟩
    exact Submodule.subset_span ⟨∑ i, e i, k, ht, _,
      (mem_pow_iff hy hb _ _).2 (mono_mem hb e le_rfl), rfl⟩
end Filtration

end

section

open scoped Pointwise

/-! ## The ordered constant for an external semidirect product `C ⋉ A` -/
theorem ordered_external {p : ℕ} [Fact p.Prime] {A C : Type*} [CommGroup A] [Finite A] [Group C]
    [Finite C] [IsCyclic C] (φ : C →* MulAut A) (hA : IsPGroup p A) (hker : IsPGroup p φ.ker)
    (hact : ∀ c : C, ∃ ξ : ℤ, ∀ v : A, ∃ w ∈ frattini A, φ c v = v ^ ξ * w) :
    orderedDavenport (A ⋊[φ] C) = Nat.card C + smallDavenport 1 A ∧
      smallDavenport 1 (A ⋊[φ] C) + 1 = Nat.card C + smallDavenport 1 A := by
  have : Finite (A ⋊[φ] C) := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  set A' := (SemidirectProduct.inl : A →* A ⋊[φ] C).range with hA'
  set C' := (SemidirectProduct.inr : C →* A ⋊[φ] C).range with hC'
  have : A'.Normal := by
    rw [hA', SemidirectProduct.range_inl_eq_ker_rightHom]; infer_instance
  let eA : A ≃* A' := MonoidHom.ofInjective SemidirectProduct.inl_injective
  let eC : C ≃* C' := MonoidHom.ofInjective SemidirectProduct.inr_injective
  have : IsMulCommutative A' := ⟨⟨fun a b => by
    apply eA.symm.injective; rw [map_mul, map_mul, mul_comm]⟩⟩
  have : IsCyclic C' := isCyclic_of_surjective eC eC.surjective
  have hcomp := isComplement'_range_inl_range_inr φ
  have hfr : ∀ w ∈ frattini A, eA w ∈ frattini A' := by
    intro w hw
    have h1 : (frattini A).map eA.toMonoidHom = frattini A' := by
      have := (eA.mapSubgroup).map_radical
      exact this
    rw [← h1]; exact ⟨w, hw, rfl⟩
  have h := orderedDavenport_eq_card_add_smallDavenport (p := p) A' C' (hA.of_equiv eA)
    (disjoint_iff.1 hcomp.disjoint) hcomp.sup_eq_top ?_ ?_
  · rwa [Nat.card_congr eC.symm.toEquiv, smallDavenport_congr eA.symm] at h
  · -- the kernel
    rintro ⟨g, ⟨c, rfl⟩, hg⟩
    have hc : c ∈ φ.ker := by
      rw [MonoidHom.mem_ker]; ext a
      have h1 := (Subgroup.mem_centralizer_iff.1 hg) (SemidirectProduct.inl a) ⟨a, rfl⟩
      have h2 := SemidirectProduct.inl_aut (φ := φ) c a
      rw [← h1, map_inv SemidirectProduct.inr, mul_inv_cancel_right] at h2
      exact SemidirectProduct.inl_injective h2
    obtain ⟨k, hk⟩ := hker ⟨c, hc⟩
    refine ⟨k, Subtype.ext ?_⟩
    have := congrArg Subtype.val hk
    simp only [Subgroup.coe_pow, Subgroup.coe_one] at this ⊢
    rw [← map_pow, this, map_one]
  · rintro _ ⟨c, rfl⟩
    obtain ⟨ξ, hξ⟩ := hact c⁻¹
    refine ⟨ξ, fun ⟨v, ⟨a, ha⟩⟩ => ?_⟩
    obtain ⟨w, hw, h⟩ := hξ a
    refine ⟨eA w, hfr w hw, ?_⟩
    subst ha
    have h1 : (SemidirectProduct.inl (φ c⁻¹ a) : A ⋊[φ] C) =
        (SemidirectProduct.inr c)⁻¹ * SemidirectProduct.inl a * SemidirectProduct.inr c := by
      rw [SemidirectProduct.inl_aut, inv_inv, map_inv SemidirectProduct.inr]
    change (SemidirectProduct.inr c)⁻¹ * SemidirectProduct.inl a * SemidirectProduct.inr c =
      (SemidirectProduct.inl a) ^ ξ * SemidirectProduct.inl w
    rw [← h1, h, map_mul, map_zpow]

/-! ## `tr:prop:local-input`, last sentence: in (3), `A ≥ b + d - 2` is enough -/
example {Q : Type*} [Group Q] {d q : ℕ} (F : FrobeniusData Q d q) (hd : 4 ≤ d) (hq : q.Prime)
    {c A b : ℕ} (hc : c = 2 ∨ c = 3) (hqc : q = d * c + 1) (hA : 1 ≤ A) (hb : 1 ≤ b)
    (h : b + d - 2 ≤ A) : F.LAs A b := by
  refine F.local_input (by omega) hq hqc hA hb (Or.inr (Or.inr ⟨hd, hc, by omega, ?_⟩))
  have h1 : (0 : ℤ) ≤ (A : ℤ) - b - d + 2 := by omega
  have h2 : (0 : ℤ) ≤ (q : ℤ) := by positivity
  have h3 : (5 : ℤ) ≤ (b : ℤ) * (d + 1) := by nlinarith
  nlinarith [mul_nonneg h1 h2]

/-- `f(Hol(C_p)) = p`, for the group `ℤ/pℤ`. -/
example {p : ℕ} (hp : p.Prime) : fInv (Multiplicative (ZMod p) ⋊[MonoidHom.id (MulAut
    (Multiplicative (ZMod p)))] MulAut (Multiplicative (ZMod p))) = p := by
  have h : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have := fInv_holomorph (C := Multiplicative (ZMod p)) (by rwa [h])
  rwa [h] at this

/-! ## frobenius-structure: for `M ≥ 2`, a complement has exactly `q` conjugates -/
theorem card_conjugates {Q : Type*} [Group Q] {M q : ℕ} (F : FrobeniusData Q M q) (hq : q.Prime)
    (hM : 2 ≤ M) {C : Subgroup Q} (hC : F.N.IsComplement' C) :
    Nat.card {D : Subgroup Q // ∃ h : Q, MulAut.conj h • C = D} = q := by
  have hfin := F.finite (by omega) hq.pos
  have hcard : Nat.card C = M := by
    have h1 := hC.card_mul_card
    rw [F.natCard_N, F.natCard_eq, mul_comm] at h1
    exact Nat.eq_of_mul_eq_mul_right hq.pos h1
  have : Nontrivial C := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨⟨c, hc⟩, hc1⟩ := exists_ne (1 : C)
  have hc1' : c ≠ 1 := fun h => hc1 (Subtype.ext h)
  have hcN : c ∉ F.N := fun h => hc1' (Subgroup.disjoint_def.1 hC.disjoint h hc)
  rw [← F.natCard_N]
  refine (Nat.card_congr (Equiv.ofBijective
    (fun n : F.N =>
      (⟨MulAut.conj (n : Q) • C, n, rfl⟩ : {D : Subgroup Q // ∃ h : Q, MulAut.conj h • C = D}))
    ⟨?_, ?_⟩)).symm
  · intro n m hnm
    have h1 : MulAut.conj (n : Q) • C = MulAut.conj (m : Q) • C := congrArg Subtype.val hnm
    -- `c` conjugated by `m⁻¹ n` lies in `C` and has the same class as `c`
    have h2 : (m : Q)⁻¹ * (n * c * (n : Q)⁻¹) * m ∈ C := by
      have h3 : (n : Q) * c * (n : Q)⁻¹ ∈ MulAut.conj (m : Q) • C := h1 ▸ ⟨c, hc, by simp⟩
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at h3
      simpa [MulAut.smul_def, mul_assoc] using h3
    have h4 : c⁻¹ * ((m : Q)⁻¹ * (n * c * (n : Q)⁻¹) * m) = 1 := by
      refine Subgroup.disjoint_def.1 hC.disjoint ?_ (C.mul_mem (C.inv_mem hc) h2)
      rw [F.mem_N_iff]
      simp [F.cl_mul, F.cl_inv, F.mem_N_iff.1 n.property, F.mem_N_iff.1 m.property]
    by_contra hne
    refine hcN (F.mem_ker_of_commute ((m : Q)⁻¹ * n)
      (F.N.mul_mem (F.N.inv_mem m.property) n.property) ?_ c ?_)
    · rw [ne_eq, inv_mul_eq_one]; exact fun h => hne (Subtype.ext h.symm)
    · rw [inv_mul_eq_one] at h4
      change c * ((m : Q)⁻¹ * n) = (m : Q)⁻¹ * n * c
      nth_rw 1 [h4]; group
  · rintro ⟨_, h, rfl⟩
    obtain ⟨⟨⟨n, hn⟩, ⟨d, hd⟩⟩, rfl⟩ := hC.2 h
    refine ⟨⟨n, hn⟩, Subtype.ext ?_⟩
    change MulAut.conj n • C = MulAut.conj (n * d) • C
    rw [map_mul, mul_smul, Subgroup.conj_smul_eq_self_of_mem hd]

end

section

open scoped Pointwise

/-! ## Third round: the forms in which a statement is used elsewhere give the words of the paper -/

/-- `thm:one-faithful-prime` for `G(m,n,λ)`. -/
example {m n q : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n) (hl : lam ^ m ≡ 1 [ZMOD n]) (hq : q.Prime)
    (hqn : q ∣ n) (ho : orderOf (lam : ZMod q) = m) {k : ℕ} (S : Multiset (MetacyclicGroup m n lam))
    (hS : k * n + m - 1 ≤ S.card) : HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ n) k S :=
  (isSplitMetacyclic_metacyclicGroup hm hn hl).hasDisjoint_short_of_one_faithful_prime hq hqn ho hS

/-- `cor:short-constants` for `G(m,n,λ)`. -/
example {m n q : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n) (hl : lam ^ m ≡ 1 [ZMOD n]) (hq : q.Prime)
    (hqn : q ∣ n) (ho : orderOf (lam : ZMod q) = m) :
    fInv (MetacyclicGroup m n lam) = n ∧ sLE n (MetacyclicGroup m n lam) = ((n + m - 1 : ℕ) : ℕ∞) :=
  have h := isSplitMetacyclic_metacyclicGroup hm hn hl
  ⟨h.fInv_eq_of_one_faithful_prime hq hqn ho, h.sLE_eq_of_one_faithful_prime hq hqn ho⟩

/-- `1 ∈ V_0`. -/
example {p : ℕ} [Fact p.Prime] {A X : Type*} [CommGroup A] [Group X] (j : A →* X) (ξ : ZMod p)
    (x : X) :
    (1 : MonoidAlgebra (ZMod p) X) ∈ groupFiltration p j ξ x 0 :=
  one_mem_mixedFiltration

/-- Cauchy–Davenport for two subsets of a group of prime order. -/
example {G : Type*} [Group G] [Fintype G] [DecidableEq G] {q : ℕ} (hq : q.Prime)
    (hG : Nat.card G = q) {s t : Finset G} (hs : s.Nonempty) (ht : t.Nonempty) :
    min q (s.card + t.card - 1) ≤ (s * t).card := by
  have h : (q : ℕ∞) ≤ Monoid.minOrder G := by
    refine Monoid.le_minOrder.2 fun a ha _ => ?_
    have : orderOf a = q := by
      have h1 := orderOf_dvd_natCard a
      rw [hG] at h1
      exact ((Nat.dvd_prime hq).1 h1).resolve_left (by rwa [orderOf_eq_one_iff])
    rw [this]
  have h2 := (min_le_min_right _ h).trans (cauchy_davenport_minOrder_mul hs ht)
  rcases le_total q (s.card + t.card - 1) with hle | hle
  · rw [min_eq_left (by exact_mod_cast hle)] at h2
    rw [min_eq_left hle]
    exact_mod_cast h2
  · rw [min_eq_right (by exact_mod_cast hle)] at h2
    rw [min_eq_right hle]
    exact_mod_cast h2

/-- Kneser's theorem with the stabilizer as a subgroup. -/
example {G : Type*} [AddCommGroup G] [Finite G] [DecidableEq G] {A B : Finset G} (hA : A.Nonempty)
    (hB : B.Nonempty) (E : AddSubgroup G) (hE : ∀ g, g ∈ E ↔ g +ᵥ (A + B) = A + B) :
    ((A : Set G) + E).ncard + ((B : Set G) + E).ncard ≤ (A + B).card + Nat.card E := by
  have h : ((A + B).addStabilizer : Set G) = E := by
    ext g
    rw [Finset.mem_coe, Finset.mem_addStabilizer_iff (hA.add hB), SetLike.mem_coe, hE]
  have h2 := Finset.card_add_stabilizer_add_le hA hB
  have h3 : Nat.card E = (A + B).addStabilizer.card := by
    rw [← Set.ncard_coe_finset, h]; rfl
  rw [h3, ← h, ← Finset.coe_add, ← Finset.coe_add, Set.ncard_coe_finset, Set.ncard_coe_finset]
  exact h2

/-- In `exists_frobeniusData_quotient` the hypothesis of normality always holds: `G/⟨x^d,y^p⟩` is a
group `C_d ⋉ C_p` with faithful action, and its subgroup of order `p` is the image of `⟨x^d,y⟩`. -/
example {G : Type*} [Group G] {m n p : ℕ} {lam : ℤ} {x y : G} (h : IsSplitMetacyclic m n lam x y)
    (hpn : p ∣ n) : (coordSubgroup x y (orderOf (lam : ZMod p)) p).Normal := by
  have hd : orderOf (lam : ZMod p) ∣ m := by
    rw [orderOf_dvd_iff_pow_eq_one]
    have h1 := (h.pow_modEq_one).of_dvd (Int.natCast_dvd_natCast.2 hpn)
    simpa using (ZMod.intCast_eq_intCast_iff _ _ _).2 h1
  rw [h.normal_coordSubgroup_iff hd hpn, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [pow_orderOf_eq_one, sub_self]

/-- `|C_C(N)| = m / ord_n(λ)`: the hypothesis of `davenportFormula_of_nonfaithful` is that of the
paper. -/
example {m n : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n) (hl : lam ^ m ≡ 1 [ZMOD n])
    (hp : ∀ p : ℕ, p.Prime →
      p ∣ Nat.card ↥(Subgroup.zpowers (PresentedGroup.of 0 : MetacyclicGroup m n lam) ⊓
      Subgroup.centralizer (Subgroup.zpowers (PresentedGroup.of 1 : MetacyclicGroup m n lam) :
        Set (MetacyclicGroup m n lam))) →
      padicValNat p m ≤ padicValNat p n ∧ lam ≡ 1 [ZMOD p]) {k : ℕ} (hk : 1 ≤ k) :
    smallDavenport k (MetacyclicGroup m n lam) = k * n + m - 2 :=
  bass_multiwise_nonfaithful hm hn hl hp hk

/-- The value of `𝖽ₖ` for one faithful prime follows from the two assertions of the paper: the
extraction of `thm:one-faithful-prime` and the lower bound `eq:intro-lower`. -/
example {G : Type*} [Group G] {m n : ℕ} {lam : ℤ} {x y : G} (h : IsSplitMetacyclic m n lam x y)
    {k : ℕ} (hk : 1 ≤ k) (hext : ∀ S : Multiset G, k * n + m - 1 ≤ S.card →
      HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ n) k S)
    (hlow : k * n + m - 2 ≤ smallDavenport k G) :
    smallDavenport k G = k * n + m - 2 := by
  have := h.finite
  refine le_antisymm ?_ hlow
  have hkn : 1 ≤ k * n := Nat.mul_pos hk h.pos_right
  have hm := h.pos_left
  by_contra hlt
  push Not at hlt
  obtain ⟨⟨S, hcard, hS⟩, -⟩ := isGreatest_smallDavenport (G := G) hk
  exact hS ((hext S (by omega)).mono fun _ _ hT => hT.1)

/-! ## Third round: hypotheses which cannot be omitted -/

/-- `metacyclic-groups`: without `s ∣ n` the criterion is false. In `G(2,3,2)` the subgroup `⟨x,y²⟩`
is the whole group, and `2 ∤ 2¹ - 1`. -/
example :
    (coordSubgroup (PresentedGroup.of 0 : MetacyclicGroup 2 3 2) (PresentedGroup.of 1) 1 2).Normal ∧
      ¬ (2 : ℤ) ∣ 2 ^ 1 - 1 := by
  have h := isSplitMetacyclic_metacyclicGroup (m := 2) (n := 3) (lam := 2) (by norm_num)
    (by norm_num) (by decide)
  refine ⟨?_, by norm_num⟩
  suffices hT : coordSubgroup (PresentedGroup.of 0 : MetacyclicGroup 2 3 2)
      (PresentedGroup.of 1) 1 2 = ⊤ by
    rw [hT]; infer_instance
  have h3 : (PresentedGroup.of 1 : MetacyclicGroup 2 3 2) ^ 3 = 1 := by
    have h4 := pow_orderOf_eq_one (PresentedGroup.of 1 : MetacyclicGroup 2 3 2)
    rwa [h.orderOf_y] at h4
  rw [eq_top_iff, ← h.sup_eq_top, sup_le_iff, Subgroup.zpowers_le, Subgroup.zpowers_le]
  constructor
  · have h1 := pow_right_mem_coordSubgroup (PresentedGroup.of 0 : MetacyclicGroup 2 3 2)
      (PresentedGroup.of 1) 1 2
    have h2 := Subgroup.pow_mem _ h1 2
    rwa [← pow_mul, show 2 * 2 = 3 + 1 by norm_num, pow_add, h3, one_mul, pow_one] at h2
  · have h1 := pow_left_mem_coordSubgroup (PresentedGroup.of 0 : MetacyclicGroup 2 3 2)
      (PresentedGroup.of 1) 1 2
    rwa [pow_one] at h1

/-- `lem:prefix-sets` (2): false for a sequence which is not zero-sum. -/
example : AddSubgroup.closure ((partialSums [(1 : ZMod 2)] : Finset (ZMod 2)) : Set (ZMod 2)) ≠
    AddSubgroup.closure {x | x ∈ ([1] : List (ZMod 2))} := by
  intro h
  have h1 : (1 : ZMod 2) ∈ AddSubgroup.closure {x | x ∈ ([1] : List (ZMod 2))} :=
    AddSubgroup.subset_closure (by simp)
  rw [← h, show (partialSums [(1 : ZMod 2)] : Finset (ZMod 2)) = {0} by decide,
    Finset.coe_singleton, AddSubgroup.closure_singleton_zero, AddSubgroup.mem_bot] at h1
  exact absurd h1 (by decide)

/-- `cauchy-davenport`: false in `C_4`. -/
example : ¬ min 4 (({0, 2} : Finset (ZMod 4)).card + ({0, 2} : Finset (ZMod 4)).card - 1) ≤
    (({0, 2} : Finset (ZMod 4)) + {0, 2}).card := by decide

/-- `frobenius-structure`: `C_2 × C_3` has order `Mq` with `M ∣ q - 1`, and `C_Q(y) ≠ N`. -/
example : 2 ∣ 3 - 1 ∧ ∃ x y : Multiplicative (ZMod 2) × Multiplicative (ZMod 3),
    orderOf y = 3 ∧ x ∈ Subgroup.centralizer {y} ∧ x ∉ Subgroup.zpowers y := by
  refine ⟨by norm_num, (.ofAdd 1, 1), (1, .ofAdd 1), ?_, ?_, ?_⟩
  · rw [Prod.orderOf]; simp [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  · rw [Subgroup.mem_centralizer_singleton_iff]; exact mul_comm _ _
  · rintro ⟨k, hk⟩
    have := congrArg Prod.fst hk
    simp only [Prod.pow_fst, one_zpow] at this
    exact absurd this (by decide)

end

end Davenport.SemanticChecksLabels

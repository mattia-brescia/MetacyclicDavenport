/-
Copyright (c) 2026 Mattia Brescia. Released under the Apache 2.0 license (see the file LICENSE).
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Additive.InsertionConfiguration
public import Davenport.Additive.PrefixSets
import Davenport.Additive.PhaseThreeFactors
import Mathlib.Data.Int.Interval
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Tactic.Abel

/-!
# The inverse theorem on zero-sum sequences of length `M` over `C_M`

This file proves `thm:phase-lemma` of the paper (Section 5.2): a zero-sum sequence `V` of length `M`
over `C_M ∖ {0}` contains no insertion configuration of weight at least `M` if and only if `V` is
homogeneous or `V = g^[M-2] w₁ w₂` with `ord g = M` and `w₁, w₂ ≠ g`.

## Main results

* `Davenport.phase_lemma` : `thm:phase-lemma`.
* `Davenport.insertionWeight_lt_iff` : the same result in the form given in the introduction.
* `Davenport.not_exists_insertionConfiguration_iff` : the same statement for sequences of length
  `|Γ|` over an arbitrary finite abelian group `Γ`. The paper considers cyclic groups only.

## The proof

Suppose that `V` is not homogeneous and contains no configuration of weight at least `|Γ| = |V|`.
The steps are those of the paper.

1. By `prop:phase-three-factors`, `V = Z W` with `Z` and `W` minimal zero-sum sequences with at
   least two terms (`Davenport.PhaseLemma.exists_eq_add`), which are not both homogeneous
   (`Davenport.PhaseLemma.not_forall_eq_and_forall_eq`).
2. For all the orderings of `Z` and `W`, the set `𝒫(W)` is a translate of the complement of `𝒫(Z)`
   (`Davenport.PhaseLemma.isComplementaryPair_of_eq_add`). Hence the sets of partial sums of two
   orderings of the same factor are translates of one another
   (`Davenport.IsComplementaryPair.partialSumsTranslate`).
3. The exchange of two cyclically consecutive distinct terms moves exactly one partial sum
   (`Davenport.IsMinimalZeroSum.isEndpoint_of_ne`), so that there are at least two different `τ`
   with `|𝒫(Z) ∖ (𝒫(Z) + τ)| = 1` (`Davenport.IsMinimalZeroSum.exists_two_isEndpoint`), and one of
   them has order at least three (`Davenport.IsComplementaryPair.exists_two_nsmul_ne_zero`).
4. Let `H = ⟨τ⟩`. If, for every ordering of `T`, the set `𝒫(T)` is a union of cosets of `H`, except
   for one coset from which at least two elements are missing, then the terms of `T` belong to `H`
   (`Davenport.IsMinimalZeroSum.forall_mem_of_isNearlyPeriodic`). Hence `τ` generates the group
   (`Davenport.IsComplementaryPair.forall_mem_zmultiples`).
5. Now `𝒫(Z)` and `𝒫(W)` are progressions with difference `τ`, and each factor `T` has the form
   `a^[|T|-1] b` with `a = ± τ` (`Davenport.IsMinimalZeroSum.exists_eq_replicate_add_singleton`,
   `Davenport.IsMinimalZeroSum.ne_and_eq_or_eq_neg`).
6. The two factors are compared in `Davenport.PhaseLemma.exists_eq_replicate_of_neg`.

## Differences from the paper

* If both factors are homogeneous, with terms `b` and `c`, the paper obtains `|Z| = |W| = M/2` and
  therefore `⟨b⟩ = ⟨c⟩` from the divisibilities `|Z|, |W| ∣ M`, since the group is cyclic. Here
  `⟨b⟩ = ⟨c⟩` follows from step 2, since `𝒫(Z)` and `𝒫(W)` are both invariant under the
  translations by `b` and by `c` (`Davenport.IsComplementaryPair.mem_zmultiples`).
* In step 3 the paper uses that a cyclic group has at most one element of order two. In general, if
  two translations of order two move one element of `𝒫(Z)` each, then step 4 can be applied to the
  subgroup of order four which they generate (`Davenport.IsEndpoint.of_two_involutions`).
* In step 4 we do not use the number `k_T` of the elements of `𝒫(T)` in the exceptional coset. The
  hypothesis `k_T ≤ d - 2`, where `d` is the order of `τ`, becomes "at least two elements of the
  exceptional coset are missing" (`Davenport.IsNearlyPeriodic`), and the conclusion `|T| = k_T ≥ 2`
  is replaced by the remark that the exceptional coset is `H` itself and contains `𝒫(T)`, which has
  at least two elements.
* Again in step 4, in order to exclude that the terms of `T` belong to a coset of `H` different from
  `H`, the paper counts the partial sums in each coset. Here this follows once more from the
  exchange of two distinct terms, or from the invariance of `𝒫(T)` under a translation if `T` is
  homogeneous.
* In step 5 the formula `|Y ∖ (Y + jτ)| = min {j, M - j, v, M - v}` for a progression `Y` with `v`
  elements is replaced by `Davenport.IsEndpoint.eq_or_eq_neg`, which has a direct proof.
-/

@[expose] public section

open scoped Pointwise

namespace Davenport

/-! ### Orderings with consecutive distinct terms -/

section Changes

variable {α β : Type*}

/-- If the images under `f` of the terms of `T` are not all equal, then `T` has an ordering
`u v z ⋯` in which `f u ≠ f v` and `f v ≠ f z`; if `T` has only two terms `u, v`, then `z = u` is
the term which follows `v` in the cyclic order. -/
theorem exists_two_changes (f : α → β) {T : Multiset α} {a b : α} (ha : a ∈ T) (hb : b ∈ T)
    (hab : f a ≠ f b) :
    ∃ (u v z : α) (m m' : List α), ((u :: v :: m : List α) : Multiset α) = T ∧
      m ++ [u] = z :: m' ∧ f u ≠ f v ∧ f v ≠ f z := by
  obtain ⟨T, rfl⟩ := Multiset.exists_cons_of_mem ha
  obtain ⟨T, rfl⟩ := Multiset.exists_cons_of_mem
    ((Multiset.mem_cons.1 hb).resolve_left fun h => hab (by rw [h]))
  obtain ⟨t, rfl⟩ : ∃ t : List α, (t : Multiset α) = T := ⟨T.toList, Multiset.coe_toList T⟩
  rcases t with _ | ⟨c, t⟩
  · exact ⟨a, b, a, [], [], rfl, rfl, hab, hab.symm⟩
  · by_cases h : f b = f c
    · exact ⟨b, a, c, c :: t, t ++ [b], Multiset.cons_swap b a (c :: t : List α), rfl, hab.symm,
        h ▸ hab⟩
    · exact ⟨a, b, c, c :: t, t ++ [a], rfl, rfl, hab, h⟩

/-- If a sequence `T` with at least two terms is not of the form `a^[|T|-1] b`, then it has an
ordering `u v w t ⋯` in which `u ≠ v`, `v ≠ w` and `w ≠ t`; if `T` has only three terms `u, v, w`,
then `t = u` is the term which follows `w` in the cyclic order. -/
theorem exists_three_changes {T : Multiset α} (h2 : 2 ≤ T.card)
    (hT : ∀ a b, T ≠ Multiset.replicate (T.card - 1) a + {b}) :
    ∃ (u v w t : α) (m m' : List α), ((u :: v :: w :: m : List α) : Multiset α) = T ∧
      m ++ [u] ++ [v] = t :: m' ∧ u ≠ v ∧ v ≠ w ∧ w ≠ t := by
  let _ : DecidableEq α := Classical.decEq α
  by_cases hnd : T.Nodup
  · -- the terms are pairwise distinct
    obtain ⟨l, rfl⟩ : ∃ l : List α, (l : Multiset α) = T := ⟨T.toList, Multiset.coe_toList T⟩
    rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩
    · simp at h2
    · simp at h2
    · exact absurd rfl (hT x y)
    · have hnd' : (x :: y :: z :: l).Nodup := hnd
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnd'
      obtain ⟨⟨hxy, hxz, -⟩, ⟨hyz, -⟩, hz, -⟩ := hnd'
      rcases l with _ | ⟨c, l⟩
      · exact ⟨x, y, z, x, [], [y], rfl, rfl, hxy, hyz, Ne.symm hxz⟩
      · exact ⟨x, y, z, c, c :: l, l ++ [x] ++ [y], rfl, rfl, hxy, hyz,
          fun h => hz (by simp [h])⟩
  · -- a term `a` occurs at least twice
    rw [Multiset.nodup_iff_count_le_one] at hnd
    push Not at hnd
    obtain ⟨a, ha⟩ := hnd
    set T₁ := T.filter fun x => ¬ x = a with hT₁
    have hdec : T = Multiset.replicate (T.count a) a + T₁ := by
      conv_lhs => rw [← Multiset.filter_add_not (fun x => x = a) T]
      rw [Multiset.filter_eq']
    have hcard : T.card = T.count a + T₁.card := by
      conv_lhs => rw [hdec]
      simp
    have hmem : ∀ x ∈ T₁, x ≠ a := fun x hx => (Multiset.mem_filter.1 hx).2
    obtain ⟨t, ht⟩ : ∃ t : List α, (t : Multiset α) = T₁ := ⟨T₁.toList, Multiset.coe_toList T₁⟩
    rcases t with _ | ⟨b, _ | ⟨c, t⟩⟩
    · exfalso
      have h0 : T₁ = 0 := ht.symm
      refine hT a a ?_
      rw [h0, Multiset.card_zero, add_zero] at hcard
      conv_lhs => rw [hdec, h0, add_zero, ← hcard]
      rw [← Multiset.replicate_one, ← Multiset.replicate_add]
      congr 1
      omega
    · exfalso
      have h1 : T₁ = {b} := ht.symm
      refine hT a b ?_
      rw [h1, Multiset.card_singleton] at hcard
      conv_lhs => rw [hdec, h1]
      congr 2
      omega
    · have hb : b ≠ a := hmem b (by rw [← ht]; simp)
      have hc : c ≠ a := hmem c (by rw [← ht]; simp)
      obtain ⟨k, hk⟩ : ∃ k, T.count a = k + 2 := ⟨T.count a - 2, by omega⟩
      refine ⟨a, b, a, c, c :: (List.replicate k a ++ t), List.replicate k a ++ t ++ [a] ++ [b],
        ?_, by simp, hb.symm, hb, hc.symm⟩
      conv_rhs => rw [hdec, hk, ← ht]
      rw [← Multiset.coe_replicate]
      change _ = ((List.replicate (k + 2) a ++ b :: c :: t : List α) : Multiset α)
      rw [Multiset.coe_eq_coe, List.perm_iff_count]
      intro x
      simp only [List.count_cons, List.count_append, List.replicate_succ]
      omega

end Changes

variable {Γ : Type*} [AddCommGroup Γ]

/-! ### Translations which move one element -/

/-- `X ∖ (X + τ) = {a}`: the translation by `τ` removes from `X` exactly the element `a`. If `τ` has
finite order, then `X` is the union of some cosets of `⟨τ⟩` and of a progression
`{a, a + τ, …, a + (k-1)τ}`, of which `a` is the first element. -/
structure IsEndpoint (τ : Γ) (X : Finset Γ) (a : Γ) : Prop where
  mem : a ∈ X
  sub_notMem : a - τ ∉ X
  sub_mem : ∀ x ∈ X, x ≠ a → x - τ ∈ X

namespace IsEndpoint

variable {τ σ : Γ} {X : Finset Γ} {a b c : Γ}

theorem unique (ha : IsEndpoint τ X a) (hb : IsEndpoint τ X b) : a = b := by
  by_contra hne
  exact ha.sub_notMem (hb.sub_mem a ha.mem hne)

theorem ne_zero (ha : IsEndpoint τ X a) : τ ≠ 0 := by
  rintro rfl
  exact ha.sub_notMem (by simpa using ha.mem)

theorem vadd [DecidableEq Γ] (ha : IsEndpoint τ X a) (t : Γ) :
    IsEndpoint τ (t +ᵥ X) (t + a) where
  mem := Finset.vadd_mem_vadd_finset ha.mem
  sub_notMem := by
    rw [add_sub_assoc, ← vadd_eq_add, Finset.vadd_mem_vadd_finset_iff]
    exact ha.sub_notMem
  sub_mem := by
    intro x hx hne
    obtain ⟨y, hy, rfl⟩ := Finset.mem_vadd_finset.1 hx
    rw [vadd_eq_add, add_sub_assoc, ← vadd_eq_add, Finset.vadd_mem_vadd_finset_iff]
    exact ha.sub_mem y hy fun h => hne (by rw [h, vadd_eq_add])

theorem _root_.Davenport.isEndpoint_iff [DecidableEq Γ] :
    IsEndpoint τ X a ↔ X \ (τ +ᵥ X) = {a} := by
  have key : ∀ x, x ∈ τ +ᵥ X ↔ x - τ ∈ X := by
    intro x
    rw [← Finset.neg_vadd_mem_iff, vadd_eq_add, neg_add_eq_sub]
  constructor
  · intro ha
    ext x
    rw [Finset.mem_sdiff, key, Finset.mem_singleton]
    exact ⟨fun h => by_contra fun hne => h.2 (ha.sub_mem x h.1 hne),
      fun h => h ▸ ⟨ha.mem, ha.sub_notMem⟩⟩
  · intro h
    have ha : a ∈ X \ (τ +ᵥ X) := by rw [h]; exact Finset.mem_singleton_self a
    rw [Finset.mem_sdiff, key] at ha
    refine ⟨ha.1, ha.2, fun x hx hne => ?_⟩
    by_contra hx'
    have : x ∈ X \ (τ +ᵥ X) := Finset.mem_sdiff.2 ⟨hx, by rwa [key]⟩
    rw [h] at this
    exact hne (Finset.mem_singleton.1 this)

/-- Since `X` and `X + τ` have the same number of elements, also `X ∖ (X - τ)` has exactly one
element, the last element of the progression. -/
theorem exists_neg (ha : IsEndpoint τ X a) : ∃ b, IsEndpoint (-τ) X b := by
  classical
  have h₁ : (X \ (-τ +ᵥ X)).card = 1 := by
    rw [← Finset.card_vadd_finset τ, Finset.vadd_finset_sdiff, vadd_neg_vadd,
      Finset.card_sdiff_comm (Finset.card_vadd_finset τ X), isEndpoint_iff.1 ha,
      Finset.card_singleton]
  obtain ⟨b, hb⟩ := Finset.card_eq_one.1 h₁
  exact ⟨b, isEndpoint_iff.2 hb⟩

/-- The complement of `X` ends where `X` begins. -/
theorem compl [Fintype Γ] [DecidableEq Γ] (ha : IsEndpoint τ X a) :
    IsEndpoint (-τ) Xᶜ (a - τ) where
  mem := Finset.mem_compl.2 ha.sub_notMem
  sub_notMem := by simpa using ha.mem
  sub_mem := by
    intro x hx hne
    rw [Finset.mem_compl] at hx ⊢
    intro hx'
    apply hx
    have := ha.sub_mem _ hx' fun h => hne (by rw [← h]; abel)
    simpa using this

theorem compl_neg [Fintype Γ] [DecidableEq Γ] (hb : IsEndpoint (-τ) X b) :
    IsEndpoint τ Xᶜ (b + τ) := by
  simpa using hb.compl

/-- Outside the coset of `a`, the set `X` is a union of cosets of `⟨τ⟩`. -/
theorem add_mem [Finite Γ] (ha : IsEndpoint τ X a) {x : Γ} (hx : x ∈ X)
    (hxa : x - a ∉ AddSubgroup.zmultiples τ) {h : Γ} (hh : h ∈ AddSubgroup.zmultiples τ) :
    x + h ∈ X := by
  have key : ∀ n : ℕ, x - n • τ ∈ X := by
    intro n
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      have := ha.sub_mem _ ih fun h => hxa (by rw [← h]; simp)
      rwa [succ_nsmul, ← sub_sub]
  obtain ⟨n, hn⟩ := (mem_multiples_iff_mem_zmultiples (y := -h)).2 (neg_mem hh)
  have := key n
  simp only at hn
  rwa [hn, sub_neg_eq_add] at this

/-- If `τ` generates the group and `X` has at least two elements, then the first and the last
element of the progression `X` are different. -/
theorem ne_of_two_le_card [Finite Γ] (hτ : ∀ x : Γ, x ∈ AddSubgroup.zmultiples τ)
    (h2 : 2 ≤ X.card) (ha : IsEndpoint τ X a) (hb : IsEndpoint (-τ) X b) : a ≠ b := by
  rintro rfl
  obtain ⟨x, hx, hxa⟩ := Finset.exists_mem_ne (by omega : 1 < X.card) a
  have key : ∀ n : ℕ, x - n • τ ∈ X ∧ x - n • τ ≠ a := by
    intro n
    induction n with
    | zero => simp [hx, hxa]
    | succ n ih =>
      have h := ha.sub_mem _ ih.1 ih.2
      rw [succ_nsmul, ← sub_sub]
      refine ⟨h, fun h' => hb.sub_notMem ?_⟩
      rw [← h']
      simpa using ih.1
  obtain ⟨n, hn⟩ := (mem_multiples_iff_mem_zmultiples (y := x - a)).2 (hτ _)
  simp only at hn
  exact (key n).2 (by rw [hn, sub_sub_cancel])

/-- **Rigidity of progressions.** Let `τ` generate the finite group `Γ`, let `2 ≤ |X| ≤ |Γ| - 2` and
suppose that `X ∖ (X + τ) = {a}`, `X ∖ (X - τ) = {b}` and `X ∖ (X + σ) = {c}`. Then `σ = τ` and
`c = a`, or `σ = -τ` and `c = b`.

In the paper this is deduced from the formula `|Y ∖ (Y + jτ)| = min {j, M - j, v, M - v}` for a
progression `Y` with difference `τ` and `v` elements. Here we argue directly: if for instance
`c = a`, then `a + τ - σ ∈ X` and `a - σ ∉ X`, so that `a + τ - σ` is the first element of `X`. -/
theorem eq_or_eq_neg [Fintype Γ] (hτ : ∀ x : Γ, x ∈ AddSubgroup.zmultiples τ) (h2 : 2 ≤ X.card)
    (h2' : X.card + 2 ≤ Fintype.card Γ) (ha : IsEndpoint τ X a) (hb : IsEndpoint (-τ) X b)
    (hc : IsEndpoint σ X c) : (σ = τ ∧ c = a) ∨ (σ = -τ ∧ c = b) := by
  classical
  have hab : a ≠ b := ha.ne_of_two_le_card hτ h2 hb
  have hτ0 : τ ≠ 0 := ha.ne_zero
  -- the element of `X` following `c`, if any, and the element preceding it
  have hnext : c ≠ b → c + τ - σ = a := by
    intro hcb
    have h₁ : c + τ ∈ X := by simpa using hb.sub_mem c hc.mem hcb
    have h₂ : c + τ - σ ∈ X := hc.sub_mem _ h₁ (by simpa using hτ0)
    by_contra hne
    apply hc.sub_notMem
    have := ha.sub_mem _ h₂ hne
    rwa [show c + τ - σ - τ = c - σ by abel] at this
  have hprev : c ≠ a → c - τ - σ = b := by
    intro hca
    have h₁ : c - τ ∈ X := ha.sub_mem c hc.mem hca
    have h₂ : c - τ - σ ∈ X := hc.sub_mem _ h₁ (by simpa using hτ0)
    by_contra hne
    apply hc.sub_notMem
    have := hb.sub_mem _ h₂ hne
    rwa [show c - τ - σ - -τ = c - σ by abel] at this
  by_cases hca : c = a
  · subst hca
    refine Or.inl ⟨?_, rfl⟩
    have := hnext hab
    rw [add_sub_assoc, add_eq_left, sub_eq_zero] at this
    exact this.symm
  by_cases hcb : c = b
  · subst hcb
    refine Or.inr ⟨?_, rfl⟩
    have := hprev hca
    rw [sub_sub, sub_eq_self] at this
    exact (neg_eq_of_add_eq_zero_right this).symm
  -- otherwise `a = b + 2 τ`, and the complement of `X` has only one element
  · exfalso
    have h₁ := hnext hcb
    have h₂ := hprev hca
    have hcard : 2 ≤ Xᶜ.card := by rw [Finset.card_compl]; omega
    refine hb.compl_neg.ne_of_two_le_card hτ hcard ha.compl ?_
    rw [← h₁, ← h₂]
    abel

/-- The elements of the subgroup generated by two elements `τ₁, τ₂` with `2 τ₁ = 2 τ₂ = 0`. -/
theorem _root_.Davenport.eq_of_mem_closure_pair {τ₁ τ₂ h : Γ} (hτ₁ : 2 • τ₁ = 0) (hτ₂ : 2 • τ₂ = 0)
    (hh : h ∈ AddSubgroup.closure {τ₁, τ₂}) : h = 0 ∨ h = τ₁ ∨ h = τ₂ ∨ h = τ₁ + τ₂ := by
  have key : ∀ (m : ℤ) (τ : Γ), 2 • τ = 0 → m • τ = 0 ∨ m • τ = τ := by
    intro m τ hτ
    have h2 : (2 : ℤ) • τ = 0 := by exact_mod_cast hτ
    rcases Int.even_or_odd' m with ⟨k, rfl | rfl⟩
    · exact Or.inl (by rw [mul_comm, mul_smul, h2, smul_zero])
    · exact Or.inr (by rw [add_smul, mul_comm, mul_smul, h2, smul_zero, zero_add, one_smul])
  obtain ⟨m, n, rfl⟩ := AddSubgroup.mem_closure_pair.1 hh
  rcases key m τ₁ hτ₁ with h | h <;> rcases key n τ₂ hτ₂ with h' | h' <;> simp [h, h']

/-- Suppose that two translations `τ₁, τ₂` of order two remove from `X` two different elements `p`
and `q`. Then `X` is a union of cosets of the subgroup `{0, τ₁, τ₂, τ₁ + τ₂}`, except for the coset
of `p`, from which only the element `p + τ₁` is missing. -/
theorem of_two_involutions {τ₁ τ₂ p q : Γ} (hpq : p ≠ q) (h₁ : IsEndpoint τ₁ X p)
    (h₂ : IsEndpoint τ₂ X q) (hτ₁ : 2 • τ₁ = 0) (hτ₂ : 2 • τ₂ = 0) :
    (∀ x ∉ X, x - p ∈ AddSubgroup.closure {τ₁, τ₂} → x = p + τ₁) ∧
      ∀ x ∈ X, x - p ∉ AddSubgroup.closure {τ₁, τ₂} → ∀ h ∈ AddSubgroup.closure {τ₁, τ₂},
        x + h ∈ X := by
  have hn₁ : -τ₁ = τ₁ := neg_eq_of_add_eq_zero_right (by rwa [two_nsmul] at hτ₁)
  have hn₂ : -τ₂ = τ₂ := neg_eq_of_add_eq_zero_right (by rwa [two_nsmul] at hτ₂)
  have hs₁ : ∀ x ∈ X, x ≠ p → x + τ₁ ∈ X := fun x hx hne => by
    have := h₁.sub_mem x hx hne
    rwa [sub_eq_add_neg, hn₁] at this
  have hs₂ : ∀ x ∈ X, x ≠ q → x + τ₂ ∈ X := fun x hx hne => by
    have := h₂.sub_mem x hx hne
    rwa [sub_eq_add_neg, hn₂] at this
  have hp₂ : p + τ₂ ∈ X := hs₂ p h₁.mem hpq
  have hp₂₁ : p + τ₂ + τ₁ ∈ X := hs₁ _ hp₂ (by simpa using h₂.ne_zero)
  have hq : q = p + τ₂ + τ₁ := by
    by_contra hne
    have := hs₂ _ hp₂₁ (Ne.symm hne)
    rw [show p + τ₂ + τ₁ + τ₂ = p + τ₁ + 2 • τ₂ by rw [two_nsmul]; abel, hτ₂, add_zero] at this
    exact h₁.sub_notMem (by rwa [sub_eq_add_neg, hn₁])
  constructor
  · intro x hx hxp
    rcases eq_of_mem_closure_pair hτ₁ hτ₂ hxp with h | h | h | h
    · exact absurd h₁.mem (by rwa [sub_eq_zero.1 h] at hx)
    · rw [← h]; abel
    · exact absurd hp₂ (by rwa [← h, add_sub_cancel])
    · exact absurd hp₂₁ (by rwa [add_assoc, add_comm τ₂, ← h, add_sub_cancel])
  · intro x hx hxp h hh
    have hτ₁L : τ₁ ∈ AddSubgroup.closure {τ₁, τ₂} := AddSubgroup.subset_closure (by simp)
    have hτ₂L : τ₂ ∈ AddSubgroup.closure {τ₁, τ₂} := AddSubgroup.subset_closure (by simp)
    have hxp' : ∀ y ∈ AddSubgroup.closure {τ₁, τ₂}, x + y ≠ p := by
      rintro y hy rfl
      exact hxp (by simpa using neg_mem hy)
    have hxq' : ∀ y ∈ AddSubgroup.closure {τ₁, τ₂}, x + y ≠ q := by
      intro y hy h
      refine hxp' (y - τ₂ - τ₁)
        (AddSubgroup.sub_mem _ (AddSubgroup.sub_mem _ hy hτ₂L) hτ₁L) ?_
      rw [show x + (y - τ₂ - τ₁) = x + y - τ₂ - τ₁ by abel, h, hq]
      abel
    have hx0 : x ≠ p := by simpa using hxp' 0 (zero_mem _)
    have hxq0 : x ≠ q := by simpa using hxq' 0 (zero_mem _)
    rcases eq_of_mem_closure_pair hτ₁ hτ₂ hh with rfl | rfl | rfl | rfl
    · simpa using hx
    · exact hs₁ x hx hx0
    · exact hs₂ x hx hxq0
    · rw [← add_assoc]
      exact hs₂ _ (hs₁ x hx hx0) (hxq' _ hτ₁L)

end IsEndpoint

/-! ### Sets which are periodic outside one coset -/

/-- `X` is a union of cosets of the subgroup `H`, except for the coset `a + H`, which meets `X` and
from which at least two elements are missing. -/
structure IsNearlyPeriodic (H : AddSubgroup Γ) (X : Finset Γ) (a : Γ) : Prop where
  mem : a ∈ X
  exists_notMem : ∃ c c', c ≠ c' ∧ c ∉ X ∧ c' ∉ X ∧ c - a ∈ H ∧ c' - a ∈ H
  add_mem : ∀ x ∈ X, x - a ∉ H → ∀ h ∈ H, x + h ∈ X

namespace IsNearlyPeriodic

variable {H : AddSubgroup Γ} {X : Finset Γ} {a b : Γ}

theorem vadd [DecidableEq Γ] (hX : IsNearlyPeriodic H X a) (t : Γ) :
    IsNearlyPeriodic H (t +ᵥ X) (t + a) where
  mem := Finset.vadd_mem_vadd_finset hX.mem
  exists_notMem := by
    obtain ⟨c, c', hne, hc, hc', hca, hca'⟩ := hX.exists_notMem
    refine ⟨t + c, t + c', fun h => hne (add_left_cancel h), ?_, ?_, by simpa, by simpa⟩
    · rwa [← vadd_eq_add, Finset.vadd_mem_vadd_finset_iff]
    · rwa [← vadd_eq_add, Finset.vadd_mem_vadd_finset_iff]
  add_mem := by
    intro x hx hxa h hh
    obtain ⟨y, hy, rfl⟩ := Finset.mem_vadd_finset.1 hx
    rw [vadd_eq_add, add_assoc, ← vadd_eq_add, Finset.vadd_mem_vadd_finset_iff]
    exact hX.add_mem y hy (by simpa using hxa) h hh

/-- The exceptional coset is unique. -/
theorem sub_mem (ha : IsNearlyPeriodic H X a) (hb : IsNearlyPeriodic H X b) : a - b ∈ H := by
  by_contra hab
  obtain ⟨c, -, -, hc, -, hca, -⟩ := ha.exists_notMem
  apply hc
  simpa using hb.add_mem a ha.mem hab _ hca

end IsNearlyPeriodic

/-! ### Zero-sum sequences whose sets of partial sums are periodic outside one coset

Let `T` be a minimal zero-sum sequence with at least two terms such that, for every ordering of `T`,
the set `𝒫(T)` is a union of cosets of the subgroup `H`, except for one coset which meets it and
from which at least two elements are missing. We prove that the terms of `T` belong to `H`. In the
paper this is the assertion on the factors `T` with `k_T ≤ d - 2`. -/

section NearlyPeriodic

variable [DecidableEq Γ] {T : Multiset Γ} {H : AddSubgroup Γ}

namespace IsMinimalZeroSum

omit [DecidableEq Γ] in
theorem sum_list_eq_zero (hT : IsMinimalZeroSum T) {l : List Γ} (hl : (l : Multiset Γ) = T) :
    l.sum = 0 := by
  rw [← Multiset.sum_coe, hl, hT.sum_eq_zero]

/-- Let `u ≠ v` be the first two terms of `T`, in some ordering. Then the partial sum `u` belongs to
the exceptional coset of `𝒫(T)`. Otherwise `u + H ⊆ 𝒫(T)`, and `u` is the only element of `u + H`
which is missing from the set of partial sums obtained by exchanging `u` and `v`. -/
theorem sub_mem_of_isNearlyPeriodic (hT : IsMinimalZeroSum T)
    (hP : ∀ l : List Γ, (l : Multiset Γ) = T → ∃ a, IsNearlyPeriodic H (partialSums l) a)
    {u v : Γ} {m : List Γ} (hl : ((u :: v :: m : List Γ) : Multiset Γ) = T) (huv : u ≠ v) {a : Γ}
    (ha : IsNearlyPeriodic H (partialSums (u :: v :: m)) a) : u - a ∈ H := by
  by_contra hua
  have hl' : ((v :: u :: m : List Γ) : Multiset Γ) = T := by
    rw [← hl]; exact Multiset.cons_swap v u (m : Multiset Γ)
  obtain ⟨a', ha'⟩ := hP _ hl'
  have hsd := partialSums_swap_sdiff (hl ▸ hT) huv
  have hu : u ∈ partialSums (u :: v :: m) \ partialSums (v :: u :: m) := by
    rw [hsd]; exact Finset.mem_singleton_self u
  rw [Finset.mem_sdiff] at hu
  -- the elements of `u + H` different from `u` are partial sums also after the exchange
  have key : ∀ h ∈ H, h ≠ 0 → u + h ∈ partialSums (v :: u :: m) := by
    intro h hh h0
    by_contra hcon
    have : u + h ∈ partialSums (u :: v :: m) \ partialSums (v :: u :: m) :=
      Finset.mem_sdiff.2 ⟨ha.add_mem u hu.1 hua h hh, hcon⟩
    rw [hsd, Finset.mem_singleton, add_eq_left] at this
    exact h0 this
  obtain ⟨c, c', hcc, hc, hc', hca, hca'⟩ := ha'.exists_notMem
  have hd : c - c' ∈ H := by simpa using H.sub_mem hca hca'
  have hua' : u - a' ∈ H := by
    by_contra hcon
    refine hu.2 ?_
    have h₁ := key (c - c') hd (sub_ne_zero.2 hcc)
    have h₂ : u + (c - c') - a' ∉ H := fun h => hcon (by
      have := H.sub_mem h hd
      rwa [show u + (c - c') - a' - (c - c') = u - a' by abel] at this)
    have h₃ := ha'.add_mem _ h₁ h₂ (-(c - c')) (H.neg_mem hd)
    rwa [add_neg_cancel_right] at h₃
  have h₁ : c - u ∈ H := by simpa using H.sub_mem hca hua'
  have h₂ : c' - u ∈ H := by simpa using H.sub_mem hca' hua'
  have hcu : c = u := by
    by_contra hne
    exact hc (by simpa using key _ h₁ (sub_ne_zero.2 hne))
  have hcu' : c' = u := by
    by_contra hne
    exact hc' (by simpa using key _ h₂ (sub_ne_zero.2 hne))
  exact hcc (hcu.trans hcu'.symm)

/-- If moreover `u` and `v` have different images modulo `H`, then the exceptional coset of `𝒫(T)`
contains only the partial sum `u`. -/
theorem eq_of_isNearlyPeriodic (hT : IsMinimalZeroSum T)
    (hP : ∀ l : List Γ, (l : Multiset Γ) = T → ∃ a, IsNearlyPeriodic H (partialSums l) a)
    {u v : Γ} {m : List Γ} (hl : ((u :: v :: m : List Γ) : Multiset Γ) = T) (huv : u - v ∉ H)
    {x : Γ} (hx : x ∈ partialSums (u :: v :: m)) (hxu : x - u ∈ H) : x = u := by
  have hne : u ≠ v := by rintro rfl; simp at huv
  have hl' : ((v :: u :: m : List Γ) : Multiset Γ) = T := by
    rw [← hl]; exact Multiset.cons_swap v u (m : Multiset Γ)
  obtain ⟨a', ha'⟩ := hP _ hl'
  have hva' := sub_mem_of_isNearlyPeriodic hT hP hl' hne.symm ha'
  have hsd := partialSums_swap_sdiff (hl ▸ hT) hne
  have hu : u ∈ partialSums (u :: v :: m) \ partialSums (v :: u :: m) := by
    rw [hsd]; exact Finset.mem_singleton_self u
  rw [Finset.mem_sdiff] at hu
  by_contra hxne
  have hx' : x ∈ partialSums (v :: u :: m) := by
    by_contra hcon
    have := Finset.mem_sdiff.2 ⟨hx, hcon⟩
    rw [hsd] at this
    exact hxne (Finset.mem_singleton.1 this)
  have hxa' : x - a' ∉ H := fun h => huv (by
    have := H.sub_mem (H.sub_mem h hxu) hva'
    rwa [show x - a' - (x - u) - (v - a') = u - v by abel] at this)
  exact hu.2 (by simpa using ha'.add_mem x hx' hxa' _ (H.neg_mem hxu))

/-- Let `u v z ⋯` be an ordering of `T` in which `u ≠ v` and `v ≠ z`. Since the partial sums `u` and
`u + v` belong both to the exceptional coset of `𝒫(T)`, one has `v ∈ H`. -/
theorem mem_of_isNearlyPeriodic (hT : IsMinimalZeroSum T)
    (hP : ∀ l : List Γ, (l : Multiset Γ) = T → ∃ a, IsNearlyPeriodic H (partialSums l) a)
    {u v z : Γ} {m m' : List Γ} (hl : ((u :: v :: m : List Γ) : Multiset Γ) = T)
    (hm : m ++ [u] = z :: m') (huv : u ≠ v) (hvz : v ≠ z) : v ∈ H := by
  obtain ⟨a, ha⟩ := hP _ hl
  have hrot := partialSums_cons_eq_vadd (hT.sum_list_eq_zero hl)
  rw [List.cons_append, hm] at hrot
  have hl' : ((v :: z :: m' : List Γ) : Multiset Γ) = T := by
    rw [← hl, ← hm, Multiset.coe_eq_coe, ← List.cons_append]
    exact List.perm_append_singleton u (v :: m)
  obtain ⟨b, hb⟩ := hP _ hl'
  have h₁ := sub_mem_of_isNearlyPeriodic hT hP hl huv ha
  have h₂ := sub_mem_of_isNearlyPeriodic hT hP hl' hvz hb
  have h₃ := (hrot ▸ hb.vadd u : IsNearlyPeriodic H (partialSums (u :: v :: m)) (u + b)).sub_mem ha
  have := H.sub_mem (H.add_mem h₂ h₃) h₁
  rwa [show v - b + (u + b - a) - (u - a) = v by abel] at this

/-- If all the terms of `T` are equal to `b`, then `𝒫(T)` is invariant under the translation by
`b`. -/
theorem vadd_partialSums_of_forall_eq (hT : IsMinimalZeroSum T) {b : Γ} (hb : ∀ x ∈ T, x = b)
    {l : List Γ} (hl : (l : Multiset Γ) = T) : b +ᵥ partialSums l = partialSums l := by
  have hs := hT.sum_list_eq_zero hl
  have hne : l ≠ [] := by rintro rfl; exact hT.ne_zero hl.symm
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (List.length_pos_iff.2 hne).ne'
  have hrep : l = List.replicate (n + 1) b :=
    List.eq_replicate_iff.2 ⟨hn, fun x hx => hb x (by rw [← hl]; exact hx)⟩
  subst hrep
  rw [List.replicate_succ] at hs
  have := partialSums_cons_eq_vadd hs
  rw [← List.replicate_succ', ← List.replicate_succ] at this
  exact this.symm

/-- Let `T` be a minimal zero-sum sequence with at least two terms. If, for every ordering of `T`,
the set `𝒫(T)` is a union of cosets of `H`, except for one coset which meets it and from which at
least two elements are missing, then all the terms of `T` belong to `H`. -/
theorem forall_mem_of_isNearlyPeriodic (hT : IsMinimalZeroSum T) (h2 : 2 ≤ T.card)
    (hP : ∀ l : List Γ, (l : Multiset Γ) = T → ∃ a, IsNearlyPeriodic H (partialSums l) a) :
    ∀ x ∈ T, x ∈ H := by
  -- the terms of `T` belong to one coset of `H`
  have hcong : ∀ x ∈ T, ∀ y ∈ T, x - y ∈ H := by
    intro x hx y hy
    by_contra hxy
    have hf : (QuotientAddGroup.mk y : Γ ⧸ H) ≠ QuotientAddGroup.mk x := fun h =>
      hxy (by rw [sub_eq_neg_add]; exact QuotientAddGroup.eq.1 h)
    obtain ⟨u, v, z, m, m', hl, hm, huv, hvz⟩ :=
      exists_two_changes (QuotientAddGroup.mk : Γ → Γ ⧸ H) hy hx hf
    have huv' : u - v ∉ H := fun h => huv.symm (QuotientAddGroup.eq.2 (by rwa [neg_add_eq_sub]))
    have hv := mem_of_isNearlyPeriodic hT hP hl hm (fun h => huv (by rw [h]))
      fun h => hvz (by rw [h])
    have hv0 : v ≠ 0 := hT.ne_zero_of_mem h2 (by rw [← hl]; simp)
    have huv_mem : u + v ∈ partialSums (u :: v :: m) :=
      (mem_partialSums_cons_cons (hT.sum_list_eq_zero hl)).2
        (Or.inr (Or.inr ⟨[], List.nil_prefix, by simp⟩))
    have := eq_of_isNearlyPeriodic hT hP hl huv' huv_mem (by simpa using hv)
    exact hv0 (by simpa using this)
  by_cases hne : ∃ x ∈ T, ∃ y ∈ T, x ≠ y
  · obtain ⟨x, hx, y, hy, hxy⟩ := hne
    obtain ⟨u, v, z, m, m', hl, hm, huv, hvz⟩ := exists_two_changes id hx hy hxy
    have hv := mem_of_isNearlyPeriodic hT hP hl hm huv hvz
    intro w hw
    simpa using H.add_mem (hcong w hw v (by rw [← hl]; simp)) hv
  · push Not at hne
    intro w hw
    obtain ⟨a, ha⟩ := hP _ (Multiset.coe_toList T)
    have hinv := hT.vadd_partialSums_of_forall_eq (fun x hx => hne x hx w hw)
      (Multiset.coe_toList T)
    have := (hinv ▸ ha.vadd w : IsNearlyPeriodic H (partialSums T.toList) (w + a)).sub_mem ha
    simpa using this

end IsMinimalZeroSum

end NearlyPeriodic

/-! ### Pairs of sequences with complementary sets of partial sums -/

/-- The sets of partial sums of any two orderings of `T` are translates of one another. -/
def PartialSumsTranslate [DecidableEq Γ] (T : Multiset Γ) : Prop :=
  ∀ l₁ l₂ : List Γ, (l₁ : Multiset Γ) = T → (l₂ : Multiset Γ) = T →
    ∃ t : Γ, partialSums l₂ = t +ᵥ partialSums l₁

section Complementary

variable [Fintype Γ] [DecidableEq Γ] {Z W : Multiset Γ}

theorem vadd_finset_compl (g : Γ) (X : Finset Γ) : g +ᵥ Xᶜ = (g +ᵥ X)ᶜ := by
  ext x
  rw [Finset.mem_compl, ← Finset.neg_vadd_mem_iff, ← Finset.neg_vadd_mem_iff, Finset.mem_compl]

/-- For all the orderings of `Z` and `W`, the complement of `𝒫(Z)` is a translate of `𝒫(W)`. -/
def IsComplementaryPair (Z W : Multiset Γ) : Prop :=
  ∀ l l' : List Γ, (l : Multiset Γ) = Z → (l' : Multiset Γ) = W →
    ∃ g : Γ, (partialSums l)ᶜ = g +ᵥ partialSums l'

namespace IsComplementaryPair

theorem symm (h : IsComplementaryPair Z W) : IsComplementaryPair W Z := by
  intro l' l hl' hl
  obtain ⟨g, hg⟩ := h l l' hl hl'
  refine ⟨-g, ?_⟩
  have h₁ : partialSums l' = -g +ᵥ (partialSums l)ᶜ := by rw [hg, neg_vadd_vadd]
  rw [h₁, vadd_finset_compl, compl_compl]

/-- The sets of partial sums of any two orderings of `Z` are translates of one another. -/
theorem partialSumsTranslate (h : IsComplementaryPair Z W) : PartialSumsTranslate Z := by
  intro l₁ l₂ h₁ h₂
  obtain ⟨g₁, hg₁⟩ := h l₁ W.toList h₁ (Multiset.coe_toList W)
  obtain ⟨g₂, hg₂⟩ := h l₂ W.toList h₂ (Multiset.coe_toList W)
  refine ⟨g₂ - g₁, compl_injective ?_⟩
  rw [← vadd_finset_compl, hg₁, hg₂, vadd_vadd, sub_add_cancel]

/-- Let `(Z, W)` be a complementary pair of minimal zero-sum sequences with at least two terms. If
`𝒫(Z)` is a union of cosets of `H`, except for one coset which meets it and from which at least two
elements are missing, then the terms of `Z` belong to `H`, by
`Davenport.IsMinimalZeroSum.forall_mem_of_isNearlyPeriodic`. Hence `H` is the exceptional coset, it
contains at least two elements of `𝒫(Z)`, and the same argument applies to `W`. Therefore `H` is the
entire group. In the paper, this is the proof of the equality `H = C_M`. -/
theorem forall_mem_of_isNearlyPeriodic (h : IsComplementaryPair Z W) (hZ : IsMinimalZeroSum Z)
    (hW : IsMinimalZeroSum W) (hZ2 : 2 ≤ Z.card) (hW2 : 2 ≤ W.card) {l : List Γ}
    (hl : (l : Multiset Γ) = Z) {H : AddSubgroup Γ} {a : Γ}
    (ha : IsNearlyPeriodic H (partialSums l) a) : ∀ x : Γ, x ∈ H := by
  have hZH := hZ.forall_mem_of_isNearlyPeriodic (H := H) hZ2 fun l₂ hl₂ => by
    obtain ⟨t, ht⟩ := h.partialSumsTranslate l l₂ hl hl₂
    exact ⟨t + a, ht ▸ ha.vadd t⟩
  have hXH : ∀ x ∈ partialSums l, x ∈ H :=
    partialSums_subset_closure (hZ.sum_list_eq_zero hl) fun x hx => hZH x (by rw [← hl]; exact hx)
  obtain ⟨x₁, hx₁, x₂, hx₂, hx₁₂⟩ := Finset.one_lt_card.1
    (by rw [hZ.card_partialSums hl]; omega : 1 < (partialSums l).card)
  obtain ⟨c, -, -, hc, -, hca, -⟩ := ha.exists_notMem
  have hcH : c ∈ H := by simpa using H.add_mem hca (hXH a ha.mem)
  have hXc : IsNearlyPeriodic H (partialSums l)ᶜ c := by
    refine ⟨Finset.mem_compl.2 hc, ⟨x₁, x₂, hx₁₂, by simpa using hx₁, by simpa using hx₂,
      H.sub_mem (hXH _ hx₁) hcH, H.sub_mem (hXH _ hx₂) hcH⟩, fun x _ hxc h hh => ?_⟩
    refine Finset.mem_compl.2 fun hxh => hxc (H.sub_mem ?_ hcH)
    simpa using H.sub_mem (hXH _ hxh) hh
  have hWH := hW.forall_mem_of_isNearlyPeriodic (H := H) hW2 fun l' hl' => by
    obtain ⟨g, hg⟩ := h l l' hl hl'
    refine ⟨-g + c, ?_⟩
    have := hXc.vadd (-g)
    rwa [hg, neg_vadd_vadd] at this
  obtain ⟨g, hg⟩ := h l W.toList hl (Multiset.coe_toList W)
  have hYH : ∀ y ∈ partialSums W.toList, y ∈ H :=
    partialSums_subset_closure (hW.sum_list_eq_zero (Multiset.coe_toList W))
      fun x hx => hWH x (Multiset.mem_toList.1 hx)
  have hgH : g ∈ H := by
    have hc' := Finset.mem_compl.2 hc
    rw [hg] at hc'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_vadd_finset.1 hc'
    simpa using H.sub_mem hcH (hYH y hy)
  intro x
  by_cases hx : x ∈ partialSums l
  · exact hXH x hx
  · rw [← Finset.mem_compl, hg] at hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_vadd_finset.1 hx
    exact H.add_mem hgH (hYH y hy)

/-- Let `(Z, W)` be a complementary pair of minimal zero-sum sequences with at least two terms. If
`|𝒫(Z) ∖ (𝒫(Z) + τ)| = 1` for some `τ` of order at least three, then `τ` generates the group.
Indeed, since the exceptional coset of `⟨τ⟩` has at least three elements, two of them are missing
either from `𝒫(Z)` or from its complement. -/
theorem forall_mem_zmultiples (h : IsComplementaryPair Z W) (hZ : IsMinimalZeroSum Z)
    (hW : IsMinimalZeroSum W) (hZ2 : 2 ≤ Z.card) (hW2 : 2 ≤ W.card) {l : List Γ}
    (hl : (l : Multiset Γ) = Z) {τ a : Γ} (ha : IsEndpoint τ (partialSums l) a)
    (hτ : 2 • τ ≠ 0) : ∀ x : Γ, x ∈ AddSubgroup.zmultiples τ := by
  have hτH := AddSubgroup.mem_zmultiples τ
  by_cases hnext : a + τ ∈ partialSums l
  · -- two elements are missing from the complement of `𝒫(Z)`, which is a translate of `𝒫(W)`
    obtain ⟨g, hg⟩ := h l W.toList hl (Multiset.coe_toList W)
    have hXc : IsNearlyPeriodic (AddSubgroup.zmultiples τ) (partialSums l)ᶜ (a - τ) := by
      refine ⟨ha.compl.mem, ⟨a, a + τ, by simpa using ha.ne_zero, by simpa using ha.mem,
        by simpa using hnext, by simp, ?_⟩, fun x hx hxa h hh => ?_⟩
      · rw [show a + τ - (a - τ) = τ + τ by abel]
        exact add_mem hτH hτH
      · refine ha.compl.add_mem hx ?_ ?_ <;> rwa [AddSubgroup.zmultiples_neg]
    have hY := hXc.vadd (-g)
    rw [hg, neg_vadd_vadd] at hY
    exact h.symm.forall_mem_of_isNearlyPeriodic hW hZ hW2 hZ2 (Multiset.coe_toList W) hY
  · -- two elements are missing from `𝒫(Z)`
    refine h.forall_mem_of_isNearlyPeriodic hZ hW hZ2 hW2 hl (a := a)
      ⟨ha.mem, ⟨a - τ, a + τ, fun h' => hτ ?_, ha.sub_notMem, hnext, by simp, by simp⟩,
        fun x hx hxa h hh => ha.add_mem hx hxa hh⟩
    rw [two_nsmul]
    have : a + τ - (a - τ) = 0 := by rw [h', sub_self]
    rwa [show a + τ - (a - τ) = τ + τ by abel] at this

/-- If `Z` and `W` are homogeneous with terms `b` and `c`, and `(Z, W)` is a complementary pair,
then `c ∈ ⟨b⟩`: indeed `𝒫(W)`, and therefore `𝒫(Z)`, is invariant under the translation by `c`. -/
theorem mem_zmultiples (h : IsComplementaryPair Z W) (hZ : IsMinimalZeroSum Z)
    (hW : IsMinimalZeroSum W) {b c : Γ} (hb : ∀ x ∈ Z, x = b) (hc : ∀ x ∈ W, x = c) :
    c ∈ AddSubgroup.zmultiples b := by
  obtain ⟨g, hg⟩ := h _ _ (Multiset.coe_toList Z) (Multiset.coe_toList W)
  have hY := hW.vadd_partialSums_of_forall_eq hc (Multiset.coe_toList W)
  have hX : c +ᵥ partialSums Z.toList = partialSums Z.toList := by
    refine compl_injective ?_
    rw [← vadd_finset_compl, hg, vadd_comm, hY]
  have hmem : c ∈ partialSums Z.toList := by
    rw [← hX]
    exact Finset.mem_vadd_finset.2 ⟨0, zero_mem_partialSums _, by simp⟩
  refine partialSums_subset_closure (hZ.sum_list_eq_zero (Multiset.coe_toList Z)) ?_ c hmem
  intro x hx
  rw [hb x (Multiset.mem_toList.1 hx)]
  exact AddSubgroup.mem_zmultiples b

end IsComplementaryPair

end Complementary

/-! ### The translations given by the exchange of two terms -/

section Exchange

variable [DecidableEq Γ] {T : Multiset Γ}

namespace IsMinimalZeroSum

/-- If the exchange of the first two terms `u ≠ v` of `T` translates `𝒫(T)` by `σ`, then
`𝒫(T) ∖ (𝒫(T) + σ) = {u}`. -/
theorem isEndpoint_of_ne (hT : IsMinimalZeroSum T) {u v : Γ} {m : List Γ}
    (hl : ((u :: v :: m : List Γ) : Multiset Γ) = T) (huv : u ≠ v) {σ : Γ}
    (hσ : partialSums (v :: u :: m) = σ +ᵥ partialSums (u :: v :: m)) :
    IsEndpoint σ (partialSums (u :: v :: m)) u :=
  isEndpoint_iff.2 (by rw [← hσ]; exact partialSums_swap_sdiff (hl ▸ hT) huv)

/-- Suppose that `T` is not homogeneous and that the sets of partial sums of its orderings are
translates of one another. Since there is an ordering with two pairs of cyclically consecutive
distinct terms, there are at least two different `τ` with `|𝒫(T) ∖ (𝒫(T) + τ)| = 1`. -/
theorem exists_two_isEndpoint (hT : IsMinimalZeroSum T) (h2 : 2 ≤ T.card)
    (htr : PartialSumsTranslate T)
    (hne : ∃ x ∈ T, ∃ y ∈ T, x ≠ y) :
    ∃ (l : List Γ) (τ₁ τ₂ a₁ a₂ : Γ), (l : Multiset Γ) = T ∧ a₁ ≠ a₂ ∧
      IsEndpoint τ₁ (partialSums l) a₁ ∧ IsEndpoint τ₂ (partialSums l) a₂ := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hne
  obtain ⟨u, v, z, m, m', hl, hm, huv, hvz⟩ := exists_two_changes id hx hy hxy
  have hl₂ : ((v :: u :: m : List Γ) : Multiset Γ) = T := by
    rw [← hl]; exact Multiset.cons_swap v u (m : Multiset Γ)
  have hl₃ : ((v :: z :: m' : List Γ) : Multiset Γ) = T := by
    rw [← hl, ← hm, Multiset.coe_eq_coe, ← List.cons_append]
    exact List.perm_append_singleton u (v :: m)
  have hl₄ : ((z :: v :: m' : List Γ) : Multiset Γ) = T := by
    rw [← hl₃]; exact Multiset.cons_swap z v (m' : Multiset Γ)
  obtain ⟨τ₁, h₁⟩ := htr _ _ hl hl₂
  obtain ⟨τ₂, h₂⟩ := htr _ _ hl₃ hl₄
  have hrot := partialSums_cons_eq_vadd (hT.sum_list_eq_zero hl)
  rw [List.cons_append, hm] at hrot
  refine ⟨_, τ₁, τ₂, u, u + v, hl, fun h => ?_, hT.isEndpoint_of_ne hl huv h₁, ?_⟩
  · exact hT.ne_zero_of_mem h2 (a := v) (by rw [← hl]; simp) (left_eq_add.1 h)
  · rw [hrot]
    exact (hT.isEndpoint_of_ne hl₃ hvz h₂).vadd u

end IsMinimalZeroSum

/-- Let `(Z, W)` be a complementary pair of minimal zero-sum sequences with at least two terms, and
suppose that `Z` is not homogeneous. Then there is `τ` of order at least three such that
`|𝒫(Z) ∖ (𝒫(Z) + τ)| = 1`.

In a cyclic group this follows at once from `Davenport.IsMinimalZeroSum.exists_two_isEndpoint`, as
there is at most one element of order two. In general, suppose that the two translations have order
two, and let `L` be the subgroup of order four which they generate. By
`Davenport.IsEndpoint.of_two_involutions` the complement of `𝒫(Z)`, which is a translate of `𝒫(W)`,
is a union of cosets of `L`, except for one coset which contains only one of its elements. By
`Davenport.IsComplementaryPair.forall_mem_of_isNearlyPeriodic`, `L` is the entire group, and
therefore `|W| = 1`. -/
theorem IsComplementaryPair.exists_two_nsmul_ne_zero [Fintype Γ] {Z W : Multiset Γ}
    (h : IsComplementaryPair Z W) (hZ : IsMinimalZeroSum Z) (hW : IsMinimalZeroSum W)
    (hZ2 : 2 ≤ Z.card) (hW2 : 2 ≤ W.card) (hne : ∃ x ∈ Z, ∃ y ∈ Z, x ≠ y) :
    ∃ (l : List Γ) (τ a : Γ), (l : Multiset Γ) = Z ∧ IsEndpoint τ (partialSums l) a ∧
      2 • τ ≠ 0 := by
  obtain ⟨l, τ₁, τ₂, p, q, hl, hpq, h₁, h₂⟩ :=
    hZ.exists_two_isEndpoint hZ2 h.partialSumsTranslate hne
  by_cases hτ₁ : 2 • τ₁ = 0
  swap
  · exact ⟨l, τ₁, p, hl, h₁, hτ₁⟩
  by_cases hτ₂ : 2 • τ₂ = 0
  swap
  · exact ⟨l, τ₂, q, hl, h₂, hτ₂⟩
  exfalso
  obtain ⟨hmiss, hper⟩ := IsEndpoint.of_two_involutions hpq h₁ h₂ hτ₁ hτ₂
  set L := AddSubgroup.closure {τ₁, τ₂} with hL
  have hτ₁L : τ₁ ∈ L := AddSubgroup.subset_closure (by simp)
  have hτ₂L : τ₂ ∈ L := AddSubgroup.subset_closure (by simp)
  have hp₂ : p - τ₂ ∈ partialSums l := h₂.sub_mem p h₁.mem hpq
  -- at least two elements of `p + L` are missing from the complement of `𝒫(Z)`
  have hXc : IsNearlyPeriodic L (partialSums l)ᶜ (p - τ₁) := by
    refine ⟨h₁.compl.mem, ⟨p, p - τ₂, fun h' => h₂.ne_zero (by simpa using h'.symm),
      by simpa using h₁.mem, by simpa using hp₂, by simpa using hτ₁L, ?_⟩,
      fun x hx hxa h hh => ?_⟩
    · rw [show p - τ₂ - (p - τ₁) = τ₁ - τ₂ by abel]
      exact sub_mem hτ₁L hτ₂L
    · refine Finset.mem_compl.2 fun hxh => Finset.mem_compl.1 hx ?_
      have := hper _ hxh (fun h' => hxa ?_) (-h) (neg_mem hh)
      · simpa using this
      · have := add_mem (sub_mem h' hh) hτ₁L
        rwa [show x + h - p - h + τ₁ = x - (p - τ₁) by abel] at this
  obtain ⟨g, hg⟩ := h l W.toList hl (Multiset.coe_toList W)
  have hY := hXc.vadd (-g)
  rw [hg, neg_vadd_vadd] at hY
  have hall := h.symm.forall_mem_of_isNearlyPeriodic hW hZ hW2 hZ2 (Multiset.coe_toList W) hY
  -- hence the complement of `𝒫(Z)` has only one element
  have hcard : (partialSums l)ᶜ.card ≤ 1 := Finset.card_le_one.2 fun x hx y hy =>
    (hmiss x (Finset.mem_compl.1 hx) (hall _)).trans
      (hmiss y (Finset.mem_compl.1 hy) (hall _)).symm
  rw [hg, Finset.card_vadd_finset, hW.card_partialSums (Multiset.coe_toList W)] at hcard
  omega

end Exchange

/-! ### Sequences whose sets of partial sums are progressions -/

section Progression

variable [Fintype Γ] [DecidableEq Γ] {T : Multiset Γ} {τ : Γ}

namespace IsMinimalZeroSum

/-- Let `τ` be a generator of the group and suppose that `𝒫(T)` is a progression with difference
`τ` for every ordering of `T`. If `u ≠ v` are the first two terms of `T`, then the partial sum `u`
is the first or the last element of the progression `𝒫(T)`. -/
theorem eq_or_eq_of_isEndpoint (hT : IsMinimalZeroSum T) (h2 : 2 ≤ T.card)
    (h2' : T.card + 2 ≤ Fintype.card Γ)
    (htr : PartialSumsTranslate T)
    (hτ : ∀ x : Γ, x ∈ AddSubgroup.zmultiples τ)
    {u v : Γ} {m : List Γ} (hl : ((u :: v :: m : List Γ) : Multiset Γ) = T) (huv : u ≠ v) {a b : Γ}
    (ha : IsEndpoint τ (partialSums (u :: v :: m)) a)
    (hb : IsEndpoint (-τ) (partialSums (u :: v :: m)) b) : u = a ∨ u = b := by
  have hl' : ((v :: u :: m : List Γ) : Multiset Γ) = T := by
    rw [← hl]; exact Multiset.cons_swap v u (m : Multiset Γ)
  obtain ⟨σ, hσ⟩ := htr _ _ hl hl'
  have hc := hT.isEndpoint_of_ne hl huv hσ
  have hcard := hT.card_partialSums hl
  rcases ha.eq_or_eq_neg hτ (by omega) (by omega) hb hc with ⟨-, h⟩ | ⟨-, h⟩
  · exact Or.inl h
  · exact Or.inr h

/-- Let `τ` be a generator of the group and suppose that `𝒫(T)` is a progression with difference
`τ` for every ordering of `T`, with `2 ≤ |T| ≤ |Γ| - 2`. Then `T = a^[|T|-1] b`. Otherwise there
is an ordering of `T` with three pairs of cyclically consecutive distinct terms, and the progression
`𝒫(T)` would have three distinct endpoints. -/
theorem exists_eq_replicate_add_singleton (hT : IsMinimalZeroSum T) (h2 : 2 ≤ T.card)
    (h2' : T.card + 2 ≤ Fintype.card Γ)
    (htr : PartialSumsTranslate T)
    (hτ : ∀ x : Γ, x ∈ AddSubgroup.zmultiples τ)
    (hE : ∀ l : List Γ, (l : Multiset Γ) = T → ∃ a, IsEndpoint τ (partialSums l) a) :
    ∃ a b, T = Multiset.replicate (T.card - 1) a + {b} := by
  by_contra! hcon
  obtain ⟨u, v, w, t, m, m', hl₁, hm, huv, hvw, hwt⟩ := exists_three_changes h2 hcon
  -- the two cyclic permutations of the ordering which begin with `v` and `w`
  have hl₂ : ((v :: w :: (m ++ [u]) : List Γ) : Multiset Γ) = T := by
    rw [← hl₁, Multiset.coe_eq_coe, ← List.cons_append, ← List.cons_append]
    exact List.perm_append_singleton u (v :: w :: m)
  have hl₃ : ((w :: t :: m' : List Γ) : Multiset Γ) = T := by
    rw [← hl₂, ← hm, Multiset.coe_eq_coe, ← List.cons_append]
    exact List.perm_append_singleton v (w :: (m ++ [u]))
  have hrot₁ := partialSums_cons_eq_vadd (hT.sum_list_eq_zero hl₁)
  have hrot₂ := partialSums_cons_eq_vadd (hT.sum_list_eq_zero hl₂)
  rw [List.cons_append, List.cons_append] at hrot₁
  rw [List.cons_append, hm] at hrot₂
  -- the endpoints of the three progressions
  obtain ⟨a, ha⟩ := hE _ hl₃
  obtain ⟨b, hb⟩ := ha.exists_neg
  have ha₂ := hrot₂ ▸ ha.vadd v
  have hb₂ := hrot₂ ▸ hb.vadd v
  have ha₁ := hrot₁ ▸ ha₂.vadd u
  have hb₁ := hrot₁ ▸ hb₂.vadd u
  have hw := hT.eq_or_eq_of_isEndpoint h2 h2' htr hτ hl₃ hwt ha hb
  have hv := hT.eq_or_eq_of_isEndpoint h2 h2' htr hτ hl₂ hvw ha₂ hb₂
  have hu := hT.eq_or_eq_of_isEndpoint h2 h2' htr hτ hl₁ huv ha₁ hb₁
  rw [left_eq_add, left_eq_add] at hu hv
  have hw0 : w ≠ 0 := hT.ne_zero_of_mem h2 (by rw [← hl₁]; simp)
  have hv0 : v ≠ 0 := hT.ne_zero_of_mem h2 (by rw [← hl₁]; simp)
  have hvw0 : v + w ≠ 0 := by
    have := hT.sum_ne_zero_of_lt ((v :: w :: [] : List Γ) : Multiset Γ) (by simp) (by
      rw [Multiset.lt_iff_cons_le]
      exact ⟨u, by rw [← hl₁]; exact Multiset.coe_le.2 (List.Sublist.subperm (by simp))⟩)
    simpa using this
  rcases hw with rfl | rfl
  · rcases hv with rfl | rfl
    · exact hw0 rfl
    · rcases hu with h | h
      · exact hvw0 h
      · exact hv0 (by simpa using h)
  · rcases hv with rfl | rfl
    · rcases hu with h | h
      · exact hv0 (by simpa using h)
      · exact hvw0 h
    · exact hw0 rfl

/-- In the situation of `Davenport.IsMinimalZeroSum.exists_eq_replicate_add_singleton`, one has
`a ≠ b` and `a = ± τ`, since the exchange of `a` and `b` in the ordering `a b a ⋯ a` translates the
set of partial sums by `-a`. -/
theorem ne_and_eq_or_eq_neg (hT : IsMinimalZeroSum T) (h2 : 2 ≤ T.card)
    (h2' : T.card + 2 ≤ Fintype.card Γ) (hτ : ∀ x : Γ, x ∈ AddSubgroup.zmultiples τ)
    (hE : ∀ l : List Γ, (l : Multiset Γ) = T → ∃ a, IsEndpoint τ (partialSums l) a) {a b : Γ}
    (hab : T = Multiset.replicate (T.card - 1) a + {b}) : a ≠ b ∧ (a = τ ∨ a = -τ) := by
  have hbT : b ∈ T := by rw [hab]; simp
  have hne : a ≠ b := by
    rintro rfl
    have hall : ∀ x ∈ T, x = a := by
      intro x hx
      rw [hab] at hx
      rcases Multiset.mem_add.1 hx with hx | hx
      · exact Multiset.eq_of_mem_replicate hx
      · exact Multiset.mem_singleton.1 hx
    obtain ⟨e, he⟩ := hE _ (Multiset.coe_toList T)
    have he' := he.vadd a
    rw [hT.vadd_partialSums_of_forall_eq hall (Multiset.coe_toList T)] at he'
    exact hT.ne_zero_of_mem h2 hbT (by simpa using he'.unique he)
  refine ⟨hne, ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, T.card = k + 2 := ⟨T.card - 2, by omega⟩
  have hl : ((a :: b :: List.replicate k a : List Γ) : Multiset Γ) = T := by
    rw [hab, hk, ← Multiset.coe_replicate, ← Multiset.coe_singleton, Multiset.coe_add,
      Multiset.coe_eq_coe, show k + 2 - 1 = k + 1 by omega, List.replicate_succ]
    exact List.Perm.cons a (List.perm_append_singleton b (List.replicate k a)).symm
  have hrot := partialSums_cons_eq_vadd (hT.sum_list_eq_zero hl)
  rw [List.cons_append, ← List.replicate_succ', List.replicate_succ] at hrot
  have hσ : partialSums (b :: a :: List.replicate k a) =
      -a +ᵥ partialSums (a :: b :: List.replicate k a) := by rw [hrot, neg_vadd_vadd]
  have hc := hT.isEndpoint_of_ne hl hne hσ
  obtain ⟨e, he⟩ := hE _ hl
  obtain ⟨e', he'⟩ := he.exists_neg
  have hcard := hT.card_partialSums hl
  rcases he.eq_or_eq_neg hτ (by omega) (by omega) he' hc with ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inr (neg_eq_iff_eq_neg.1 h)
  · exact Or.inl (neg_injective h)

end IsMinimalZeroSum

end Progression

/-! ### The inverse theorem -/

section Inverse

variable [Fintype Γ] [DecidableEq Γ] {V Z W : Multiset Γ}

namespace PhaseLemma

/-- By `Davenport.exists_insertionConfiguration_of_three_factors`, if `V` is not homogeneous and
contains no insertion configuration of weight at least `|Γ|`, then every factorization of `V` into
minimal zero-sum sequences has at most two factors. -/
theorem card_factorization_le_two (h0 : (0 : Γ) ∉ V) (hcard : V.card = Fintype.card Γ)
    (hno : ¬ ∃ Z W, IsInsertionConfiguration V Z W ∧ Fintype.card Γ ≤ insertionWeight Z W)
    (hne : ∃ x ∈ V, ∃ y ∈ V, x ≠ y) {F : Multiset (Multiset Γ)}
    (hF : ∀ T ∈ F, IsMinimalZeroSum T) (hFV : F.sum = V) : F.card ≤ 2 := by
  by_contra! h3
  have hdvd : Nat.card (AddSubgroup.closure {x | x ∈ V}) ∣ V.card := by
    rw [hcard, ← Nat.card_eq_fintype_card]
    exact AddSubgroup.card_addSubgroup_dvd_card _
  obtain ⟨Z, W, h₁, h₂⟩ := exists_insertionConfiguration_of_three_factors h0 hne hdvd hF hFV h3
  exact hno ⟨Z, W, h₁, hcard ▸ h₂⟩

/-- Under the same assumptions, `V` is not the concatenation of three non-empty zero-sum
sequences. -/
theorem not_three_zero_sum (h0 : (0 : Γ) ∉ V) (hcard : V.card = Fintype.card Γ)
    (hno : ¬ ∃ Z W, IsInsertionConfiguration V Z W ∧ Fintype.card Γ ≤ insertionWeight Z W)
    (hne : ∃ x ∈ V, ∃ y ∈ V, x ≠ y) {S₁ S₂ S₃ : Multiset Γ} (h₁ : S₁ ≠ 0) (h₂ : S₂ ≠ 0)
    (h₃ : S₃ ≠ 0) (hs₁ : S₁.sum = 0) (hs₂ : S₂.sum = 0) (hs₃ : S₃.sum = 0) :
    V ≠ S₁ + S₂ + S₃ := by
  intro hV
  have hpos : ∀ {S : Multiset Γ} {F : Multiset (Multiset Γ)}, S ≠ 0 → F.sum = S → 1 ≤ F.card := by
    intro S F hS hF
    rw [Nat.one_le_iff_ne_zero, Ne, Multiset.card_eq_zero]
    rintro rfl
    exact hS (by simpa using hF.symm)
  obtain ⟨F₁, hF₁, hF₁s⟩ := exists_minimalZeroSum_factorization hs₁
  obtain ⟨F₂, hF₂, hF₂s⟩ := exists_minimalZeroSum_factorization hs₂
  obtain ⟨F₃, hF₃, hF₃s⟩ := exists_minimalZeroSum_factorization hs₃
  have := card_factorization_le_two h0 hcard hno hne (F := F₁ + F₂ + F₃) (by
    intro T hT
    rcases Multiset.mem_add.1 hT with hT | hT
    · rcases Multiset.mem_add.1 hT with hT | hT
      · exact hF₁ T hT
      · exact hF₂ T hT
    · exact hF₃ T hT) (by rw [Multiset.sum_add, Multiset.sum_add, hF₁s, hF₂s, hF₃s, hV])
  have h₁ := hpos h₁ hF₁s
  have h₂ := hpos h₂ hF₂s
  have h₃ := hpos h₃ hF₃s
  rw [Multiset.card_add, Multiset.card_add] at this
  omega

/-- Under the same assumptions, `V` is the concatenation of two minimal zero-sum sequences with at
least two terms. -/
theorem exists_eq_add (h0 : (0 : Γ) ∉ V) (hsum : V.sum = 0) (hcard : V.card = Fintype.card Γ)
    (hno : ¬ ∃ Z W, IsInsertionConfiguration V Z W ∧ Fintype.card Γ ≤ insertionWeight Z W)
    (hne : ∃ x ∈ V, ∃ y ∈ V, x ≠ y) :
    ∃ Z W, V = Z + W ∧ IsMinimalZeroSum Z ∧ IsMinimalZeroSum W ∧ 2 ≤ Z.card ∧ 2 ≤ W.card := by
  obtain ⟨F, hF, hFV⟩ := exists_minimalZeroSum_factorization hsum
  have hle := card_factorization_le_two h0 hcard hno hne hF hFV
  have h2 : ∀ T ∈ F, 2 ≤ T.card := by
    intro T hT
    have hpos := (hF T hT).card_pos
    by_contra hlt
    obtain ⟨z, rfl⟩ := Multiset.card_eq_one.1 (by omega : T.card = 1)
    have hz : z = 0 := by simpa using (hF _ hT).sum_eq_zero
    apply h0
    rw [← hFV, ← hz]
    exact Multiset.mem_join.2 ⟨_, hT, by simp⟩
  have h01 : F.card ≠ 0 ∧ F.card ≠ 1 := by
    constructor <;> intro h
    · obtain ⟨x, hx, -⟩ := hne
      rw [← hFV, Multiset.card_eq_zero.1 h] at hx
      simp at hx
    · obtain ⟨T, rfl⟩ := Multiset.card_eq_one.1 h
      rw [Multiset.sum_singleton] at hFV
      subst hFV
      have hT := hF T (by simp)
      have h₁ := hT.card_le_card_closure
      have h₂ : Nat.card (AddSubgroup.closure {x | x ∈ T}) ≤ T.card := by
        rw [hcard, ← Nat.card_eq_fintype_card]
        exact AddSubgroup.card_le_card_addGroup _
      obtain ⟨x, hx, y, hy, hxy⟩ := hne
      exact hxy (hT.card_eq_card_closure_iff.1 (le_antisymm h₁ h₂) x hx y hy)
  obtain ⟨Z, W, rfl⟩ := Multiset.card_eq_two.1 (by omega : F.card = 2)
  refine ⟨Z, W, ?_, hF Z (by simp), hF W (by simp), h2 Z (by simp), h2 W (by simp)⟩
  rw [← hFV]
  simp

/-- If `V = Z W` contains no insertion configuration of weight at least `|Γ| = |V|`, then `𝒫(W)` is
a translate of the complement of `𝒫(Z)`, for all the orderings of `Z` and `W`. -/
theorem isComplementaryPair_of_eq_add (hcard : V.card = Fintype.card Γ)
    (hno : ¬ ∃ Z W, IsInsertionConfiguration V Z W ∧ Fintype.card Γ ≤ insertionWeight Z W)
    (hV : V = Z + W) (hZ : IsMinimalZeroSum Z) (hW : IsMinimalZeroSum W) :
    IsComplementaryPair Z W := by
  intro l l' hl hl'
  have hconf : IsInsertionConfiguration V l [l'] := by
    refine ⟨?_, hZ.sum_list_eq_zero hl, ?_, ?_, ?_⟩
    · rintro rfl; exact hZ.ne_zero hl.symm
    · rintro w hw rfl
      rw [← List.mem_singleton.1 hw] at hl'
      exact hW.ne_zero hl'.symm
    · intro w hw
      rw [List.mem_singleton.1 hw]
      exact hW.sum_list_eq_zero hl'
    · simp [hl, hl', hV]
  have hsub : partialSums l - partialSums l' ≠ Finset.univ := by
    intro h
    refine hno ⟨l, [l'], hconf, ?_⟩
    simp [insertionWeight, h]
  have hc : (partialSums l).card + (partialSums l').card = Fintype.card Γ := by
    rw [hZ.card_partialSums hl, hW.card_partialSums hl', ← Multiset.card_add, ← hV, hcard]
  obtain ⟨g, hg⟩ := (sub_ne_univ_iff_of_card_eq hc).1 hsub
  exact ⟨g, hg.symm⟩

/-- If `V = Z W` is not homogeneous and contains no insertion configuration of weight at least
`|Γ| = |V|`, then the factors `Z` and `W` are not both homogeneous. -/
theorem not_forall_eq_and_forall_eq (h0 : (0 : Γ) ∉ V) (hcard : V.card = Fintype.card Γ)
    (hno : ¬ ∃ Z W, IsInsertionConfiguration V Z W ∧ Fintype.card Γ ≤ insertionWeight Z W)
    (hne : ∃ x ∈ V, ∃ y ∈ V, x ≠ y) (hV : V = Z + W) (hZ : IsMinimalZeroSum Z)
    (hW : IsMinimalZeroSum W) {b c : Γ} (hb : ∀ x ∈ Z, x = b) (hc : ∀ x ∈ W, x = c) : False := by
  have h := isComplementaryPair_of_eq_add hcard hno hV hZ hW
  have hcb := h.mem_zmultiples hZ hW hb hc
  have hbc := h.symm.mem_zmultiples hW hZ hc hb
  have hord : addOrderOf c = addOrderOf b := by
    rw [← Nat.card_zmultiples, ← Nat.card_zmultiples]
    exact le_antisymm (AddSubgroup.card_le_of_le (AddSubgroup.zmultiples_le_of_mem hcb))
      (AddSubgroup.card_le_of_le (AddSubgroup.zmultiples_le_of_mem hbc))
  have hZ' := hZ.eq_replicate_addOrderOf hb
  have hW' := hW.eq_replicate_addOrderOf hc
  rw [hord] at hW'
  have hbne : b ≠ c := by
    rintro rfl
    obtain ⟨x, hx, y, hy, hxy⟩ := hne
    have hall : ∀ x ∈ V, x = b := by
      intro x hx
      rw [hV] at hx
      exact (Multiset.mem_add.1 hx).elim (hb x) (hc x)
    exact hxy ((hall x hx).trans (hall y hy).symm)
  have hc0 : c ≠ 0 := by
    rintro rfl
    obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero hW.ne_zero
    exact h0 (by rw [hV, ← hc y hy]; exact Multiset.mem_add.2 (Or.inr hy))
  obtain ⟨F, hF, hFs, hF3⟩ := exists_three_factors_of_replicate rfl hcb hbne hc0
  have := card_factorization_le_two h0 hcard hno hne hF (by rw [hFs, hV, ← hZ', ← hW'])
  omega

/-- The final step of the proof of `thm:phase-lemma` in the case where the elements which occur with
high multiplicity in the two factors are different, that is opposite to each other. If one of the
factors has length two, then its two terms may be exchanged; otherwise `V` contains two disjoint
copies of the zero-sum sequence `(-a) a`, with non-empty complement. -/
theorem exists_eq_replicate_of_neg (h0 : (0 : Γ) ∉ V) (hcard : V.card = Fintype.card Γ)
    (hno : ¬ ∃ Z W, IsInsertionConfiguration V Z W ∧ Fintype.card Γ ≤ insertionWeight Z W)
    (hne : ∃ x ∈ V, ∃ y ∈ V, x ≠ y) {p q : ℕ} {a b b' : Γ}
    (hV : V = (Multiset.replicate (p + 1) a + {b}) + (Multiset.replicate (q + 1) (-a) + {b'}))
    (hZ : (Multiset.replicate (p + 1) a + {b}).sum = 0)
    (hW : (Multiset.replicate (q + 1) (-a) + {b'}).sum = 0) (hab : a ≠ b) (hab' : -a ≠ b') :
    ∃ g w₁ w₂, (g = a ∨ g = -a) ∧ w₁ ≠ g ∧ w₂ ≠ g ∧
      V = Multiset.replicate (p + q + 2) g + {w₁, w₂} := by
  rcases p with _ | p
  · -- `Z = a (-a)`
    have hb : b = -a := by
      have : a + b = 0 := by simpa using hZ
      exact (neg_eq_of_add_eq_zero_right this).symm
    subst hb
    refine ⟨-a, a, b', Or.inr rfl, hab, hab'.symm, ?_⟩
    rw [hV, show 0 + q + 2 = (q + 1) + 1 by omega, Multiset.replicate_succ (-a) (q + 1)]
    simp only [zero_add, Multiset.replicate_one, Multiset.insert_eq_cons, ← Multiset.singleton_add]
    abel
  rcases q with _ | q
  · -- `W = (-a) a`
    have hb' : b' = a := by
      have : -a + b' = 0 := by simpa using hW
      exact (neg_add_eq_zero.1 this).symm
    subst hb'
    refine ⟨b', b, -b', Or.inl rfl, hab.symm, hab', ?_⟩
    rw [hV, show p + 1 + 0 + 2 = (p + 1 + 1) + 1 by omega,
      Multiset.replicate_succ b' (p + 1 + 1)]
    simp only [zero_add, Multiset.replicate_one, Multiset.insert_eq_cons, ← Multiset.singleton_add]
    abel
  · exfalso
    set U : Multiset Γ :=
      Multiset.replicate p a + {b} + (Multiset.replicate q (-a) + {b'}) with hU
    have hV' : V = {a, -a} + {a, -a} + U := by
      rw [hV, hU]
      simp only [Multiset.replicate_succ, Multiset.insert_eq_cons, ← Multiset.singleton_add]
      abel
    have hpair : ({a, -a} : Multiset Γ).sum = 0 := by simp
    have hUs : U.sum = 0 := by
      have h₁ : V.sum = 0 := by rw [hV, Multiset.sum_add, hZ, hW, add_zero]
      rw [hV', Multiset.sum_add, Multiset.sum_add, hpair, zero_add, zero_add] at h₁
      exact h₁
    refine not_three_zero_sum h0 hcard hno hne ?_ ?_ ?_ hpair hpair hUs hV'
    · simp
    · simp
    · rw [← Multiset.card_pos, hU]
      simp only [Multiset.card_add, Multiset.card_singleton]
      omega

/-- The implication (⇒) of `thm:phase-lemma` for a sequence `V = Z W`, where `Z` and `W` are minimal
zero-sum sequences and `Z` is not homogeneous. -/
theorem exists_eq_replicate_of_eq_add (h0 : (0 : Γ) ∉ V)
    (hcard : V.card = Fintype.card Γ)
    (hno : ¬ ∃ Z W, IsInsertionConfiguration V Z W ∧ Fintype.card Γ ≤ insertionWeight Z W)
    (hV : V = Z + W) (hZ : IsMinimalZeroSum Z) (hW : IsMinimalZeroSum W) (hZ2 : 2 ≤ Z.card)
    (hW2 : 2 ≤ W.card) (hZne : ∃ x ∈ Z, ∃ y ∈ Z, x ≠ y) :
    ∃ g w₁ w₂, addOrderOf g = Fintype.card Γ ∧ w₁ ≠ g ∧ w₂ ≠ g ∧
      V = Multiset.replicate (Fintype.card Γ - 2) g + {w₁, w₂} := by
  have h := isComplementaryPair_of_eq_add hcard hno hV hZ hW
  have hcards : Z.card + W.card = Fintype.card Γ := by rw [← Multiset.card_add, ← hV, hcard]
  -- a generator `τ` of the group for which `𝒫(Z)` and `𝒫(W)` are progressions with difference `τ`
  obtain ⟨l, τ, a, hl, ha, hτ2⟩ := h.exists_two_nsmul_ne_zero hZ hW hZ2 hW2 hZne
  have hτ := h.forall_mem_zmultiples hZ hW hZ2 hW2 hl ha hτ2
  have hEZ : ∀ l₂ : List Γ, (l₂ : Multiset Γ) = Z → ∃ a, IsEndpoint τ (partialSums l₂) a := by
    intro l₂ hl₂
    obtain ⟨t, ht⟩ := h.partialSumsTranslate l l₂ hl hl₂
    exact ⟨t + a, ht ▸ ha.vadd t⟩
  have hEW : ∀ l' : List Γ, (l' : Multiset Γ) = W → ∃ a, IsEndpoint τ (partialSums l') a := by
    intro l' hl'
    obtain ⟨g, hg⟩ := h l l' hl hl'
    obtain ⟨b, hb⟩ := ha.exists_neg
    have hb' := hb.compl_neg.vadd (-g)
    rw [hg, neg_vadd_vadd] at hb'
    exact ⟨_, hb'⟩
  have hord : ∀ g : Γ, g = τ ∨ g = -τ → addOrderOf g = Fintype.card Γ := by
    have hτo : addOrderOf τ = Fintype.card Γ := by
      rw [addOrderOf_eq_card_of_forall_mem_zmultiples hτ, Nat.card_eq_fintype_card]
    rintro g (rfl | rfl)
    · exact hτo
    · rw [addOrderOf_neg, hτo]
  -- the two factors
  obtain ⟨a₁, b₁, hZe⟩ := hZ.exists_eq_replicate_add_singleton hZ2 (by omega)
    h.partialSumsTranslate hτ hEZ
  obtain ⟨hab₁, ha₁⟩ := hZ.ne_and_eq_or_eq_neg hZ2 (by omega) hτ hEZ hZe
  obtain ⟨a₂, b₂, hWe⟩ := hW.exists_eq_replicate_add_singleton hW2 (by omega)
    h.symm.partialSumsTranslate hτ hEW
  obtain ⟨hab₂, ha₂⟩ := hW.ne_and_eq_or_eq_neg hW2 (by omega) hτ hEW hWe
  obtain ⟨p, hp⟩ : ∃ p, Z.card = p + 2 := ⟨Z.card - 2, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q, W.card = q + 2 := ⟨W.card - 2, by omega⟩
  rw [hp, show p + 2 - 1 = p + 1 by omega] at hZe
  rw [hq, show q + 2 - 1 = q + 1 by omega] at hWe
  rw [show Fintype.card Γ - 2 = p + q + 2 by omega]
  by_cases haa : a₂ = a₁
  · subst haa
    refine ⟨a₂, b₁, b₂, hord a₂ ha₂, hab₁.symm, hab₂.symm, ?_⟩
    rw [hV, hZe, hWe, show p + q + 2 = (p + 1) + (q + 1) by omega,
      Multiset.replicate_add (p + 1) (q + 1), Multiset.insert_eq_cons, ← Multiset.singleton_add]
    abel
  · have hneg : a₂ = -a₁ := by
      rcases ha₁ with rfl | rfl <;> rcases ha₂ with rfl | rfl
      · exact absurd rfl haa
      · rfl
      · rw [neg_neg]
      · exact absurd rfl haa
    subst hneg
    have hne : ∃ x ∈ V, ∃ y ∈ V, x ≠ y := by
      obtain ⟨x, hx, y, hy, hxy⟩ := hZne
      exact ⟨x, by rw [hV]; exact Multiset.mem_add.2 (Or.inl hx), y,
        by rw [hV]; exact Multiset.mem_add.2 (Or.inl hy), hxy⟩
    obtain ⟨g, w₁, w₂, hg, h₁, h₂, h₃⟩ := exists_eq_replicate_of_neg h0 hcard hno hne
      (by rw [hV, ← hZe, ← hWe]) (hZe ▸ hZ.sum_eq_zero) (hWe ▸ hW.sum_eq_zero) hab₁ hab₂
    refine ⟨g, w₁, w₂, hord g ?_, h₁, h₂, h₃⟩
    rcases hg with rfl | rfl
    · exact ha₁
    · exact ha₂

end PhaseLemma

open PhaseLemma in
/-- The implication (⇒) of `thm:phase-lemma`, for a finite abelian group `Γ`: let `V` be a zero-sum
sequence over `Γ ∖ {0}` of length `|Γ|`. If `V` contains no insertion configuration of weight at
least `|Γ|`, then `V` is homogeneous or `V = g^[|Γ|-2] w₁ w₂`, where `g` has order `|Γ|` and
`w₁, w₂ ≠ g`. -/
theorem forall_eq_or_exists_eq_replicate (h0 : (0 : Γ) ∉ V) (hsum : V.sum = 0)
    (hcard : V.card = Fintype.card Γ)
    (hno : ¬ ∃ Z W, IsInsertionConfiguration V Z W ∧ Fintype.card Γ ≤ insertionWeight Z W) :
    (∀ x ∈ V, ∀ y ∈ V, x = y) ∨
      ∃ g w₁ w₂, addOrderOf g = Fintype.card Γ ∧ w₁ ≠ g ∧ w₂ ≠ g ∧
        V = Multiset.replicate (Fintype.card Γ - 2) g + {w₁, w₂} := by
  refine or_iff_not_imp_left.2 fun hne => ?_
  push Not at hne
  obtain ⟨Z, W, hV, hZ, hW, hZ2, hW2⟩ := exists_eq_add h0 hsum hcard hno hne
  by_cases hZne : ∃ x ∈ Z, ∃ y ∈ Z, x ≠ y
  · exact exists_eq_replicate_of_eq_add h0 hcard hno hV hZ hW hZ2 hW2 hZne
  by_cases hWne : ∃ x ∈ W, ∃ y ∈ W, x ≠ y
  · exact exists_eq_replicate_of_eq_add h0 hcard hno (hV.trans (add_comm Z W)) hW hZ hW2 hZ2 hWne
  · exfalso
    push Not at hZne hWne
    obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hZ.ne_zero
    obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hW.ne_zero
    exact not_forall_eq_and_forall_eq h0 hcard hno hne hV hZ hW (fun x hx => hZne x hx b hb)
      fun x hx => hWne x hx c hc

end Inverse

/-! ### Sequences without configurations of large weight -/

section Converse

variable [DecidableEq Γ]

/-- The implication (⇐) of `thm:phase-lemma` for homogeneous sequences: if all the terms of `V` are
equal to `b`, then every zero-sum subsequence has a multiple of `ord b` terms, and its partial sums
are multiples of `b`. Hence the weight of an insertion configuration `(Z; W₁, …, W_ℓ)` is at most
`∑ⱼ |Wⱼ| < |V|`. -/
theorem insertionWeight_lt_card_of_forall_eq [Finite Γ] {V : Multiset Γ} {b : Γ}
    (hb : ∀ x ∈ V, x = b) {Z : List Γ} {W : List (List Γ)} (h : IsInsertionConfiguration V Z W) :
    insertionWeight Z W < V.card := by
  have hsub : ∀ l : List Γ, (l : Multiset Γ) ≤ V → l.sum = 0 →
      ∀ x ∈ partialSums l, x ∈ AddSubgroup.zmultiples b := by
    intro l hl hs
    refine partialSums_subset_closure hs fun x hx => ?_
    rw [hb x (Multiset.mem_of_le hl hx)]
    exact AddSubgroup.mem_zmultiples b
  have hw : ∀ w ∈ W, (partialSums Z - partialSums w).card ≤ w.length := by
    intro w hw
    have h₁ : (partialSums Z - partialSums w).card ≤ addOrderOf b := by
      rw [← Nat.card_zmultiples, ← card_toFinset_eq]
      refine Finset.card_le_card fun x hx => ?_
      obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_sub.1 hx
      rw [Set.Finite.mem_toFinset]
      exact sub_mem (hsub Z h.head_le h.head_sum y hy)
        (hsub w (h.mem_le hw) (h.sum_eq_zero w hw) z hz)
    refine h₁.trans (addOrderOf_le_of_nsmul_eq_zero (List.length_pos_iff.2 (h.ne_nil w hw)) ?_)
    have h₂ : w = List.replicate w.length b :=
      List.eq_replicate_iff.2 ⟨rfl, fun x hx => hb x (Multiset.mem_of_le (h.mem_le hw) hx)⟩
    have h₃ := h.sum_eq_zero w hw
    rwa [h₂, List.sum_replicate] at h₃
  have h₁ : insertionWeight Z W ≤ (W.map List.length).sum := List.sum_le_sum hw
  have h₂ := h.length_le
  have h₃ := List.length_pos_iff.2 h.head_ne_nil
  omega

/-- Let `Z = g^[i] a g^[j]` be an ordered zero-sum sequence. Then `𝒫(Z)` is contained in the
progression `{-j g, …, -g, 0, g, …, i g}`. -/
theorem exists_zsmul_eq_of_mem_partialSums {g a : Γ} {i j : ℕ}
    (hs : (List.replicate i g ++ a :: List.replicate j g).sum = 0) {x : Γ}
    (hx : x ∈ partialSums (List.replicate i g ++ a :: List.replicate j g)) :
    ∃ k : ℤ, -(j : ℤ) ≤ k ∧ k ≤ i ∧ k • g = x := by
  obtain ⟨p, ⟨q, hpq⟩, rfl⟩ := (mem_partialSums_of_sum_eq_zero hs).1 hx
  -- a sum of `n ≤ i` terms preceding `a`
  have key : ∀ r : List Γ, p ++ r = List.replicate i g →
      ∃ k : ℤ, -(j : ℤ) ≤ k ∧ k ≤ i ∧ k • g = p.sum := by
    intro r hr
    obtain ⟨hlen, hp, -⟩ := List.append_eq_replicate_iff.1 hr
    refine ⟨p.length, by omega, by omega, ?_⟩
    conv_rhs => rw [hp, List.sum_replicate]
    exact natCast_zsmul g p.length
  rcases List.append_eq_append_iff.1 hpq with ⟨r, hr, -⟩ | ⟨r, hr, hr'⟩
  · exact key r hr.symm
  rcases r with _ | ⟨a', r⟩
  · exact key [] (by rw [hr, List.append_nil, List.append_nil])
  -- the opposite of a sum of `n ≤ j` terms following `a`
  · rw [List.cons_append, List.cons.injEq] at hr'
    obtain ⟨hlen, -, hq⟩ := List.append_eq_replicate_iff.1 hr'.2.symm
    refine ⟨-(q.length : ℤ), by omega, by omega, ?_⟩
    rw [← hpq, List.sum_append] at hs
    rw [neg_smul, natCast_zsmul, eq_neg_of_add_eq_zero_left hs]
    conv_rhs => rw [hq, List.sum_replicate]

/-- Let `g` have order `M ≥ 2`. Every non-empty zero-sum subsequence of `V = g^[M-2] w₁ w₂` has a
term different from `g`. -/
theorem one_le_countP_ne {M : ℕ} {g w₁ w₂ : Γ} (hM : 2 ≤ M) (hg : addOrderOf g = M)
    (h₁ : w₁ ≠ g) (h₂ : w₂ ≠ g) {l : List Γ} (hl0 : l ≠ []) (hs : l.sum = 0)
    (hl : (l : Multiset Γ) ≤ Multiset.replicate (M - 2) g + {w₁, w₂}) :
    1 ≤ l.countP (· ≠ g) := by
  by_contra! hlt
  have hall : ∀ x ∈ l, x = g := by
    intro x hx
    by_contra hne
    have := List.countP_eq_zero.1 (by omega : l.countP (· ≠ g) = 0) x hx
    simp [hne] at this
  have hrep : l = List.replicate l.length g := List.eq_replicate_iff.2 ⟨rfl, hall⟩
  have hle : l.length ≤ M - 2 := by
    have h₃ := Multiset.count_le_of_le g hl
    rw [Multiset.count_add, Multiset.count_replicate_self, Multiset.insert_eq_cons,
      Multiset.count_cons_of_ne h₁.symm, Multiset.count_singleton, ite_eq_right h₂.symm, add_zero,
      Multiset.coe_count] at h₃
    rwa [hrep, List.count_replicate_self] at h₃
  have h₄ := List.length_pos_iff.2 hl0
  have h₅ : l.length • g = 0 := by
    rw [hrep, List.sum_replicate] at hs
    exact hs
  have := addOrderOf_le_of_nsmul_eq_zero h₄ h₅
  omega

/-- If an ordered zero-sum sequence `Z` has exactly one term different from `g`, then `𝒫(Z)` is
contained in a progression with difference `g` and `|Z|` elements, which contains `0`. -/
theorem exists_progression_of_countP_eq_one {g : Γ} {l : List Γ} (hs : l.sum = 0)
    (h1 : l.countP (· ≠ g) = 1) :
    ∃ i j : ℕ, i + j + 1 = l.length ∧
      ∀ x ∈ partialSums l, ∃ k : ℤ, -(j : ℤ) ≤ k ∧ k ≤ i ∧ k • g = x := by
  obtain ⟨a, ha, hag⟩ := List.countP_pos_iff.1 (by omega : 0 < l.countP (· ≠ g))
  obtain ⟨p, q, rfl⟩ := List.append_of_mem ha
  rw [List.countP_append, List.countP_cons, ite_eq_left hag] at h1
  have hrep : ∀ r : List Γ, r.countP (· ≠ g) = 0 → r = List.replicate r.length g := by
    intro r hr
    refine List.eq_replicate_iff.2 ⟨rfl, fun x hx => ?_⟩
    by_contra hne
    have := List.countP_eq_zero.1 hr x hx
    simp [hne] at this
  have hp := hrep p (by omega)
  have hq := hrep q (by omega)
  refine ⟨p.length, q.length, by simp; omega, fun x hx => ?_⟩
  rw [hp, hq] at hs hx
  exact exists_zsmul_eq_of_mem_partialSums hs hx

/-- The implication (⇐) of `thm:phase-lemma` for the sequence `V = g^[M-2] w₁ w₂`, where `g` has
order `M` and `w₁, w₂ ≠ g`. Every zero-sum subsequence contains one of the terms `w₁, w₂`, so that a
configuration of positive weight consists of two blocks `Z, W`, each with exactly one term different
from `g`. The sets `𝒫(Z)` and `𝒫(W)` are progressions with difference `g`, and the weight is at most
`|Z| + |W| - 1 ≤ M - 1`. -/
theorem insertionWeight_lt_of_eq_replicate_add {M : ℕ} {g w₁ w₂ : Γ} (hM : 2 ≤ M)
    (hg : addOrderOf g = M) (h₁ : w₁ ≠ g) (h₂ : w₂ ≠ g) {Z : List Γ} {W : List (List Γ)}
    (h : IsInsertionConfiguration (Multiset.replicate (M - 2) g + {w₁, w₂}) Z W) :
    insertionWeight Z W < M := by
  have hZ := one_le_countP_ne hM hg h₁ h₂ h.head_ne_nil h.head_sum h.head_le
  have hW : ∀ w ∈ W, 1 ≤ w.countP (· ≠ g) := fun w hw =>
    one_le_countP_ne hM hg h₁ h₂ (h.ne_nil w hw) (h.sum_eq_zero w hw) (h.mem_le hw)
  -- there are at most two terms different from `g`
  have hcount : Z.countP (· ≠ g) + (W.map (List.countP (· ≠ g))).sum ≤ 2 := by
    have h₃ := Multiset.countP_le_of_le (· ≠ g) h.le
    have h₄ : ∀ W : List (List Γ), (W.map fun w : List Γ => (w : Multiset Γ)).sum.countP (· ≠ g) =
        (W.map (List.countP (· ≠ g))).sum := by
      intro W
      induction W with
      | nil => simp
      | cons w W ih => simp [ih]
    rw [Multiset.countP_add, h₄, Multiset.coe_countP, Multiset.countP_add] at h₃
    refine h₃.trans ?_
    have h₅ : (Multiset.replicate (M - 2) g).countP (· ≠ g) = 0 :=
      Multiset.countP_eq_zero.2 fun x hx => by simp [Multiset.eq_of_mem_replicate hx]
    rw [h₅, zero_add]
    exact Multiset.countP_le_card _ _
  have hlen := h.length_le
  rw [show (Multiset.replicate (M - 2) g + {w₁, w₂}).card = M by simp; omega] at hlen
  rcases W with _ | ⟨w, _ | ⟨w', W⟩⟩
  · simp only [insertionWeight, List.map_nil, List.sum_nil]
    omega
  · have hw := hW w (by simp)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hcount hlen
    obtain ⟨i, j, hij, hZP⟩ := exists_progression_of_countP_eq_one h.head_sum
      (by omega : Z.countP (· ≠ g) = 1)
    obtain ⟨i', j', hij', hwP⟩ := exists_progression_of_countP_eq_one (h.sum_eq_zero w (by simp))
      (by omega : w.countP (· ≠ g) = 1)
    have hsub : partialSums Z - partialSums w ⊆
        (Finset.Icc (-(j : ℤ) - i') (i + j')).image fun k => k • g := by
      intro x hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_sub.1 hx
      obtain ⟨k, hk₁, hk₂, rfl⟩ := hZP y hy
      obtain ⟨k', hk₁', hk₂', rfl⟩ := hwP z hz
      exact Finset.mem_image.2 ⟨k - k', Finset.mem_Icc.2 ⟨by omega, by omega⟩, sub_smul _ _ _⟩
    have h₆ := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Int.card_Icc] at h₆
    simp only [insertionWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    omega
  · have hw := hW w (by simp)
    have hw' := hW w' (by simp)
    simp only [List.map_cons, List.sum_cons] at hcount
    omega

end Converse

/-- `thm:phase-lemma` for an arbitrary finite abelian group `Γ` with at least two elements: a
zero-sum sequence `V` over `Γ ∖ {0}` of length `|Γ|` contains no insertion configuration of weight
at least `|Γ|` if and only if `V` is homogeneous or `V = g^[|Γ|-2] w₁ w₂`, where `g` has order `|Γ|`
and `w₁, w₂ ≠ g`. The second case is possible only if `Γ` is cyclic, which is the case considered in
the paper. -/
theorem not_exists_insertionConfiguration_iff [Fintype Γ] [DecidableEq Γ]
    (hΓ : 2 ≤ Fintype.card Γ) {V : Multiset Γ} (h0 : (0 : Γ) ∉ V) (hsum : V.sum = 0)
    (hcard : V.card = Fintype.card Γ) :
    (¬ ∃ Z W, IsInsertionConfiguration V Z W ∧ Fintype.card Γ ≤ insertionWeight Z W) ↔
      (∃ b, V = Multiset.replicate (Fintype.card Γ) b) ∨
      (∃ g w₁ w₂, addOrderOf g = Fintype.card Γ ∧ w₁ ≠ g ∧ w₂ ≠ g ∧
        V = Multiset.replicate (Fintype.card Γ - 2) g + {w₁, w₂}) := by
  constructor
  · intro hno
    refine (forall_eq_or_exists_eq_replicate h0 hsum hcard hno).imp_left fun h => ?_
    obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.1 (by omega) : V ≠ 0)
    exact ⟨b, Multiset.eq_replicate.2 ⟨hcard, fun x hx => h x hx b hb⟩⟩
  · rintro (⟨b, hV⟩ | ⟨g, w₁, w₂, hg, h₁, h₂, hV⟩) ⟨Z, W, hconf, hle⟩
    · have := insertionWeight_lt_card_of_forall_eq (b := b)
        (fun x hx => Multiset.eq_of_mem_replicate (hV ▸ hx)) hconf
      omega
    · have := insertionWeight_lt_of_eq_replicate_add hΓ hg h₁ h₂ (hV ▸ hconf)
      omega

/-- `thm:phase-lemma`: let `M ≥ 2` and let `V` be a zero-sum sequence over `C_M ∖ {0}` of length
`M`. Then `V` contains no insertion configuration of weight at least `M` if and only if `V` is
homogeneous or `V = g^[M-2] w₁ w₂` with `ord g = M` and `w₁, w₂ ≠ g`. -/
theorem phase_lemma {M : ℕ} (hM : 2 ≤ M) (V : Multiset (ZMod M)) (h0 : (0 : ZMod M) ∉ V)
    (hsum : V.sum = 0) (hcard : V.card = M) :
    (¬ ∃ Z W, IsInsertionConfiguration V Z W ∧ M ≤ insertionWeight Z W) ↔
      (∃ b, V = Multiset.replicate M b) ∨
      (∃ g w₁ w₂, addOrderOf g = M ∧ w₁ ≠ g ∧ w₂ ≠ g ∧
        V = Multiset.replicate (M - 2) g + {w₁, w₂}) := by
  have : NeZero M := ⟨by omega⟩
  have h := not_exists_insertionConfiguration_iff (Γ := ZMod M) (by rwa [ZMod.card]) h0 hsum
    (by rw [hcard, ZMod.card])
  rwa [ZMod.card] at h

/-- `thm:phase-lemma` in the form given in the introduction: the zero-sum sequences `V` of length
`M` over `C_M ∖ {0}` for which `∑ⱼ |𝒫(Z) - 𝒫(Wⱼ)| < M`, for every family `(Z; W₁, …, W_ℓ)` of
disjoint non-empty ordered zero-sum subsequences, are precisely those whose terms are all equal or
which contain at least `M - 2` copies of a generator. -/
theorem insertionWeight_lt_iff {M : ℕ} (hM : 2 ≤ M) (V : Multiset (ZMod M))
    (h0 : (0 : ZMod M) ∉ V) (hsum : V.sum = 0) (hcard : V.card = M) :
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

end Davenport

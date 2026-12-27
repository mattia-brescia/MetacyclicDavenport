/-
Copyright (c) 2026 Mattia Brescia. Released under the Apache 2.0 license (see the file LICENSE).
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Sequences.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Nat.Prime.Defs
import Davenport.Sequences.Basic
import Mathlib.Algebra.Order.Monoid.Multiset
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Families of short product-one subsequences and their savings

In Section 6.1 the paper calls `q - |P|` the *saving* of a product-one subsequence `P` of length at
most `q`. The proof of `loc:prop:core` consists in the construction of few disjoint subsequences of
this kind with large total saving. The predicate `Davenport.HasSaving q n σ S` records this: `S`
contains at most `n` pairwise disjoint product-one subsequences of length at most `q` with total
saving at least `σ`. Families contained in disjoint parts of a sequence are put together by
`Davenport.HasSaving.add`.

The file also contains the purely numerical inequalities used in the proof of `loc:prop:core`.

## Main statements

* `Davenport.HasSaving.add`, `Davenport.HasSaving.mono` : union of families, monotonicity.
* `Davenport.IsProductOne.hasSaving` : the family consisting of one subsequence.
* `Davenport.mul_le_add_sub_mul` : `ab ≤ (a + b - ℓ)ℓ` for `a ≤ ℓ ≤ b`, the inequality behind the
  choice of the number of normal terms used in the completion of a block.
* `Davenport.sum_loss_le` : the loss in the completion of the last `h ≤ c` blocks is at most
  `q - M - c`.
-/

@[expose] public section

namespace Davenport

section Saving

variable {G : Type*} [Monoid G] {q n n' σ σ' : ℕ} {S S' : Multiset G}

/-- The sequence `S` contains at most `n` pairwise disjoint product-one subsequences of length at
most `q` with total saving at least `σ`, where the *saving* of a subsequence `T` is `q - |T|`. -/
def HasSaving (q n σ : ℕ) (S : Multiset G) : Prop :=
  ∃ P : Multiset (Multiset G), P.sum ≤ S ∧ (∀ T ∈ P, IsProductOne T ∧ T.card ≤ q) ∧
    P.card ≤ n ∧ σ ≤ (P.map fun T => q - T.card).sum

/-- The empty family. -/
@[simp]
theorem hasSaving_zero : HasSaving q 0 0 S := ⟨0, by simp, by simp, by simp, by simp⟩

theorem HasSaving.mono (h : HasSaving q n σ S) (hn : n ≤ n') (hσ : σ' ≤ σ) (hS : S ≤ S') :
    HasSaving q n' σ' S' := by
  obtain ⟨P, hPS, hP, hPn, hPσ⟩ := h
  exact ⟨P, hPS.trans hS, hP, hPn.trans hn, hσ.trans hPσ⟩

/-- Two families contained in disjoint parts of a sequence can be put together. -/
theorem HasSaving.add (h : HasSaving q n σ S) (h' : HasSaving q n' σ' S') :
    HasSaving q (n + n') (σ + σ') (S + S') := by
  obtain ⟨P, hPS, hP, hPn, hPσ⟩ := h
  obtain ⟨P', hPS', hP', hPn', hPσ'⟩ := h'
  refine ⟨P + P', ?_, ?_, ?_, ?_⟩
  · rw [Multiset.sum_add]
    exact add_le_add hPS hPS'
  · intro T hT
    rcases Multiset.mem_add.1 hT with hT | hT
    · exact hP T hT
    · exact hP' T hT
  · rw [Multiset.card_add]
    exact add_le_add hPn hPn'
  · rw [Multiset.map_add, Multiset.sum_add]
    exact add_le_add hPσ hPσ'

/-- The family consisting of one product-one subsequence `T` with `|T| + σ ≤ q`. -/
theorem IsProductOne.hasSaving {T : Multiset G} (hT : IsProductOne T) (hTS : T ≤ S)
    (h : T.card + σ ≤ q) : HasSaving q 1 σ S := by
  refine ⟨{T}, by simpa using hTS, ?_, by simp, ?_⟩
  · intro U hU
    rw [Multiset.mem_singleton] at hU
    subst hU
    exact ⟨hT, by omega⟩
  · rw [Multiset.map_singleton, Multiset.sum_singleton]
    omega

end Saving

/-- A sequence of length at least `n` is the concatenation of a sequence of length `n` and of
another sequence. -/
theorem exists_add_eq_card_eq {α : Type*} {S : Multiset α} {n : ℕ} (h : n ≤ S.card) :
    ∃ T U, T + U = S ∧ T.card = n := by
  obtain ⟨T, hTS, hT⟩ := exists_le_card_eq h
  obtain ⟨U, rfl⟩ := Multiset.le_iff_exists_add.1 hTS
  exact ⟨T, U, rfl, hT⟩

/-- The length of a concatenation of sequences of length `n`. -/
theorem card_sum_of_forall_card_eq {α : Type*} {P : Multiset (Multiset α)} {n : ℕ}
    (hP : ∀ B ∈ P, B.card = n) : P.sum.card = P.card * n := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons B P ih =>
    rw [Multiset.sum_cons, Multiset.card_add, hP B (Multiset.mem_cons_self B P),
      ih fun B' hB' => hP B' (Multiset.mem_cons_of_mem hB'), Multiset.card_cons, add_mul, one_mul,
      add_comm]

/-! ### Numerical inequalities

In this section `q = Mc + 1`, where `M ≥ 4` and `c ∈ {2, 3}`. -/

/-- If `a ≤ ℓ ≤ b`, then `ab ≤ (a + b - ℓ)ℓ`: indeed `(ℓ - a)(b - ℓ) ≥ 0`. A block of length `ℓ`
in a Frobenius group with kernel of order `q = ab + 1` can therefore be completed with at most
`a + b - ℓ` terms of the kernel to a sequence of length at most `a + b`. -/
theorem mul_le_add_sub_mul {a b ℓ : ℕ} (ha : a ≤ ℓ) (hb : ℓ ≤ b) :
    a * b ≤ (a + b - ℓ) * ℓ := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hb
  have h : a + (a + x + y) - (a + x) = a + y := by omega
  rw [h]
  nlinarith

theorem add_le_mul_add_one {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : a + b ≤ a * b + 1 := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' ha
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hb
  nlinarith

/-- The number `v = (q - 1)/2`. -/
theorem exists_eq_two_mul_add_one {M c q : ℕ} (hq : q.Prime) (hc : c = 2 ∨ c = 3)
    (hqM : q = M * c + 1) : ∃ v, q = 2 * v + 1 ∧ M ≤ v := by
  refine ⟨(q - 1) / 2, ?_⟩
  have hodd := hq.eq_two_or_odd
  rcases hc with rfl | rfl <;> omega

/-- The savings `q - M - (c - i)`, for `i < h`, and the losses `c - i` add up to `h(q - M)`. -/
theorem sum_saving_add_sum_loss {M c q h : ℕ} (hcq : c + M ≤ q) :
    ∑ i ∈ Finset.range h, (q - M - (c - i)) + ∑ i ∈ Finset.range h, (c - i) = h * (q - M) := by
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => (by omega :
    q - M - (c - i) + (c - i) = q - M), Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- The total loss `s = ∑_{i<h} (c - i)` is at most `c(c + 1)/2 ≤ 3(c - 1) ≤ (c - 1)(M - 1)`, which
is the number `q - M - c`. -/
theorem sum_loss_le {M c q h : ℕ} (hM : 4 ≤ M) (hc : c = 2 ∨ c = 3) (hqM : q = M * c + 1)
    (hhc : h ≤ c) : ∑ i ∈ Finset.range h, (c - i) ≤ q - (c + M) := by
  rcases hc with rfl | rfl <;> interval_cases h <;> simp [Finset.sum_range_succ] <;> omega

/-- If `h ≥ 2`, at least `q - 1` of `h(q - 1)` normal terms are left after the use of
`s = ∑_{i<h} (c - i)` of them. -/
theorem sum_loss_add_le {M c q h : ℕ} (hM : 4 ≤ M) (hc : c = 2 ∨ c = 3) (hqM : q = M * c + 1)
    (hhc : h ≤ c) (hh : 2 ≤ h) : ∑ i ∈ Finset.range h, (c - i) + (q - 1) ≤ h * (q - 1) := by
  have h1 := sum_loss_le hM hc hqM hhc
  have h2 : 2 * (q - 1) ≤ h * (q - 1) := Nat.mul_le_mul_right _ hh
  omega

end Davenport

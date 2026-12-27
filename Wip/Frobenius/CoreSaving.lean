/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Sequences.Basic
public import Mathlib

/-!
# Families of short product-one subsequences and their savings

In Section 6.1 the paper calls `q - |P|` the *saving* of a product-one subsequence `P` of length at
most `q`. The proof of `loc:prop:core` consists in the construction of few disjoint subsequences of
this kind with large total saving. The predicate `Davenport.HasSaving q n σ S` records this: `S`
contains at most `n` pairwise disjoint product-one subsequences of length at most `q` with total
saving at least `σ`. Families contained in disjoint parts of a sequence are put together by
`Davenport.HasSaving.add`.

The file also contains the numerical inequality behind the choice of the number of normal terms used
in the completion of a block.

## Main statements

* `Davenport.HasSaving.add`, `Davenport.HasSaving.mono` : union of families, monotonicity.
* `Davenport.IsProductOne.hasSaving` : the family consisting of one subsequence.
* `Davenport.mul_le_add_sub_mul` : `ab ≤ (a + b - ℓ)ℓ` for `a ≤ ℓ ≤ b`.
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

/-- If `a ≤ ℓ ≤ b`, then `ab ≤ (a + b - ℓ)ℓ`: indeed `(ℓ - a)(b - ℓ) ≥ 0`. A block of length `ℓ` in
a Frobenius group with kernel of order `q = ab + 1` can therefore be completed with at most
`a + b - ℓ` terms of the kernel to a sequence of length at most `a + b`. -/
theorem mul_le_add_sub_mul {a b ℓ : ℕ} (ha : a ≤ ℓ) (hb : ℓ ≤ b) :
    a * b ≤ (a + b - ℓ) * ℓ := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hb
  have h : a + (a + x + y) - (a + x) = a + y := by omega
  rw [h]
  nlinarith

end Davenport

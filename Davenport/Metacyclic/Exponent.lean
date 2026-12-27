/-
Copyright (c) 2026 Mattia Brescia. Released under the Apache 2.0 license (see the file LICENSE).
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Invariants.Defs
public import Davenport.Metacyclic.Defs
public import Mathlib.GroupTheory.Exponent
import Davenport.Invariants.Basic
import Davenport.Metacyclic.NonFaithful
import Davenport.Metacyclic.OneFaithfulPrime
import Davenport.Metacyclic.Presentation
import Davenport.Sequences.Basic
import Mathlib.Order.CompletePartialOrder

/-!
# Product-one subsequences of length at most the exponent

This file covers `cor:eta` (Section 9 of arXiv:2612.37532v1). Recall that `η(G)` is the constant
`𝗌_{≤exp(G)}(G)`, which in Lean is `sLE (Monoid.exponent G) G`.

Let `G = G(m,n,λ) = NC` satisfy the hypotheses of `app:prop:nonfaithful`, and suppose that `m ∤ n`
or that `ord_q(λ) = m` for some prime divisor `q` of `n`. Then `kn + m - 1` is the least length of a
sequence over `G` which guarantees `k` pairwise disjoint product-one subsequences, each of length at
most `exp(G)`. In particular, `η(G) = n + m - 1`.

As in the paper, if `m ∤ n`, then `exp(G) ≥ lcm(m,n) ≥ 2n ≥ 𝖽(G) + 1`, and disjoint product-one
subsequences can always be chosen of length at most `𝖽(G) + 1`; in the other case the result follows
from `thm:one-faithful-prime`, since `n ≤ exp(G)`.

## Main statements

* `Davenport.HasDisjoint.card_le_smallDavenport_add_one` : `k` disjoint product-one subsequences can
  be replaced by subsequences of length at most `𝖽(G) + 1`.
* `Davenport.IsSplitMetacyclic.isLeast_length_short_exponent` and
  `Davenport.IsSplitMetacyclic.sLE_exponent_eq` : `cor:eta` for every group of type `(m, n, λ)`.
* `Davenport.short_constants_exponent` : `cor:eta`.
-/

@[expose] public section

namespace Davenport

/-! ### Shortening disjoint product-one subsequences -/

section Shortening

/-- If every member of a disjoint family contains a subsequence satisfying `Q`, there is a disjoint
family of the same size whose members satisfy `Q`. -/
theorem HasDisjoint.of_forall_exists_le {α : Type*} {P Q : Multiset α → Prop} {k : ℕ}
    {S : Multiset α} (h : HasDisjoint P k S) (hPQ : ∀ T ≤ S, P T → ∃ U ≤ T, Q U) :
    HasDisjoint Q k S := by
  induction k generalizing S with
  | zero => exact hasDisjoint_zero
  | succ k ih =>
    obtain ⟨T, R, rfl, hT, hR⟩ := hasDisjoint_succ.1 h
    rw [add_comm k 1]
    exact (hasDisjoint_one.2 (hPQ T (Multiset.le_add_right T R) hT)).add
      (ih hR fun V hV => hPQ V (hV.trans (Multiset.le_add_left R T)))

variable {G : Type*} [Group G] [Finite G] {k : ℕ}

/-- Over a finite group, `k` disjoint product-one subsequences can be replaced by `k` disjoint
product-one subsequences of length at most `𝖽(G) + 1`. -/
theorem HasDisjoint.card_le_smallDavenport_add_one {S : Multiset G}
    (h : HasDisjoint IsProductOne k S) :
    HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ smallDavenport 1 G + 1) k S := by
  refine h.of_forall_exists_le fun T _ hT => ?_
  rcases lt_or_ge (smallDavenport 1 G) T.card with hc | hc
  · exact exists_isProductOne_card_le_of_smallDavenport_lt hc
  · exact ⟨T, le_rfl, hT, hc.trans (Nat.le_succ _)⟩

/-- If every sequence over `G` of length greater than `𝖽ₖ(G)` contains `k` disjoint product-one
subsequences satisfying `P`, then `𝖽ₖ(G) + 1` is the least length with this property. -/
theorem isLeast_smallDavenport_add_one {P : Multiset G → Prop} (hk : 1 ≤ k)
    (h : ∀ S : Multiset G, smallDavenport k G + 1 ≤ S.card →
      HasDisjoint (fun T => IsProductOne T ∧ P T) k S) :
    IsLeast {s : ℕ | ∀ S : Multiset G, s ≤ S.card →
      HasDisjoint (fun T => IsProductOne T ∧ P T) k S} (smallDavenport k G + 1) := by
  refine ⟨h, fun s hs => ?_⟩
  obtain ⟨S, hS, hS1⟩ := exists_card_eq_smallDavenport (G := G) hk
  by_contra! hlt
  exact hS1 ((hs S (by omega)).mono fun T _ hT => hT.1)

end Shortening

/-! ### The corollary for split metacyclic groups -/

namespace IsSplitMetacyclic

variable {G : Type*} [Group G] {m n : ℕ} {lam : ℤ} {x y : G}

/-- `n ≤ exp(G)`. -/
theorem right_le_exponent (h : IsSplitMetacyclic m n lam x y) : n ≤ Monoid.exponent G := by
  have := h.finite
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite)
    (h.orderOf_y ▸ Monoid.order_dvd_exponent y)

/-- If `m ∤ n`, then `2n ≤ exp(G)`: indeed `lcm(m,n)` divides `exp(G)` and it is a proper multiple
of `n`. -/
theorem two_mul_le_exponent (h : IsSplitMetacyclic m n lam x y) (hmn : ¬ m ∣ n) :
    2 * n ≤ Monoid.exponent G := by
  have := h.finite
  have h1 : m ∣ Monoid.exponent G := h.orderOf_x ▸ Monoid.order_dvd_exponent x
  obtain ⟨c, hc⟩ : n ∣ Monoid.exponent G := h.orderOf_y ▸ Monoid.order_dvd_exponent y
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact Monoid.exponent_ne_zero_of_finite (G := G) (by rw [hc, mul_zero])
  have hc1 : c ≠ 1 := by
    rintro rfl
    exact hmn (by rwa [hc, mul_one] at h1)
  rw [hc, mul_comm 2 n]
  exact Nat.mul_le_mul_left n (by omega)

/-- The upper bound in `cor:eta`. Suppose that `v_p(m) ≤ v_p(n)` and `λ ≡ 1 (mod p)` for every prime
divisor `p` of `|C_C(N)|`, and that `m ∤ n` or `ord_q(λ) = m` for some prime divisor `q` of `n`.
Then every sequence over `G` of length at least `kn + m - 1` contains `k` pairwise disjoint
product-one subsequences, each of length at most `exp(G)`. -/
theorem hasDisjoint_short_exponent (h : IsSplitMetacyclic m n lam x y)
    (hK : ∀ p : ℕ, p.Prime →
      p ∣ Nat.card (Subgroup.zpowers x ⊓ Subgroup.centralizer (Subgroup.zpowers y : Set G) :
        Subgroup G) →
      padicValNat p m ≤ padicValNat p n ∧ lam ≡ 1 [ZMOD p])
    (hor : ¬ m ∣ n ∨ ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ orderOf (lam : ZMod q) = m) {k : ℕ} (hk : 1 ≤ k)
    {S : Multiset G} (hS : k * n + m - 1 ≤ S.card) :
    HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ Monoid.exponent G) k S := by
  have := h.finite
  rcases hor with hmn | ⟨q, hq, hqn, hord⟩
  · -- `𝖽(G) + 1 = n + m - 1 ≤ 2n ≤ exp(G)`
    have h1 : smallDavenport 1 G + 1 ≤ Monoid.exponent G := by
      refine le_trans ?_ (h.two_mul_le_exponent hmn)
      have h2 := h.le_of_smallDavenport_two_eq (h.smallDavenport_eq_of_nonfaithful hK one_le_two)
      rw [h.smallDavenport_eq_of_nonfaithful hK le_rfl]
      have := h.pos_left
      omega
    have h2 : smallDavenport k G < S.card := by
      rw [h.smallDavenport_eq_of_nonfaithful hK hk]
      have := Nat.mul_pos hk h.pos_right
      have := h.pos_left
      omega
    exact (hasDisjoint_of_smallDavenport_lt h2).card_le_smallDavenport_add_one.mono
      fun T _ hT => ⟨hT.1, hT.2.trans h1⟩
  · exact (h.hasDisjoint_short_of_one_faithful_prime hq hqn hord hS).mono
      fun T _ hT => ⟨hT.1, hT.2.trans h.right_le_exponent⟩

/-- **`cor:eta`**, for every group `G = NC` of type `(m, n, λ)`. Suppose that `v_p(m) ≤ v_p(n)` and
`λ ≡ 1 (mod p)` for every prime divisor `p` of `|C_C(N)|`, and that `m ∤ n` or `ord_q(λ) = m` for
some prime divisor `q` of `n`. Then, for every `k ≥ 1`, the least length of a sequence over `G`
which guarantees `k` pairwise disjoint non-empty product-one subsequences, each of length at most
`exp(G)`, is `kn + m - 1`. -/
theorem isLeast_length_short_exponent (h : IsSplitMetacyclic m n lam x y)
    (hK : ∀ p : ℕ, p.Prime →
      p ∣ Nat.card (Subgroup.zpowers x ⊓ Subgroup.centralizer (Subgroup.zpowers y : Set G) :
        Subgroup G) →
      padicValNat p m ≤ padicValNat p n ∧ lam ≡ 1 [ZMOD p])
    (hor : ¬ m ∣ n ∨ ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ orderOf (lam : ZMod q) = m) {k : ℕ}
    (hk : 1 ≤ k) :
    IsLeast {s : ℕ | ∀ S : Multiset G, s ≤ S.card →
      HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ Monoid.exponent G) k S}
      (k * n + m - 1) := by
  have := h.finite
  have h1 : smallDavenport k G + 1 = k * n + m - 1 := by
    rw [h.smallDavenport_eq_of_nonfaithful hK hk]
    have := Nat.mul_pos hk h.pos_right
    have := h.pos_left
    omega
  rw [← h1]
  exact isLeast_smallDavenport_add_one hk
    fun S hS => h.hasDisjoint_short_exponent hK hor hk (h1 ▸ hS)

/-- **`cor:eta`**, last assertion, for every group `G = NC` of type `(m, n, λ)`: under the same
hypotheses, `η(G) = 𝗌_{≤exp(G)}(G) = n + m - 1`. -/
theorem sLE_exponent_eq (h : IsSplitMetacyclic m n lam x y)
    (hK : ∀ p : ℕ, p.Prime →
      p ∣ Nat.card (Subgroup.zpowers x ⊓ Subgroup.centralizer (Subgroup.zpowers y : Set G) :
        Subgroup G) →
      padicValNat p m ≤ padicValNat p n ∧ lam ≡ 1 [ZMOD p])
    (hor : ¬ m ∣ n ∨ ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ orderOf (lam : ZMod q) = m) :
    sLE (Monoid.exponent G) G = (n + m - 1 : ℕ) := by
  have := h.finite
  refine le_antisymm (sLE_le_natCast_iff.2 fun S hS => ?_) ?_
  · exact hasDisjoint_one.1
      (h.hasDisjoint_short_exponent hK hor le_rfl (by rwa [one_mul]))
  · refine le_trans (Nat.cast_le.2 ?_) (smallDavenport_add_one_le_sLE (Monoid.exponent G) G)
    rw [h.smallDavenport_eq_of_nonfaithful hK le_rfl]
    omega

end IsSplitMetacyclic

/-- **`cor:eta`**. Let `G = G(m,n,λ)` and suppose that, for every prime divisor `p` of `|C_C(N)|`,
we have `v_p(m) ≤ v_p(n)` and `λ ≡ 1 (mod p)`. If `m ∤ n` or `ord_q(λ) = m` for some prime divisor
`q` of `n`, then, for every `k ≥ 1`, the least length of a sequence over `G` which guarantees `k`
pairwise disjoint non-empty product-one subsequences, each of length at most `exp(G)`, is
`kn + m - 1`. In particular, `η(G) = 𝗌_{≤exp(G)}(G) = n + m - 1`. -/
theorem short_constants_exponent {m n : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hlam : lam ^ m ≡ 1 [ZMOD n])
    (hK : ∀ p : ℕ, p.Prime →
      p ∣ Nat.card (Subgroup.zpowers (PresentedGroup.of 0 : MetacyclicGroup m n lam) ⊓
        Subgroup.centralizer (Subgroup.zpowers (PresentedGroup.of 1 : MetacyclicGroup m n lam)) :
          Subgroup (MetacyclicGroup m n lam)) →
      padicValNat p m ≤ padicValNat p n ∧ lam ≡ 1 [ZMOD p])
    (hor : ¬ m ∣ n ∨ ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ orderOf (lam : ZMod q) = m) :
    (∀ k : ℕ, 1 ≤ k → IsLeast {s : ℕ | ∀ S : Multiset (MetacyclicGroup m n lam), s ≤ S.card →
        HasDisjoint (fun T => IsProductOne T ∧
          T.card ≤ Monoid.exponent (MetacyclicGroup m n lam)) k S} (k * n + m - 1)) ∧
      sLE (Monoid.exponent (MetacyclicGroup m n lam)) (MetacyclicGroup m n lam) =
        (n + m - 1 : ℕ) :=
  have h := isSplitMetacyclic_metacyclicGroup hm hn hlam
  ⟨fun _ hk => h.isLeast_length_short_exponent hK hor hk, h.sLE_exponent_eq hK hor⟩

end Davenport

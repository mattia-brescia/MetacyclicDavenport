/-
Copyright (c) 2026 Mattia Brescia. Released under the Apache 2.0 license (see the file LICENSE).
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Invariants.Defs
public import Davenport.Metacyclic.Defs
public import Mathlib.GroupTheory.Complement
import Davenport.Metacyclic.Final
import Davenport.Metacyclic.Presentation

/-!
# Bass' conjecture for all the multiwise Davenport constants

This file states `thm:main` of arXiv:2612.37532v1 (Theorem 1.1) in its two final forms: for the
group `G(m,n,λ) = ⟨x, y ∣ x^m = y^n = 1, x⁻¹yx = y^λ⟩` with `ord_n(λ) = m`, and for a finite group
which is the semidirect product of a normal cyclic subgroup `N` and of a cyclic subgroup `C` acting
faithfully on `N`. The proof is `Davenport.davenportFormula_of_faithful`.

## Main statements

* `Davenport.bass_multiwise` : `𝖽ₖ(G(m,n,λ)) = kn + m - 2` if `ord_n(λ) = m`.
* `Davenport.bass_multiwise_internal` : the same theorem for internal semidirect products.
-/

@[expose] public section

namespace Davenport

-- `hlam` follows from `hord`; it is the condition under which the paper defines `G(m,n,λ)`.
set_option linter.unusedVariables false in
/-- **Theorem 1.1** (`thm:main`). If `ord_n(λ) = m`, then `𝖽ₖ(G(m,n,λ)) = kn + m - 2` for every
positive integer `k`. -/
theorem bass_multiwise {m n : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hlam : lam ^ m ≡ 1 [ZMOD n]) (hord : orderOf (lam : ZMod n) = m) {k : ℕ} (hk : 1 ≤ k) :
    smallDavenport k (MetacyclicGroup m n lam) = k * n + m - 2 :=
  davenportFormula_of_faithful hm hn hord k hk

/-- **Theorem 1.1**, in the language of internal semidirect products: `G = NC`, where `N` is a
normal cyclic subgroup, `C` is a cyclic complement of `N` and `C` acts faithfully on `N` by
conjugation. -/
theorem bass_multiwise_internal {G : Type*} [Group G] [Finite G] (N C : Subgroup G) [N.Normal]
    [IsCyclic N] [IsCyclic C] (hNC : N.IsComplement' C)
    (hfaithful : ∀ c ∈ C, (∀ a ∈ N, c⁻¹ * a * c = a) → c = 1) {k : ℕ} (hk : 1 ≤ k) :
    smallDavenport k G = k * Nat.card N + Nat.card C - 2 := by
  obtain ⟨x, y, lam, hy, hx, h⟩ := exists_isSplitMetacyclic N C hNC
  have hord : orderOf (lam : ZMod (Nat.card N)) = Nat.card C := by
    refine h.orderOf_eq_of_faithful dvd_rfl fun c hc hca => hfaithful c (hx ▸ hc) fun a ha => ?_
    exact hca a (by rwa [Nat.div_self h.pos_right, pow_one, hy])
  rw [h.smallDavenport_eq]
  exact davenportFormula_of_faithful h.pos_left h.pos_right hord k hk

end Davenport

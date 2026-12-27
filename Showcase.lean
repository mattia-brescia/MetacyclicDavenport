/-
Copyright (c) 2026 Mattia Brescia. Released under the Apache 2.0 license (see the file LICENSE).
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
import Davenport

/-!
# Showcase

The definitions and the main results of the library, with the axioms on which the proofs depend. Print
them with `lake env lean Showcase.lean`. The same statements, with all their definitions and without the
library, are in `Challenge/Main.lean` and `Challenge/Further.lean`.
-/

open Davenport

/-! ### Definitions -/

-- Products of the terms of a sequence in all possible orders.
#print Davenport.prodSet
-- Product-one sequences: they are not empty.
#print Davenport.IsProductOne
-- `k` pairwise disjoint subsequences with a given property.
#print Davenport.HasDisjoint
-- The constants `𝖽ₖ(G)`, `𝗌_L(G)`, `𝗌_{≤ℓ}(G)`, `f(G)`.
#print Davenport.smallDavenport
#print Davenport.sInv
#print Davenport.sLE
#print Davenport.fInv
-- The groups `⟨x, y ∣ x^m = y^n = 1, x⁻¹yx = y^λ⟩`.
#print Davenport.metacyclicRels
#print Davenport.MetacyclicGroup

/-! ### Theorem 1.1: Bass' conjecture, for all the multiwise constants -/

#check @bass_multiwise
#print axioms bass_multiwise
-- The same theorem for a finite group which is a semidirect product `C ⋉ N`, without coordinates.
#check @bass_multiwise_internal
#print axioms bass_multiwise_internal

/-! ### Theorem 1.2 and Corollary 1.3: short product-one subsequences -/

#check @one_faithful_prime
#print axioms one_faithful_prime
#check @one_faithful_prime_internal
#print axioms one_faithful_prime_internal
#check @short_constants
#print axioms short_constants

/-! ### Other theorems of the paper -/

-- Theorem 5.5: zero-sum sequences of length `M` over `C_M`, and their insertion configurations.
#check @phase_lemma
#print axioms phase_lemma
-- Theorem 5.1: `𝗌_{≤q}(C_M ⋉ C_q) ≤ M + q - 1`.
#check @FrobeniusData.sLE_le
#print axioms FrobeniusData.sLE_le
-- Proposition 3.5: the local alternative.
#check @FrobeniusData.local_input
#print axioms FrobeniusData.local_input
-- Theorem 7.1: the ordered Davenport constant.
#check @orderedDavenport_eq_and_smallDavenport_eq_of_frattini
#print axioms orderedDavenport_eq_and_smallDavenport_eq_of_frattini
#check @orderedDavenport_eq_card_add_smallDavenport
#print axioms orderedDavenport_eq_card_add_smallDavenport
-- Proposition 9.1 and Corollaries 9.2, 9.3: actions which are not faithful.
#check @bass_multiwise_nonfaithful
#print axioms bass_multiwise_nonfaithful
#check @bass_multiwise_prime_pow_iff
#print axioms bass_multiwise_prime_pow_iff
#check @bass_multiwise_quotient_center
#print axioms bass_multiwise_quotient_center
-- Corollaries 9.4 and 9.5: lengths in an ideal, and lengths up to the exponent.
#check @isLeast_dvd_card_of_faithful
#print axioms isLeast_dvd_card_of_faithful
#check @short_constants_exponent
#print axioms short_constants_exponent
-- Proposition 9.6: metacyclic groups which do not split.
#check @smallDavenport_of_nonsplit
#print axioms smallDavenport_of_nonsplit
#check @sLE_le_of_nonsplit
#print axioms sLE_le_of_nonsplit
-- Corollary 9.7: equality in Dimitrov's inequality.
#check @orderedDavenport_eq_loewyLength
#print axioms orderedDavenport_eq_loewyLength
-- The holomorph of a group of prime order.
#check @fInv_lt_eInv_lt_holomorph
#print axioms fInv_lt_eInv_lt_holomorph

/-! ### General tools, for arbitrary finite groups -/

-- The supremum in the definition of `𝖽ₖ(G)` is a maximum.
#check @isGreatest_smallDavenport
#print axioms isGreatest_smallDavenport
-- Lemma 2.3 (3) and the lower bound: a normal subgroup and its quotient.
#check @smallDavenport_le_smallDavenport_quotient
#print axioms smallDavenport_le_smallDavenport_quotient
#check @smallDavenport_add_smallDavenport_quotient_le
#print axioms smallDavenport_add_smallDavenport_quotient_le
-- Lemma 2.10: insertion of blocks in a sequence with product in a commutative normal subgroup.
#check @block_insertion_subset
#print axioms block_insertion_subset
-- Olson's theorem for abelian `p`-groups.
#check @smallDavenport_one_of_primary
#print axioms smallDavenport_one_of_primary

/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
import Davenport

/-!
# Showcase

The main definitions and results of the library, with the axioms on which they depend. Compile this
file with `lake env lean Showcase.lean`.
-/

open Davenport

/-! ### Definitions -/

#print Davenport.prodSet
#print Davenport.IsProductOne
#print Davenport.HasDisjoint
#print Davenport.smallDavenport
#print Davenport.sLE
#print Davenport.MetacyclicGroup

/-! ### Theorem 1.1: Bass' conjecture, for all the multiwise constants -/

#check @bass_multiwise
#check @bass_multiwise_internal
#print axioms bass_multiwise
#print axioms bass_multiwise_internal

/-! ### Theorem 1.2 and Corollary 1.3: short product-one subsequences -/

#check @one_faithful_prime
#check @one_faithful_prime_internal
#check @short_constants
#print axioms one_faithful_prime
#print axioms one_faithful_prime_internal
#print axioms short_constants

/-! ### General tools, for arbitrary finite groups -/

-- The supremum in the definition of `𝖽ₖ(G)` is a maximum.
#check @isGreatest_smallDavenport
-- Passage to a normal subgroup and to its quotient.
#check @smallDavenport_le_smallDavenport_quotient
#check @smallDavenport_add_smallDavenport_quotient_le
-- Insertion of blocks in a sequence with product in a commutative normal subgroup.
#check @block_insertion_subset
-- Zero-sum sequences of length `M` over the cyclic group of order `M`.
#check @phase_lemma
-- The ordered Davenport constant of split extensions of abelian `p`-groups by cyclic groups.
#check @orderedDavenport_eq_and_smallDavenport_eq
#print axioms block_insertion_subset
#print axioms phase_lemma
#print axioms orderedDavenport_eq_and_smallDavenport_eq

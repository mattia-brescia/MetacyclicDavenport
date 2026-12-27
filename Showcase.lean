/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
import Davenport

/-!
# Showcase

The main definitions and results of the library, with their axioms. Compile it with
`lake env lean Showcase.lean`.
-/

open Davenport

#print Davenport.prodSet
#print Davenport.IsProductOne
#print Davenport.HasDisjoint
#print Davenport.smallDavenport
#print Davenport.MetacyclicGroup

-- The supremum in the definition is attained.
#check @isGreatest_smallDavenport

-- General tools.
#check @smallDavenport_le_smallDavenport_quotient
#check @block_insertion_subset
#check @orderedDavenport_eq_and_smallDavenport_eq

#print axioms isGreatest_smallDavenport
#print axioms smallDavenport_le_smallDavenport_quotient
#print axioms block_insertion_subset
#print axioms orderedDavenport_eq_and_smallDavenport_eq

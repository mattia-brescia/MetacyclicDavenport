/-
Copyright (c) 2026 Mattia Brescia. Released under the Apache 2.0 license (see the file LICENSE).
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Sequences.Defs
public import Davenport.Sequences.Basic
public import Davenport.Sequences.PartialProducts
public import Davenport.Sequences.CyclicPermutations
public import Davenport.Invariants.Defs
public import Davenport.Invariants.Basic
public import Davenport.Invariants.Cyclic
public import Davenport.Invariants.MinimalProductOne
public import Davenport.Additive.CauchyDavenport
public import Davenport.Additive.Kneser
public import Davenport.Additive.Scherk
public import Davenport.Additive.ErdosGinzburgZiv
public import Davenport.Additive.Concentration
public import Davenport.Additive.InsertionConfiguration
public import Davenport.Additive.PrefixSets
public import Davenport.Additive.PhaseThreeFactors
public import Davenport.Additive.PhaseLemma
public import Davenport.Transfer.ShortPacking
public import Davenport.Transfer.BlockInsertion
public import Davenport.Transfer.KernelReduction
public import Davenport.Transfer.LocalAlternative
public import Davenport.Transfer.Colours
public import Davenport.Transfer.LargeCofactor
public import Davenport.Frobenius.Defs
public import Davenport.Frobenius.Class
public import Davenport.Frobenius.Reduced
public import Davenport.Frobenius.Structure
public import Davenport.Frobenius.Insertion
public import Davenport.Frobenius.Cosets
public import Davenport.Frobenius.HeavyClass
public import Davenport.Frobenius.Concentration
public import Davenport.Frobenius.ShortExtraction
public import Davenport.Frobenius.Moves
public import Davenport.Frobenius.Dihedral
public import Davenport.Frobenius.CofactorOne
public import Davenport.Frobenius.Three
public import Davenport.Frobenius.CoreSaving
public import Davenport.Frobenius.CoreBlocks
public import Davenport.Frobenius.CoreClass
public import Davenport.Frobenius.CorePairs
public import Davenport.Frobenius.LocalCore
public import Davenport.Frobenius.LocalInput
public import Davenport.Frobenius.MinimalProductOne
public import Davenport.Primary.GroupAlgebraFiltration
public import Davenport.Primary.OrderedDavenport
public import Davenport.Primary.ElementaryAbelian
public import Davenport.Primary.LoewyLength
public import Davenport.Primary.Olson
public import Davenport.Metacyclic.Defs
public import Davenport.Metacyclic.Coordinate
public import Davenport.Metacyclic.Formula
public import Davenport.Metacyclic.Basic
public import Davenport.Metacyclic.Presentation
public import Davenport.Metacyclic.Quotients
public import Davenport.Metacyclic.Frobenius
public import Davenport.Metacyclic.LowerBound
public import Davenport.Metacyclic.Reductions
public import Davenport.Metacyclic.OneFaithfulPrime
public import Davenport.Metacyclic.Transfer
public import Davenport.Metacyclic.Primary
public import Davenport.Metacyclic.Final
public import Davenport.Metacyclic.Main
public import Davenport.Metacyclic.NonFaithful
public import Davenport.Metacyclic.NonFaithfulPrimary
public import Davenport.Metacyclic.CentralQuotients
public import Davenport.Metacyclic.Exponent
public import Davenport.Metacyclic.NonSplit
public import Davenport.Metacyclic.Congruence
public import Davenport.Metacyclic.Holomorph
public import Davenport.Metacyclic.Introduction

/-!
# Product-one sequences over finite groups

This module imports the whole library.

* `Sequences`: sequences over a group as multisets, the set `π(S)` of the products of the terms of a
  sequence in all possible orders, disjoint subsequences, blocks with product in a subgroup.
* `Invariants`: the constants `𝖽ₖ(G)`, `𝗌_L(G)`, `𝗌_{≤ℓ}(G)`, `f(G)`, `e(G)` of a finite group;
  their behaviour under homomorphisms; cyclic groups.
* `Additive`: sumsets and zero-sum sequences over abelian groups.
* `Transfer`: from a normal subgroup and its quotient to the whole group; insertion of blocks.
* `Frobenius`: the groups `C_M ⋉ C_q` with `q` prime and faithful action.
* `Primary`: filtrations of group algebras, the ordered Davenport constant, Olson's theorem.
* `Metacyclic`: split metacyclic groups, and the main theorems (`Metacyclic/Main.lean`,
  `Metacyclic/OneFaithfulPrime.lean`), with their consequences.

`DEPENDENCIES.md` gives the correspondence with the labels of arXiv:2612.37532v1.
-/

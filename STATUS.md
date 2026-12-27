# Status

Updated 27 December 2026. States: NOT STARTED, STATEMENT DRAFTED, STATEMENT REVIEWED, IN PROGRESS,
COMPILED WITH PLACEHOLDERS, KERNEL VERIFIED, SEMANTICALLY REVIEWED, FULLY VERIFIED, BLOCKED.

KERNEL VERIFIED means: compiled in `Davenport/`, no `sorry`, `#print axioms` gives only `propext`,
`Classical.choice`, `Quot.sound`.

## Closed (KERNEL VERIFIED, semantic review pending)

| Label | Lean | File |
|---|---|---|
| `eq:intro-lower` (general form) | `smallDavenport_add_smallDavenport_quotient_le` | `Transfer/ShortPacking` |
| `eq:cyclic-multiwise`, `𝗌_{≤n}(C_n) = n` | `smallDavenport_of_isCyclic`, `sLE_natCard_of_isCyclic` | `Invariants/Cyclic` |
| `lem:inductive-short-packing` (1)(2)(3) | `hasDisjoint_isBlock_of_sLE`, `sLE_mul_le`, `smallDavenport_le_smallDavenport_quotient` | `Transfer/ShortPacking` |
| `lem:block-insertion` (1)(2) | `block_insertion_subset`, `exists_isProductOne_of_card_le` | `Transfer/BlockInsertion` |
| `prop:kernel-reduction` (general form) | `sLE_le_of_isCyclic_of_quotient`, `hasDisjoint_short_of_sLE_le_add` | `Transfer/KernelReduction` |
| Cauchy–Davenport, `t` sets | `min_card_le_card_prod` | `Additive/CauchyDavenport` |
| `thm:Kneser` and `t`-set form | `kneser_mul_stabilizer`, `kneser_prod_stabilizer` | `Additive/Kneser` |
| `scherk` | `kemperman_scherk` | `Additive/Scherk` |
| `thm:EGZ` | `hasDisjoint_zeroSum_of_card`, `sInv_singleton_mul` | `Additive/ErdosGinzburgZiv` |
| `prop:concentration`, additive part | `exists_coset_of_no_zeroSum` | `Additive/Concentration` |
| `pp:thm:ordinary` | `orderedDavenport_eq_and_smallDavenport_eq` | `Primary/OrderedDavenport` |
| `pre:lem:ranktwo`, upper bounds | `hasDisjoint_zero_sum_rank_two`, `exists_short_zero_sum_rank_two` | `Primary/ElementaryAbelian` |

## In progress (one agent per worktree `../worktrees/NAME`, branch `work/NAME`)

| Worktree | Nucleus | Proves |
|---|---|---|
| `referee` | semantic review of definitions and `Challenge/Main.lean` | report in `Audit/reports/` |
| `phase` | `lem:prefix-sets`, `prop:phase-three-factors` (both committed), `thm:phase-lemma` | `Davenport/Additive/Phase*` |
| `frobenius` | Sections 2.3 and 4 | `Skeleton/FrobeniusTools` |
| `local` | Section 6 without its core | `Skeleton/Moves`, `Skeleton/LocalInput` |
| `core` | `loc:prop:core`, `loc:thm:main` | `Skeleton/LocalCore` |
| `transfer` | `loc:int:transfer`, `pre:lem:colours`, abstract `cl:lem:large-cofactor` | `Skeleton/Transfer` |
| `metacyclic` | types, coordinate subgroups, presentation, `eq:intro-lower` | `Skeleton/Metacyclic` |
| `reductions` | Section 3 in numbers, Section 8, `thm:main` | `Skeleton/Reductions`, `Skeleton/Final` |
| `primary` | `thm:one-faithful-prime`, `cor:short-constants`, `pp:thm:primary` | `Skeleton/Primary` |

Not assigned yet: `prop:concentration` for sequences over `Q` and
`thm:prime-kernel-short-extraction-general` (`Skeleton/Extraction`); it needs `phase` and
`frobenius`.

## How to merge a finished branch

`git merge work/NAME`; move `Wip/P.lean` to `Davenport/P.lean` once the skeletons it imports are
proved, replacing `Skeleton.X` by the real modules; add the module to `Davenport.lean`; delete the
skeleton module when nothing imports it; `lake build`; `#print axioms`.

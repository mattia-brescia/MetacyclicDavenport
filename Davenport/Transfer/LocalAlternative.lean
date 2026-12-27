/-
Copyright (c) 2026 Mattia Brescia. Released under the Apache 2.0 license (see the file LICENSE).
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Frobenius.Defs
public import Davenport.Invariants.Defs
import Davenport.Invariants.Basic
import Davenport.Sequences.Basic
import Davenport.Transfer.ShortPacking

/-!
# From the local alternative to a bound for `𝖽ₖ(G)`

Let `H ≤ K` be normal subgroups of a finite group `G` such that `G/H` is a Frobenius group with
kernel `K/H` of order `q`. The local alternative `LA(A,b)` in `G/H` says that a sequence over `G` of
length `Aq + bM - 1` contains `A + b - 1` disjoint `H`-blocks or `Aq + b - 1` disjoint `K`-blocks.
In both cases the argument of `lem:inductive-short-packing`, part (3), applies, with the bound for
`𝖽ₖ(H)` or with the bound for `𝖽ₖ(K)`. This file proves `loc:int:transfer`.

## Main statements

* `Davenport.HasDisjoint.of_isBlock_of_smallDavenport_lt` : more than `𝖽ₖ(A)` disjoint `A`-blocks
  contain `k` disjoint product-one subsequences.
* `Davenport.smallDavenport_le_of_LA` : `loc:int:transfer`.
-/

@[expose] public section

namespace Davenport

variable {G : Type*} [Group G]

/-- A sequence over `G` which contains more than `𝖽ₖ(A)` pairwise disjoint `A`-blocks contains `k`
pairwise disjoint product-one subsequences. -/
theorem HasDisjoint.of_isBlock_of_smallDavenport_lt {A : Subgroup G} [Finite A] {k r : ℕ}
    {S : Multiset G} (h : HasDisjoint (IsBlock A) r S) (hr : smallDavenport k A < r) :
    HasDisjoint IsProductOne k S :=
  h.of_isBlock fun _ hT => hasDisjoint_of_smallDavenport_lt (hT ▸ hr)

/-- If `K` is the preimage in `G` of a subgroup `N` of `G/H`, disjoint `N`-blocks in the image of
`S` in `G/H` come from disjoint `K`-blocks in `S`. -/
theorem hasDisjoint_map_mk_isBlock_iff (H : Subgroup G) [H.Normal] {N : Subgroup (G ⧸ H)}
    {K : Subgroup G} (hK : N.comap (QuotientGroup.mk' H) = K) {r : ℕ} {S : Multiset G} :
    HasDisjoint (IsBlock N) r (S.map (QuotientGroup.mk' H)) ↔ HasDisjoint (IsBlock K) r S := by
  rw [hasDisjoint_map_iff]
  simp only [← isBlock_comap_iff, hK]

-- The hypothesis `hk` is part of the statement of the paper, but the proof does not need it.
set_option linter.unusedVariables false in
/-- `loc:int:transfer`. Let `H ≤ K` be normal subgroups of `G` such that `G/H` is a Frobenius group
with kernel `K/H` of order `q`. If `𝖽ₖ(H) ≤ A + b - 2`, `𝖽ₖ(K) ≤ Aq + b - 2` and `LA(A,b)` holds in
`G/H`, then `𝖽ₖ(G) ≤ Aq + bM - 2`. -/
theorem smallDavenport_le_of_LA {G : Type*} [Group G] [Finite G] (H K : Subgroup G) [H.Normal]
    [K.Normal] {M q : ℕ} (F : FrobeniusData (G ⧸ H) M q)
    (hK : F.N.comap (QuotientGroup.mk' H) = K) {A b k : ℕ} (hA : 1 ≤ A) (hb : 1 ≤ b) (hk : 1 ≤ k)
    (hM : 0 < M) (hq : 0 < q) (hLA : F.LA A b) (hdH : smallDavenport k H ≤ A + b - 2)
    (hdK : smallDavenport k K ≤ A * q + b - 2) :
    smallDavenport k G ≤ A * q + b * M - 2 := by
  have h1 : 1 ≤ A * q := Nat.mul_pos hA hq
  have h2 : 1 ≤ b * M := Nat.mul_pos hb hM
  refine smallDavenport_le_of_forall fun S hS => ?_
  rcases hLA (S.map (QuotientGroup.mk' H)) (by rw [Multiset.card_map]; omega) with h | h
  · exact ((hasDisjoint_map_mk_iff H).1 h).of_isBlock_of_smallDavenport_lt (by omega)
  · exact ((hasDisjoint_map_mk_isBlock_iff H hK).1 h).of_isBlock_of_smallDavenport_lt (by omega)

end Davenport

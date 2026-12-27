/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Frobenius.Reduced
public import Davenport.Transfer.BlockInsertion
public import Davenport.Transfer.ShortPacking
public import Mathlib

/-!
# Skeleton: transfer through Frobenius quotients (Sections 2.6, 3 and 8)

**Provisional**, see `AGENTS.md`, section "Skeletons". The statements are about arbitrary finite groups
with a Frobenius quotient; metacyclic groups do not appear.
-/

@[expose] public section

namespace Davenport

open scoped Classical in
/-- `pre:lem:colours`. Let `K` be a normal subgroup of `X` such that `X/K` is a Frobenius group
`C_d ⋉ C_q`, and let `L` be the preimage of its kernel. If `S` is `u`-short-free and
`d(𝖽(K) + 1) ≤ u`, then `S` has at most `d𝖽(K) + q(d-1)` terms outside `L`. -/
theorem card_filter_notMem_le {X : Type*} [Group X] [Finite X] (K : Subgroup X) [K.Normal]
    {d q : ℕ} (F : FrobeniusData (X ⧸ K) d q) (hd : 0 < d) (hq : q.Prime) {L : Subgroup X}
    (hL : F.N.comap (QuotientGroup.mk' K) = L) {u : ℕ} {S : Multiset X} (hS : IsShortFree u S)
    (hu : d * (smallDavenport 1 K + 1) ≤ u) :
    (S.filter fun g => g ∉ L).card ≤ d * smallDavenport 1 K + q * (d - 1) := sorry

/-- `loc:int:transfer`. Let `H ≤ K` be normal subgroups of `G` such that `G/H` is a Frobenius group
with kernel `K/H` of order `q`. If `𝖽ₖ(H) ≤ A + b - 2`, `𝖽ₖ(K) ≤ Aq + b - 2` and `LA(A,b)` holds in
`G/H`, then `𝖽ₖ(G) ≤ Aq + bM - 2`. -/
theorem smallDavenport_le_of_LA {G : Type*} [Group G] [Finite G] (H K : Subgroup G) [H.Normal]
    [K.Normal] {M q : ℕ} (F : FrobeniusData (G ⧸ H) M q)
    (hK : F.N.comap (QuotientGroup.mk' H) = K) {A b k : ℕ} (hA : 1 ≤ A) (hb : 1 ≤ b) (hk : 1 ≤ k)
    (hM : 0 < M) (hq : 0 < q) (hLA : F.LA A b) (hdH : smallDavenport k H ≤ A + b - 2)
    (hdK : smallDavenport k K ≤ A * q + b - 2) :
    smallDavenport k G ≤ A * q + b * M - 2 := sorry

/-- The group-theoretic content of `cl:lem:large-cofactor`. Let `Z ≤ L` and `W` be normal subgroups
of `G`, where `Z` has prime order `p` and centralizer `L` and `G/W` is a Frobenius group `C_d ⋉ C_p`
with kernel `L/W`. Assume that `𝖽(W) ≤ A + b - 2`, `𝖽ⱼ(L) ≤ jpA + b - 2` and
`𝖽ⱼ(L/Z) ≤ jA + b - 2` for every `j ≥ 1`, where `b < A` and `p < A`. If `p ≥ 4d + 1`, then
`𝖽ₖ(G) ≤ kpA + db - 2` for every `k ≥ 1`. -/
theorem smallDavenport_le_of_large_cofactor {G : Type*} [Group G] [Finite G] (Z W L : Subgroup G)
    [Z.Normal] [W.Normal] [L.Normal] {p d A b : ℕ} (hp : p.Prime) (hd : 2 ≤ d)
    (hpd : 4 * d + 1 ≤ p) (hb : 1 ≤ b) (hbA : b < A) (hpA : p < A) (hZ : Nat.card Z = p)
    (hZL : Subgroup.centralizer (Z : Set G) = L) (F : FrobeniusData (G ⧸ W) d p)
    (hF : F.N.comap (QuotientGroup.mk' W) = L) (hdW : smallDavenport 1 W ≤ A + b - 2)
    (hdL : ∀ j, 1 ≤ j → smallDavenport j L ≤ j * (p * A) + b - 2)
    (hdJ : ∀ j, 1 ≤ j → smallDavenport j (L ⧸ Z.subgroupOf L) ≤ j * A + b - 2) {k : ℕ}
    (hk : 1 ≤ k) : smallDavenport k G ≤ k * (p * A) + d * b - 2 := sorry

end Davenport

/-
Copyright (c) 2026 Mattia Brescia. Released under the Apache 2.0 license (see the file LICENSE).
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Frobenius.Defs
public import Davenport.Invariants.Defs
public import Davenport.Sequences.Basic
public import Davenport.Sequences.PartialProducts
import Davenport.Invariants.Basic
import Davenport.Transfer.BlockInsertion
import Davenport.Transfer.Colours
import Davenport.Transfer.LocalAlternative
import Davenport.Transfer.ShortPacking
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Torsor.Defs
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Frobenius quotients with a large cofactor

Let `Z` and `W` be normal subgroups of a finite group `G`, where `Z` has prime order `p`, and let
`L = C_G(Z)`. Suppose that `G/W` is a Frobenius group `C_d ⋉ C_p` with kernel `L/W`. In
`cl:lem:large-cofactor` the group `G` is split metacyclic, `n = pA`, `m = db`, `Z = U_p` and
`J = L/Z`; the proof uses only the bounds for the Davenport constants of `W`, `L` and `L/Z` given by
`cl:lem:centralizer`, and this file contains it for an arbitrary finite group `G` with these
properties: if `p ≥ 4d + 1`, then `𝖽ₖ(G) ≤ kpA + db - 2`.

Let `S` be a sequence of length `kpA + db - 1`, and write `S = E · R`, where `E` consists of the
terms outside `L` and `R` of the terms in `L`.

* If `|E| ≤ db`, the terms of `E` are arranged in `⌊|E|/d⌋` disjoint `L`-blocks, and the bound for
  `𝖽ₖ(L)` gives `k` disjoint product-one subsequences.
* If `|E| > db`, there is a product-one subsequence of length at most `pA`. First, `pre:lem:colours`
  gives a lower bound for `|R|`. Let `u = min(⌊|E|/d⌋, A + b - 1)` and `v = A + b - 1 - u`. Then `u`
  disjoint `L`-blocks in `E` and a suitable subsequence `V` of `R` of length `v`, which contains no
  `Z`-block, give a `Z`-block `T` with a term outside `L`, since `𝖽(L/Z) < u + v`. The remaining
  terms of `R` contain `t = (p - 1)/2` disjoint `Z`-blocks, and `T` can be completed to a
  product-one sequence with some of them, by `lem:block-insertion`, part (2).

The bound for `𝖽ₖ(G)` follows by induction on `k`.

With respect to the paper there are three small simplifications. The induction starts from `k = 0`.
All the terms of `V`, not only those of `T`, are removed from `R` before the `Z`-blocks are
extracted. The estimate `|Ω(Wᵢ)Ω(T)⁻¹| ≥ 2` is proved directly, without `|Ω(Wᵢ)| = 1`. For this
estimate the first term of `T` must be a *proper* partial product: `|T| ≥ 2`, because a term outside
`L` is not in `Z`.

## Main statements

* `Davenport.exists_card_eq_forall_not_isBlock` : the choice of `V`.
* `Davenport.exists_isBlock_exists_notMem` : the choice of `T`.
* `Davenport.exists_isProductOne_add_of_notMem_centralizer` : the completion of `T`.
* `Davenport.hasDisjoint_of_card_notMem_le`, `Davenport.not_isShortFree_of_lt_card_notMem` : the two
  cases of the proof.
* `Davenport.smallDavenport_le_of_large_cofactor` : the group-theoretic content of
  `cl:lem:large-cofactor`.
-/

@[expose] public section

open scoped Pointwise

namespace Davenport

/-! ### Extraction of disjoint subsequences -/

section Extraction

variable {α : Type*}

/-- *Greedy extraction inside a given sequence.* If every subsequence of `S` of length at least `n`
has a subsequence of length at most `ℓ` satisfying `P` and `|S| ≥ n + (r - 1)ℓ`, then `S` has `r`
disjoint ones. -/
theorem hasDisjoint_of_forall_le_exists {P : Multiset α → Prop} {n ℓ : ℕ} {S : Multiset α}
    (h : ∀ U ≤ S, n ≤ U.card → ∃ T ≤ U, P T ∧ T.card ≤ ℓ) (r : ℕ)
    (hS : n + (r - 1) * ℓ ≤ S.card) : HasDisjoint (fun T => P T ∧ T.card ≤ ℓ) r S := by
  induction r generalizing S with
  | zero => exact hasDisjoint_zero
  | succ r ih =>
    rw [Nat.add_sub_cancel] at hS
    obtain ⟨T, hTS, hT⟩ := h S le_rfl (le_trans (Nat.le_add_right _ _) hS)
    obtain ⟨U, rfl⟩ := Multiset.le_iff_exists_add.1 hTS
    refine hasDisjoint_succ.2 ⟨T, U, rfl, hT, ?_⟩
    rcases r with _ | r
    · exact hasDisjoint_zero
    · refine ih (fun V hV => h V (hV.trans (Multiset.le_add_left U T))) ?_
      rw [Multiset.card_add] at hS
      have h1 : (r + 1) * ℓ = r * ℓ + ℓ := by ring
      have h2 := hT.2
      rw [Nat.add_sub_cancel]
      omega

/-- The concatenation of `|F|` sequences of length at most `ℓ` has length at most `|F|ℓ`. -/
theorem card_sum_le_card_mul {F : Multiset (Multiset α)} {ℓ : ℕ} (h : ∀ B ∈ F, B.card ≤ ℓ) :
    F.sum.card ≤ F.card * ℓ := by
  rw [← Multiset.cardHom_apply, map_multiset_sum]
  simpa using Multiset.sum_le_card_nsmul (F.map Multiset.card) ℓ (by simpa using h)

end Extraction

/-! ### Blocks for a subgroup `Z` and for a subgroup `L` -/

section Blocks

variable {G : Type*} [Group G]

/-- If `S` does not contain `k + 1` disjoint product-one subsequences and `|S| > 𝖽ₖ(G) + u`, then
`S` is `u`-short-free. -/
theorem isShortFree_of_not_hasDisjoint [Finite G] {k u : ℕ} {S : Multiset G}
    (hS : ¬ HasDisjoint IsProductOne (k + 1) S) (h : smallDavenport k G + u < S.card) :
    IsShortFree u S := by
  rintro ⟨T, hTS, hT, hcard⟩
  obtain ⟨U, rfl⟩ := Multiset.le_iff_exists_add.1 hTS
  rw [Multiset.card_add] at h
  exact hS (hasDisjoint_succ.2 ⟨T, U, rfl, hT, hasDisjoint_of_smallDavenport_lt (by omega)⟩)

/-- The terms in `L` of a sequence are `L`-blocks of length `1`. -/
theorem isBlock_of_mem_map_singleton {L : Subgroup G} {R : Multiset G} (hR : ∀ g ∈ R, g ∈ L)
    {B : Multiset G} (hB : B ∈ R.map fun g => {g}) : IsBlock L B := by
  obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.1 hB
  exact ⟨Multiset.singleton_ne_zero g, g, by simp, hR g hg⟩

/-- A sequence `R` of terms in `L` contains `|R|` disjoint `L`-blocks. -/
theorem hasDisjoint_isBlock_card {L : Subgroup G} {R : Multiset G} (hR : ∀ g ∈ R, g ∈ L) :
    HasDisjoint (IsBlock L) R.card R :=
  ⟨R.map fun g => {g}, Multiset.card_map _ _, fun _ hB => isBlock_of_mem_map_singleton hR hB,
    (Multiset.sum_map_singleton R).le⟩

/-- Let `E` be a sequence of `L`-blocks and choose a product in `L` of each of them. If the sequence
of these products is a block for the subgroup `Z ∩ L` of `L`, the union of the blocks is a
`Z`-block. -/
theorem isBlock_sum_of_isBlock_map_blockProd {Z L : Subgroup G} {E : Multiset (Multiset G)}
    (hE : ∀ B ∈ E, IsBlock L B) (h : IsBlock (Z.subgroupOf L) (E.map (blockProd L))) :
    IsBlock Z E.sum := by
  obtain ⟨h0, a, ha, haZ⟩ := h
  refine ⟨?_, a, ?_, Subgroup.mem_subgroupOf.1 haZ⟩
  · obtain ⟨B, hB⟩ := Multiset.exists_mem_of_ne_zero (s := E) (by simpa using h0)
    exact fun h1 => (hE B hB).ne_zero (Multiset.sum_eq_zero_iff.1 h1 B hB)
  · have h1 := map_mem_prodSet_map L.subtype ha
    rw [Multiset.map_map] at h1
    have h2 := prodSet_map_subset_prodSet_sum (F := E) (a := fun B => (blockProd L B : G))
      (B := id) (fun B hB => (hE B hB).blockProd_mem) h1
    rwa [Multiset.map_id] at h2

/-- A sequence of more than `𝖽ⱼ(L/Z)` disjoint `L`-blocks contains `j` disjoint subsequences, the
union of each of which is a `Z`-block. -/
theorem hasDisjoint_isBlock_sum_of_smallDavenport_lt {Z L : Subgroup G} [(Z.subgroupOf L).Normal]
    [Finite L] {j : ℕ} {E : Multiset (Multiset G)} (hE : ∀ B ∈ E, IsBlock L B)
    (h : smallDavenport j (L ⧸ Z.subgroupOf L) < E.card) :
    HasDisjoint (fun E' => IsBlock Z E'.sum) j E := by
  have h1 : HasDisjoint IsProductOne j
      ((E.map (blockProd L)).map (QuotientGroup.mk' (Z.subgroupOf L))) :=
    hasDisjoint_of_smallDavenport_lt (by rwa [Multiset.card_map, Multiset.card_map])
  rw [hasDisjoint_map_mk_iff, hasDisjoint_map_iff] at h1
  exact h1.mono fun E' hE' hb =>
    isBlock_sum_of_isBlock_map_blockProd (fun B hB => hE B (Multiset.mem_of_le hE' hB)) hb

/-- A sequence of more than `𝖽ⱼ(L/Z)` terms in `L` contains `j` disjoint `Z`-blocks. -/
theorem hasDisjoint_isBlock_of_smallDavenport_lt {Z L : Subgroup G} [(Z.subgroupOf L).Normal]
    [Finite L] {j : ℕ} {R : Multiset G} (hR : ∀ g ∈ R, g ∈ L)
    (h : smallDavenport j (L ⧸ Z.subgroupOf L) < R.card) : HasDisjoint (IsBlock Z) j R := by
  have h1 := hasDisjoint_isBlock_sum_of_smallDavenport_lt (Z := Z) (L := L) (j := j)
    (E := R.map fun g => {g}) (fun B hB => isBlock_of_mem_map_singleton hR hB)
    (by rwa [Multiset.card_map])
  have h2 := h1.sum_map (B := id) (Q := IsBlock Z) fun E _ hE => by rwa [Multiset.map_id]
  rwa [Multiset.map_id, Multiset.sum_map_singleton] at h2

/-- Let `Z` be a finite subgroup and let `R` be an `n`-short-free sequence of length at least
`|Z|v`, where `|Z|v ≤ n`. Then `R` has a subsequence of length `v` which contains no `Z`-block. -/
theorem exists_card_eq_forall_not_isBlock {Z : Subgroup G} [Finite Z] {n v : ℕ} {R : Multiset G}
    (hR : IsShortFree n R) (hvn : Nat.card Z * v ≤ n) (hvR : Nat.card Z * v ≤ R.card) :
    ∃ V ≤ R, V.card = v ∧ ∀ T ≤ V, ¬ IsBlock Z T := by
  by_contra hcon
  push Not at hcon
  have h1 : HasDisjoint (fun B => IsBlock Z B ∧ B.card ≤ v) (Nat.card Z) R := by
    refine hasDisjoint_of_forall_le_exists (n := v) (fun U hU hUv => ?_) _ ?_
    · obtain ⟨V, hVU, hV⟩ := exists_le_card_eq hUv
      obtain ⟨T, hTV, hT⟩ := hcon V (hVU.trans hU) hV
      exact ⟨T, hTV.trans hVU, hT, hV ▸ Multiset.card_le_card hTV⟩
    · obtain ⟨z, hz⟩ : ∃ z, Nat.card Z = z + 1 := Nat.exists_eq_add_one.2 Nat.card_pos
      rw [hz] at hvR ⊢
      rw [Nat.add_sub_cancel]
      linarith
  obtain ⟨T, hTR, hT, hTcard⟩ := hasDisjoint_one.1 <|
    h1.of_blocks_card_le (j := 1) (ℓ' := Nat.card Z) fun T hT =>
      hasDisjoint_one.2 (exists_isProductOne_le_of_card_le hT.ge)
  exact hR ⟨T, hTR, hT, hTcard.trans (by rwa [mul_comm])⟩

/-- Let `E` be a sequence of terms outside `L` which contains `u` disjoint `L`-blocks of length at
most `d`, and let `V` be a sequence of terms in `L` which contains no `Z`-block. If
`u + |V| > 𝖽(L/Z)`, then `E · V` contains a `Z`-block `T` with a term outside `L` and with
`|T| ≤ du + |V|`. -/
theorem exists_isBlock_exists_notMem {Z L : Subgroup G} [(Z.subgroupOf L).Normal] [Finite L]
    {d u : ℕ} {E V : Multiset G} (hE : ∀ g ∈ E, g ∉ L)
    (hEu : HasDisjoint (fun B => IsBlock L B ∧ B.card ≤ d) u E) (hV : ∀ g ∈ V, g ∈ L)
    (hVZ : ∀ T ≤ V, ¬ IsBlock Z T)
    (h : smallDavenport 1 (L ⧸ Z.subgroupOf L) < u + V.card) :
    ∃ T ≤ E + V, IsBlock Z T ∧ (∃ g ∈ T, g ∉ L) ∧ T.card ≤ d * u + V.card := by
  classical
  obtain ⟨D, rfl, hD, hDE⟩ := hEu
  -- the blocks of `D` and the terms of `V` give a sequence of length `u + |V|` over `L`
  have h1 : ∀ B ∈ D + V.map (fun g => {g}), IsBlock L B := fun B hB =>
    (Multiset.mem_add.1 hB).elim (fun h => (hD B h).1) (isBlock_of_mem_map_singleton hV)
  obtain ⟨D', hD', hT⟩ := hasDisjoint_one.1 <|
    hasDisjoint_isBlock_sum_of_smallDavenport_lt (Z := Z) (j := 1) h1
      (by rwa [Multiset.card_add, Multiset.card_map])
  have h2 : D'.sum ≤ D.sum + V := by
    obtain ⟨D'', hD''⟩ := Multiset.le_iff_exists_add.1 hD'
    have h3 := congrArg Multiset.sum hD''
    rw [Multiset.sum_add, Multiset.sum_map_singleton, Multiset.sum_add] at h3
    rw [h3]
    exact Multiset.le_add_right _ _
  refine ⟨D'.sum, h2.trans (add_le_add hDE le_rfl), hT, ?_, ?_⟩
  · -- otherwise `T` would be contained in `V`
    by_contra hcon
    push Not at hcon
    have h3 : D'.sum ≤ (D.sum + V).filter (· ∈ L) := Multiset.le_filter.2 ⟨h2, hcon⟩
    rw [Multiset.filter_add, Multiset.filter_eq_nil.2 fun a ha => hE a (Multiset.mem_of_le hDE ha),
      zero_add, Multiset.filter_eq_self.2 hV] at h3
    exact hVZ _ h3 hT
  · calc D'.sum.card ≤ (D.sum + V).card := Multiset.card_le_card h2
      _ = D.sum.card + V.card := Multiset.card_add _ _
      _ ≤ D.card * d + V.card :=
          Nat.add_le_add_right (card_sum_le_card_mul fun B hB => (hD B hB).2) _
      _ = d * D.card + V.card := by rw [mul_comm]

end Blocks

/-! ### Completion of a block with a term which acts non-trivially -/

section Completion

variable {G : Type*} [Group G] {Z : Subgroup G} [Z.Normal]

/-- A `Z`-block which contains the term `g` has an ordering with first term `g` and with product in
`Z`, obtained by a cyclic permutation. -/
theorem IsBlock.exists_list_cons {T : Multiset G} (hT : IsBlock Z T) {g : G} (hg : g ∈ T) :
    ∃ l : List G, ((g :: l : List G) : Multiset G) = T ∧ (g :: l).prod ∈ Z := by
  obtain ⟨-, a, ⟨l, rfl, rfl⟩, ha⟩ := hT
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem (Multiset.mem_coe.1 hg)
  refine ⟨l₂ ++ l₁, Multiset.coe_eq_coe.2 (List.perm_append_comm (l₁ := g :: l₂)), ?_⟩
  have h : (g :: (l₂ ++ l₁)).prod = l₁.prod⁻¹ * (l₁ ++ g :: l₂).prod * l₁.prod⁻¹⁻¹ := by
    simp only [List.prod_cons, List.prod_append]
    group
  rw [h]
  exact (inferInstance : Z.Normal).conj_mem _ ha _

/-- If the first term `g` of the ordered sequence `Y = g :: l`, where `l ≠ []`, does not centralize
`Z`, then `|Ω(W)Ω(Y)⁻¹| ≥ 2` for every ordered sequence `W`. -/
theorem two_le_ncard_inv_Omega_mul_Omega [Finite Z] {g : G} {l : List G} (hl : l ≠ [])
    (hg : g ∉ Subgroup.centralizer (Z : Set G)) (W : List G) :
    2 ≤ ((Omega Z (g :: l))⁻¹ * Omega Z W).ncard := by
  have h1 : (MulAut.conjNormal g : MulAut Z) ≠ 1 := by
    intro h
    refine hg (Subgroup.mem_centralizer_iff.2 fun z hz => ?_)
    have h2 := congrArg (fun φ : MulAut Z => ((φ ⟨z, hz⟩ : Z) : G)) h
    simp only [MulAut.conjNormal_apply, MulAut.one_apply] at h2
    rw [mul_inv_eq_iff_eq_mul] at h2
    exact h2.symm
  rw [← Set.ncard_pair h1]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro φ (rfl | rfl)
  · exact mem_inv_Omega_mul_Omega.2 ⟨[g], [], by simp [List.dropLast_cons_of_ne_nil hl],
      List.nil_prefix, by simp⟩
  · exact mem_inv_Omega_mul_Omega.2 ⟨[], [], List.nil_prefix, List.nil_prefix, by simp⟩

/-- Let `Z` be a normal subgroup of prime order `p`, let `T` be a `Z`-block which contains a term
outside `C_G(Z)`, and let `W₁, …, W_t` be disjoint `Z`-blocks, none of which is product-one. If
`2t ≥ p - 1`, the union of `T` and of some of the `Wᵢ` is product-one. -/
theorem exists_isProductOne_add_of_notMem_centralizer (hZ : (Nat.card Z).Prime) {t : ℕ}
    (ht : Nat.card Z - 1 ≤ 2 * t) {T R : Multiset G} (hT : IsBlock Z T) {g : G} (hgT : g ∈ T)
    (hg : g ∉ Subgroup.centralizer (Z : Set G))
    (hR : HasDisjoint (fun B => IsBlock Z B ∧ ¬ IsProductOne B) t R) :
    ∃ U ≤ R, IsProductOne (T + U) := by
  have : Fact (Nat.card Z).Prime := ⟨hZ⟩
  have : Finite Z := Nat.finite_of_card_ne_zero hZ.ne_zero
  have : IsCyclic Z := isCyclic_of_prime_card (p := Nat.card Z) rfl
  obtain ⟨l, rfl, hl⟩ := hT.exists_list_cons hgT
  have hl0 : l ≠ [] := by
    rintro rfl
    exact hg (Subgroup.le_centralizer Z (by simpa using hl))
  obtain ⟨B, hB, hsum⟩ := hasDisjoint_iff_exists_fin.1 hR
  have h1 : ∀ i, ∃ W : List G, (W : Multiset G) = B i ∧ W.prod ∈ Z := fun i => by
    obtain ⟨-, a, ⟨W, hW, rfl⟩, ha⟩ := (hB i).1
    exact ⟨W, hW, ha⟩
  choose W hW hWZ using h1
  -- the product of each block is different from `1`
  have h2 : ∀ i ∈ (Finset.univ : Finset (Fin t)), (⟨(W i).prod, hWZ i⟩ : Z) ≠ 1 := fun i _ h =>
    (hB i).2 ⟨(hB i).1.ne_zero, W i, hW i, congrArg Subtype.val h⟩
  have h3 : Nat.card Z - 1 ≤ ∑ i, ((Omega Z (g :: l))⁻¹ * Omega Z (W i)).ncard :=
    calc Nat.card Z - 1 ≤ 2 * t := ht
      _ = ∑ _i : Fin t, 2 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i _ => two_le_ncard_inv_Omega_mul_Omega hl0 hg (W i)
  obtain ⟨I, -, hI⟩ := exists_isProductOne_of_card_le hZ Finset.univ (Z := g :: l) (W := W)
    (u := ⟨_, hl⟩) (List.cons_ne_nil g l) rfl (fun i _ => rfl) h2 h3
  refine ⟨∑ i ∈ I, (W i : Multiset G), ?_, hI⟩
  calc ∑ i ∈ I, (W i : Multiset G) ≤ ∑ i, (W i : Multiset G) :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ I)
    _ = ∑ i, B i := Finset.sum_congr rfl fun i _ => hW i
    _ ≤ R := hsum

end Completion

/-! ### Numerical inequalities

In the following lemmas `e` and `s` are the numbers of terms of a sequence of length
`kpA + db - 1` outside `L` and in `L`, `w` is `𝖽(W)`, and `p = 2t + 1`. -/

namespace LargeCofactor

variable {p d t A b k e s : ℕ}

/-- If `e ≤ db`, replacing the `e` terms outside `L` by `⌊e/d⌋` blocks leaves at least `kpA + b - 1`
terms. -/
theorem add_lt_div_add {n : ℕ} (hd : 0 < d) (hb : 1 ≤ b) (he : e ≤ d * b)
    (h : e + s = n + d * b - 1) : n + b < e / d + s + 2 := by
  have h1 := Nat.div_add_mod e d
  have h2 := Nat.mod_lt e hd
  have h0 : 1 ≤ d * b := Nat.mul_pos hd hb
  have h3 : e + b ≤ d * b + e / d := by
    rcases le_or_gt b (e / d) with hw | hw
    · omega
    · obtain ⟨c, hc⟩ : ∃ c, b = e / d + 1 + c := ⟨b - (e / d + 1), by omega⟩
      have h4 : c ≤ d * c := Nat.le_mul_of_pos_left c hd
      have h5 : d * b = d * (e / d) + d + d * c := by
        conv_lhs => rw [hc]
        ring
      omega
  omega

/-- `d(𝖽(W) + 1) ≤ pA`. -/
theorem mul_add_one_le {w : ℕ} (hpd : 4 * d + 1 ≤ p) (hb : 1 ≤ b) (hbA : b < A)
    (hw : w ≤ A + b - 2) : d * (w + 1) ≤ p * A :=
  calc d * (w + 1) ≤ d * (2 * A) := Nat.mul_le_mul_left d (by omega)
    _ = 2 * d * A := by ring
    _ ≤ p * A := Nat.mul_le_mul_right A (by omega)

/-- The lower bound for the number `s` of the terms in `L`. -/
theorem lt_card {w : ℕ} (hp : p = 2 * t + 1) (hdt : 2 * d ≤ t) (hd : 1 ≤ d) (hb : 1 ≤ b)
    (hbA : b < A) (hpA : p < A) (hw : w ≤ A + b - 2) (he : e ≤ d * w + p * (d - 1)) (hk : 1 ≤ k)
    (h : e + s = k * (p * A) + d * b - 1) : t * A + b - 1 + (A - 1) < s := by
  have h1 : d * w + 2 * d ≤ d * A + d * b := by
    calc d * w + 2 * d = d * (w + 2) := by ring
      _ ≤ d * (A + b) := Nat.mul_le_mul_left d (by omega)
      _ = d * A + d * b := by ring
  have h2 : p * (d - 1) + A ≤ d * A := by
    obtain ⟨c, rfl⟩ : ∃ c, d = c + 1 := ⟨d - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    calc p * c + A ≤ A * c + A := Nat.add_le_add_right (Nat.mul_le_mul_right c hpA.le) A
      _ = (c + 1) * A := by ring
  have h3 : p * A ≤ k * (p * A) := Nat.le_mul_of_pos_left _ hk
  have h4 : p * A = 2 * (t * A) + A := by rw [hp]; ring
  have h5 : 2 * (d * A) ≤ t * A := by
    calc 2 * (d * A) = 2 * d * A := by ring
      _ ≤ t * A := Nat.mul_le_mul_right A hdt
  omega

/-- If `u = min(⌊e/d⌋, A + b - 1)` and `u + v = A + b - 1`, the terms in `L` are at least `pv`. -/
theorem mul_le_card {u v : ℕ} (hdp : d ≤ p) (hd : 0 < d) (hbu : b ≤ u)
    (hu : u = min (e / d) (A + b - 1)) (huv : u + v = A + b - 1) (hk : 1 ≤ k)
    (h : e + s = k * (p * A) + d * b - 1) : p * v ≤ s := by
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · simp
  · have h1 : e < d * (u + 1) := by
      have : u = e / d := by omega
      rw [this]
      exact Nat.lt_mul_div_succ e hd
    obtain ⟨c, hc⟩ : ∃ c, A = v + c := ⟨A - v, by omega⟩
    have h2 : d * (u + 1) = d * c + d * b := by
      rw [show u + 1 = c + b by omega]
      ring
    have h3 : p * A ≤ k * (p * A) := Nat.le_mul_of_pos_left _ hk
    have h4 : p * A = p * v + p * c := by rw [hc]; ring
    have h5 : d * c ≤ p * c := Nat.mul_le_mul_right c hdp
    omega

/-- The total length of the blocks used in the completion is at most `pA`. -/
theorem total_length_le {u v : ℕ} (hp : p = 2 * t + 1) (hdt : 2 * d ≤ t) (hd : 1 ≤ d)
    (hb : 1 ≤ b) (hbA : b < A) (huv : u + v = A + b - 1) :
    d * u + v + (t * A + b - 1) ≤ p * A := by
  have h1 : d * u + v ≤ t * A := by
    calc d * u + v ≤ d * u + d * v := Nat.add_le_add_left (Nat.le_mul_of_pos_left v hd) _
      _ = d * (u + v) := by ring
      _ ≤ d * (2 * A) := Nat.mul_le_mul_left d (by omega)
      _ = 2 * d * A := by ring
      _ ≤ t * A := Nat.mul_le_mul_right A hdt
  have h2 : p * A = 2 * (t * A) + A := by rw [hp]; ring
  omega

end LargeCofactor

/-! ### The two cases of the proof -/

section Cases

variable {G : Type*} [Group G]

/-- If `G/W` is a Frobenius group `C_d ⋉ C_q` and `L` is the preimage of its kernel, every sequence
`S` over `G` contains `⌊|S|/d⌋` disjoint `L`-blocks of length at most `d`. -/
theorem FrobeniusData.hasDisjoint_isBlock_comap {W L : Subgroup G} [W.Normal] {d q : ℕ}
    (F : FrobeniusData (G ⧸ W) d q) (hF : F.N.comap (QuotientGroup.mk' W) = L) (hd : 0 < d)
    (S : Multiset G) : HasDisjoint (fun B => IsBlock L B ∧ B.card ≤ d) (S.card / d) S := by
  have : NeZero d := ⟨hd.ne'⟩
  have h := hasDisjoint_isBlock_ker_of_forall_mem (F.cls.comp (QuotientGroup.mk' W)) ⊤ (S := S)
    fun _ _ => Subgroup.mem_top _
  have hcard : Nat.card (⊤ : Subgroup (Multiplicative (ZMod d))) = d := by
    rw [Subgroup.card_top, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  rwa [hcard, ← MonoidHom.comap_ker, hF] at h

/-- The case of `cl:lem:large-cofactor` in which at most `db` terms lie outside `L`. Here `n` is
`kpA`, and `E` and `R` consist of the terms outside `L` and of the terms in `L`. -/
theorem hasDisjoint_of_card_notMem_le [Finite G] {W L : Subgroup G} [W.Normal] {d q b k n : ℕ}
    (F : FrobeniusData (G ⧸ W) d q) (hF : F.N.comap (QuotientGroup.mk' W) = L) (hd : 0 < d)
    (hb : 1 ≤ b) (hn : 1 ≤ n) (hdL : smallDavenport k L ≤ n + b - 2) {E R : Multiset G}
    (hR : ∀ g ∈ R, g ∈ L) (hcard : E.card + R.card = n + d * b - 1) (he : E.card ≤ d * b) :
    HasDisjoint IsProductOne k (E + R) := by
  have h1 : HasDisjoint (IsBlock L) (E.card / d + R.card) (E + R) :=
    ((F.hasDisjoint_isBlock_comap hF hd E).mono fun _ _ hB => hB.1).add
      (hasDisjoint_isBlock_card hR)
  refine h1.of_isBlock_of_smallDavenport_lt ?_
  have := LargeCofactor.add_lt_div_add hd hb he hcard
  omega

/-- The case of `cl:lem:large-cofactor` in which more than `db` terms lie outside `L`: a sequence
`E · R` of length `kpA + db - 1`, where `E` consists of the terms outside `L` and `R` of the terms
in `L`, contains a product-one subsequence of length at most `pA`. -/
theorem not_isShortFree_of_lt_card_notMem [Finite G] {Z W L : Subgroup G} [Z.Normal] [W.Normal]
    {p d A b : ℕ} (hp : p.Prime) (hd : 2 ≤ d) (hpd : 4 * d + 1 ≤ p) (hb : 1 ≤ b) (hbA : b < A)
    (hpA : p < A) (hZ : Nat.card Z = p) (hZL : Subgroup.centralizer (Z : Set G) = L)
    (F : FrobeniusData (G ⧸ W) d p) (hF : F.N.comap (QuotientGroup.mk' W) = L)
    (hdW : smallDavenport 1 W ≤ A + b - 2)
    (hdJ : ∀ j, 1 ≤ j → smallDavenport j (L ⧸ Z.subgroupOf L) ≤ j * A + b - 2) {k : ℕ}
    (hk : 1 ≤ k) {E R : Multiset G} (hE : ∀ g ∈ E, g ∉ L) (hR : ∀ g ∈ R, g ∈ L)
    (hcard : E.card + R.card = k * (p * A) + d * b - 1) (he : d * b < E.card) :
    ¬ IsShortFree (p * A) (E + R) := by
  classical
  intro hS
  obtain ⟨t, ht⟩ : ∃ t, p = 2 * t + 1 := hp.eq_two_or_odd'.resolve_left (by omega)
  -- the number of terms in `L`
  have hs : t * A + b - 1 + (A - 1) < R.card := by
    refine LargeCofactor.lt_card ht (by omega) (by omega) hb hbA hpA hdW ?_ hk hcard
    have h1 := card_filter_notMem_le W F (by omega) hp hF hS
      (LargeCofactor.mul_add_one_le hpd hb hbA hdW)
    rwa [Multiset.filter_add, Multiset.filter_eq_self.2 hE,
      Multiset.filter_eq_nil.2 fun a ha => not_not.2 (hR a ha), add_zero] at h1
  -- `u` disjoint `L`-blocks outside `L`, and `v` terms in `L` without `Z`-blocks
  obtain ⟨u, hu⟩ : ∃ u, u = min (E.card / d) (A + b - 1) := ⟨_, rfl⟩
  obtain ⟨v, huv⟩ : ∃ v, u + v = A + b - 1 := ⟨A + b - 1 - u, by omega⟩
  have hbu : b ≤ u := by
    have h1 : b ≤ E.card / d := (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; exact he.le)
    omega
  have hEu : HasDisjoint (fun B => IsBlock L B ∧ B.card ≤ d) u E :=
    (F.hasDisjoint_isBlock_comap hF (by omega) E).mono_num (by omega)
  have hRS : R ≤ E + R := Multiset.le_add_left R E
  have : Finite Z := Finite.of_injective _ Z.subtype_injective
  obtain ⟨V, hVR, hVcard, hVZ⟩ := exists_card_eq_forall_not_isBlock (Z := Z) (n := p * A) (v := v)
    (R := R) (fun ⟨T, hTR, hT⟩ => hS ⟨T, hTR.trans hRS, hT⟩)
    (by rw [hZ]; exact Nat.mul_le_mul_left p (by omega))
    (by rw [hZ]; exact LargeCofactor.mul_le_card (by omega) (by omega) hbu hu huv hk hcard)
  -- a `Z`-block with a term outside `L`
  obtain ⟨T, hTEV, hT, ⟨g, hgT, hgL⟩, hTcard⟩ := exists_isBlock_exists_notMem hE hEu
    (fun g hg => hR g (Multiset.mem_of_le hVR hg)) hVZ
    (by have := hdJ 1 le_rfl; omega)
  -- `t` disjoint `Z`-blocks in the remaining terms of `L`
  obtain ⟨R₀, rfl⟩ := Multiset.le_iff_exists_add.1 hVR
  rw [Multiset.card_add] at hs
  obtain ⟨R₁, hR₁, hR₁card⟩ := exists_le_card_eq (S := R₀) (n := t * A + b - 1) (by omega)
  have hlen := LargeCofactor.total_length_le (d := d) ht (by omega) (by omega) hb hbA huv
  have hR₁S : R₁ ≤ E + (V + R₀) := (hR₁.trans (Multiset.le_add_left R₀ V)).trans hRS
  have hblocks : HasDisjoint (fun B => IsBlock Z B ∧ ¬ IsProductOne B) t R₁ := by
    refine HasDisjoint.mono (P := IsBlock Z) ?_ fun B hB hBZ => ⟨hBZ, fun hB1 => hS ?_⟩
    · refine hasDisjoint_isBlock_of_smallDavenport_lt (L := L)
        (fun g hg => hR g (Multiset.mem_add.2 (Or.inr (Multiset.mem_of_le hR₁ hg)))) ?_
      have h1 := hdJ t (by omega)
      have h2 : 0 < t * A := Nat.mul_pos (by omega) (by omega)
      omega
    · have h1 := Multiset.card_le_card hB
      exact ⟨B, hB.trans hR₁S, hB1, by omega⟩
  -- completion
  obtain ⟨U, hU, hTU⟩ := exists_isProductOne_add_of_notMem_centralizer (t := t) (by rwa [hZ])
    (by omega) hT hgT (by rwa [hZL]) hblocks
  refine hS ⟨T + U, ?_, hTU, ?_⟩
  · rw [← add_assoc]
    exact add_le_add hTEV (hU.trans hR₁)
  · have h1 := Multiset.card_le_card hU
    rw [Multiset.card_add]
    omega

-- The hypothesis `hk` is part of the statement of the paper, but the induction starts from `k = 0`.
set_option linter.unusedVariables false in
/-- The group-theoretic content of `cl:lem:large-cofactor`. Let `Z ≤ L` and `W` be normal subgroups
of `G`, where `Z` has prime order `p` and centralizer `L` and `G/W` is a Frobenius group `C_d ⋉ C_p`
with kernel `L/W`. Assume that `𝖽(W) ≤ A + b - 2`, `𝖽ⱼ(L) ≤ jpA + b - 2` and
`𝖽ⱼ(L/Z) ≤ jA + b - 2` for every `j ≥ 1`, where `b < A` and `p < A`. If `p ≥ 4d + 1`, then
`𝖽ₖ(G) ≤ kpA + db - 2` for every `k ≥ 1`. The proof is that of the paper, with the simplifications
listed at the beginning of this file. -/
theorem smallDavenport_le_of_large_cofactor {G : Type*} [Group G] [Finite G] (Z W L : Subgroup G)
    [Z.Normal] [W.Normal] [L.Normal] {p d A b : ℕ} (hp : p.Prime) (hd : 2 ≤ d)
    (hpd : 4 * d + 1 ≤ p) (hb : 1 ≤ b) (hbA : b < A) (hpA : p < A) (hZ : Nat.card Z = p)
    (hZL : Subgroup.centralizer (Z : Set G) = L) (F : FrobeniusData (G ⧸ W) d p)
    (hF : F.N.comap (QuotientGroup.mk' W) = L) (hdW : smallDavenport 1 W ≤ A + b - 2)
    (hdL : ∀ j, 1 ≤ j → smallDavenport j L ≤ j * (p * A) + b - 2)
    (hdJ : ∀ j, 1 ≤ j → smallDavenport j (L ⧸ Z.subgroupOf L) ≤ j * A + b - 2) {k : ℕ}
    (hk : 1 ≤ k) : smallDavenport k G ≤ k * (p * A) + d * b - 2 := by
  classical
  have h1 : 2 ≤ d * b := le_trans hd (Nat.le_mul_of_pos_right d hb)
  clear hk
  induction k with
  | zero => exact smallDavenport_le_of_forall fun _ _ => hasDisjoint_zero
  | succ k ih =>
    refine smallDavenport_le_of_forall fun S hS => ?_
    have h2 : (k + 1) * (p * A) = k * (p * A) + p * A := by ring
    have hcard : S.card = (k + 1) * (p * A) + d * b - 1 := by omega
    by_contra hcon
    -- `S` is `pA`-short-free
    have hfree : IsShortFree (p * A) S := isShortFree_of_not_hasDisjoint hcon (by omega)
    have hER : S.filter (· ∉ L) + S.filter (· ∈ L) = S := by
      rw [add_comm, Multiset.filter_add_not]
    rw [← hER, Multiset.card_add] at hcard
    rcases le_or_gt (S.filter (· ∉ L)).card (d * b) with he | he
    · refine hcon ?_
      rw [← hER]
      have h3 : 1 ≤ p * A := Nat.mul_pos hp.pos (by omega)
      exact hasDisjoint_of_card_notMem_le F hF (by omega) hb (by omega) (hdL (k + 1) (by omega))
        (fun g hg => (Multiset.mem_filter.1 hg).2) hcard he
    · refine not_isShortFree_of_lt_card_notMem hp hd hpd hb hbA hpA hZ hZL F hF hdW hdJ
        (by omega : 1 ≤ k + 1) (fun g hg => (Multiset.mem_filter.1 hg).2)
        (fun g hg => (Multiset.mem_filter.1 hg).2) hcard he ?_
      rwa [hER]

end Cases

end Davenport

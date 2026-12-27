/-
Copyright (c) 2026 Mattia Brescia. Released under the Apache 2.0 license (see the file LICENSE).
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Invariants.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Davenport.Sequences.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Ring

/-!
# Basic theory of the Davenport constants

## Main statements

* `Davenport.exists_isProductOne_le_of_card_le` : a sequence of length at least `|G|` over a finite
  group `G` has a product-one subsequence of length at most `|G|`.
* `Davenport.isGreatest_smallDavenport` : for `G` finite and `k ≥ 1` the supremum defining `𝖽ₖ(G)`
  is a maximum.
* `Davenport.smallDavenport_le_iff`, `Davenport.hasDisjoint_of_smallDavenport_lt`,
  `Davenport.card_le_smallDavenport` : the working characterizations of `𝖽ₖ(G)`.
* `Davenport.sLE_le_natCast_iff` : `𝗌_{≤ℓ}(G) ≤ n` if and only if every sequence of length at least
  `n` has a product-one subsequence of length at most `ℓ`.
* `Davenport.smallDavenport_congr`, `Davenport.sLE_congr` : invariance under isomorphisms.
* `Davenport.smallDavenport_add_one_le_sLE` : `𝖽(G) + 1 ≤ 𝗌_{≤ℓ}(G)`.
* `Davenport.isLeast_fInv` : `f(G) = min{ℓ ≥ 1 : 𝗌_{≤ℓ}(G) = 𝖽(G) + 1}`.
-/

@[expose] public section

namespace Davenport

variable {G H : Type*}

/-! ### Product-one subsequences over finite groups -/

section Finite

variable [Group G]

/-- Over a finite group, every sequence of length at least `|G|` has a product-one subsequence of
length at most `|G|`: two of the initial segments of an ordering have the same product. -/
theorem exists_isProductOne_le_of_card_le [Finite G] {S : Multiset G} (h : Nat.card G ≤ S.card) :
    ∃ T ≤ S, IsProductOne T ∧ T.card ≤ Nat.card G := by
  classical
  have := Fintype.ofFinite G
  induction S using Quotient.inductionOn with | h l =>
  replace h : Nat.card G ≤ l.length := h
  have hcard : Fintype.card G < Fintype.card (Fin (Nat.card G + 1)) := by
    rw [Fintype.card_fin, Nat.card_eq_fintype_card]
    exact Nat.lt_succ_self _
  obtain ⟨i, j, hij, hprod⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (Nat.card G + 1) => (l.take i).prod) hcard
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm hprod.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
  have hj : (j : ℕ) ≤ Nat.card G := Nat.lt_succ_iff.1 j.isLt
  have hij' : (i : ℕ) < j := hlt
  have hlen : ((l.drop i).take (j - i)).length = j - i := by
    rw [List.length_take, List.length_drop]
    omega
  refine ⟨((l.drop i).take (j - i) : List G), ?_, ?_, ?_⟩
  · exact Multiset.coe_le.2 ((List.take_sublist _ _).trans (List.drop_sublist _ _)).subperm
  · refine isProductOne_coe_of_prod_eq_one ?_ ?_
    · intro h0
      rw [h0, List.length_nil] at hlen
      omega
    · have h1 : l.take j = l.take i ++ (l.drop i).take (j - i) := by
        have h2 : (j : ℕ) = i + (j - i) := by omega
        conv_lhs => rw [h2, List.take_add]
      have h3 : (l.take i).prod = (l.take j).prod := hprod
      rw [h1, List.prod_append] at h3
      exact (mul_eq_left.1 h3.symm)
  · rw [Multiset.coe_card, hlen]
    omega

/-- A sequence of at least `|H|` elements of a finite subgroup `H` contains a product-one
subsequence of length at most `|H|`. -/
theorem exists_isProductOne_le_of_forall_mem (H : Subgroup G) [Finite H] {S : Multiset G}
    (hS : ∀ g ∈ S, g ∈ H) (h : Nat.card H ≤ S.card) :
    ∃ T ≤ S, IsProductOne T ∧ T.card ≤ Nat.card H := by
  lift S to Multiset H using hS
  rw [Multiset.card_map] at h
  obtain ⟨T, hTS, hT, hcard⟩ := exists_isProductOne_le_of_card_le h
  exact ⟨T.map H.subtype, Multiset.map_le_map hTS, hT.map H.subtype, by rwa [Multiset.card_map]⟩

/-- Every sequence of length at least `k|G|` contains `k` disjoint product-one subsequences. -/
theorem hasDisjoint_isProductOne_of_mul_card_le [Finite G] {k : ℕ} {S : Multiset G}
    (h : k * Nat.card G ≤ S.card) :
    HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ Nat.card G) k S := by
  rcases k with _ | k
  · exact hasDisjoint_zero
  · refine hasDisjoint_of_forall_exists (n := Nat.card G)
      (fun U hU => exists_isProductOne_le_of_card_le hU) (k + 1) ?_
    rw [Nat.add_sub_cancel]
    calc Nat.card G + k * Nat.card G = (k + 1) * Nat.card G := by ring
      _ ≤ S.card := h

end Finite

/-! ### The constants `𝖽ₖ(G)` -/

section SmallDavenport

theorem not_hasDisjoint_isProductOne_zero [Monoid G] {k : ℕ} (hk : 1 ≤ k) :
    ¬ HasDisjoint IsProductOne k (0 : Multiset G) := fun h => by
  obtain ⟨T, hT, hT1⟩ := hasDisjoint_one.1 (h.mono_num hk)
  exact hT1.1 (Multiset.le_zero.1 hT)

theorem bddAbove_smallDavenport [Group G] [Finite G] (k : ℕ) :
    BddAbove {n : ℕ | ∃ S : Multiset G, S.card = n ∧ ¬ HasDisjoint IsProductOne k S} := by
  refine ⟨k * Nat.card G, ?_⟩
  rintro n ⟨S, rfl, hS⟩
  by_contra hlt
  exact hS ((hasDisjoint_isProductOne_of_mul_card_le (not_le.1 hlt).le).mono fun T _ hT => hT.1)

/-- The supremum defining `𝖽ₖ(G)` is a maximum when `G` is finite and `k ≥ 1`. -/
theorem isGreatest_smallDavenport [Group G] [Finite G] {k : ℕ} (hk : 1 ≤ k) :
    IsGreatest {n : ℕ | ∃ S : Multiset G, S.card = n ∧ ¬ HasDisjoint IsProductOne k S}
      (smallDavenport k G) :=
  ⟨Nat.sSup_mem ⟨0, 0, rfl, not_hasDisjoint_isProductOne_zero hk⟩ (bddAbove_smallDavenport k),
    fun _ hn => le_csSup (bddAbove_smallDavenport k) hn⟩

/-- A sequence without `k` disjoint product-one subsequences has length at most `𝖽ₖ(G)`. -/
theorem card_le_smallDavenport [Group G] [Finite G] {k : ℕ} {S : Multiset G}
    (h : ¬ HasDisjoint IsProductOne k S) : S.card ≤ smallDavenport k G :=
  le_csSup (bddAbove_smallDavenport k) ⟨S, rfl, h⟩

/-- Every sequence of length greater than `𝖽ₖ(G)` contains `k` disjoint product-one
subsequences. -/
theorem hasDisjoint_of_smallDavenport_lt [Group G] [Finite G] {k : ℕ} {S : Multiset G}
    (h : smallDavenport k G < S.card) : HasDisjoint IsProductOne k S := by
  by_contra hS
  exact absurd (card_le_smallDavenport hS) (not_le.2 h)

/-- To bound `𝖽ₖ(G)` by `n` it is enough to consider the sequences of length `n + 1`. -/
theorem smallDavenport_le_of_forall [Monoid G] {k n : ℕ}
    (h : ∀ S : Multiset G, S.card = n + 1 → HasDisjoint IsProductOne k S) :
    smallDavenport k G ≤ n := by
  refine csSup_le' ?_
  rintro _ ⟨S, rfl, hS⟩
  by_contra hlt
  obtain ⟨T, hTS, hT⟩ := exists_le_card_eq (S := S) (n := n + 1) (by omega)
  exact hS ((h T hT).mono_seq hTS)

theorem smallDavenport_le_iff [Group G] [Finite G] {k n : ℕ} :
    smallDavenport k G ≤ n ↔ ∀ S : Multiset G, n < S.card → HasDisjoint IsProductOne k S :=
  ⟨fun h _ hS => hasDisjoint_of_smallDavenport_lt (lt_of_le_of_lt h hS),
    fun h => smallDavenport_le_of_forall fun S hS => h S (by omega)⟩

/-- There is a sequence of length `𝖽ₖ(G)` without `k` disjoint product-one subsequences. -/
theorem exists_card_eq_smallDavenport [Group G] [Finite G] {k : ℕ} (hk : 1 ≤ k) :
    ∃ S : Multiset G, S.card = smallDavenport k G ∧ ¬ HasDisjoint IsProductOne k S :=
  (isGreatest_smallDavenport hk).1

/-- Isomorphisms preserve the number of disjoint product-one subsequences. -/
theorem hasDisjoint_isProductOne_map_iff [Monoid G] [Monoid H] {f : G →* H}
    (hf : Function.Injective f) {k : ℕ} {S : Multiset G} :
    HasDisjoint IsProductOne k (S.map f) ↔ HasDisjoint IsProductOne k S := by
  rw [hasDisjoint_map_iff]
  simp only [isProductOne_map_iff_of_injective hf]

/-- `𝖽ₖ` is invariant under isomorphisms. -/
theorem smallDavenport_congr [Monoid G] [Monoid H] (e : G ≃* H) (k : ℕ) :
    smallDavenport k G = smallDavenport k H := by
  unfold smallDavenport
  congr 1
  ext n
  constructor
  · rintro ⟨S, rfl, hS⟩
    exact ⟨S.map (e : G →* H), Multiset.card_map _ _,
      fun h => hS ((hasDisjoint_isProductOne_map_iff e.injective).1 h)⟩
  · rintro ⟨S, rfl, hS⟩
    exact ⟨S.map (e.symm : H →* G), Multiset.card_map _ _,
      fun h => hS ((hasDisjoint_isProductOne_map_iff e.symm.injective).1 h)⟩

theorem smallDavenport_mono_num [Group G] [Finite G] {j k : ℕ} (hjk : j ≤ k) :
    smallDavenport j G ≤ smallDavenport k G := by
  rw [smallDavenport_le_iff]
  exact fun S hS => (hasDisjoint_of_smallDavenport_lt hS).mono_num hjk

/-- `𝖽ₖ` does not increase when passing to a subgroup, or to any group which embeds. -/
theorem smallDavenport_le_of_injective [Group G] [Group H] [Finite H] {f : G →* H}
    (hf : Function.Injective f) (k : ℕ) : smallDavenport k G ≤ smallDavenport k H := by
  have : Finite G := Finite.of_injective f hf
  rw [smallDavenport_le_iff]
  intro S hS
  have h := hasDisjoint_of_smallDavenport_lt (S := S.map f) (by rwa [Multiset.card_map])
  rw [hasDisjoint_map_iff] at h
  exact h.mono fun T _ hT => (isProductOne_map_iff_of_injective hf).1 hT

/-- `𝖽ₖ` does not increase when passing to a quotient. -/
theorem smallDavenport_le_of_surjective [Group G] [Finite G] [Group H] {f : G →* H}
    (hf : Function.Surjective f) (k : ℕ) : smallDavenport k H ≤ smallDavenport k G := by
  have : Finite H := Finite.of_surjective f hf
  rw [smallDavenport_le_iff]
  intro S hS
  obtain ⟨S', rfl⟩ : ∃ S' : Multiset G, S'.map f = S :=
    ⟨S.map (Function.surjInv hf), by simp [Multiset.map_map, Function.surjInv_eq hf]⟩
  rw [Multiset.card_map] at hS
  rw [hasDisjoint_map_iff]
  exact (hasDisjoint_of_smallDavenport_lt hS).mono fun T _ hT => hT.map f

/-- `𝖽₁(G)` in terms of product-one free sequences. -/
theorem exists_isProductOne_of_smallDavenport_lt [Group G] [Finite G] {S : Multiset G}
    (h : smallDavenport 1 G < S.card) : ∃ T ≤ S, IsProductOne T :=
  hasDisjoint_one.1 (hasDisjoint_of_smallDavenport_lt h)

/-- A sequence of length greater than `𝖽(G)` has a product-one subsequence of length at most
`𝖽(G) + 1`. -/
theorem exists_isProductOne_card_le_of_smallDavenport_lt [Group G] [Finite G] {S : Multiset G}
    (h : smallDavenport 1 G < S.card) :
    ∃ T ≤ S, IsProductOne T ∧ T.card ≤ smallDavenport 1 G + 1 := by
  obtain ⟨U, hUS, hU⟩ := exists_le_card_eq (S := S) (n := smallDavenport 1 G + 1) h
  obtain ⟨T, hTU, hT⟩ := exists_isProductOne_of_smallDavenport_lt (S := U) (by omega)
  exact ⟨T, hTU.trans hUS, hT, (Multiset.card_le_card hTU).trans hU.le⟩

/-- A sequence of length greater than `𝖽(G)` has a product-one subsequence of length at most
`f(G)`: the minimum in the definition of `f(G)` exists. -/
theorem exists_isProductOne_card_le_fInv [Group G] [Finite G] {S : Multiset G}
    (h : smallDavenport 1 G < S.card) : ∃ T ≤ S, IsProductOne T ∧ T.card ≤ fInv G := by
  have hf : fInv G ∈ {t : ℕ | 1 ≤ t ∧ ∀ S : Multiset G, S.card = smallDavenport 1 G + 1 →
      ∃ T ≤ S, IsProductOne T ∧ T.card ≤ t} :=
    Nat.sInf_mem ⟨smallDavenport 1 G + 1, by omega, fun S hS =>
      exists_isProductOne_card_le_of_smallDavenport_lt (by omega)⟩
  obtain ⟨U, hUS, hU⟩ := exists_le_card_eq (S := S) (n := smallDavenport 1 G + 1) h
  obtain ⟨T, hTU, hT⟩ := hf.2 U hU
  exact ⟨T, hTU.trans hUS, hT⟩

end SmallDavenport

/-! ### The constants `𝗌_L(G)` and `𝗌_{≤ℓ}(G)` -/

section ShortExtraction

variable [Monoid G] {L : Set ℕ} {ℓ n : ℕ}

/-- `𝗌_L(G) ≤ n` if and only if every sequence of length at least `n` has a product-one
subsequence whose length belongs to `L`. -/
theorem sInv_le_natCast_iff :
    sInv L G ≤ n ↔ ∀ S : Multiset G, n ≤ S.card → ∃ T ≤ S, IsProductOne T ∧ T.card ∈ L := by
  constructor
  · intro h
    by_contra hcon
    have h1 : ((n + 1 : ℕ) : ℕ∞) ≤ sInv L G := by
      refine le_iInf₂ fun s hs => ?_
      rw [Nat.cast_le]
      by_contra hlt
      exact hcon fun S hS => hs S (by omega)
    have h2 : ((n + 1 : ℕ) : ℕ∞) ≤ (n : ℕ) := h1.trans h
    rw [Nat.cast_le] at h2
    omega
  · intro h
    exact iInf₂_le n h

theorem natCast_lt_sInv_iff :
    (n : ℕ∞) < sInv L G ↔
      ∃ S : Multiset G, n ≤ S.card ∧ ∀ T ≤ S, IsProductOne T → T.card ∉ L := by
  rw [← not_le, sInv_le_natCast_iff]
  push Not
  rfl

/-- `𝗌_{≤ℓ}(G) ≤ n` if and only if every sequence of length at least `n` has a product-one
subsequence of length at most `ℓ`. -/
theorem sLE_le_natCast_iff :
    sLE ℓ G ≤ n ↔ ∀ S : Multiset G, n ≤ S.card → ∃ T ≤ S, IsProductOne T ∧ T.card ≤ ℓ := by
  rw [sLE, sInv_le_natCast_iff]
  refine forall₂_congr fun S _ => exists_congr fun T => and_congr_right fun _ =>
    and_congr_right fun hT => ?_
  rw [Set.mem_Icc]
  exact ⟨fun h => h.2, fun h => ⟨hT.card_pos, h⟩⟩

/-- It is enough to consider the sequences of length exactly `n`. -/
theorem sLE_le_of_forall
    (h : ∀ S : Multiset G, S.card = n → ∃ T ≤ S, IsProductOne T ∧ T.card ≤ ℓ) :
    sLE ℓ G ≤ n := by
  rw [sLE_le_natCast_iff]
  intro S hS
  obtain ⟨U, hUS, hU⟩ := exists_le_card_eq hS
  obtain ⟨T, hTU, hT⟩ := h U hU
  exact ⟨T, hTU.trans hUS, hT⟩

/-- A `u`-short-free sequence is shorter than `𝗌_{≤u}(G)`. -/
theorem natCast_lt_sLE_of_forall {S : Multiset G} (h : ¬ ∃ T ≤ S, IsProductOne T ∧ T.card ≤ ℓ) :
    (S.card : ℕ∞) < sLE ℓ G := by
  rw [← not_le, sLE_le_natCast_iff]
  exact fun h' => h (h' S le_rfl)

theorem exists_of_sLE_le_card {S : Multiset G} (h : sLE ℓ G ≤ S.card) :
    ∃ T ≤ S, IsProductOne T ∧ T.card ≤ ℓ :=
  sLE_le_natCast_iff.1 h S le_rfl

theorem sLE_anti {ℓ ℓ' : ℕ} (h : ℓ ≤ ℓ') : sLE ℓ' G ≤ sLE ℓ G := by
  induction hs : sLE ℓ G using ENat.recTopCoe with
  | top => exact le_top
  | coe n =>
    rw [sLE_le_natCast_iff]
    intro S hS
    obtain ⟨T, hTS, hT, hcard⟩ := sLE_le_natCast_iff.1 hs.le S hS
    exact ⟨T, hTS, hT, hcard.trans h⟩

/-- If `G` embeds in `H`, then `𝗌_L(G) ≤ 𝗌_L(H)`. -/
theorem sInv_le_of_injective [Monoid H] {f : G →* H} (hf : Function.Injective f) (L : Set ℕ) :
    sInv L G ≤ sInv L H := by
  induction hs : sInv L H using ENat.recTopCoe with
  | top => exact le_top
  | coe n =>
    rw [sInv_le_natCast_iff]
    intro S hS
    obtain ⟨T, hTS, hT, hcard⟩ :=
      sInv_le_natCast_iff.1 hs.le (S.map f) (by rwa [Multiset.card_map])
    obtain ⟨T', hT'S, rfl⟩ := exists_le_map_eq f hTS
    exact ⟨T', hT'S, (isProductOne_map_iff_of_injective hf).1 hT, by
      rwa [Multiset.card_map] at hcard⟩

/-- If `H` is a homomorphic image of `G`, then `𝗌_L(H) ≤ 𝗌_L(G)`. -/
theorem sInv_le_of_surjective [Monoid H] {f : G →* H} (hf : Function.Surjective f) (L : Set ℕ) :
    sInv L H ≤ sInv L G := by
  induction hs : sInv L G using ENat.recTopCoe with
  | top => exact le_top
  | coe n =>
    rw [sInv_le_natCast_iff]
    intro S hS
    obtain ⟨S', rfl⟩ : ∃ S' : Multiset G, S'.map f = S :=
      ⟨S.map (Function.surjInv hf), by simp [Multiset.map_map, Function.surjInv_eq hf]⟩
    obtain ⟨T, hTS, hT, hcard⟩ :=
      sInv_le_natCast_iff.1 hs.le S' (by rwa [Multiset.card_map] at hS)
    exact ⟨T.map f, Multiset.map_le_map hTS, hT.map f, by rwa [Multiset.card_map]⟩

/-- `𝗌_L` is invariant under isomorphisms. -/
theorem sInv_congr [Monoid H] (e : G ≃* H) (L : Set ℕ) : sInv L G = sInv L H :=
  le_antisymm (sInv_le_of_injective (f := (e : G →* H)) e.injective L)
    (sInv_le_of_surjective (f := (e : G →* H)) e.surjective L)

/-- `𝗌_{≤ℓ}` is invariant under isomorphisms. -/
theorem sLE_congr [Monoid H] (e : G ≃* H) (ℓ : ℕ) : sLE ℓ G = sLE ℓ H :=
  sInv_congr e _

end ShortExtraction

section Comparison

variable [Group G] [Finite G] {ℓ n : ℕ}

/-- `𝖽(G) + 1 ≤ 𝗌_{≤ℓ}(G)` for every `ℓ`. -/
theorem smallDavenport_add_one_le_sLE (ℓ : ℕ) (G : Type*) [Group G] [Finite G] :
    ((smallDavenport 1 G + 1 : ℕ) : ℕ∞) ≤ sLE ℓ G := by
  obtain ⟨S, hS, hS1⟩ := exists_card_eq_smallDavenport (G := G) le_rfl
  have h : (S.card : ℕ∞) < sLE ℓ G := natCast_lt_sLE_of_forall fun ⟨T, hTS, hT, _⟩ =>
    hS1 (hasDisjoint_one.2 ⟨T, hTS, hT⟩)
  rw [hS] at h
  rw [Nat.cast_add, Nat.cast_one]
  exact Order.add_one_le_of_lt h

theorem smallDavenport_le_of_sLE_le (h : sLE ℓ G ≤ (n + 1 : ℕ)) : smallDavenport 1 G ≤ n := by
  have := (smallDavenport_add_one_le_sLE ℓ G).trans h
  rw [Nat.cast_le] at this
  omega

/-- `𝗌_{≤ℓ}(G) ≤ |G|` as soon as `ℓ ≥ |G|`. -/
theorem sLE_le_card (h : Nat.card G ≤ ℓ) : sLE ℓ G ≤ Nat.card G := by
  rw [sLE_le_natCast_iff]
  intro S hS
  obtain ⟨T, hTS, hT, hcard⟩ := exists_isProductOne_le_of_card_le hS
  exact ⟨T, hTS, hT, hcard.trans h⟩

/-- `𝗌_{≤ℓ}(G) = 𝖽(G) + 1` for every `ℓ > 𝖽(G)`. -/
theorem sLE_eq_of_smallDavenport_lt (h : smallDavenport 1 G < ℓ) :
    sLE ℓ G = (smallDavenport 1 G + 1 : ℕ) := by
  refine le_antisymm ?_ (smallDavenport_add_one_le_sLE ℓ G)
  rw [sLE_le_natCast_iff]
  intro S hS
  obtain ⟨T, hTS, hT, hcard⟩ := exists_isProductOne_card_le_of_smallDavenport_lt (S := S) hS
  exact ⟨T, hTS, hT, hcard.trans h⟩

theorem fInv_pos (G : Type*) [Group G] [Finite G] : 0 < fInv G := by
  obtain ⟨T, -, hT, h⟩ := exists_isProductOne_card_le_fInv (G := G)
    (S := Multiset.replicate (smallDavenport 1 G + 1) 1) (by simp)
  exact hT.card_pos.trans_le h

/-- `𝗌_{≤f(G)}(G) = 𝖽(G) + 1`. -/
theorem sLE_fInv (G : Type*) [Group G] [Finite G] :
    sLE (fInv G) G = (smallDavenport 1 G + 1 : ℕ) :=
  le_antisymm (sLE_le_natCast_iff.2 fun _ hS => exists_isProductOne_card_le_fInv hS)
    (smallDavenport_add_one_le_sLE _ G)

/-- `f(G) = min{ℓ ≥ 1 : 𝗌_{≤ℓ}(G) = 𝖽(G) + 1}`, as it is stated after `def:short-extraction`. -/
theorem isLeast_fInv (G : Type*) [Group G] [Finite G] :
    IsLeast {ℓ : ℕ | 1 ≤ ℓ ∧ sLE ℓ G = (smallDavenport 1 G + 1 : ℕ)} (fInv G) :=
  ⟨⟨fInv_pos G, sLE_fInv G⟩, fun _ hℓ =>
    Nat.sInf_le ⟨hℓ.1, fun S hS => sLE_le_natCast_iff.1 hℓ.2.le S hS.ge⟩⟩

end Comparison

end Davenport

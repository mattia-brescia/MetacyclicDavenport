/-
Copyright (c) 2026 Mattia Brescia. Released under the Apache 2.0 license (see the file LICENSE).
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Sequences.Defs
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Ring

/-!
# Product sets, blocks and disjoint subsequences

Basic properties of the notions defined in `Davenport.Sequences.Defs`. Nothing here assumes that
the group is finite or commutative.

## Main statements

* `Davenport.prodSet_map` : `π(f(S)) = f(π(S))` for a homomorphism `f`.
* `Davenport.isProductOne_cons_iff` : over a group, a product-one sequence can be ordered with
  product `1` beginning with any of its terms.
* `Davenport.isBlock_comap_iff`, `Davenport.isBlock_iff_isProductOne_map` : `A`-blocks are the
  sequences whose image in `G/A` is product-one.
* `Davenport.isBlock_ker_iff` : if `f` maps to a commutative group, `B` is a `ker f`-block if and
  only if `B ≠ 0` and the product of the images of its terms is `1`.
* `Davenport.prodSet_map_subset_prodSet_sum` : a product of chosen products of blocks is a product
  of the union of the blocks.
* `Davenport.HasDisjoint.of_map`, `Davenport.HasDisjoint.sum_map` : disjoint families can be pulled
  back along a map of the terms, and pushed forward along the formation of unions of blocks.
* `Davenport.hasDisjoint_of_forall_exists` : greedy extraction.
* `Davenport.HasDisjoint.of_blocks` : disjoint product-one subsequences of a sequence of products of
  disjoint `A`-blocks give disjoint product-one subsequences of the original sequence.
-/

@[expose] public section

namespace Davenport

variable {α β G H : Type*}

/-! ### Lifting lists and subsequences along a map -/

/-- Every ordering of the image of a sequence comes from an ordering of the sequence. -/
theorem exists_list_map_eq (f : α → β) {S : Multiset α} {l : List β}
    (h : (l : Multiset β) = S.map f) : ∃ s : List α, (s : Multiset α) = S ∧ s.map f = l := by
  classical
  induction l generalizing S with
  | nil =>
    refine ⟨[], ?_, rfl⟩
    have : S.map f = 0 := by rw [← h]; rfl
    rw [Multiset.map_eq_zero] at this
    rw [this]; rfl
  | cons b l ih =>
    have h' : S.map f = b ::ₘ (l : Multiset β) := by rw [← h]; rfl
    obtain ⟨a, haS, hab, hS⟩ := (Multiset.map_eq_cons f S l b).2 h'
    obtain ⟨s, hs, hsl⟩ := ih (S := S.erase a) hS.symm
    refine ⟨a :: s, ?_, by rw [List.map_cons, hab, hsl]⟩
    rw [← Multiset.cons_coe, hs, Multiset.cons_erase haS]

/-- Every subsequence of the image of `S` is the image of a subsequence of `S`. -/
theorem exists_le_map_eq (f : α → β) {S : Multiset α} {T : Multiset β} (h : T ≤ S.map f) :
    ∃ T' ≤ S, T'.map f = T := by
  induction S using Quotient.inductionOn with | h s =>
  induction T using Quotient.inductionOn with | h t =>
  obtain ⟨t', htt', ht's⟩ := Multiset.coe_le.1 h
  obtain ⟨u, hus, rfl⟩ := List.sublist_map_iff.1 ht's
  exact ⟨(u : Multiset α), Multiset.coe_le.2 hus.subperm, Quotient.sound htt'⟩

/-- A subsequence of `U + V` is the sum of a subsequence of `U` and one of `V`. -/
theorem exists_eq_add_of_le_add {S U V : Multiset α} (h : S ≤ U + V) :
    ∃ T₁ ≤ U, ∃ T₂ ≤ V, S = T₁ + T₂ := by
  classical
  refine ⟨S ∩ U, Multiset.inter_le_right, S - U, tsub_le_iff_left.2 h, ?_⟩
  rw [add_comm, Multiset.sub_add_inter]

/-- A sequence of length at least `n` has a subsequence of length `n`. -/
theorem exists_le_card_eq {S : Multiset α} {n : ℕ} (h : n ≤ S.card) : ∃ T ≤ S, T.card = n := by
  induction S using Quotient.inductionOn with | h l =>
  exact ⟨(l.take n : Multiset α), Multiset.coe_le.2 (List.take_sublist n l).subperm,
    by simpa using h⟩

/-! ### Product sets -/

section Monoid

variable [Monoid G] [Monoid H]

theorem prod_mem_prodSet (l : List G) : l.prod ∈ prodSet (l : Multiset G) := ⟨l, rfl, rfl⟩

theorem prodSet_nonempty (S : Multiset G) : (prodSet S).Nonempty := by
  induction S using Quotient.inductionOn with | h l =>
  exact ⟨_, prod_mem_prodSet l⟩

@[simp]
theorem prodSet_zero : prodSet (0 : Multiset G) = {1} := by
  ext g
  constructor
  · rintro ⟨l, hl, rfl⟩
    rw [Multiset.coe_eq_zero] at hl
    simp [hl]
  · rintro rfl
    exact ⟨[], rfl, rfl⟩

@[simp]
theorem prodSet_singleton (g : G) : prodSet ({g} : Multiset G) = {g} := by
  ext h
  constructor
  · rintro ⟨l, hl, rfl⟩
    rw [Multiset.coe_eq_singleton] at hl
    simp [hl]
  · rintro rfl
    exact ⟨[h], rfl, List.prod_singleton⟩

theorem mul_mem_prodSet_add {S T : Multiset G} {a b : G} (ha : a ∈ prodSet S)
    (hb : b ∈ prodSet T) : a * b ∈ prodSet (S + T) := by
  obtain ⟨l, rfl, rfl⟩ := ha
  obtain ⟨l', rfl, rfl⟩ := hb
  exact ⟨l ++ l', rfl, List.prod_append⟩

/-- `π(f(S)) = f(π(S))`. -/
theorem prodSet_map (f : G →* H) (S : Multiset G) : prodSet (S.map f) = f '' prodSet S := by
  ext h
  constructor
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨s, rfl, rfl⟩ := exists_list_map_eq f hl
    exact ⟨s.prod, prod_mem_prodSet s, map_list_prod f s⟩
  · rintro ⟨_, ⟨l, rfl, rfl⟩, rfl⟩
    exact ⟨l.map f, rfl, (map_list_prod f l).symm⟩

theorem map_mem_prodSet_map (f : G →* H) {S : Multiset G} {g : G} (hg : g ∈ prodSet S) :
    f g ∈ prodSet (S.map f) := by
  rw [prodSet_map]
  exact Set.mem_image_of_mem f hg

/-- Over a commutative monoid all orderings have the same product. -/
theorem prodSet_eq_singleton {M : Type*} [CommMonoid M] (S : Multiset M) :
    prodSet S = {S.prod} := by
  ext g
  constructor
  · rintro ⟨l, rfl, rfl⟩
    exact (Multiset.prod_coe l).symm
  · rintro rfl
    induction S using Quotient.inductionOn with | h l =>
    exact ⟨l, rfl, (Multiset.prod_coe l).symm⟩

/-- All the products of `S` have the same image in a commutative monoid. -/
theorem map_eq_prod_of_mem_prodSet {M : Type*} [CommMonoid M] (f : G →* M) {S : Multiset G}
    {g : G} (hg : g ∈ prodSet S) : f g = (S.map f).prod := by
  have := map_mem_prodSet_map f hg
  rwa [prodSet_eq_singleton, Set.mem_singleton_iff] at this

/-- If `a i` is one of the products of the sequence `B i` for all `i ∈ F`, then every product of the
sequence of the `a i` is a product of the concatenation of the `B i`. -/
theorem prodSet_map_subset_prodSet_sum {F : Multiset α} {a : α → G} {B : α → Multiset G}
    (h : ∀ i ∈ F, a i ∈ prodSet (B i)) : prodSet (F.map a) ⊆ prodSet (F.map B).sum := by
  rintro g ⟨l, hl, rfl⟩
  obtain ⟨s, rfl, rfl⟩ := exists_list_map_eq a hl
  clear hl
  induction s with
  | nil => simp
  | cons i s ih =>
    have h1 : a i ∈ prodSet (B i) := h i (by simp)
    have h2 : (s.map a).prod ∈ prodSet ((s : Multiset α).map B).sum :=
      ih fun j hj => h j (Multiset.mem_coe.2 (List.mem_cons_of_mem i (Multiset.mem_coe.1 hj)))
    rw [← Multiset.cons_coe, Multiset.map_cons, Multiset.sum_cons, List.map_cons, List.prod_cons]
    exact mul_mem_prodSet_add h1 h2

/-- The products of a sequence in which a term `z` is singled out. -/
theorem mem_prodSet_cons {z g : G} {S : Multiset G} : g ∈ prodSet (z ::ₘ S) ↔
    ∃ l₁ l₂ : List G, ((l₁ ++ l₂ : List G) : Multiset G) = S ∧ l₁.prod * z * l₂.prod = g := by
  constructor
  · rintro ⟨l, hl, rfl⟩
    have hz : z ∈ l := by
      rw [← Multiset.mem_coe, hl]
      exact Multiset.mem_cons_self z S
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hz
    refine ⟨l₁, l₂, (Multiset.cons_inj_right z).1 ?_, by simp [mul_assoc]⟩
    rw [Multiset.cons_coe, ← hl, Multiset.coe_eq_coe]
    exact List.perm_middle.symm
  · rintro ⟨l₁, l₂, rfl, rfl⟩
    refine ⟨l₁ ++ z :: l₂, ?_, by simp [mul_assoc]⟩
    rw [Multiset.cons_coe, Multiset.coe_eq_coe]
    exact List.perm_middle

/-- Terms equal to `1` do not change the set of products. -/
@[simp]
theorem prodSet_cons_one (S : Multiset G) : prodSet (1 ::ₘ S) = prodSet S := by
  ext g
  rw [mem_prodSet_cons]
  constructor
  · rintro ⟨l₁, l₂, rfl, rfl⟩
    exact ⟨l₁ ++ l₂, rfl, by simp⟩
  · rintro ⟨l, rfl, rfl⟩
    exact ⟨[], l, rfl, by simp⟩

theorem prodSet_add_of_forall_eq_one (S : Multiset G) {T : Multiset G} (hT : ∀ a ∈ T, a = 1) :
    prodSet (S + T) = prodSet S := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a T ih =>
    have ha : a = 1 := hT a (Multiset.mem_cons_self a T)
    rw [ha, Multiset.add_cons, prodSet_cons_one]
    exact ih fun b hb => hT b (Multiset.mem_cons_of_mem hb)

/-- The products of `g^{[r]}`. -/
@[simp]
theorem prodSet_replicate (r : ℕ) (g : G) : prodSet (Multiset.replicate r g) = {g ^ r} := by
  induction r with
  | zero => simp
  | succ r ih =>
    ext h
    constructor
    · rintro ⟨l, hl, rfl⟩
      have hl' : l = List.replicate (r + 1) g := by
        rw [← Multiset.coe_replicate, Multiset.coe_eq_coe] at hl
        exact List.perm_replicate.1 hl
      rw [hl', List.prod_replicate]
      rfl
    · rintro rfl
      exact ⟨List.replicate (r + 1) g, Multiset.coe_replicate _ g, List.prod_replicate _ g⟩

/-! ### Product-one sequences -/

theorem IsProductOne.ne_zero {S : Multiset G} (h : IsProductOne S) : S ≠ 0 := h.1

theorem IsProductOne.one_mem {S : Multiset G} (h : IsProductOne S) : (1 : G) ∈ prodSet S := h.2

theorem IsProductOne.card_pos {S : Multiset G} (h : IsProductOne S) : 0 < S.card :=
  Multiset.card_pos.2 h.1

@[simp]
theorem not_isProductOne_zero : ¬ IsProductOne (0 : Multiset G) := fun h => h.1 rfl

theorem isProductOne_coe_of_prod_eq_one {l : List G} (hl : l ≠ []) (h : l.prod = 1) :
    IsProductOne (l : Multiset G) :=
  ⟨by simpa using hl, l, rfl, h⟩

theorem isProductOne_iff_exists_list {S : Multiset G} :
    IsProductOne S ↔ ∃ l : List G, l ≠ [] ∧ (l : Multiset G) = S ∧ l.prod = 1 := by
  constructor
  · rintro ⟨h0, l, rfl, hl⟩
    exact ⟨l, by simpa using h0, rfl, hl⟩
  · rintro ⟨l, h0, rfl, hl⟩
    exact isProductOne_coe_of_prod_eq_one h0 hl

theorem isProductOne_iff_prod_eq_one {M : Type*} [CommMonoid M] {S : Multiset M} :
    IsProductOne S ↔ S ≠ 0 ∧ S.prod = 1 := by
  rw [IsProductOne, prodSet_eq_singleton, Set.mem_singleton_iff, eq_comm (a := (1 : M))]

/-- Product-one sequences over an abelian group in additive notation. -/
theorem isProductOne_iff_map_toAdd {A : Type*} [AddCommGroup A] {T : Multiset (Multiplicative A)} :
    IsProductOne T ↔ T.map Multiplicative.toAdd ≠ 0 ∧ (T.map Multiplicative.toAdd).sum = 0 := by
  rw [isProductOne_iff_prod_eq_one, ← toAdd_multiset_sum, toAdd_eq_zero, ne_eq, ne_eq,
    Multiset.map_eq_zero]

theorem IsProductOne.map (f : G →* H) {S : Multiset G} (h : IsProductOne S) :
    IsProductOne (S.map f) :=
  ⟨by simpa using h.1, by simpa using map_mem_prodSet_map f h.2⟩

theorem isProductOne_map_iff_of_injective {f : G →* H} (hf : Function.Injective f)
    {S : Multiset G} : IsProductOne (S.map f) ↔ IsProductOne S := by
  refine ⟨fun h => ⟨by simpa using h.1, ?_⟩, IsProductOne.map f⟩
  have h2 := h.2
  rw [prodSet_map] at h2
  obtain ⟨g, hg, hg1⟩ := h2
  rwa [hf (hg1.trans (map_one f).symm)] at hg

theorem IsProductOne.add {S T : Multiset G} (hS : IsProductOne S) (hT : IsProductOne T) :
    IsProductOne (S + T) := by
  refine ⟨fun h => hS.1 (add_eq_zero.1 h).1, ?_⟩
  simpa using mul_mem_prodSet_add hS.2 hT.2

end Monoid

/-! ### Blocks -/

section Group

variable [Group G] [Group H]

/-- A product-one sequence over a group can be ordered with product `1` beginning with any of its
terms. -/
theorem isProductOne_cons_iff {z : G} {S : Multiset G} :
    IsProductOne (z ::ₘ S) ↔ z⁻¹ ∈ prodSet S := by
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨l₁, l₂, rfl, h1⟩ := mem_prodSet_cons.1 h
    refine ⟨l₂ ++ l₁, Multiset.coe_eq_coe.2 List.perm_append_comm, ?_⟩
    rw [List.prod_append]
    rw [mul_assoc, mul_eq_one_comm, mul_assoc] at h1
    exact eq_inv_of_mul_eq_one_right h1
  · intro h
    refine ⟨Multiset.cons_ne_zero, ?_⟩
    have h1 := mul_mem_prodSet_add (S := {z}) (T := S) (a := z) (by simp) h
    rwa [mul_inv_cancel, Multiset.singleton_add] at h1

theorem isProductOne_pair {g h : G} : IsProductOne ({g, h} : Multiset G) ↔ g * h = 1 := by
  rw [Multiset.insert_eq_cons, isProductOne_cons_iff, prodSet_singleton, Set.mem_singleton_iff,
    inv_eq_iff_mul_eq_one]

theorem IsBlock.ne_zero {A : Subgroup G} {B : Multiset G} (h : IsBlock A B) : B ≠ 0 := h.1

theorem IsBlock.card_pos {A : Subgroup G} {B : Multiset G} (h : IsBlock A B) : 0 < B.card :=
  Multiset.card_pos.2 h.1

/-- For the trivial subgroup the blocks are the product-one sequences. -/
@[simp]
theorem isBlock_bot {B : Multiset G} : IsBlock ⊥ B ↔ IsProductOne B := by
  simp [IsBlock, IsProductOne, Subgroup.mem_bot]

theorem IsProductOne.isBlock (A : Subgroup G) {B : Multiset G} (h : IsProductOne B) :
    IsBlock A B := ⟨h.1, 1, h.2, A.one_mem⟩

theorem IsBlock.mono {A A' : Subgroup G} (hA : A ≤ A') {B : Multiset G} (h : IsBlock A B) :
    IsBlock A' B := by
  obtain ⟨h0, a, ha, haA⟩ := h
  exact ⟨h0, a, ha, hA haA⟩

/-- Blocks for the preimage of a subgroup are the sequences whose image is a block. -/
theorem isBlock_comap_iff (f : G →* H) (K : Subgroup H) {B : Multiset G} :
    IsBlock (K.comap f) B ↔ IsBlock K (B.map f) := by
  simp only [IsBlock, prodSet_map, Set.exists_mem_image, Subgroup.mem_comap, ne_eq,
    Multiset.map_eq_zero]

/-- Blocks for a kernel are the sequences whose image is product-one. -/
theorem isBlock_ker_iff_isProductOne_map (f : G →* H) {B : Multiset G} :
    IsBlock f.ker B ↔ IsProductOne (B.map f) := by
  rw [← MonoidHom.comap_bot, isBlock_comap_iff, isBlock_bot]

/-- If `A` is normal, `B` is an `A`-block if and only if its image in `G/A` is product-one. -/
theorem isBlock_iff_isProductOne_map (A : Subgroup G) [A.Normal] {B : Multiset G} :
    IsBlock A B ↔ IsProductOne (B.map (QuotientGroup.mk' A)) := by
  rw [← isBlock_ker_iff_isProductOne_map, QuotientGroup.ker_mk']

/-- If `f` maps to a commutative group, `B` is a `ker f`-block if and only if it is non-empty and
the product of the images of its terms is `1`. -/
theorem isBlock_ker_iff {M : Type*} [CommGroup M] (f : G →* M) {B : Multiset G} :
    IsBlock f.ker B ↔ B ≠ 0 ∧ (B.map f).prod = 1 := by
  rw [isBlock_ker_iff_isProductOne_map, isProductOne_iff_prod_eq_one, ne_eq, ne_eq,
    Multiset.map_eq_zero]

/-- If `f` maps to a commutative group, all the products of a `ker f`-block belong to `ker f`. -/
theorem IsBlock.prodSet_subset_ker {M : Type*} [CommGroup M] {f : G →* M} {B : Multiset G}
    (h : IsBlock f.ker B) : prodSet B ⊆ f.ker := by
  intro g hg
  rw [SetLike.mem_coe, MonoidHom.mem_ker, map_eq_prod_of_mem_prodSet f hg]
  exact ((isBlock_ker_iff f).1 h).2

/-- If `G/A` is abelian, `π(B) ⊆ A` for every `A`-block `B`. -/
theorem IsBlock.prodSet_subset {A : Subgroup G} [A.Normal] (hA : commutator G ≤ A)
    {B : Multiset G} (h : IsBlock A B) : prodSet B ⊆ A := by
  let _ : CommGroup (G ⧸ A) :=
    { (inferInstance : Group (G ⧸ A)) with
      mul_comm := (Subgroup.Normal.quotient_commutative_iff_commutator_le.2 hA).is_comm.comm }
  have h' : IsBlock (QuotientGroup.mk' A).ker B := by rwa [QuotientGroup.ker_mk']
  have := IsBlock.prodSet_subset_ker (f := QuotientGroup.mk' A) h'
  rwa [QuotientGroup.ker_mk'] at this

/-- Every `A`-block contains a minimal `A`-block. -/
theorem IsBlock.exists_isMinimalBlock_le {A : Subgroup G} {B : Multiset G} (h : IsBlock A B) :
    ∃ T ≤ B, IsMinimalBlock A T := by
  induction B using Multiset.strongInductionOn with | ih B ih =>
  by_cases hmin : ∀ T < B, ¬ IsBlock A T
  · exact ⟨B, le_rfl, h, hmin⟩
  · push Not at hmin
    obtain ⟨T, hTB, hT⟩ := hmin
    obtain ⟨U, hUT, hU⟩ := ih T hTB hT
    exact ⟨U, hUT.trans hTB.le, hU⟩

/-- If `f` maps to a commutative group, a sequence whose image has product `1` is a concatenation of
minimal `ker f`-blocks. -/
theorem exists_sum_eq_of_prod_map_eq_one {M : Type*} [CommGroup M] (f : G →* M)
    {S : Multiset G} (hS : (S.map f).prod = 1) :
    ∃ F : Multiset (Multiset G), F.sum = S ∧ ∀ B ∈ F, IsMinimalBlock f.ker B := by
  induction S using Multiset.strongInductionOn with | ih S ih =>
  by_cases h0 : S = 0
  · exact ⟨0, by simp [h0], by simp⟩
  · obtain ⟨T, hTS, hT⟩ := ((isBlock_ker_iff f).2 ⟨h0, hS⟩).exists_isMinimalBlock_le
    obtain ⟨U, rfl⟩ := Multiset.le_iff_exists_add.1 hTS
    have hTprod := ((isBlock_ker_iff f).1 hT.1).2
    have hU : (U.map f).prod = 1 := by
      rwa [Multiset.map_add, Multiset.prod_add, hTprod, one_mul] at hS
    have hlt : U < T + U := by
      refine lt_of_le_of_ne (Multiset.le_add_left U T) fun h => hT.1.1 ?_
      simpa using h
    obtain ⟨F, hF, hFm⟩ := ih U hlt hU
    refine ⟨T ::ₘ F, by rw [Multiset.sum_cons, hF], ?_⟩
    intro B hB
    rcases Multiset.mem_cons.1 hB with rfl | hB
    · exact hT
    · exact hFm B hB

end Group

/-! ### Disjoint families of subsequences -/

section HasDisjoint

variable {P Q : Multiset α → Prop} {j k : ℕ} {S T : Multiset α}

@[simp]
theorem hasDisjoint_zero : HasDisjoint P 0 S := ⟨0, by simp, by simp, by simp⟩

theorem HasDisjoint.mono (h : HasDisjoint P k S) (hPQ : ∀ T ≤ S, P T → Q T) :
    HasDisjoint Q k S := by
  obtain ⟨F, hF, hP, hS⟩ := h
  exact ⟨F, hF, fun T hT => hPQ T ((Multiset.le_sum_of_mem hT).trans hS) (hP T hT), hS⟩

theorem HasDisjoint.mono_seq (h : HasDisjoint P k S) (hST : S ≤ T) : HasDisjoint P k T := by
  obtain ⟨F, hF, hP, hS⟩ := h
  exact ⟨F, hF, hP, hS.trans hST⟩

theorem HasDisjoint.mono_num (h : HasDisjoint P k S) (hjk : j ≤ k) : HasDisjoint P j S := by
  obtain ⟨F, hF, hP, hS⟩ := h
  obtain ⟨F', hF', hcard⟩ := exists_le_card_eq (S := F) (n := j) (hF ▸ hjk)
  obtain ⟨E, rfl⟩ := Multiset.le_iff_exists_add.1 hF'
  refine ⟨F', hcard, fun T hT => hP T (Multiset.mem_of_le hF' hT), le_trans ?_ hS⟩
  rw [Multiset.sum_add]
  exact Multiset.le_add_right _ _

theorem HasDisjoint.add (h : HasDisjoint P j S) (h' : HasDisjoint P k T) :
    HasDisjoint P (j + k) (S + T) := by
  obtain ⟨F, hF, hP, hS⟩ := h
  obtain ⟨F', hF', hP', hS'⟩ := h'
  refine ⟨F + F', by rw [Multiset.card_add, hF, hF'], ?_, ?_⟩
  · intro U hU
    rcases Multiset.mem_add.1 hU with hU | hU
    · exact hP U hU
    · exact hP' U hU
  · rw [Multiset.sum_add]
    exact add_le_add hS hS'

theorem hasDisjoint_one : HasDisjoint P 1 S ↔ ∃ T ≤ S, P T := by
  constructor
  · rintro ⟨F, hF, hP, hS⟩
    obtain ⟨T, rfl⟩ := Multiset.card_eq_one.1 hF
    exact ⟨T, by simpa using hS, hP T (by simp)⟩
  · rintro ⟨T, hT, hPT⟩
    exact ⟨{T}, by simp, by simpa using hPT, by simpa using hT⟩

theorem hasDisjoint_succ :
    HasDisjoint P (k + 1) S ↔ ∃ T U, T + U = S ∧ P T ∧ HasDisjoint P k U := by
  constructor
  · rintro ⟨F, hF, hP, hS⟩
    obtain ⟨T, F', rfl, hF'⟩ := Multiset.card_eq_succ_iff.1 hF
    obtain ⟨R, rfl⟩ := Multiset.le_iff_exists_add.1 hS
    refine ⟨T, F'.sum + R, by rw [Multiset.sum_cons, add_assoc], hP T (by simp), F', hF',
      fun U hU => hP U (by simp [hU]), Multiset.le_add_right _ _⟩
  · rintro ⟨T, U, rfl, hT, hU⟩
    rw [add_comm k 1]
    exact (hasDisjoint_one.2 ⟨T, le_rfl, hT⟩).add hU

/-- A family of `|ι|` disjoint subsequences indexed by a finite type. -/
theorem HasDisjoint.of_fintype {ι : Type*} [Fintype ι] (T : ι → Multiset α) (hP : ∀ i, P (T i))
    (hS : ∑ i, T i ≤ S) : HasDisjoint P (Fintype.card ι) S :=
  ⟨Finset.univ.val.map T, by simp, by simpa using hP, hS⟩

/-- Disjoint families as functions on `Fin k`. -/
theorem hasDisjoint_iff_exists_fin :
    HasDisjoint P k S ↔ ∃ T : Fin k → Multiset α, (∀ i, P (T i)) ∧ ∑ i, T i ≤ S := by
  constructor
  · intro h
    induction k generalizing S with
    | zero => exact ⟨fun _ => 0, fun i => i.elim0, by simp⟩
    | succ k ih =>
      obtain ⟨T, U, rfl, hT, hU⟩ := hasDisjoint_succ.1 h
      obtain ⟨T', hT', hsum⟩ := ih hU
      refine ⟨Fin.cons T T', fun i => ?_, ?_⟩
      · refine Fin.cases ?_ (fun i => ?_) i
        · simpa using hT
        · simpa using hT' i
      · rw [Fin.sum_univ_succ]
        simpa using hsum
  · rintro ⟨T, hT, hsum⟩
    simpa using HasDisjoint.of_fintype T hT hsum

/-- Disjoint families in the image of a sequence are the images of the disjoint families of the
sequence. -/
theorem hasDisjoint_map_iff {f : α → β} {P : Multiset β → Prop} :
    HasDisjoint P k (S.map f) ↔ HasDisjoint (fun T => P (T.map f)) k S := by
  induction k generalizing S with
  | zero => simp
  | succ k ih =>
    constructor
    · intro h
      obtain ⟨T, U, hTU, hT, hU⟩ := hasDisjoint_succ.1 h
      obtain ⟨T', hT'S, rfl⟩ := exists_le_map_eq f (hTU ▸ Multiset.le_add_right T U)
      obtain ⟨U', rfl⟩ := Multiset.le_iff_exists_add.1 hT'S
      rw [Multiset.map_add, add_right_inj] at hTU
      exact hasDisjoint_succ.2 ⟨T', U', rfl, hT, ih.1 (hTU ▸ hU)⟩
    · intro h
      obtain ⟨T, U, rfl, hT, hU⟩ := hasDisjoint_succ.1 h
      exact hasDisjoint_succ.2 ⟨T.map f, U.map f, (Multiset.map_add f T U).symm, hT, ih.2 hU⟩

/-- A disjoint family of subsequences of a sequence `F` of blocks gives, by taking unions of
blocks, a disjoint family of subsequences of the union of all the blocks. -/
theorem HasDisjoint.sum_map {F : Multiset β} {P : Multiset β → Prop} {B : β → Multiset α}
    (h : HasDisjoint P k F) (hPQ : ∀ E ≤ F, P E → Q (E.map B).sum) :
    HasDisjoint Q k (F.map B).sum := by
  induction k generalizing F with
  | zero => simp
  | succ k ih =>
    obtain ⟨T, U, rfl, hT, hU⟩ := hasDisjoint_succ.1 h
    refine hasDisjoint_succ.2 ⟨(T.map B).sum, (U.map B).sum, ?_, ?_, ?_⟩
    · rw [Multiset.map_add, Multiset.sum_add]
    · exact hPQ T (Multiset.le_add_right T U) hT
    · exact ih hU fun E hE => hPQ E (hE.trans (Multiset.le_add_left U T))

/-- If the members of a disjoint family consist of terms satisfying `p`, the family is contained in
the subsequence of the terms satisfying `p`. -/
theorem HasDisjoint.filter {p : α → Prop} [DecidablePred p] (h : HasDisjoint P k S)
    (hP : ∀ T ≤ S, P T → ∀ a ∈ T, p a) : HasDisjoint P k (S.filter p) := by
  obtain ⟨F, hF, hFP, hS⟩ := h
  refine ⟨F, hF, hFP, Multiset.le_filter.2 ⟨hS, fun a ha => ?_⟩⟩
  obtain ⟨T, hT, haT⟩ := Multiset.mem_join.1 ha
  exact hP T ((Multiset.le_sum_of_mem hT).trans hS) (hFP T hT) a haT

/-- The sequence `S`, written with an explicit index type `ι` for the occurrences of its terms,
contains `k` disjoint subsequences satisfying `P` if and only if there are `k` pairwise disjoint
sets of indices such that the corresponding subsequences satisfy `P`. -/
theorem hasDisjoint_iff_indexed {ι : Type*} [Fintype ι] (s : ι → α) :
    HasDisjoint P k (Finset.univ.val.map s) ↔
      ∃ I : Fin k → Finset ι, Pairwise (fun i j => Disjoint (I i) (I j)) ∧
        ∀ i, P ((I i).val.map s) := by
  classical
  rw [hasDisjoint_map_iff, hasDisjoint_iff_exists_fin]
  constructor
  · rintro ⟨T, hT, hsum⟩
    have hnodup : (∑ i, T i).Nodup := Multiset.nodup_of_le hsum Finset.univ.nodup
    have hle : ∀ i, T i ≤ ∑ i, T i := fun i =>
      Finset.single_le_sum_of_canonicallyOrdered (f := T) (Finset.mem_univ i)
    refine ⟨fun i => ⟨T i, Multiset.nodup_of_le (hle i) hnodup⟩, ?_, hT⟩
    intro i j hij
    have h2 : T i + T j ≤ ∑ i, T i := by
      rw [← Finset.sum_pair hij]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have h3 := (Multiset.nodup_add.1 (Multiset.nodup_of_le h2 hnodup)).2.2
    rw [← Finset.disjoint_val]
    exact h3
  · rintro ⟨I, hI, hP⟩
    refine ⟨fun i => (I i).val, hP, ?_⟩
    rw [Multiset.le_iff_count]
    intro x
    have hx : Multiset.count x (Finset.univ : Finset ι).val = 1 :=
      Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ x)
    rw [hx, Multiset.count_sum']
    have : ∀ i, Multiset.count x (I i).val = if x ∈ I i then 1 else 0 := fun i =>
      Multiset.count_eq_of_nodup (I i).nodup
    simp only [this, Finset.sum_boole]
    refine Nat.cast_le_one.2 (Finset.card_le_one.2 ?_)
    intro i hi j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    by_contra hij
    exact Finset.disjoint_left.1 (hI hij) hi hj

/-- `hasDisjoint_iff_indexed` for the canonical type of the occurrences of the terms of `S`. -/
theorem hasDisjoint_iff_occurrences [DecidableEq α] :
    HasDisjoint P k S ↔
      ∃ I : Fin k → Finset S, Pairwise (fun i j => Disjoint (I i) (I j)) ∧
        ∀ i, P ((I i).val.map fun x : S => (x : α)) := by
  rw [← hasDisjoint_iff_indexed, Multiset.map_univ_coe]

/-- *Greedy extraction.* If every sequence of length at least `n` has a subsequence of length at
most `ℓ` satisfying `P`, then every sequence of length at least `n + (r - 1)ℓ` has `r` disjoint
ones. -/
theorem hasDisjoint_of_forall_exists {n ℓ : ℕ}
    (h : ∀ U : Multiset α, n ≤ U.card → ∃ T ≤ U, P T ∧ T.card ≤ ℓ) (r : ℕ)
    (hS : n + (r - 1) * ℓ ≤ S.card) : HasDisjoint (fun T => P T ∧ T.card ≤ ℓ) r S := by
  induction r generalizing S with
  | zero => exact hasDisjoint_zero
  | succ r ih =>
    rw [Nat.add_sub_cancel] at hS
    obtain ⟨T, hTS, hT⟩ := h S (le_trans (Nat.le_add_right _ _) hS)
    obtain ⟨U, rfl⟩ := Multiset.le_iff_exists_add.1 hTS
    refine hasDisjoint_succ.2 ⟨T, U, rfl, hT, ?_⟩
    rcases r with _ | r
    · exact hasDisjoint_zero
    · refine ih ?_
      rw [Multiset.card_add] at hS
      have h1 : (r + 1) * ℓ = r * ℓ + ℓ := by ring
      have h2 := hT.2
      rw [Nat.add_sub_cancel]
      omega

end HasDisjoint

/-! ### Passing from blocks to the sequence of their products -/

section Blocks

variable [Group G] {A : Subgroup G}

open Classical in
/-- A product of the sequence `B` which lies in `A`, if there is one. -/
noncomputable def blockProd (A : Subgroup G) (B : Multiset G) : A :=
  if h : ∃ a : A, (a : G) ∈ prodSet B then h.choose else 1

theorem IsBlock.blockProd_mem {B : Multiset G} (h : IsBlock A B) :
    (blockProd A B : G) ∈ prodSet B := by
  obtain ⟨-, a, ha, haA⟩ := h
  have h' : ∃ a : A, (a : G) ∈ prodSet B := ⟨⟨a, haA⟩, ha⟩
  rw [blockProd, dite_eq_left h']
  exact h'.choose_spec

/-- Let `F` be a sequence of `A`-blocks, or more generally of indices `i` of non-empty sequences
`B i` over `G`, and let `a i ∈ A` be a product of `B i`. If the sequence of the `a i` is
product-one, the union of the blocks is product-one. -/
theorem isProductOne_sum_map {F : Multiset α} {B : α → Multiset G} {a : α → A}
    (hB : ∀ i ∈ F, B i ≠ 0) (ha : ∀ i ∈ F, (a i : G) ∈ prodSet (B i))
    (h : IsProductOne (F.map a)) : IsProductOne (F.map B).sum := by
  constructor
  · obtain ⟨i, hi⟩ := Multiset.exists_mem_of_ne_zero (s := F) (by simpa using h.1)
    intro h0
    exact hB i hi (Multiset.sum_eq_zero_iff.1 h0 _ (Multiset.mem_map_of_mem B hi))
  · have h1 := map_mem_prodSet_map A.subtype h.2
    rw [Multiset.map_map, map_one] at h1
    exact prodSet_map_subset_prodSet_sum (a := fun i => (a i : G)) ha h1

/-- **From blocks to product-one subsequences.** Let `S` contain `k` disjoint `A`-blocks satisfying
`P`. If every sequence of length `k` over `A` contains `j` disjoint product-one subsequences
satisfying `R`, then `S` contains `j` disjoint product-one subsequences. If a union of `|U|` blocks
satisfying `P` satisfies `Q` whenever `U` satisfies `R`, then these subsequences satisfy `Q`. -/
theorem HasDisjoint.of_blocks {P Q : Multiset G → Prop} {R : Multiset A → Prop} {j k : ℕ}
    {S : Multiset G} (h : HasDisjoint (fun B => IsBlock A B ∧ P B) k S)
    (h' : ∀ T : Multiset A, T.card = k → HasDisjoint (fun U => IsProductOne U ∧ R U) j T)
    (hQ : ∀ (E : Multiset (Multiset G)) (U : Multiset A), E.card = U.card → (∀ B ∈ E, P B) →
      R U → Q E.sum) :
    HasDisjoint (fun U => IsProductOne U ∧ Q U) j S := by
  obtain ⟨F, hF, hP, hS⟩ := h
  have h1 := hasDisjoint_map_iff.1 (h' (F.map (blockProd A)) (by rw [Multiset.card_map, hF]))
  refine HasDisjoint.mono_seq ?_ hS
  have h2 := h1.sum_map (B := id) (Q := fun U => IsProductOne U ∧ Q U) fun E hE hE' => by
    have hmem : ∀ B ∈ E, IsBlock A B ∧ P B := fun B hB => hP B (Multiset.mem_of_le hE hB)
    refine ⟨isProductOne_sum_map (fun B hB => (hmem B hB).1.1)
      (fun B hB => (hmem B hB).1.blockProd_mem) hE'.1, ?_⟩
    rw [Multiset.map_id]
    exact hQ E _ (Multiset.card_map _ _).symm (fun B hB => (hmem B hB).2) hE'.2
  rwa [Multiset.map_id] at h2

/-- `HasDisjoint.of_blocks` without control of the lengths. -/
theorem HasDisjoint.of_isBlock {j k : ℕ} {S : Multiset G} (h : HasDisjoint (IsBlock A) k S)
    (h' : ∀ T : Multiset A, T.card = k → HasDisjoint IsProductOne j T) :
    HasDisjoint IsProductOne j S := by
  have h1 : HasDisjoint (fun B => IsBlock A B ∧ True) k S := h.mono fun T _ hT => ⟨hT, trivial⟩
  have := h1.of_blocks (R := fun _ => True) (Q := fun _ => True)
    (fun T hT => (h' T hT).mono fun U _ hU => ⟨hU, trivial⟩) fun _ _ _ _ _ => trivial
  exact this.mono fun T _ hT => hT.1

/-- `HasDisjoint.of_blocks` with the bound on the lengths of Section 2.1: blocks of length at most
`ℓ` and subsequences of length at most `ℓ'` over `A` give subsequences of length at most `ℓℓ'`. -/
theorem HasDisjoint.of_blocks_card_le {j k ℓ ℓ' : ℕ} {S : Multiset G}
    (h : HasDisjoint (fun B => IsBlock A B ∧ B.card ≤ ℓ) k S)
    (h' : ∀ T : Multiset A, T.card = k →
      HasDisjoint (fun U => IsProductOne U ∧ U.card ≤ ℓ') j T) :
    HasDisjoint (fun U => IsProductOne U ∧ U.card ≤ ℓ * ℓ') j S := by
  refine h.of_blocks h' fun E U hEU hE hU => ?_
  have h1 : E.sum.card ≤ E.card * ℓ := by
    rw [← Multiset.cardHom_apply, map_multiset_sum]
    have := Multiset.sum_le_card_nsmul (E.map Multiset.card) ℓ (by simpa using hE)
    simpa using this
  calc E.sum.card ≤ E.card * ℓ := h1
    _ ≤ ℓ' * ℓ := Nat.mul_le_mul_right _ (hEU ▸ hU)
    _ = ℓ * ℓ' := Nat.mul_comm _ _

end Blocks

end Davenport

/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Frobenius.Class
public import Davenport.Frobenius.Reduced
public import Mathlib.Algebra.Field.ZMod
import Davenport.Frobenius.Moves
import Davenport.Invariants.Basic
import Davenport.Sequences.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Tactic.Abel

/-!
# The local alternative for complements of order two

This file covers `loc:thm:dihedral`: if `M = 2`, so that `Q` is a dihedral group of order `2q`, then
`LA_s(A,b)` holds for all `A, b ≥ 1`.

As in the paper, one is reduced to a sequence `S₀ = E₀ · R₀` whose external terms are pairwise
distinct reflections, whose normal terms are different from `1`, with `|R₀| ≤ q - 2` and
`|S₀| ≥ q + 2t - 1`, in which one has to find `t` disjoint product-one subsequences of length at
most `q`. The paper constructs a tree whose vertices are `|R₀| + 1` elements of `Q ∖ N` and whose
edges are labelled by the terms of `R₀`, and pairs any `2t` of its vertices by edge-disjoint paths,
by minimizing the total length of the paths.

Here there are no graphs. The set `V` of the vertices is constructed by the same induction on the
labels, and the existence of the disjoint paths is part of the inductive statement
(`exists_vertices`). When the vertex `gz` and the label `z` are added, a subset `X` of the vertices
with an even number of elements which contains `gz` is treated as follows: if the parent `g` belongs
to `X`, one pairs `g` and `gz` by means of `z`; otherwise one replaces `gz` by `g`, applies the
induction hypothesis, and extends by `z` the path which ends in `g`. A path from `g` to `g'` is
replaced by the relation `F.Linked g g' W`, where `W` is the sequence of the labels of the path.

## Main statements

* `Davenport.FrobeniusData.exists_vertices` : the vertices of the tree and the disjoint paths.
* `Davenport.FrobeniusData.hasDisjoint_short_of_nodup` : the main step, for the sequence `S₀`.
* `Davenport.FrobeniusData.LAs_of_two` : `loc:thm:dihedral`, first assertion.
* `Davenport.FrobeniusData.LAs_of_two_blocks` : `loc:thm:dihedral`, with the second assertion on the
  form of the `N`-blocks.
-/

@[expose] public section

namespace Davenport

/-- If every subsequence of `S` which satisfies `P` contains a subsequence which satisfies `P'`,
then `k` disjoint subsequences of `S` satisfying `P` give `k` disjoint ones satisfying `P'`. -/
theorem HasDisjoint.mono_of_exists_le {α : Type*} {P P' : Multiset α → Prop} {k : ℕ}
    {S : Multiset α} (h : HasDisjoint P k S) (hP : ∀ T ≤ S, P T → ∃ U ≤ T, P' U) :
    HasDisjoint P' k S := by
  induction k generalizing S with
  | zero => exact hasDisjoint_zero
  | succ k ih =>
    obtain ⟨T, V, rfl, hT, hV⟩ := hasDisjoint_succ.1 h
    obtain ⟨U, hUT, hU⟩ := hP T (Multiset.le_add_right T V) hT
    have h1 := ih hV fun W hW => hP W (hW.trans (Multiset.le_add_left V T))
    exact ((hasDisjoint_one.2 ⟨U, hUT, hU⟩).add h1).mono_num (by omega)

namespace FrobeniusData

/-! ### The kernel -/

section Kernel

variable {Q : Type*} [Group Q] {M q : ℕ} (F : FrobeniusData Q M q)

/-- The elements of `N` commute with each other, since `N` has prime order. -/
theorem commute_of_mem_N (hq : q.Prime) {a b : Q} (ha : a ∈ F.N) (hb : b ∈ F.N) :
    Commute a b := by
  have : Fact q.Prime := ⟨hq⟩
  have : IsCyclic F.N := isCyclic_of_prime_card F.card_ker
  have h : (⟨a, ha⟩ : F.N) * ⟨b, hb⟩ = ⟨b, hb⟩ * ⟨a, ha⟩ := IsCyclic.commGroup.mul_comm _ _
  exact congrArg Subtype.val h

/-- The elements of `N` different from `1` have order `q`. -/
theorem orderOf_of_mem_N (hq : q.Prime) {z : Q} (hz : z ∈ F.N) (hz1 : z ≠ 1) : orderOf z = q := by
  have : Fact q.Prime := ⟨hq⟩
  refine orderOf_eq_prime ?_ hz1
  have h := pow_card_eq_one' (x := (⟨z, hz⟩ : F.N))
  rw [F.card_ker] at h
  exact congrArg Subtype.val h

/-- Every sequence of `q` terms of `N` contains a product-one subsequence. -/
theorem exists_isProductOne_of_forall_mem_N (hq : q.Prime) {T : Multiset Q}
    (hT : ∀ g ∈ T, g ∈ F.N) (hcard : q ≤ T.card) : ∃ U ≤ T, IsProductOne U ∧ U.card ≤ q := by
  have : Finite F.N := Nat.finite_of_card_ne_zero (by rw [F.card_ker]; exact hq.ne_zero)
  lift T to Multiset F.N using hT
  rw [Multiset.card_map] at hcard
  obtain ⟨U, hUT, hU, hUq⟩ := exists_isProductOne_le_of_card_le (F.card_ker.le.trans hcard)
  refine ⟨U.map F.N.subtype, Multiset.map_le_map hUT, hU.map F.N.subtype, ?_⟩
  rw [Multiset.card_map]
  exact hUq.trans F.card_ker.le

/-- If `V` is a non-empty set of less than `q` elements and `z ∈ N`, `z ≠ 1`, then `gz ∉ V` for some
`g ∈ V`, since right multiplication by `z` has only orbits of length `q`. -/
theorem exists_mul_notMem (hq : q.Prime) {z : Q} (hz : z ∈ F.N) (hz1 : z ≠ 1) {V : Finset Q}
    (hV : V.Nonempty) (hVq : V.card < q) : ∃ g ∈ V, g * z ∉ V := by
  by_contra! hcon
  obtain ⟨g, hg⟩ := hV
  have h1 : ∀ k : ℕ, g * z ^ k ∈ V := by
    intro k
    induction k with
    | zero => simpa using hg
    | succ k ih =>
      rw [pow_succ, ← mul_assoc]
      exact hcon _ ih
  refine absurd (Finset.card_le_card_of_injOn (s := Finset.range q) (t := V)
    (fun k => g * z ^ k) (fun k _ => h1 k) ?_) (by rw [Finset.card_range]; exact not_le.2 hVq)
  intro i hi j hj hij
  rw [Finset.coe_range, Set.mem_Iio, ← F.orderOf_of_mem_N hq hz hz1] at hi hj
  exact pow_injOn_Iio_orderOf hi hj (mul_left_cancel hij)

/-- The normal terms of a subsequence. -/
theorem normal_le_normal {S T : Multiset Q} (h : T ≤ S) : F.normal T ≤ F.normal S := by
  classical
  exact Multiset.filter_le_filter _ h

theorem normal_add (S T : Multiset Q) : F.normal (S + T) = F.normal S + F.normal T := by
  classical
  exact Multiset.filter_add _ _ _

theorem normal_eq_self {S : Multiset Q} (h : ∀ g ∈ S, g ∈ F.N) : F.normal S = S := by
  classical
  exact Multiset.filter_eq_self.2 h

/-- Every `N`-block contains a term of `N` or two terms outside `N`. -/
theorem exists_le_of_isBlock {B : Multiset Q} (hB : IsBlock F.N B) :
    ∃ U ≤ B, (∃ g ∈ F.N, U = {g}) ∨ (∃ g h, g ∉ F.N ∧ h ∉ F.N ∧ U = {g, h}) := by
  by_cases h : ∃ g ∈ B, g ∈ F.N
  · obtain ⟨g, hgB, hg⟩ := h
    exact ⟨{g}, Multiset.singleton_le.2 hgB, Or.inl ⟨g, hg, rfl⟩⟩
  · push Not at h
    obtain ⟨g, hg⟩ := Multiset.exists_mem_of_ne_zero hB.ne_zero
    obtain ⟨B', rfl⟩ := Multiset.exists_cons_of_mem hg
    have hB' : B' ≠ 0 := by
      rintro rfl
      exact h g hg (F.isBlock_N_singleton.1 hB)
    obtain ⟨g', hg'⟩ := Multiset.exists_mem_of_ne_zero hB'
    exact ⟨{g, g'}, Multiset.cons_le_cons g (Multiset.singleton_le.2 hg'),
      Or.inr ⟨g, g', h g hg, h g' (Multiset.mem_cons_of_mem hg'), rfl⟩⟩

end Kernel

variable {Q : Type*} [Group Q] {q : ℕ} (F : FrobeniusData Q 2 q)

/-! ### Reflections -/

/-- If `M = 2`, all the elements outside `N` have the same class. -/
theorem cl_eq_one_of_notMem {g : Q} (hg : g ∉ F.N) : F.cl g = 1 := by
  have h : ∀ i : ZMod 2, i ≠ 0 → i = 1 := by decide
  exact h _ fun h0 => hg (F.mem_N_iff.2 h0)

/-- If `M = 2`, the elements outside `N` are involutions. -/
theorem mul_self_eq_one_of_notMem {g : Q} (hg : g ∉ F.N) : g * g = 1 := by
  by_contra h
  have h1 : g * g ∈ F.N := by
    rw [F.mem_N_iff, F.cl_mul, F.cl_eq_one_of_notMem hg]
    decide
  exact hg (F.mem_ker_of_commute _ h1 h g ((Commute.refl g).mul_right (Commute.refl g)))

/-- If `M = 2`, there are at most `q` elements outside `N`. -/
theorem card_le_of_forall_notMem (hq : q.Prime) {V : Finset Q} (hV : ∀ g ∈ V, g ∉ F.N) :
    V.card ≤ q := by
  rcases V.eq_empty_or_nonempty with rfl | ⟨g, hg⟩
  · simp
  have : Finite F.N := Nat.finite_of_card_ne_zero (by rw [F.card_ker]; exact hq.ne_zero)
  have h1 : ∀ x ∈ V, g⁻¹ * x ∈ F.N := fun x hx => by
    rw [F.mem_N_iff, F.cl_mul, F.cl_inv, F.cl_eq_one_of_notMem (hV x hx),
      F.cl_eq_one_of_notMem (hV g hg), neg_add_cancel]
  have h2 : Function.Injective fun x : V => (⟨g⁻¹ * x, h1 x x.property⟩ : F.N) := by
    intro x y hxy
    exact Subtype.ext (mul_left_cancel (congrArg Subtype.val hxy))
  have h3 := Nat.card_le_card_of_injective _ h2
  rwa [F.card_ker, Nat.card_eq_fintype_card, Fintype.card_coe] at h3

/-! ### Pairs of reflections linked by normal terms -/

/-- The elements `g` and `g'` are *linked* by the sequence `W` over `N` if `W = W₁W₂` and
`g ∏W₁ = g' ∏W₂`. In the paper `W₁` and `W₂` are the sequences `W₊` and `W₋` of the labels of the
edges traversed in the positive and negative directions by the path from `g` to `g'`. -/
def Linked (g g' : Q) (W : Multiset Q) : Prop :=
  ∃ l₁ l₂ : List Q, ((l₁ ++ l₂ : List Q) : Multiset Q) = W ∧ (∀ x ∈ l₁ ++ l₂, x ∈ F.N) ∧
    g * l₁.prod = g' * l₂.prod

variable {F}

theorem Linked.symm {g g' : Q} {W : Multiset Q} (h : F.Linked g g' W) : F.Linked g' g W := by
  obtain ⟨l₁, l₂, hW, hN, hprod⟩ := h
  refine ⟨l₂, l₁, ?_, fun x hx => hN x ?_, hprod.symm⟩
  · rw [← hW]
    exact Multiset.coe_eq_coe.2 List.perm_append_comm
  · rw [List.mem_append] at hx ⊢
    exact hx.symm

theorem Linked.mem_N {g g' : Q} {W : Multiset Q} (h : F.Linked g g' W) : ∀ x ∈ W, x ∈ F.N := by
  obtain ⟨l₁, l₂, rfl, hN, -⟩ := h
  exact fun x hx => hN x (Multiset.mem_coe.1 hx)

/-- An edge of the tree. -/
theorem linked_mul (g : Q) {z : Q} (hz : z ∈ F.N) : F.Linked g (g * z) {z} :=
  ⟨[z], [], rfl, by simpa using hz, by simp⟩

/-- Extension of a path by the edge from `g` to `gz`. -/
theorem Linked.mul_left (hq : q.Prime) {g g' z : Q} {W : Multiset Q} (h : F.Linked g g' W)
    (hz : z ∈ F.N) : F.Linked (g * z) g' (z ::ₘ W) := by
  obtain ⟨l₁, l₂, rfl, hN, hprod⟩ := h
  refine ⟨l₁, z :: l₂, Multiset.coe_eq_coe.2 List.perm_middle, ?_, ?_⟩
  · intro x hx
    rw [List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | hx
    · exact hN x (List.mem_append_left _ hx)
    · exact hz
    · exact hN x (List.mem_append_right _ hx)
  · have h1 : l₁.prod ∈ F.N :=
      Subgroup.list_prod_mem _ fun x hx => hN x (List.mem_append_left _ hx)
    have h2 : l₂.prod ∈ F.N :=
      Subgroup.list_prod_mem _ fun x hx => hN x (List.mem_append_right _ hx)
    rw [List.prod_cons, (F.commute_of_mem_N hq hz h2).eq, ← mul_assoc g', ← hprod, mul_assoc,
      (F.commute_of_mem_N hq hz h1).eq, mul_assoc]

/-- Two reflections linked by `W` form with `W` a product-one sequence: if `a = g ∏W₁ = g' ∏W₂`,
then `a` is a reflection and `g W₁ g' W₂` has product `a² = 1`. -/
theorem Linked.isProductOne {g g' : Q} {W : Multiset Q} (h : F.Linked g g' W) (hg' : g' ∉ F.N) :
    IsProductOne (g ::ₘ g' ::ₘ W) := by
  obtain ⟨l₁, l₂, rfl, hN, hprod⟩ := h
  have h2 : l₂.prod ∈ F.N := Subgroup.list_prod_mem _ fun x hx => hN x (List.mem_append_right _ hx)
  have h3 : ((g :: (l₁ ++ g' :: l₂) : List Q) : Multiset Q) =
      g ::ₘ g' ::ₘ ((l₁ ++ l₂ : List Q) : Multiset Q) := by
    rw [← Multiset.cons_coe]
    exact congrArg _ (Multiset.coe_eq_coe.2 List.perm_middle)
  rw [← h3]
  refine isProductOne_coe_of_prod_eq_one (List.cons_ne_nil _ _) ?_
  rw [List.prod_cons, List.prod_append, List.prod_cons, ← mul_assoc, hprod]
  exact F.mul_self_eq_one_of_notMem fun h => hg' ((Subgroup.mul_mem_cancel_right _ h2).1 h)

variable (F)

/-- A sequence formed by two reflections and by a sequence over `N` which links them. -/
def IsLinkedPair (T : Multiset Q) : Prop :=
  ∃ g g' W, g ∉ F.N ∧ g' ∉ F.N ∧ F.Linked g g' W ∧ T = g ::ₘ g' ::ₘ W

variable {F}

theorem IsLinkedPair.isProductOne {T : Multiset Q} (h : F.IsLinkedPair T) : IsProductOne T := by
  obtain ⟨g, g', W, -, hg', hW, rfl⟩ := h
  exact hW.isProductOne hg'

/-- All the terms of a linked pair, except two, are normal. -/
theorem IsLinkedPair.card_eq {T : Multiset Q} (h : F.IsLinkedPair T) :
    T.card = (F.normal T).card + 2 := by
  classical
  obtain ⟨g, g', W, hg, hg', hW, rfl⟩ := h
  have h1 : F.normal (g ::ₘ g' ::ₘ W) = W := by
    rw [normal, Multiset.filter_cons_of_neg _ (by simpa using hg),
      Multiset.filter_cons_of_neg _ (by simpa using hg'), Multiset.filter_eq_self]
    exact hW.mem_N
  rw [h1, Multiset.card_cons, Multiset.card_cons]

/-- If a reflection `g` belongs to a linked pair, it is one of its two reflections. -/
theorem IsLinkedPair.exists_of_mem {T : Multiset Q} (h : F.IsLinkedPair T) {g : Q} (hg : g ∉ F.N)
    (hgT : g ∈ T) : ∃ g' W, g' ∉ F.N ∧ F.Linked g g' W ∧ T = g ::ₘ g' ::ₘ W := by
  obtain ⟨a, a', W, ha, ha', hW, rfl⟩ := h
  rw [Multiset.mem_cons, Multiset.mem_cons] at hgT
  rcases hgT with rfl | rfl | hgW
  · exact ⟨a', W, ha', hW, rfl⟩
  · exact ⟨a, W, ha, hW.symm, Multiset.cons_swap _ _ _⟩
  · exact absurd (hW.mem_N g hgW) hg

/-- Replacement of the vertex `gz` by its parent `g`: `t` disjoint linked pairs in `g · U` give `t`
disjoint linked pairs in `(gz) · z · U`. -/
theorem hasDisjoint_isLinkedPair_mul (hq : q.Prime) {g z : Q} (hg : g ∉ F.N) (hz : z ∈ F.N)
    {t : ℕ} {U : Multiset Q} (h : HasDisjoint F.IsLinkedPair t (g ::ₘ U)) :
    HasDisjoint F.IsLinkedPair t (g * z ::ₘ z ::ₘ U) := by
  obtain ⟨P, hPt, hP, hPU⟩ := h
  by_cases hgP : g ∈ P.sum
  · obtain ⟨T, hTP, hgT⟩ := Multiset.mem_join.1 hgP
    obtain ⟨P', rfl⟩ := Multiset.exists_cons_of_mem hTP
    obtain ⟨g', W, hg', hW, rfl⟩ := (hP T hTP).exists_of_mem hg hgT
    refine ⟨(g * z ::ₘ g' ::ₘ z ::ₘ W) ::ₘ P', by simpa using hPt, ?_, ?_⟩
    · intro V hV
      rcases Multiset.mem_cons.1 hV with rfl | hV
      · exact ⟨g * z, g', z ::ₘ W, fun h => hg ((Subgroup.mul_mem_cancel_right _ hz).1 h), hg',
          hW.mul_left hq hz, rfl⟩
      · exact hP V (Multiset.mem_cons_of_mem hV)
    · rw [Multiset.sum_cons, Multiset.cons_add, Multiset.cons_add, Multiset.cons_le_cons_iff] at hPU
      rw [Multiset.sum_cons, Multiset.cons_swap g' z, Multiset.cons_add, Multiset.cons_add,
        Multiset.cons_add, Multiset.cons_le_cons_iff, Multiset.cons_le_cons_iff]
      exact hPU
  · refine ⟨P, hPt, hP, ((Multiset.le_cons_of_notMem hgP).1 hPU).trans ?_⟩
    exact (Multiset.le_cons_self _ _).trans (Multiset.le_cons_self _ _)

/-- The inductive step in the construction of the tree. Suppose that, for every subset `X` of `V`
with `2t` elements, the sequence `X · R` contains `t` disjoint linked pairs. If the vertex `gz` and
the label `z` are added, where `g ∈ V`, the same holds for `V ∪ {gz}` and `R · z`. Indeed, let
`gz ∈ X`: if `g ∈ X`, then `g` and `gz` are linked by `z`; otherwise one replaces `gz` by `g`. -/
theorem hasDisjoint_isLinkedPair_insert [DecidableEq Q] (hq : q.Prime) {g z : Q} (hg : g ∉ F.N)
    (hz : z ∈ F.N) {V : Finset Q} (hgV : g ∈ V) {R : Multiset Q}
    (hV : ∀ (t : ℕ) (X : Finset Q), X ⊆ V → X.card = 2 * t →
      HasDisjoint F.IsLinkedPair t (X.val + R))
    {t : ℕ} {X : Finset Q} (hX : X ⊆ insert (g * z) V) (hXt : X.card = 2 * t) :
    HasDisjoint F.IsLinkedPair t (X.val + z ::ₘ R) := by
  by_cases hgzX : g * z ∈ X
  · obtain ⟨Y, hY, rfl⟩ : ∃ Y : Finset Q, g * z ∉ Y ∧ insert (g * z) Y = X :=
      ⟨X.erase (g * z), Finset.notMem_erase _ _, Finset.insert_erase hgzX⟩
    have hYV : Y ⊆ V := fun x hx => (Finset.mem_insert.1 (hX (Finset.mem_insert_of_mem hx))
      ).resolve_left fun h => hY (h ▸ hx)
    rw [Finset.card_insert_of_notMem hY] at hXt
    rw [Finset.insert_val_of_notMem hY]
    by_cases hgY : g ∈ Y
    · -- the new vertex is paired with its parent
      obtain ⟨Y', hY', rfl⟩ : ∃ Y' : Finset Q, g ∉ Y' ∧ insert g Y' = Y :=
        ⟨Y.erase g, Finset.notMem_erase _ _, Finset.insert_erase hgY⟩
      rw [Finset.card_insert_of_notMem hY'] at hXt
      obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      have h1 := hV s Y' ((Finset.subset_insert _ _).trans hYV) (by omega)
      have h2 : F.IsLinkedPair (g ::ₘ g * z ::ₘ {z}) :=
        ⟨g, g * z, {z}, hg, fun h => hg ((Subgroup.mul_mem_cancel_right _ hz).1 h),
          linked_mul g hz, rfl⟩
      rw [Finset.insert_val_of_notMem hY']
      refine hasDisjoint_succ.2 ⟨_, _, ?_, h2, h1⟩
      rw [← Multiset.singleton_add g, ← Multiset.singleton_add (g * z),
        ← Multiset.singleton_add g, ← Multiset.singleton_add (g * z), ← Multiset.singleton_add z]
      abel
    · -- the new vertex is replaced by its parent
      have h1 := hV t (insert g Y) (Finset.insert_subset hgV hYV)
        (by rw [Finset.card_insert_of_notMem hgY]; exact hXt)
      rw [Finset.insert_val_of_notMem hgY, Multiset.cons_add] at h1
      have h2 := hasDisjoint_isLinkedPair_mul hq hg hz h1
      rwa [Multiset.cons_add, Multiset.add_cons]
  · have hXV : X ⊆ V := fun x hx => (Finset.mem_insert.1 (hX hx)).resolve_left
      fun h => hgzX (h ▸ hx)
    exact (hV t X hXV hXt).mono_seq (add_le_add_right (Multiset.le_cons_self _ _) _)

/-- The tree in the proof of `loc:thm:dihedral`, without graphs. For every sequence `R` of less than
`q` terms of `N`, different from `1`, there is a set `V` of `|R| + 1` elements of `Q ∖ N` such that,
for every subset `X` of `V` with `2t` elements, the sequence `X · R` contains `t` disjoint linked
pairs. The set `V` is constructed as in the paper, by adding `gz` with `g ∈ V` and `gz ∉ V` for each
term `z` of `R`; the pairing by edge-disjoint paths, which the paper obtains by minimizing the total
length of the paths, is part of the statement proved by induction. -/
theorem exists_vertices (F : FrobeniusData Q 2 q) (hq : q.Prime) {R : Multiset Q}
    (hR : ∀ z ∈ R, z ∈ F.N ∧ z ≠ 1) (hRq : R.card < q) :
    ∃ V : Finset Q, V.card = R.card + 1 ∧ (∀ g ∈ V, g ∉ F.N) ∧
      ∀ (t : ℕ) (X : Finset Q), X ⊆ V → X.card = 2 * t →
        HasDisjoint F.IsLinkedPair t (X.val + R) := by
  classical
  induction R using Multiset.induction_on with
  | empty =>
    obtain ⟨g, hg⟩ := F.cl_surjective 1
    refine ⟨{g}, by simp, ?_, fun t X hX hXt => ?_⟩
    · intro x hx
      rw [Finset.mem_singleton.1 hx, F.mem_N_iff, hg]
      decide
    · have h1 := Finset.card_le_card hX
      rw [Finset.card_singleton] at h1
      obtain rfl : t = 0 := by omega
      exact hasDisjoint_zero
  | cons z R ih =>
    rw [Multiset.card_cons] at hRq
    obtain ⟨hz, hz1⟩ := hR z (Multiset.mem_cons_self z R)
    obtain ⟨V, hVcard, hVN, hV⟩ := ih (fun x hx => hR x (Multiset.mem_cons_of_mem hx)) (by omega)
    obtain ⟨g, hgV, hgz⟩ := F.exists_mul_notMem hq hz hz1 (V := V)
      (Finset.card_pos.1 (by omega)) (by omega)
    refine ⟨insert (g * z) V, ?_, ?_, fun t X hX hXt =>
      hasDisjoint_isLinkedPair_insert hq (hVN g hgV) hz hgV hV hX hXt⟩
    · rw [Finset.card_insert_of_notMem hgz, hVcard, Multiset.card_cons]
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact fun h => hVN g hgV ((Subgroup.mul_mem_cancel_right _ hz).1 h)
      · exact hVN x hx

/-! ### Reductions -/

variable (F)

/-- The main step of the proof of `loc:thm:dihedral`. Let `S = E · R` be a sequence of length at
least `q + 2t - 1` with at most `q - 2` normal terms, such that the terms of `E` are pairwise
distinct and those of `R` are different from `1`. Then `S` contains `t` disjoint product-one
subsequences of length at most `q`. -/
theorem hasDisjoint_short_of_nodup (hq : q.Prime) {S : Multiset Q} {t : ℕ}
    (hE : (F.external S).Nodup) (hR : ∀ z ∈ F.normal S, z ≠ 1) (hRq : (F.normal S).card + 2 ≤ q)
    (hS : q + 2 * t ≤ S.card + 1) : HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ q) t S := by
  classical
  obtain ⟨V, hVcard, hVN, hV⟩ := F.exists_vertices hq (R := F.normal S)
    (fun z hz => ⟨(F.mem_normal.1 hz).2, hR z hz⟩) (by omega)
  set E : Finset Q := ⟨F.external S, hE⟩ with hEdef
  have hEcard : E.card = (F.external S).card := rfl
  have h1 : (E ∪ V).card ≤ q := by
    refine F.card_le_of_forall_notMem hq fun g hg => ?_
    rcases Finset.mem_union.1 hg with hg | hg
    · exact (F.mem_external.1 (show g ∈ F.external S from hg)).2
    · exact hVN g hg
  have h2 := Finset.card_union_add_card_inter E V
  have h3 := F.card_external_add_card_normal S
  obtain ⟨X, hX, hXt⟩ := Finset.exists_subset_card_eq (s := E ∩ V) (n := 2 * t) (by omega)
  have h4 : X.val + F.normal S ≤ S := by
    calc X.val + F.normal S ≤ F.external S + F.normal S :=
          add_le_add_left (Finset.val_le_iff.2 (hX.trans Finset.inter_subset_left)) _
      _ = S := F.external_add_normal S
  refine ((hV t X (hX.trans Finset.inter_subset_right) hXt).mono_seq h4).mono fun T hTS hT => ?_
  refine ⟨hT.isProductOne, ?_⟩
  have h5 := Multiset.card_le_card (F.normal_le_normal hTS)
  have h6 := hT.card_eq
  omega

/-- A sequence of length at least `q + 2t - 1` with at most `q - 2` normal terms contains `t`
disjoint product-one subsequences of length at most `q`. As long as it is possible, one extracts a
term equal to `1` or two equal reflections. -/
theorem hasDisjoint_short_of_card_normal_le (hq : q.Prime) {S : Multiset Q} {t : ℕ}
    (hRq : (F.normal S).card + 2 ≤ q) (hS : q + 2 * t ≤ S.card + 1) :
    HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ q) t S := by
  classical
  induction t generalizing S with
  | zero => exact hasDisjoint_zero
  | succ t ih =>
    by_cases h1 : (1 : Q) ∈ S
    · obtain ⟨U, rfl⟩ := Multiset.exists_cons_of_mem h1
      rw [Multiset.card_cons] at hS
      have h2 := Multiset.card_le_card (F.normal_le_normal (Multiset.le_cons_self U 1))
      refine hasDisjoint_succ.2 ⟨{1}, U, Multiset.singleton_add 1 U, ⟨⟨by simp, by simp⟩, ?_⟩,
        ih (by omega) (by omega)⟩
      rw [Multiset.card_singleton]
      exact hq.one_lt.le
    by_cases hE : (F.external S).Nodup
    · exact F.hasDisjoint_short_of_nodup hq hE
        (fun z hz hz1 => h1 (hz1 ▸ (F.mem_normal.1 hz).1)) hRq hS
    · obtain ⟨g, hg⟩ : ∃ g, ¬ Multiset.count g (F.external S) ≤ 1 := by
        simpa only [Multiset.nodup_iff_count_le_one, not_forall] using hE
      have hg2 : Multiset.replicate 2 g ≤ F.external S :=
        Multiset.le_count_iff_replicate_le.1 (by omega)
      have hgN : g ∉ F.N := (F.mem_external.1
        (Multiset.mem_of_le hg2 (Multiset.mem_replicate.2 ⟨two_ne_zero, rfl⟩))).2
      obtain ⟨U, rfl⟩ := Multiset.le_iff_exists_add.1 (hg2.trans (F.external_le S))
      rw [Multiset.card_add, Multiset.card_replicate] at hS
      have h2 := Multiset.card_le_card (F.normal_le_normal
        (Multiset.le_add_left U (Multiset.replicate 2 g)))
      refine hasDisjoint_succ.2 ⟨_, U, rfl, ⟨⟨by simp, ?_⟩, ?_⟩, ih (by omega) (by omega)⟩
      · rw [prodSet_replicate, pow_two, F.mul_self_eq_one_of_notMem hgN]
        rfl
      · rw [Multiset.card_replicate]
        exact hq.two_le

/-- The first case of `loc:thm:dihedral`: a sequence of length at least `(a + 1)q + 2b - 1` with at
most `(a + 1)q - 2` normal terms contains `a + b` disjoint product-one subsequences of length at
most `q`. One extracts disjoint product-one subsequences from subsequences of `q` normal terms, as
long as it is possible. -/
theorem hasDisjoint_short_of_card_normal_le_mul (hq : q.Prime) (a : ℕ) {b : ℕ} {S : Multiset Q}
    (hRq : (F.normal S).card + 2 ≤ (a + 1) * q) (hS : (a + 1) * q + 2 * b ≤ S.card + 1) :
    HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ q) (a + b) S := by
  have hq2 : 2 < q := F.lt_of_prime two_pos hq
  induction a generalizing S with
  | zero =>
    rw [zero_add, one_mul] at hRq hS
    rw [zero_add]
    exact F.hasDisjoint_short_of_card_normal_le hq hRq hS
  | succ a ih =>
    have h1 : (a + 1 + 1) * q = (a + 1) * q + q := Nat.succ_mul _ _
    have h2 : (a + 1) * 3 ≤ (a + 1) * q := Nat.mul_le_mul_left _ hq2
    rcases le_or_gt q (F.normal S).card with h3 | h3
    · -- there are at least `q` normal terms
      obtain ⟨T, hTR, hT⟩ := exists_le_card_eq h3
      have hTN : ∀ g ∈ T, g ∈ F.N := fun g hg => (F.mem_normal.1 (Multiset.mem_of_le hTR hg)).2
      obtain ⟨U, rfl⟩ := Multiset.le_iff_exists_add.1 (hTR.trans (F.normal_le S))
      rw [F.normal_add, F.normal_eq_self hTN, Multiset.card_add] at hRq
      rw [Multiset.card_add] at hS
      have h4 := hasDisjoint_one.2 (F.exists_isProductOne_of_forall_mem_N hq hTN hT.ge)
      exact (h4.add (ih (S := U) (by omega) (by omega))).mono_num (by omega)
    · rcases Nat.lt_or_ge ((F.normal S).card + 1) q with h4 | h4
      · exact F.hasDisjoint_short_of_card_normal_le hq (by omega) (by omega)
      · -- there are `q - 1` normal terms, one of which is discarded
        obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < (F.normal S).card)
        obtain ⟨hzS, hzN⟩ := F.mem_normal.1 hz
        obtain ⟨U, rfl⟩ := Multiset.exists_cons_of_mem hzS
        have h5 : (F.normal (z ::ₘ U)).card = 1 + (F.normal U).card := by
          rw [← Multiset.singleton_add, F.normal_add, F.normal_eq_self (by simpa using hzN),
            Multiset.card_add, Multiset.card_singleton]
        rw [Multiset.card_cons] at hS
        exact (F.hasDisjoint_short_of_card_normal_le hq (S := U) (by omega) (by omega)).mono_seq
          (Multiset.le_cons_self U z)

/-- `loc:thm:dihedral`, first assertion: if `M = 2`, then `LA_s(A,b)` holds for all `A, b ≥ 1`. The
tree used in the paper is replaced by an induction on the normal terms, see `exists_vertices`. -/
theorem LAs_of_two (F : FrobeniusData Q 2 q) (hq : q.Prime) {A b : ℕ} (hA : 1 ≤ A) (hb : 1 ≤ b) :
    F.LAs A b := by
  intro S hS
  have h1 : 1 ≤ A * q := Nat.mul_pos hA hq.pos
  rcases Nat.lt_or_ge ((F.normal S).card + 1) (A * q) with h2 | h2
  · left
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hA
    exact (F.hasDisjoint_short_of_card_normal_le_mul hq a (b := b) (by omega) (by omega)).mono_num
      (by omega)
  · right
    have h3 := F.card_external_add_card_normal S
    exact (F.hasDisjoint_isBlock_N two_pos S).mono_num (by omega)

/-- `loc:thm:dihedral`, second assertion: if `M = 2`, the `N`-blocks in the second case of
`LA_s(A,b)` may be chosen to be single terms of `N` or pairs of reflections, since every `N`-block
contains a subsequence of one of these two forms. -/
theorem LAs_of_two_blocks (F : FrobeniusData Q 2 q) (hq : q.Prime) {A b : ℕ} (hA : 1 ≤ A)
    (hb : 1 ≤ b) {S : Multiset Q} (hS : S.card = A * q + b * 2 - 1) :
    HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ q) (A + b - 1) S ∨
      HasDisjoint (fun B => (∃ g ∈ F.N, B = {g}) ∨ (∃ g h, g ∉ F.N ∧ h ∉ F.N ∧ B = {g, h}))
        (A * q + b - 1) S :=
  (F.LAs_of_two hq hA hb S hS).imp_right fun h =>
    h.mono_of_exists_le fun _ _ hB => F.exists_le_of_isBlock hB

end FrobeniusData

end Davenport

/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Davenport.Invariants.Defs
public import Davenport.Metacyclic.Defs
public import Davenport.Primary.GroupAlgebraFiltration
public import Mathlib.GroupTheory.Frattini

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# The ordered Davenport constant

This file proves `pp:thm:ordinary` (Section 7 of arXiv:2612.37532v1). The upper bound for ordered
sequences comes from `Davenport.exists_sublist_prod_eq_one_of_primary`; the lower bound is given by
the sequence `x^{[m-1]} y₁^{[p^{b₁}-1]} ⋯ y_s^{[p^{b_s}-1]}`, which is product-one free, and the two
constants are compared by the inequality `𝖽(X) + 1 ≤ D_ord(X)`, valid for every finite group.

## Main results

* `Davenport.orderedDavenport_le_card` : `D_ord(X) ≤ |X|` for every finite group `X`.
* `Davenport.smallDavenport_one_add_one_le_orderedDavenport` : `𝖽(X) + 1 ≤ D_ord(X)` for every
  finite group `X`.
* `Davenport.orderOf_sub_one_add_sum_le_smallDavenport_one` : the lower bound for `𝖽(X)`, for any
  finite abelian normal subgroup `A` of `X` with `A ⊓ ⟨x⟩ = 1`.
* `Davenport.orderedDavenport_eq_and_smallDavenport_eq` : `pp:thm:ordinary`, where the action of `x`
  on `A / Φ(A)` is described by `x⁻¹ v x = v ^ ξ w ^ p`.
* `Davenport.orderedDavenport_eq_and_smallDavenport_eq_of_frattini` : the same theorem, where `Φ(A)`
  is the Frattini subgroup `frattini A` of Mathlib.
* `Davenport.IsSplitMetacyclic.orderedDavenport_eq_of_primary` and
  `Davenport.IsSplitMetacyclic.smallDavenport_one_eq_of_primary` : the case of the split metacyclic
  groups `G(r p ^ a, p ^ b, λ)` with `ord_p(λ) = r`, used in `pp:thm:primary` for `k = 1`.
-/

@[expose] public section

namespace Davenport

/-! ### The ordered Davenport constant of a finite group -/

section Finite

variable {X : Type*} [Group X] [Finite X]

/-- Over a finite group `X`, an ordered sequence of length at least `|X|` contains a non-empty block
of consecutive terms with product `1`. -/
private theorem exists_sublist_prod_eq_one_of_card_le {l : List X} (hl : Nat.card X ≤ l.length) :
    ∃ t : List X, t.Sublist l ∧ t ≠ [] ∧ t.prod = 1 := by
  have := Fintype.ofFinite X
  obtain ⟨i, j, hij, h⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (l.length + 1) => (l.take i).prod)
    (by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; omega)
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm h.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
  have hlt' : (i : ℕ) < j := hlt
  have hj : (j : ℕ) ≤ l.length := Nat.le_of_lt_succ j.isLt
  refine ⟨(l.drop i).take (j - i), (List.take_sublist _ _).trans (List.drop_sublist _ _), ?_, ?_⟩
  · rw [← List.length_pos_iff]
    simp only [List.length_take, List.length_drop]
    omega
  · have hsplit : l.take j = l.take i ++ (l.drop i).take (j - i) := by
      rw [← List.take_add]; congr 1; omega
    rw [hsplit, List.prod_append] at h
    exact mul_eq_left.1 h.symm

/-- `D_ord(X)` is a positive integer with the defining property. -/
theorem orderedDavenport_mem : 1 ≤ orderedDavenport X ∧
    ∀ l : List X, l.length = orderedDavenport X →
      ∃ t : List X, t.Sublist l ∧ t ≠ [] ∧ t.prod = 1 :=
  Nat.sInf_mem (s := {ℓ : ℕ | 1 ≤ ℓ ∧ ∀ l : List X, l.length = ℓ →
    ∃ t : List X, t.Sublist l ∧ t ≠ [] ∧ t.prod = 1})
    ⟨Nat.card X, Nat.card_pos, fun _ hl => exists_sublist_prod_eq_one_of_card_le hl.ge⟩

variable (X) in
/-- `D_ord(X) ≤ |X|`. -/
theorem orderedDavenport_le_card : orderedDavenport X ≤ Nat.card X :=
  Nat.sInf_le ⟨Nat.card_pos, fun _ hl => exists_sublist_prod_eq_one_of_card_le hl.ge⟩

/-- Every ordered sequence of length at least `D_ord(X)` has a product-one subsequence. -/
theorem exists_sublist_of_orderedDavenport_le {l : List X} (hl : orderedDavenport X ≤ l.length) :
    ∃ t : List X, t.Sublist l ∧ t ≠ [] ∧ t.prod = 1 := by
  obtain ⟨t, ht, h⟩ := orderedDavenport_mem.2 (l.take (orderedDavenport X))
    (by rw [List.length_take, min_eq_left hl])
  exact ⟨t, ht.trans (List.take_sublist _ _), h⟩

/-- A single product-one subsequence is a disjoint family with one member. -/
private theorem hasDisjoint_one {G : Type*} {P : Multiset G → Prop} {S T : Multiset G} (hT : T ≤ S)
    (h : P T) : HasDisjoint P 1 S :=
  ⟨{T}, by simp, by simpa using h, by simpa using hT⟩

/-- A sequence without product-one subsequences is shorter than `D_ord(X)`. -/
private theorem card_lt_orderedDavenport {S : Multiset X} (hS : ¬ HasDisjoint IsProductOne 1 S) :
    S.card < orderedDavenport X := by
  by_contra! h
  induction S using Quotient.inductionOn with
  | h l =>
    obtain ⟨t, ht, hne, h1⟩ := exists_sublist_of_orderedDavenport_le (l := l) (by simpa using h)
    exact hS (hasDisjoint_one (T := (t : Multiset X)) ht.subperm ⟨by simpa using hne, t, rfl, h1⟩)

variable (X) in
/-- `𝖽(X) + 1 ≤ D_ord(X)` for every finite group `X`. -/
theorem smallDavenport_one_add_one_le_orderedDavenport :
    smallDavenport 1 X + 1 ≤ orderedDavenport X := by
  have h : smallDavenport 1 X ≤ orderedDavenport X - 1 := by
    refine csSup_le' ?_
    rintro _ ⟨S, rfl, hS⟩
    exact Nat.le_sub_one_of_lt (card_lt_orderedDavenport hS)
  have := (orderedDavenport_mem (X := X)).1
  omega

/-- The set defining `𝖽(X)` is bounded. -/
private theorem card_le_smallDavenport_one {S : Multiset X}
    (hS : ¬ HasDisjoint IsProductOne 1 S) : S.card ≤ smallDavenport 1 X := by
  refine le_csSup ⟨orderedDavenport X, ?_⟩ ⟨S, rfl, hS⟩
  rintro _ ⟨T, rfl, hT⟩
  exact (card_lt_orderedDavenport hT).le

end Finite

/-! ### The lower bound -/

section LowerBound

/-- A subsequence of `U + V` is the sum of a subsequence of `U` and one of `V`. -/
private theorem exists_add_of_le_add {α : Type*} {T U V : Multiset α} (h : T ≤ U + V) :
    ∃ T₁ ≤ U, ∃ T₂ ≤ V, T = T₁ + T₂ := by
  classical
  refine ⟨T ∩ U, Multiset.inter_le_right, T - U, ?_, ?_⟩
  · rwa [tsub_le_iff_left]
  · rw [add_comm, Multiset.sub_add_inter]

/-- A subsequence of `∏ᵢ (a i)^{[n i]}` has the form `∏ᵢ (a i)^{[c i]}`, with `c i ≤ n i`. -/
private theorem exists_replicate_of_le_sum {α ι : Type*} (s : Finset ι) (n : ι → ℕ) (a : ι → α)
    {T : Multiset α} (h : T ≤ ∑ i ∈ s, Multiset.replicate (n i) (a i)) :
    ∃ c : ι → ℕ, (∀ i, c i ≤ n i) ∧ T = ∑ i ∈ s, Multiset.replicate (c i) (a i) := by
  classical
  induction s using Finset.induction_on generalizing T with
  | empty => exact ⟨0, fun i => Nat.zero_le _, by simpa using h⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi] at h
    obtain ⟨T₁, h₁, T₂, h₂, rfl⟩ := exists_add_of_le_add h
    obtain ⟨u, hu, rfl⟩ := Multiset.le_replicate_iff.1 h₁
    obtain ⟨c, hc, rfl⟩ := ih h₂
    refine ⟨Function.update c i u, fun j => ?_, ?_⟩
    · rcases eq_or_ne j i with rfl | hj
      · simpa using hu
      · simpa [hj] using hc j
    · rw [Finset.sum_insert hi, Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]

private theorem map_sum_replicate {α β ι : Type*} (f : α → β) (s : Finset ι) (c : ι → ℕ)
    (a : ι → α) : (∑ i ∈ s, Multiset.replicate (c i) (a i)).map f =
      ∑ i ∈ s, Multiset.replicate (c i) (f (a i)) := by
  rw [← Multiset.coe_mapAddMonoidHom, map_sum]
  simp only [Multiset.coe_mapAddMonoidHom, Multiset.map_replicate]

private theorem prod_map_pow_eq {M α : Type*} [Monoid M] (z : M) (k : α → ℕ) (l : List α) :
    (l.map fun g => z ^ k g).prod = z ^ (l.map k).sum := by
  induction l with
  | nil => simp
  | cons g l ih => simp [ih, pow_add]

/-- If `A ⊓ ⟨x⟩ = 1`, a product-one sequence `x^{[c]} T`, with `T` over the normal subgroup `A` and
`c < ord(x)`, has `c = 0`. -/
private theorem eq_zero_of_one_mem_prodSet {X : Type*} [Group X] {A : Subgroup X} [A.Normal]
    {x : X} (hinf : A ⊓ Subgroup.zpowers x = ⊥) {c : ℕ} (hc : c < orderOf x) {T : Multiset X}
    (hT : ∀ g ∈ T, g ∈ A) (h : 1 ∈ prodSet (Multiset.replicate c x + T)) : c = 0 := by
  classical
  by_contra hc0
  have hxA : x ∉ A := fun hx => by
    have : x ∈ A ⊓ Subgroup.zpowers x := ⟨hx, Subgroup.mem_zpowers x⟩
    rw [hinf, Subgroup.mem_bot] at this
    rw [this, orderOf_one] at hc
    omega
  obtain ⟨l, hl, hprod⟩ := h
  let k : X → ℕ := fun g => if g ∈ A then 0 else 1
  have hk : ∀ g ∈ l, QuotientGroup.mk' A g = QuotientGroup.mk' A x ^ k g := by
    intro g hg
    rw [← Multiset.mem_coe, hl, Multiset.mem_add] at hg
    rcases hg with hg | hg
    · rw [Multiset.eq_of_mem_replicate hg]
      simp [k, hxA]
    · simp [k, hT g hg]
  have hsum : (l.map k).sum = c := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, hl, Multiset.map_add, Multiset.sum_add,
      Multiset.map_replicate, Multiset.sum_replicate, Multiset.sum_eq_zero]
    · simp [k, hxA]
    · intro m hm
      obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.1 hm
      simp [k, hT g hg]
  have hpow : x ^ c ∈ A := by
    have h1 := congrArg (QuotientGroup.mk' A) hprod
    rw [map_list_prod, List.map_congr_left hk, prod_map_pow_eq, hsum, map_one, ← map_pow] at h1
    exact (QuotientGroup.eq_one_iff _).1 h1
  have : x ^ c ∈ A ⊓ Subgroup.zpowers x := ⟨hpow, Subgroup.npow_mem_zpowers x c⟩
  rw [hinf, Subgroup.mem_bot] at this
  exact pow_ne_one_of_lt_orderOf hc0 hc this

/-- The sequence `∏ᵢ yᵢ^{[n i - 1]}` over the direct product of the cyclic groups `⟨yᵢ⟩` of orders
`n i` has no non-empty subsequence with product `1`. -/
private theorem eq_zero_of_prod_pow_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] {n c : ι → ℕ}
    (hc : ∀ i, c i < n i)
    (h : ∏ i, Multiplicative.ofAdd (Pi.single i 1 : ∀ i, ZMod (n i)) ^ c i = 1) (i : ι) :
    c i = 0 := by
  have h' := congrFun (congrArg Multiplicative.toAdd h) i
  rw [toAdd_prod, Finset.sum_apply, Finset.sum_eq_single i] at h'
  · have : ((c i : ℕ) : ZMod (n i)) = 0 := by simpa using h'
    exact Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).1 this) (hc i)
  · intro j _ hj
    simp [hj]
  · simp

/-- Let `A` be a normal subgroup of `X`, direct product of cyclic groups `⟨yᵢ⟩` of orders `n i`,
with `A ⊓ ⟨x⟩ = 1` and `ord(x) = m`. The sequence `x^{[m-1]} ∏ᵢ yᵢ^{[n i - 1]}` has no product-one
subsequence. -/
private theorem not_isProductOne_of_le {X : Type*} [Group X] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ι → ℕ} (hn : ∀ i, 0 < n i) (A : Subgroup X) [A.Normal]
    (e : A ≃* Multiplicative (∀ i, ZMod (n i))) {x : X} (hx : 0 < orderOf x)
    (hinf : A ⊓ Subgroup.zpowers x = ⊥) {T : Multiset X}
    (hT : T ≤ Multiset.replicate (orderOf x - 1) x +
      ∑ i, Multiset.replicate (n i - 1) (e.symm (.ofAdd (Pi.single i 1)) : X)) :
    ¬ IsProductOne T := by
  rintro ⟨hT0, hT1⟩
  obtain ⟨T₁, h₁, T₂, h₂, rfl⟩ := exists_add_of_le_add hT
  obtain ⟨u, hu, rfl⟩ := Multiset.le_replicate_iff.1 h₁
  obtain ⟨c, hc, rfl⟩ := exists_replicate_of_le_sum _ _ _ h₂
  have hu0 : u = 0 := by
    refine eq_zero_of_one_mem_prodSet hinf (by omega) (fun g hg => ?_) hT1
    obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 hg
    rw [Multiset.eq_of_mem_replicate hi]
    exact Subtype.property _
  subst hu0
  rw [Multiset.replicate_zero, zero_add] at hT0 hT1
  obtain ⟨l, hl, hprod⟩ := hT1
  have hlA : ∀ g ∈ l, g ∈ A := by
    intro g hg
    rw [← Multiset.mem_coe, hl] at hg
    obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 hg
    rw [Multiset.eq_of_mem_replicate hi]
    exact Subtype.property _
  lift l to List A using hlA
  have hl' : (l : Multiset A) =
      ∑ i, Multiset.replicate (c i) (e.symm (.ofAdd (Pi.single i 1))) := by
    apply Multiset.map_injective Subtype.val_injective
    rw [Multiset.map_coe, hl, map_sum_replicate]
  have hprod' : l.prod = 1 := Subtype.ext (by rw [Subgroup.val_list_prod, hprod]; rfl)
  have hpow : ∏ i, Multiplicative.ofAdd (Pi.single i 1 : ∀ i, ZMod (n i)) ^ c i = 1 := by
    have h1 := congrArg e hprod'
    rw [map_list_prod, ← Multiset.prod_coe, ← Multiset.map_coe, hl', map_sum_replicate,
      Multiset.prod_sum, map_one] at h1
    simpa only [Multiset.prod_replicate, MulEquiv.apply_symm_apply] using h1
  have hc0 := eq_zero_of_prod_pow_eq_one (fun i => by have := hc i; have := hn i; omega) hpow
  exact hT0 (Finset.sum_eq_zero fun i _ => by rw [hc0 i, Multiset.replicate_zero])

/-- **`pp:thm:ordinary`, lower bound.** Let `A` be a normal subgroup of the finite group `X`,
isomorphic to a direct product of cyclic groups `⟨yᵢ⟩` of orders `n i`, and let `x` be an element of
order `m` with `A ⊓ ⟨x⟩ = 1`. Then the product-one free sequence `x^{[m-1]} ∏ᵢ yᵢ^{[n i - 1]}` gives
`m - 1 + ∑ i, (n i - 1) ≤ 𝖽(X)`. Nothing is assumed on the orders or on the action of `x`. -/
theorem orderOf_sub_one_add_sum_le_smallDavenport_one {X : Type*} [Group X] [Finite X] {ι : Type*}
    [Fintype ι] {n : ι → ℕ} (hn : ∀ i, 0 < n i) (A : Subgroup X) [A.Normal]
    (e : A ≃* Multiplicative (∀ i, ZMod (n i))) {x : X}
    (hinf : A ⊓ Subgroup.zpowers x = ⊥) :
    orderOf x - 1 + ∑ i, (n i - 1) ≤ smallDavenport 1 X := by
  classical
  have h := card_le_smallDavenport_one (X := X)
    (S := Multiset.replicate (orderOf x - 1) x +
      ∑ i, Multiset.replicate (n i - 1) (e.symm (.ofAdd (Pi.single i 1)) : X)) ?_
  · simpa using h
  · rintro ⟨F, hF, hP, hle⟩
    obtain ⟨T, rfl⟩ := Multiset.card_eq_one.1 hF
    rw [Multiset.sum_singleton] at hle
    exact not_isProductOne_of_le hn A e (orderOf_pos x) hinf hle
      (hP T (Multiset.mem_singleton_self T))

end LowerBound

/-! ### The theorem -/

section Theorem

variable {p : ℕ} [Fact p.Prime]

/-- **`pp:thm:ordinary`.** Let `p` be a prime and `r ∣ p - 1`. Let `A` be the direct product of
cyclic groups of orders `p ^ b i` and let `X` be the semidirect product of `A` by a cyclic group
`⟨x⟩` of order `r p ^ a`, with `A` normal in `X`. Suppose that `x` acts on `A / Φ(A) = A / A ^ p` as
multiplication by an element `ξ` of order `r` of `𝔽_pˣ`, represented here by an integer. Then
`D_ord(X) = 𝖽(X) + 1 = r p ^ a + ∑ i, (p ^ b i - 1)`.

The hypotheses `s ≥ 1` and `b_ν ≥ 1` of the paper are not needed, and `X` is not assumed to be
finite, since this follows from the other hypotheses. See
`orderedDavenport_eq_and_smallDavenport_eq_of_frattini` for the version with `Φ(A)`. -/
theorem orderedDavenport_eq_and_smallDavenport_eq {X : Type*} [Group X] {ι : Type*} [Fintype ι]
    {b : ι → ℕ} (A : Subgroup X) [A.Normal] (e : A ≃* Multiplicative (∀ i, ZMod (p ^ b i)))
    {x : X} {r a : ℕ} (hr : r ∣ p - 1) (hx : orderOf x = r * p ^ a)
    (hinf : A ⊓ Subgroup.zpowers x = ⊥) (hsup : A ⊔ Subgroup.zpowers x = ⊤)
    {ξ : ℤ} (hξ : orderOf (ξ : ZMod p) = r)
    (hact : ∀ v ∈ A, ∃ w ∈ A, x⁻¹ * v * x = v ^ ξ * w ^ p) :
    orderedDavenport X = r * p ^ a + ∑ i, (p ^ b i - 1) ∧
      smallDavenport 1 X + 1 = r * p ^ a + ∑ i, (p ^ b i - 1) := by
  classical
  have hp : p.Prime := Fact.out
  have hr0 : 0 < r := Nat.pos_of_dvd_of_pos hr (Nat.sub_pos_of_lt hp.one_lt)
  have hm : 0 < orderOf x := hx ▸ Nat.mul_pos hr0 (pow_pos hp.pos a)
  -- `X` is finite
  have hfinx : Finite (Subgroup.zpowers x) :=
    Nat.finite_of_card_ne_zero (by rw [Nat.card_zpowers]; exact hm.ne')
  have hne (i : ι) : NeZero (p ^ b i) := ⟨(pow_pos hp.pos _).ne'⟩
  have hfinA : Finite A := Finite.of_equiv _ (e.toEquiv.trans Multiplicative.toAdd).symm
  have hfin : Finite X := by
    rw [← Set.finite_univ_iff, ← Subgroup.coe_top, ← hsup, Subgroup.normal_mul]
    exact (Set.toFinite (A : Set X)).mul (Set.toFinite (Subgroup.zpowers x : Set X))
  -- the three inequalities
  have h₁ : orderedDavenport X ≤ r * p ^ a + ∑ i, (p ^ b i - 1) := by
    refine Nat.sInf_le ⟨?_, exists_sublist_prod_eq_one_of_primary A e hr ?_ hsup hξ hact⟩
    · rw [← hx]; omega
    · rw [← hx, pow_orderOf_eq_one]
  have h₂ := smallDavenport_one_add_one_le_orderedDavenport X
  have h₃ := orderOf_sub_one_add_sum_le_smallDavenport_one (fun i => pow_pos hp.pos (b i)) A e hinf
  rw [← hx] at *
  omega

/-- In a direct product `A` of cyclic groups of orders `p ^ b i`, every element of the Frattini
subgroup is a `p`-th power, i.e. `Φ(A) ≤ A ^ p`. -/
theorem exists_pow_eq_of_mem_frattini {A : Type*} [Group A] {ι : Type*} {b : ι → ℕ}
    (e : A ≃* Multiplicative (∀ i, ZMod (p ^ b i))) {v : A} (hv : v ∈ frattini A) :
    ∃ w, w ^ p = v := by
  have hp : p.Prime := Fact.out
  have key (i : ι) : ∃ d : ZMod (p ^ b i), p • d = (e v).toAdd i := by
    rcases eq_or_ne (b i) 0 with hb | hb
    · have : Subsingleton (ZMod (p ^ b i)) := by rw [hb, pow_zero]; infer_instance
      exact ⟨0, Subsingleton.elim _ _⟩
    -- the `i`-th coordinate modulo `p` maps `Φ(A)` to `Φ(C_p) = 1`
    let g : (∀ i, ZMod (p ^ b i)) →+ ZMod p :=
      (ZMod.castHom (dvd_pow_self p hb) (ZMod p)).toAddMonoidHom.comp
        (Pi.evalAddMonoidHom (fun i => ZMod (p ^ b i)) i)
    have hg : Function.Surjective g :=
      (ZMod.castHom_surjective (dvd_pow_self p hb)).comp (Function.surjective_eval i)
    have hbot : IsCoatom (⊥ : Subgroup (Multiplicative (ZMod p))) := by
      apply Subgroup.isCoatom_of_index_prime
      simpa using hp
    have h1 : g.toMultiplicative.comp e.toMonoidHom v = 1 := Subgroup.mem_bot.1
      (frattini_le_coatom hbot (frattini_le_comap_frattini_of_surjective
        (φ := g.toMultiplicative.comp e.toMonoidHom) (hg.comp e.surjective) hv))
    have h2 : ZMod.castHom (dvd_pow_self p hb) (ZMod p) ((e v).toAdd i) = 0 :=
      congrArg Multiplicative.toAdd h1
    have : NeZero (p ^ b i) := ⟨(pow_pos hp.pos _).ne'⟩
    rw [← ZMod.natCast_zmod_val ((e v).toAdd i), map_natCast, ZMod.natCast_eq_zero_iff] at h2
    obtain ⟨k, hk⟩ := h2
    refine ⟨k, ?_⟩
    rw [← ZMod.natCast_zmod_val ((e v).toAdd i), hk, nsmul_eq_mul, Nat.cast_mul]
  choose d hd using key
  refine ⟨e.symm (.ofAdd d), e.injective ?_⟩
  rw [map_pow, MulEquiv.apply_symm_apply, ← ofAdd_nsmul]
  exact congrArg Multiplicative.ofAdd (funext hd)

/-- **`pp:thm:ordinary`**, with the hypothesis on the action in the words of the paper: `x` acts on
`A / Φ(A)` as multiplication by `ξ`, where `Φ(A)` is the Frattini subgroup. -/
theorem orderedDavenport_eq_and_smallDavenport_eq_of_frattini {X : Type*} [Group X] {ι : Type*}
    [Fintype ι] {b : ι → ℕ} (A : Subgroup X) [A.Normal]
    (e : A ≃* Multiplicative (∀ i, ZMod (p ^ b i)))
    {x : X} {r a : ℕ} (hr : r ∣ p - 1) (hx : orderOf x = r * p ^ a)
    (hinf : A ⊓ Subgroup.zpowers x = ⊥) (hsup : A ⊔ Subgroup.zpowers x = ⊤)
    {ξ : ℤ} (hξ : orderOf (ξ : ZMod p) = r)
    (hact : ∀ v : A, ∃ w ∈ frattini A, x⁻¹ * v * x = v ^ ξ * w) :
    orderedDavenport X = r * p ^ a + ∑ i, (p ^ b i - 1) ∧
      smallDavenport 1 X + 1 = r * p ^ a + ∑ i, (p ^ b i - 1) := by
  refine orderedDavenport_eq_and_smallDavenport_eq A e hr hx hinf hsup hξ fun v hv => ?_
  obtain ⟨w, hw, h⟩ := hact ⟨v, hv⟩
  obtain ⟨u, rfl⟩ := exists_pow_eq_of_mem_frattini e hw
  exact ⟨u, u.property, by simpa using h⟩

/-- In a split metacyclic group, `x⁻¹ v x = v ^ λ` for every `v ∈ ⟨y⟩`. -/
private theorem IsSplitMetacyclic.conj_zpow_y {G : Type*} [Group G] {m n : ℕ} {lam : ℤ} {x y : G}
    (h : IsSplitMetacyclic m n lam x y) (k : ℤ) : x⁻¹ * y ^ k * x = (y ^ k) ^ lam := by
  have := conj_zpow (i := k) (a := x⁻¹) (b := y)
  rw [inv_inv, h.conj_y] at this
  rw [← this, ← zpow_mul, ← zpow_mul, mul_comm]

/-- The subgroup `⟨y⟩` of a split metacyclic group is normal. -/
private theorem IsSplitMetacyclic.normal_zpowers {G : Type*} [Group G] {m n : ℕ} {lam : ℤ} {x y : G}
    (h : IsSplitMetacyclic m n lam x y) : (Subgroup.zpowers y).Normal := by
  have hfin : Finite (Subgroup.zpowers y) :=
    Nat.finite_of_card_ne_zero (by rw [Nat.card_zpowers, h.orderOf_y]; exact h.pos_right.ne')
  rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff, ← h.sup_eq_top, sup_le_iff]
  refine ⟨Subgroup.le_normalizer, ?_⟩
  rw [Subgroup.zpowers_le, ← inv_mem_iff]
  refine Subgroup.mem_normalizer_fintype fun g hg => ?_
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
  rw [inv_inv, h.conj_zpow_y]
  exact Subgroup.zpow_mem _ hg _

/-- `pp:thm:ordinary` for a split metacyclic group `G(r p ^ a, p ^ b, λ)` with `ord_p(λ) = r`. -/
private theorem IsSplitMetacyclic.primary_aux {G : Type*} [Group G] {b r a : ℕ} {lam : ℤ}
    {x y : G} (h : IsSplitMetacyclic (r * p ^ a) (p ^ b) lam x y)
    (hr : orderOf (lam : ZMod p) = r) :
    orderedDavenport G = p ^ b + r * p ^ a - 1 ∧ smallDavenport 1 G = p ^ b + r * p ^ a - 2 := by
  have hp : p.Prime := Fact.out
  have hr0 : 0 < r := Nat.pos_of_mul_pos_right h.pos_left
  have hlam : (lam : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, orderOf_zero] at hr
    omega
  have := h.normal_zpowers
  -- `⟨y⟩` is cyclic of order `p ^ b`
  let e₀ : Multiplicative (ZMod (p ^ b)) ≃* Subgroup.zpowers y :=
    zmodMulEquivOfGenerator (g := ⟨y, Subgroup.mem_zpowers y⟩)
      (by
        rintro ⟨v, k, rfl⟩
        exact ⟨k, rfl⟩)
      (by rw [Nat.card_zpowers, h.orderOf_y])
  let e : Subgroup.zpowers y ≃* Multiplicative (∀ _ : Unit, ZMod (p ^ b)) :=
    e₀.symm.trans (AddEquiv.toMultiplicative (AddEquiv.funUnique Unit (ZMod (p ^ b))).symm)
  have hmain := orderedDavenport_eq_and_smallDavenport_eq (b := fun _ : Unit => b)
    (Subgroup.zpowers y) e (hr ▸ ZMod.orderOf_dvd_card_sub_one hlam) h.orderOf_x h.inf_eq_bot
    h.sup_eq_top hr fun v hv => ⟨1, one_mem _, ?_⟩
  · have h1 : 1 ≤ p ^ b := h.pos_right
    have h2 : 1 ≤ r * p ^ a := h.pos_left
    simp only [Finset.univ_unique, Finset.sum_singleton] at hmain
    omega
  · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hv
    rw [one_pow, mul_one, h.conj_zpow_y]

/-- `pp:thm:ordinary` for split metacyclic groups: if `ord_p(λ) = r`, then
`D_ord(G) = p ^ b + r p ^ a - 1` for `G = G(r p ^ a, p ^ b, λ)`. -/
theorem IsSplitMetacyclic.orderedDavenport_eq_of_primary {G : Type*} [Group G] {b r a : ℕ}
    {lam : ℤ} {x y : G} (h : IsSplitMetacyclic (r * p ^ a) (p ^ b) lam x y)
    (hr : orderOf (lam : ZMod p) = r) : orderedDavenport G = p ^ b + r * p ^ a - 1 :=
  (h.primary_aux hr).1

/-- The case `k = 1` of `pp:thm:primary`, which the paper deduces from `pp:thm:ordinary`: if
`ord_p(λ) = r`, then `𝖽(G) = p ^ b + r p ^ a - 2` for `G = G(r p ^ a, p ^ b, λ)`. No inequality
between `r p ^ a` and `p ^ b` is needed here. -/
theorem IsSplitMetacyclic.smallDavenport_one_eq_of_primary {G : Type*} [Group G] {b r a : ℕ}
    {lam : ℤ} {x y : G} (h : IsSplitMetacyclic (r * p ^ a) (p ^ b) lam x y)
    (hr : orderOf (lam : ZMod p) = r) : smallDavenport 1 G = p ^ b + r * p ^ a - 2 :=
  (h.primary_aux hr).2

end Theorem

end Davenport

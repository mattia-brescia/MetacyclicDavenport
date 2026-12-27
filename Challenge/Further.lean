/-
Copyright (c) 2026 Mattia Brescia. Released under the Apache 2.0 license (see the file LICENSE).
Authors: Mattia Brescia, with the assistance of Claude (see README.md)
-/
module

public import Challenge.Main

/-!
# Challenge: further results of the paper

The other results of arXiv:2612.37532v1 which are of independent interest: the characterization of
zero-sum sequences of Section 5 (`thm:phase-lemma`), the cases of the local alternative of
Section 6 (`tr:prop:local-input`), the ordered Davenport constant of Section 7
(`pp:thm:ordinary`), and the results of Section 9.

The file imports only `Challenge/Main.lean`, i.e. Mathlib and the definitions repeated there, and
repeats the other definitions on which the statements depend. As in `Challenge/Main.lean`, the
proofs are `sorry` on purpose; `lake comparator --config=Audit/comparator/further.json` compares the
statements with those proved by the library.
-/

@[expose] public section

open scoped Pointwise

namespace Davenport

/-! ### Zero-sum sequences over cyclic groups -/

section Additive

/-- The finite set of the partial products `1, v₁, v₁v₂, …, v₁⋯v_{ℓ-1}` of the ordered sequence
`v₁ ⋯ v_ℓ` (proper initial segments, the empty one included). -/
@[to_additive partialSums /-- The finite set `𝒫(X) = {0, x₁, x₁ + x₂, …, x₁ + ⋯ + x_{ℓ-1}}` of the
partial sums of the proper initial segments of the ordered sequence `X = x₁ ⋯ x_ℓ`. -/]
def partialProds {G : Type*} [Monoid G] [DecidableEq G] (l : List G) : Finset G :=
  (l.dropLast.inits.map List.prod).toFinset

variable {A : Type*} [AddCommGroup A]

/-- `(Z; W₁, …, W_ℓ)` is an insertion configuration in `V`: the ordered sequences `Z, W₁, …, W_ℓ`
are non-empty, they have sum zero, and they are pairwise disjoint subsequences of `V`. -/
structure IsInsertionConfiguration (V : Multiset A) (Z : List A) (W : List (List A)) : Prop where
  head_ne_nil : Z ≠ []
  head_sum : Z.sum = 0
  ne_nil : ∀ w ∈ W, w ≠ []
  sum_eq_zero : ∀ w ∈ W, w.sum = 0
  le : (Z : Multiset A) + (W.map fun w : List A => (w : Multiset A)).sum ≤ V

/-- The weight `∑ⱼ |𝒫(Z) - 𝒫(Wⱼ)|` of the configuration `(Z; W₁, …, W_ℓ)`. -/
def insertionWeight [DecidableEq A] (Z : List A) (W : List (List A)) : ℕ :=
  (W.map fun w => (partialSums Z - partialSums w).card).sum

/-- **`thm:phase-lemma`**. Let `M ≥ 2` and let `V` be a zero-sum sequence of length `M` over
`C_M ∖ {0}`. Then every insertion configuration in `V` has weight less than `M` if and only if
either all the terms of `V` are equal, or `V = g^[M-2] w₁ w₂`, where `g` is a generator of `C_M` and
`w₁, w₂ ≠ g`. -/
theorem phase_lemma {M : ℕ} (hM : 2 ≤ M) (V : Multiset (ZMod M)) (h0 : (0 : ZMod M) ∉ V)
    (hsum : V.sum = 0) (hcard : V.card = M) :
    (¬ ∃ Z W, IsInsertionConfiguration V Z W ∧ M ≤ insertionWeight Z W) ↔
      (∃ b, V = Multiset.replicate M b) ∨
      (∃ g w₁ w₂, addOrderOf g = M ∧ w₁ ≠ g ∧ w₂ ≠ g ∧
        V = Multiset.replicate (M - 2) g + {w₁, w₂}) := sorry

end Additive

/-! ### The local alternative over Frobenius groups -/

/-- An `A`-block is a non-empty sequence whose terms can be ordered with product in `A`. -/
def IsBlock {G : Type*} [Group G] (A : Subgroup G) (B : Multiset G) : Prop :=
  B ≠ 0 ∧ ∃ a ∈ prodSet B, a ∈ A

/-- The structure of `Q = C_M ⋉ C_q` with faithful action: a surjective homomorphism onto the
cyclic group of order `M`, whose kernel has order `q` and contains the centralizer of each of its
non-identity elements. -/
structure FrobeniusData (Q : Type*) [Group Q] (M q : ℕ) where
  /-- The class of an element, i.e. its image in `Q / N ≃ C_M`. -/
  cls : Q →* Multiplicative (ZMod M)
  cls_surjective : Function.Surjective cls
  card_ker : Nat.card cls.ker = q
  mem_ker_of_commute : ∀ h ∈ cls.ker, h ≠ 1 → ∀ g : Q, Commute g h → g ∈ cls.ker

namespace FrobeniusData

variable {Q : Type*} [Group Q] {M q : ℕ}

/-- The Frobenius kernel `N ≃ C_q` of `Q`. -/
abbrev N (F : FrobeniusData Q M q) : Subgroup Q := F.cls.ker

/-- The short local alternative `LA_s(A,b)` (`loc:def:alternative`): every sequence over `Q` of
length `Aq + bM - 1` contains `A + b - 1` pairwise disjoint product-one subsequences of length at
most `q`, or `Aq + b - 1` pairwise disjoint `N`-blocks. -/
def LAs (F : FrobeniusData Q M q) (A b : ℕ) : Prop :=
  ∀ S : Multiset Q, S.card = A * q + b * M - 1 →
    HasDisjoint (fun T => IsProductOne T ∧ T.card ≤ q) (A + b - 1) S ∨
      HasDisjoint (IsBlock F.N) (A * q + b - 1) S

/-- **`tr:prop:local-input`**. Let `q = Mc + 1` be prime, where `M ≥ 2`, and let `A, b ≥ 1`. Then
`LA_s(A,b)` holds in `C_M ⋉ C_q` in each of the following cases: `M = 2`, or `(M,q) = (3,7)` and
`A ≥ b`; `c = 1`, `M ≥ 4` and `A ≥ M - 2`; `M ≥ 4`, `c ∈ {2,3}`, `A ≥ b - 1` and
`(A - b - M + 2)q + b(M + 1) - 2 ≥ 0`. -/
theorem local_input (F : FrobeniusData Q M q) (hM : 2 ≤ M) (hq : q.Prime) {c A b : ℕ}
    (hqM : q = M * c + 1) (hA : 1 ≤ A) (hb : 1 ≤ b)
    (h : (M = 2 ∨ (M = 3 ∧ q = 7 ∧ b ≤ A)) ∨ (c = 1 ∧ 4 ≤ M ∧ M ≤ A + 2) ∨
      (4 ≤ M ∧ (c = 2 ∨ c = 3) ∧ b ≤ A + 1 ∧
        0 ≤ ((A : ℤ) - b - M + 2) * q + b * (M + 1) - 2)) : F.LAs A b := sorry

end FrobeniusData

/-! ### The ordered Davenport constant -/

/-- The ordered Davenport constant `D_ord(G)`: the least positive integer `ℓ` such that every
ordered sequence of length `ℓ` over `G` has a non-empty (ordered) subsequence with product `1`. -/
noncomputable def orderedDavenport (G : Type*) [Monoid G] : ℕ :=
  sInf {ℓ : ℕ | 1 ≤ ℓ ∧ ∀ l : List G, l.length = ℓ →
    ∃ t : List G, t.Sublist l ∧ t ≠ [] ∧ t.prod = 1}

/-- **`pp:thm:ordinary`**. Let `p` be a prime, `r ∣ p - 1`, and let `X` be the semidirect product of
an abelian normal `p`-subgroup `A` of type `(p^{b₁}, …, p^{b_s})` and of a cyclic group `⟨x⟩` of
order `r p^a`. If `x` acts on `A / Φ(A)` as multiplication by an element `ξ` of order `r` of
`𝔽_pˣ`, then `D_ord(X) = 𝖽(X) + 1 = r p^a + ∑ᵢ (p^{bᵢ} - 1)`. -/
theorem orderedDavenport_eq_and_smallDavenport_eq_of_frattini {p : ℕ} [Fact p.Prime] {X : Type*}
    [Group X] {ι : Type*} [Fintype ι] {b : ι → ℕ} (A : Subgroup X) [A.Normal]
    (e : A ≃* Multiplicative (∀ i, ZMod (p ^ b i)))
    {x : X} {r a : ℕ} (hr : r ∣ p - 1) (hx : orderOf x = r * p ^ a)
    (hinf : A ⊓ Subgroup.zpowers x = ⊥) (hsup : A ⊔ Subgroup.zpowers x = ⊤)
    {ξ : ℤ} (hξ : orderOf (ξ : ZMod p) = r)
    (hact : ∀ v : A, ∃ w ∈ frattini A, x⁻¹ * v * x = v ^ ξ * w) :
    orderedDavenport X = r * p ^ a + ∑ i, (p ^ b i - 1) ∧
      smallDavenport 1 X + 1 = r * p ^ a + ∑ i, (p ^ b i - 1) := sorry

/-- **`pp:thm:ordinary`**, as in the introduction: if `A` is a finite abelian `p`-group and `C` is a
cyclic group acting on `A`, with kernel of `p`-power order and inducing a group of scalar
automorphisms on `A / Φ(A)`, then `D_ord(C ⋉ A) = 𝖽(C ⋉ A) + 1 = |C| + 𝖽(A)`. -/
theorem orderedDavenport_eq_card_add_smallDavenport {p : ℕ} [Fact p.Prime] {X : Type*} [Group X]
    [Finite X] (A C : Subgroup X) [A.Normal] [IsMulCommutative A] [IsCyclic C] (hA : IsPGroup p A)
    (hinf : A ⊓ C = ⊥) (hsup : A ⊔ C = ⊤)
    (hker : IsPGroup p (C ⊓ Subgroup.centralizer (A : Set X) : Subgroup X))
    (hact : ∀ c ∈ C, ∃ ξ : ℤ, ∀ v : A, ∃ w ∈ frattini A, (c⁻¹ * v * c : X) = (v : X) ^ ξ * w) :
    orderedDavenport X = Nat.card C + smallDavenport 1 A ∧
      smallDavenport 1 X + 1 = Nat.card C + smallDavenport 1 A := sorry

/-! ### Section 9 -/

/-- **`app:prop:nonfaithful`**. Let `G = G(m,n,λ)`, with `N = ⟨y⟩` and `C = ⟨x⟩`, and put
`K = C_C(N)`. Suppose that, for every prime divisor `p` of `|K|`, we have `v_p(m) ≤ v_p(n)` and
`λ ≡ 1 (mod p)`. Then `𝖽ₖ(G) = kn + m - 2` for every `k ≥ 1`. -/
theorem bass_multiwise_nonfaithful {m n : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hlam : lam ^ m ≡ 1 [ZMOD n])
    (hK : ∀ p : ℕ, p.Prime →
      p ∣ Nat.card (Subgroup.zpowers (PresentedGroup.of 0 : MetacyclicGroup m n lam) ⊓
        Subgroup.centralizer (Subgroup.zpowers (PresentedGroup.of 1 : MetacyclicGroup m n lam)) :
          Subgroup (MetacyclicGroup m n lam)) →
      padicValNat p m ≤ padicValNat p n ∧ lam ≡ 1 [ZMOD p]) {k : ℕ} (hk : 1 ≤ k) :
    smallDavenport k (MetacyclicGroup m n lam) = k * n + m - 2 := sorry

/-- **`app:cor:primary-nonfaithful`**. Let `G = G(m,p^b,λ)`, where `p` is a prime and `b ≥ 1`. The
following conditions are equivalent:

1. `𝖽ₖ(G) = kp^b + m - 2` for every `k ≥ 1`;
2. `m ≤ p^b` and `C_C(N)` is a `p`-group.

Moreover, if these conditions are satisfied, then `D_ord(G) = p^b + m - 1`. -/
theorem bass_multiwise_prime_pow_iff {m p b : ℕ} {lam : ℤ} (hm : 0 < m) (hp : p.Prime)
    (hb : 1 ≤ b) (hlam : lam ^ m ≡ 1 [ZMOD (p ^ b : ℕ)]) :
    ((∀ k : ℕ, 1 ≤ k → smallDavenport k (MetacyclicGroup m (p ^ b) lam) = k * p ^ b + m - 2) ↔
      m ≤ p ^ b ∧ IsPGroup p
        (Subgroup.zpowers (PresentedGroup.of 0 : MetacyclicGroup m (p ^ b) lam) ⊓
          Subgroup.centralizer
            (Subgroup.zpowers (PresentedGroup.of 1 : MetacyclicGroup m (p ^ b) lam)) :
              Subgroup (MetacyclicGroup m (p ^ b) lam))) ∧
    (m ≤ p ^ b ∧ IsPGroup p
        (Subgroup.zpowers (PresentedGroup.of 0 : MetacyclicGroup m (p ^ b) lam) ⊓
          Subgroup.centralizer
            (Subgroup.zpowers (PresentedGroup.of 1 : MetacyclicGroup m (p ^ b) lam)) :
              Subgroup (MetacyclicGroup m (p ^ b) lam)) →
      orderedDavenport (MetacyclicGroup m (p ^ b) lam) = p ^ b + m - 1) := sorry

/-- **`app:cor:central-quotients`**. Let `G = G(m,n,λ)`, where `ord_n(λ) = m`, and let `Z` be a
subgroup of the centre of `G`. Then `𝖽ₖ(G/Z) = kn/|Z| + m - 2` for every `k ≥ 1`. -/
theorem bass_multiwise_quotient_center {m n : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hlam : lam ^ m ≡ 1 [ZMOD n]) (hord : orderOf (lam : ZMod n) = m)
    (Z : Subgroup (MetacyclicGroup m n lam)) [Z.Normal]
    (hZ : Z ≤ Subgroup.center (MetacyclicGroup m n lam)) {k : ℕ} (hk : 1 ≤ k) :
    smallDavenport k (MetacyclicGroup m n lam ⧸ Z) = k * (n / Nat.card Z) + m - 2 := sorry

/-- **`cor:congruence`**. Let `G = G(m,n,λ)`, where `ord_n(λ) = m`, let `r` be a positive integer
and put `h = gcd(n, r)` and `ℓ = lcm(n, r)`. If `gcd(m, h) = 1` and `λ ≡ 1 (mod h)`, then, for every
`k ≥ 1`, the least length of a sequence over `G` which guarantees `k` pairwise disjoint product-one
subsequences, each of length divisible by `r`, is `kℓ + mh - 1`. -/
theorem isLeast_dvd_card_of_faithful {m n r : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hlam : lam ^ m ≡ 1 [ZMOD n]) (hord : orderOf (lam : ZMod n) = m) (hr : 0 < r)
    (hmh : Nat.Coprime m (Nat.gcd n r)) (hlamh : lam ≡ 1 [ZMOD (Nat.gcd n r : ℕ)]) {k : ℕ}
    (hk : 1 ≤ k) :
    IsLeast {s : ℕ | ∀ S : Multiset (MetacyclicGroup m n lam), s ≤ S.card →
      HasDisjoint (fun T => IsProductOne T ∧ r ∣ T.card) k S}
      (k * Nat.lcm n r + m * Nat.gcd n r - 1) := sorry

/-- **`cor:eta`**. Let `G = G(m,n,λ)` and suppose that, for every prime divisor `p` of `|C_C(N)|`,
we have `v_p(m) ≤ v_p(n)` and `λ ≡ 1 (mod p)`. If `m ∤ n` or `ord_q(λ) = m` for some prime divisor
`q` of `n`, then, for every `k ≥ 1`, the least length of a sequence over `G` which guarantees `k`
pairwise disjoint non-empty product-one subsequences, each of length at most `exp(G)`, is
`kn + m - 1`. In particular, `η(G) = 𝗌_{≤exp(G)}(G) = n + m - 1`. -/
theorem short_constants_exponent {m n : ℕ} {lam : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hlam : lam ^ m ≡ 1 [ZMOD n])
    (hK : ∀ p : ℕ, p.Prime →
      p ∣ Nat.card (Subgroup.zpowers (PresentedGroup.of 0 : MetacyclicGroup m n lam) ⊓
        Subgroup.centralizer (Subgroup.zpowers (PresentedGroup.of 1 : MetacyclicGroup m n lam)) :
          Subgroup (MetacyclicGroup m n lam)) →
      padicValNat p m ≤ padicValNat p n ∧ lam ≡ 1 [ZMOD p])
    (hor : ¬ m ∣ n ∨ ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ orderOf (lam : ZMod q) = m) :
    (∀ k : ℕ, 1 ≤ k → IsLeast {s : ℕ | ∀ S : Multiset (MetacyclicGroup m n lam), s ≤ S.card →
        HasDisjoint (fun T => IsProductOne T ∧
          T.card ≤ Monoid.exponent (MetacyclicGroup m n lam)) k S} (k * n + m - 1)) ∧
      sLE (Monoid.exponent (MetacyclicGroup m n lam)) (MetacyclicGroup m n lam) =
        (n + m - 1 : ℕ) := sorry

/-- **`app:prop:nonsplit`**, first part. Let `N` be a normal cyclic subgroup of order `n` and index
`m` of the finite group `G`. Suppose that `m ∣ n` and that there is an element `x` of `G` such that
`G = N⟨x⟩` and `x ^ m ∈ N ^ m`. Then `𝖽ₖ(G) = kn + m - 2` for every `k ≥ 1`. -/
theorem smallDavenport_of_nonsplit {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    [IsCyclic N] {x : G} (hx : N ⊔ Subgroup.zpowers x = ⊤) (hdvd : N.index ∣ Nat.card N)
    (hpow : ∃ a ∈ N, a ^ N.index = x ^ N.index) {k : ℕ} (hk : 1 ≤ k) :
    smallDavenport k G = k * Nat.card N + N.index - 2 := sorry

/-- **`app:prop:nonsplit`**, second part. Under the same hypotheses, `𝗌_{≤n}(G) ≤ n + 2m - 2`. -/
theorem sLE_le_of_nonsplit {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    [IsCyclic N] {x : G} (hx : N ⊔ Subgroup.zpowers x = ⊤) (hdvd : N.index ∣ Nat.card N)
    (hpow : ∃ a ∈ N, a ^ N.index = x ^ N.index) :
    sLE (Nat.card N) G ≤ (Nat.card N + 2 * N.index - 2 : ℕ) := sorry

/-- The *Loewy length* of a ring `R` with nilpotent Jacobson radical: the least positive integer `ℓ`
such that the `ℓ`-th power of the Jacobson radical of `R` is zero. -/
noncomputable def loewyLength (R : Type*) [Ring R] : ℕ :=
  sInf {ℓ : ℕ | 1 ≤ ℓ ∧ Ring.jacobson R ^ ℓ = ⊥}

/-- **`app:cor:dimitrov`**. Let `G = C ⋉ A` be a finite `p`-group, where `A` is abelian and `C` is
cyclic and acts trivially on `A / Φ(A)`. Then `D_ord(G) = 𝖽(G) + 1` is the Loewy length of
`𝔽_p[G]`. -/
theorem orderedDavenport_eq_loewyLength {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) (A C : Subgroup G) [A.Normal] [IsMulCommutative A] [IsCyclic C]
    (hinf : A ⊓ C = ⊥) (hsup : A ⊔ C = ⊤)
    (hact : ∀ c ∈ C, ∀ v : A, ∃ w ∈ frattini A, (c⁻¹ * v * c : G) = v * w) :
    orderedDavenport G = smallDavenport 1 G + 1 ∧
      orderedDavenport G = loewyLength (MonoidAlgebra (ZMod p) G) := sorry

/-! ### An application stated in the introduction -/

/-- `f(Hol(C)) = p`, where `C` is a group of prime order `p` and `Hol(C) = Aut(C) ⋉ C` with the
natural action. -/
theorem fInv_holomorph {C : Type*} [Group C] (hp : (Nat.card C).Prime) :
    fInv (C ⋊[MonoidHom.id (MulAut C)] MulAut C) = Nat.card C := sorry

end Davenport

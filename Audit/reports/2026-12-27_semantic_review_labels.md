# Semantic review of the labelled statements (27 December 2026)

Do the Lean statements say what arXiv:2612.37532v1 says? This report answers for the 53 labels which
have role `main` (48) or `external` (5) in `Audit/graph.toml`, and for the definitions on which they
depend.

## Outcome

| Verdict | Labels |
|---|---|
| FAITHFUL | 41 |
| INCOMPLETE | 12 |
| WEAKER or DIFFERENT | 0 |
| VACUOUS or DEGENERATE | 0 |

The statements of `thm:main`, `thm:one-faithful-prime` and `cor:short-constants` are faithful. The
gaps do not affect them: they concern only the claim that every labelled statement of the paper has
been formalized in full.

In six of the twelve INCOMPLETE labels the missing assertion is already proved in the library, and the
label does not list it. Adding a name to `graph.toml` is enough:

* `prop:kernel-reduction`, `lem:prefix-sets`, `thm:prime-kernel-short-extraction-general`,
  `def:insertion-configuration`, `loc:lem:moves`, `pp:thm:primary`.

In the other six, some assertion is not stated anywhere in the library:

* `metacyclic-groups`, `pre:lem:ranktwo`, `frobenius-structure`, `loc:pre:completion`,
  `eq:scalar-filtration`, `cl:lem:centralizer`.

These missing assertions are true. The appendix has a Lean statement for each of them, with a proof
which compiles against this commit.

## What was reviewed

* Library at commit `e110f95`, with the build up to date. The paper is
  `sources/arXiv-2612.37532v1/Bass_multiwise.tex`; its SHA-256 agrees with `sources/SHA256SUMS`.
* Statements and definitions only, not proofs. The eight accessory labels were not reviewed.
* The definitions and statements of `Challenge/Main.lean` have the same text as those of the library
  (one declares a variable in the statement instead of in the section), so the verdicts hold for them
  too.
* I wrote none of the code and I did not read the other review.
* Doubts were tested in Lean when possible. The tests are listed before the appendix.

INCOMPLETE means that the declarations listed for a label do not cover all of its assertions, even when
another declaration of the library does.

## The labels

The number after a label is the line in the source. Names are in the namespace `Davenport`, except
`Multiset.card_subsumSet_ge_add_stabilizer`.

| Label (line) | Verdict | Lean | Reason |
|---|---|---|---|
| `def:constants` (50) | FAITHFUL | `smallDavenport`<br>`sInv`<br>`sLE`<br>`fInv`<br>`isGreatest_smallDavenport` | 𝖽ₖ is a maximum for G finite and k ≥ 1, and is not increased by one. No statement rests on the junk values for k = 0 or G infinite. |
| `eq:intro-lower` (60) | FAITHFUL | `smallDavenport_add_smallDavenport_quotient_le`<br>`IsSplitMetacyclic.le_smallDavenport` | For every λ with λ^m ≡ 1 (mod n), without faithfulness. Since kn + m ≥ 2, the subtraction is exact. |
| `thm:main` (71) | FAITHFUL | `bass_multiwise`<br>`bass_multiwise_internal`<br>`davenportFormula_of_faithful` | The hypothesis is ord_n(λ) = m, faithfulness modulo n. `hlam` is the paper's standing condition and follows from it. The internal form says the same for G = NC. |
| `thm:one-faithful-prime` (80) | FAITHFUL | `one_faithful_prime`<br>`one_faithful_prime_internal` | ord_q(λ) = m for one prime q ∣ n. Non-empty subsequences, of length at most n, for every k ≥ 1. |
| `cor:short-constants` (86) | FAITHFUL | `short_constants` | Both equalities. |
| `def:sequences` (136) | FAITHFUL | `prodSet`<br>`IsProductOne`<br>`HasDisjoint` | Disjoint subsequences are multisets with sum ≤ S. That this means distinct occurrences is proved in `hasDisjoint_iff_indexed` (not listed). The empty sequence is not product-one. |
| `eq:cyclic-multiwise` (145) | FAITHFUL | `smallDavenport_of_isCyclic`<br>`sLE_natCard_of_isCyclic` | For every finite cyclic group and j ≥ 1. The second declaration is the remark 𝗌_{≤n}(C_n) = n. |
| `def:H-blocks` (154) | FAITHFUL | `IsBlock`<br>`IsMinimalBlock` | Non-empty, with some product in A. Minimal means that no smaller multiset is an A-block, and the empty one never is. |
| `def:short-extraction` (160) | FAITHFUL | `sInv`<br>`sLE` | The value is ⊤ if there is no such s. The value 0 never occurs, so "least positive" is automatic, and 0 ∈ L has no effect. |
| `lem:inductive-short-packing` (172) | FAITHFUL | `hasDisjoint_isBlock_of_sLE`<br>`sLE_mul_le`<br>`smallDavenport_le_smallDavenport_quotient` | The three parts. Part (2) is an inequality in ℕ∞ where 𝗌 ≥ 1, so the subtraction is exact and the value ∞ is allowed. |
| `prop:kernel-reduction` (197) | **INCOMPLETE** | `sLE_le_of_isCyclic_of_quotient`<br>`hasDisjoint_short_of_sLE_le_add`<br>`smallDavenport_le_of_sLE_le_add` | Only upper bounds are listed. The equality 𝖽ₖ(G) = kn + m − 2 is in the library. |
| `cauchy-davenport` (211, external) | FAITHFUL | `min_card_le_card_prod`<br>`min_card_le_card_sum` | For a finite family of non-empty subsets of a group of prime order. The form of the paper was derived from it. |
| `scherk` (218, external) | FAITHFUL | `kemperman_scherk`<br>`kemperman_scherk_add` | Same hypothesis (0 has only the trivial representation) and same bound. |
| `thm:Kneser` (227, external) | FAITHFUL | `kneser_mul_stabilizer`<br>`kneser_prod_stabilizer` | Two sets, and several sets as in the remark after the theorem. The stabilizer is the one of the paper. |
| `thm:EGZ` (242, external) | FAITHFUL | `hasDisjoint_zeroSum_of_card`<br>`sInv_singleton_mul`<br>`exists_zeroSum_of_sub_mem` | Both assertions, with C_h written as `ZMod h`. |
| `lem:minimal-normal-block-cyclic-width` (255) | FAITHFUL | `card_le_ncard_prodSet_of_isMinimalBlock` | "G/N abelian" is written `commutator G ≤ N`. Finiteness is not needed. |
| `lem:strong-bass-normal-subgroup` (267) | FAITHFUL | `exists_isProductOne_le_of_isBlock` | Same hypotheses and conclusion. |
| `lem:block-insertion` (282) | FAITHFUL | `block_insertion_subset`<br>`exists_isProductOne_of_card_le` | Both parts. `(Omega N Z)⁻¹ * Omega N W` in `MulAut N` is Ω(W)Ω(Z)⁻¹ for the right action of the paper (tested). |
| `pre:lem:ranktwo` (308) | **INCOMPLETE** | `hasDisjoint_zero_sum_rank_two`<br>`exists_short_zero_sum_rank_two`<br>`davenportFormula_prime_prime` | The inequality 𝗌_{≤p}(C_p²) ≥ 3p − 2 is not stated in the library. |
| `pre:lem:divisible` (319) | FAITHFUL | `davenportFormula_of_dvd` | Both assertions, for every λ with λ^m ≡ 1 (mod n). |
| `pre:lem:colours` (337) | FAITHFUL | `card_filter_notMem_le` | X/K is given by `FrobeniusData (X ⧸ K) d q`, and L is the preimage of its kernel. |
| `metacyclic-groups` (345) | **INCOMPLETE** | `MetacyclicGroup`<br>`IsSplitMetacyclic`<br>`card_metacyclicGroup`<br>`IsSplitMetacyclic.nonempty_mulEquiv`<br>`IsSplitMetacyclic.coordSubgroup_type`<br>`IsSplitMetacyclic.normal_coordSubgroup`<br>`IsSplitMetacyclic.quotient_type`<br>`IsSplitMetacyclic.exists_frobeniusData_quotient` | Of the criterion for normality only "if" is listed. L_p = C_G(N/N^p) = N(C ∩ L_p) and the criterion [N,B] ≤ A are not stated in the library. |
| `tr:lem:normal` (351) | FAITHFUL | `davenportFormula_coordSubgroup` | By type. With `coordSubgroup_type` and `normal_coordSubgroup_iff` it gives the statement on ⟨x^t, y^s⟩ (tested), which is also in the library as `smallDavenport_coordSubgroup`. |
| `loc:def:alternative` (372) | FAITHFUL | `FrobeniusData.LA`<br>`FrobeniusData.LAs`<br>`FrobeniusData.LAs.LA` | Conditions (I), (I_s), (II) and the length Aq + bM − 1 as in the paper. |
| `loc:int:transfer` (386) | FAITHFUL | `smallDavenport_le_of_LA` | Stated for Q = G/H. The form with an isomorphism G/H ≃ Q was derived from it. |
| `tr:prop:transfer` (395) | FAITHFUL | `davenportFormula_of_dvd_of_modEq_one`<br>`davenportFormula_of_LA` | Both parts. In (2) LA is assumed for all groups C_d ⋉ C_p, which are isomorphic to each other, so the hypothesis is that of the paper (tested). |
| `tr:prop:local-input` (416) | FAITHFUL | `FrobeniusData.local_input` | The three cases, with the inequality of (3) in ℤ. The last sentence is immediate. |
| `frobenius-structure` (433) | **INCOMPLETE** | `FrobeniusData`<br>`FrobeniusData.natCard_eq`<br>`FrobeniusData.dvd_sub_one`<br>`FrobeniusData.commutator_le_N`<br>`FrobeniusData.orderOf_eq_addOrderOf_cl`<br>`FrobeniusData.exists_colouring` | Not stated in the library: g ∉ N lies in exactly one conjugate of C, which is C_Q(g); C_Q(h) = N for 1 ≠ h ∈ N; Q is unique up to isomorphism. |
| `lem:prefix-sets` (453) | **INCOMPLETE** | `IsMinimalZeroSum.card_partialSums`<br>`IsMinimalZeroSum.partialSums_swap_sdiff`<br>`sub_ne_univ_iff_of_card_eq` | Listed: (1) and the second half of (4). The rest is in the library. |
| `eq:insertion-partial-sums` (480) | FAITHFUL | `FrobeniusData.ncard_inv_Omega_mul_Omega`<br>`FrobeniusData.exists_isProductOne_of_insertionConfiguration` | Lean has 𝒫(Z) − 𝒫(W) in place of 𝒫(W) − 𝒫(Z), which has the same cardinality. |
| `loc:pre:completion` (486) | **INCOMPLETE** | `FrobeniusData.exists_completion` | The last sentence, ℓ + c_ℓ ≤ (q − 1)/2 + 2 ≤ q for c ≥ 2, is not stated in the library. |
| `loc:lem:fixed-points` (498) | FAITHFUL | `FrobeniusData.card_external_le`<br>`FrobeniusData.count_lt_addOrderOf_cl` | Both bounds. |
| `loc:lem:multiplicity` (506) | FAITHFUL | `FrobeniusData.card_filter_cl_eq_le`<br>`FrobeniusData.multiplicity_products` | In (2) the set is said to be in N∖1, closed under conjugation and with at least iM elements. The classes in N∖1 have M elements, so it contains at least i of them (tested). |
| `prop:general-identity-free-heavy-class` (528) | FAITHFUL | `FrobeniusData.exists_short_of_forall_cl_eq` | q + 1 terms with the same image in Q/N. |
| `thm:prime-kernel-short-extraction-general` (550) | **INCOMPLETE** | `FrobeniusData.sLE_le`<br>`FrobeniusData.hasDisjoint_short` | 𝖽ₖ(Q) = kq + M − 2 is not listed. It is in the library. |
| `prop:concentration` (558) | FAITHFUL | `exists_coset_of_no_zeroSum`<br>`FrobeniusData.concentration` | The three assertions, with "all but at most [C_M:J] − 2 terms" written as `card + 2 ≤ J.index`. If M is prime no such J exists, which gives the last sentence. |
| `devos-goddyn-mohar` (558, external) | FAITHFUL | `Multiset.card_subsumSet_ge_add_stabilizer` | Not quoted in the paper, which uses another theorem here (see Remarks). It agrees with the text of `graph.toml`; I did not consult the printed source. |
| `def:insertion-configuration` (578) | **INCOMPLETE** | `IsInsertionConfiguration`<br>`insertionWeight` | The length of a configuration is not listed. It is in the library. |
| `prop:phase-three-factors` (590) | FAITHFUL | `phase_three_factors` | "Zero-sum" is not assumed because it follows from the factorization. |
| `thm:phase-lemma` (620) | FAITHFUL | `phase_lemma` | Both directions. |
| `loc:lem:moves` (717) | **INCOMPLETE** | `FrobeniusData.hasDisjoint_short_of_saving`<br>`FrobeniusData.LAs_one`<br>`FrobeniusData.LAs_of_forall_isReduced` | (1) is listed, (2) only in a weaker form. (3) and (4) are in the library. |
| `loc:def:reduced` (744) | FAITHFUL | `FrobeniusData.IsReduced` | Length Aq + bM − 1, M-short-free, more than bM terms outside N. |
| `loc:prop:core` (754) | FAITHFUL | `FrobeniusData.hasDisjoint_short_of_isReduced` | Same hypotheses, with A ≥ b − 1 written b ≤ A + 1. |
| `loc:thm:main` (810) | FAITHFUL | `FrobeniusData.LAs_of_cofactor_two_or_three` | The inequality is in ℤ, so there is no truncation. |
| `loc:cor:cofactor-one` (834) | FAITHFUL | `FrobeniusData.LAs_of_cofactor_one` | A ≥ M − 2 is written M ≤ A + 2, which gives A ≥ 1. |
| `loc:thm:dihedral` (852) | FAITHFUL | `FrobeniusData.LAs_of_two`<br>`FrobeniusData.LAs_of_two_blocks` | Both assertions. The second is `LAs_of_two_blocks`. |
| `loc:thm:three` (898) | FAITHFUL | `FrobeniusData.LAs_of_three` | Same statement. |
| `pp:thm:ordinary` (926) | FAITHFUL | `orderedDavenport_eq_and_smallDavenport_eq`<br>`orderedDavenport_eq_and_smallDavenport_eq_of_frattini`<br>`exists_sublist_prod_eq_one_of_primary` | The form with Φ(A) is `…_of_frattini`. Slightly more general, since s = 0 and b_ν = 0 are allowed. |
| `eq:scalar-filtration` (1003) | **INCOMPLETE** | `exists_sublist_prod_eq_one_of_filtration`<br>`ActsAsScalar.mul_one_sub_single_mem` | Only the abstract principle is listed. The inclusion for the subspaces V_t of the paper is not stated in the library. |
| `pp:thm:primary` (1022) | **INCOMPLETE** | `davenportFormula_of_primary` | Listed for m = r p^a with r = ord_p(λ). The form with "C_C(N) is a p-group" is in the library. |
| `eq:inductive-hypothesis` (1074) | FAITHFUL | `DavenportFormula`<br>`InductiveHypothesis` | All (m', n', λ') with m' > 0, n' ∣ n, m'n' < mn and ord_{n'}(λ') = m'. |
| `cl:lem:centralizer` (1079) | **INCOMPLETE** | `div_orderOf_lt_div` | Only b < A is listed. The three formulas are in the library for ⟨x^d, y⟩ and ⟨x^d, y^p⟩; that these are L and W is not stated. |
| `cl:lem:large-cofactor` (1121) | FAITHFUL | `smallDavenport_le_of_large_cofactor`<br>`davenportFormula_of_large_cofactor` | p is the least prime divisor of n, n is not a prime power, d ≥ 2 and p ≥ 4d + 1. |

## The definitions

All of them agree with the paper.

| Definition | What was checked |
|---|---|
| `prodSet`, `IsProductOne`, `HasDisjoint` | All orders of the terms are allowed. Product-one sequences are non-empty. `HasDisjoint P 0 S` always holds. |
| `smallDavenport`, `fInv`, `orderedDavenport` | 𝖽ₖ is the largest length without k disjoint product-one subsequences. The other two are the least positive integers of the paper, and f(G) = min{ℓ ≥ 1 : 𝗌_{≤ℓ}(G) = 𝖽(G) + 1} was derived from `fInv`. |
| `sInv`, `sLE` | Values in ℕ∞, always at least 1. 𝗌_∅(G) = ⊤, and 𝗌_{≤1}(G) = ⊤ if G ≠ 1. |
| `metacyclicRels`, `MetacyclicGroup` | The relation is x⁻¹yx = y^λ, the convention y^x = x⁻¹yx of the paper. |
| `IsSplitMetacyclic` | ord(x) = m, ord(y) = n, x⁻¹yx = y^λ, ⟨y⟩ ∩ ⟨x⟩ = 1, ⟨y⟩⟨x⟩ = G, with m, n > 0. It does not require gcd(m, n) = 1 or a faithful action. |
| `DavenportFormula`, `InductiveHypothesis` | The formula for every k ≥ 1, and the hypothesis `eq:inductive-hypothesis`. |
| `coordSubgroup x y t s` | The subgroup ⟨x^t, y^s⟩. |
| `partialProds`, `partialSums` | Products from left to right, with the empty one and without the total one: for (a, b, c) they are 1, a, ab. |
| `Omega N V` | The automorphisms w ↦ g⁻¹wg of N, for g a proper partial product of V. |
| `IsShortFree u S` | No product-one subsequence of length at most u. |
| `FrobeniusData`, `N`, `cl`, `external`, `normal` | See the next section. `external S` and `normal S` are the sequences E and R of the paper. |
| `LA`, `LAs`, `IsReduced` | As in the paper, with the same length Aq + bM − 1. |
| `IsMinimalZeroSum` | Non-empty, with sum zero, and no proper non-empty subsequence with sum zero. |
| `IsInsertionConfiguration`, `insertionWeight`, `insertionLength` | Non-empty ordered zero-sum subsequences, pairwise disjoint; ℓ = 0 is allowed and has weight 0. |
| `augIdeal`, `scalarPoly`, `mixedFiltration`, `ActsAsScalar` | `mixedFiltration` is the V_t of the paper. It has no bound j < m, but P_j(x) = 0 for j ≥ m. |
| `Multiset.subsumSet k S` | The set Σ_k(S) of the sums of the k-term subsequences. |

## `FrobeniusData Q M q` and the groups C_M ⋉ C_q

For q prime the two notions coincide. This was proved in Lean in both directions.

* **Every such group is covered.** If Q has type (M, q, λ) with ord_q(λ) = M, there is a
  `FrobeniusData Q M q` with kernel ⟨y⟩. This is `IsSplitMetacyclic.exists_frobeniusData`, which is in
  the library.
* **Nothing else satisfies the definition.** From a `FrobeniusData Q M q` one obtains x, y, λ such
  that Q has type (M, q, λ), ord_q(λ) = M and ⟨y⟩ is the kernel. This is
  `FrobeniusData.exists_isSplitMetacyclic` in the appendix.
* The value M = 0 is impossible for q prime, so the hypothesis `0 < M` of the library is harmless. The
  value M = 1 is allowed, as in `thm:prime-kernel-short-extraction-general`.
* The kernel does not depend on the chosen data (`FrobeniusData.N_unique`), and the group is determined
  by M and q up to isomorphism (`FrobeniusData.nonempty_mulEquiv`). Hence `LA` and `LAs` are properties
  of the pair (M, q).

The first direction is the only one in the library. Since the definition replaces the groups C_M ⋉ C_q
in Sections 4–6 (decision D7), I suggest adding the second.

## The INCOMPLETE labels

### `metacyclic-groups` (line 345)

Three assertions of the paper are not covered by the listed declarations.

1. ⟨x^t, y^s⟩ is normal **only if** s ∣ λ^t − 1. The listed `normal_coordSubgroup` gives "if". The
   equivalence is `IsSplitMetacyclic.normal_coordSubgroup_iff` (`Metacyclic/Quotients`): list it.
2. AB is normal if and only if [N, B] ≤ A. Not stated in the library.
3. L_p = C_G(N/N^p) and L_p = N(C ∩ L_p). Not stated in the library, which works with ⟨x^d, y⟩, for
   d = ord_p(λ), and does not say that this subgroup centralizes N/N^p. It says that it is the
   centralizer of U_p, the subgroup of order p of N (`centralizer_zpowers_pow`). The two centralizers
   coincide, but this is not stated either.

Proposed for 2 and 3:

```lean
theorem IsSplitMetacyclic.commutator_le_iff (h : IsSplitMetacyclic m n lam x y) {t s : ℕ}
    (hs : s ∣ n) :
    ⁅Subgroup.zpowers y, Subgroup.zpowers (x ^ t)⁆ ≤ Subgroup.zpowers (y ^ s) ↔
      (s : ℤ) ∣ lam ^ t - 1

theorem IsSplitMetacyclic.mem_coordSubgroup_orderOf_iff (h : IsSplitMetacyclic m n lam x y) {p : ℕ}
    (hpn : p ∣ n) (g : G) :
    g ∈ coordSubgroup x y (orderOf (lam : ZMod p)) 1 ↔
      ∀ a ∈ Subgroup.zpowers y, g⁻¹ * a * g * a⁻¹ ∈ Subgroup.zpowers (y ^ p)

theorem IsSplitMetacyclic.zpowers_sup_inf_coordSubgroup (h : IsSplitMetacyclic m n lam x y)
    {d s : ℕ} (hd : d ∣ m) :
    Subgroup.zpowers (y ^ s) ⊔ (Subgroup.zpowers x ⊓ coordSubgroup x y d 1) = coordSubgroup x y d s
```

In the last one, s = 1 gives L_p = N(C ∩ L_p), and s = p gives the subgroup W = N^p(C ∩ L_p) of
Sections 3 and 8. It is also worth listing `isSplitMetacyclic_metacyclicGroup`
(`Metacyclic/Presentation`), which says that G(m, n, λ) satisfies the internal description.

### `prop:kernel-reduction` (line 197)

The listed declarations give 𝗌_{≤n}(G) ≤ n + m − 1, the k disjoint subsequences and
𝖽ₖ(G) ≤ kn + m − 2. The paper also asserts 𝖽(G) = n + m − 2 and 𝖽ₖ(G) = kn + m − 2.

The proposition as stated in the paper is `IsSplitMetacyclic.kernel_reduction`
(`Metacyclic/OneFaithfulPrime`): list it.

### `pre:lem:ranktwo` (line 308)

The paper asserts 𝗌_{≤p}(C_p²) = 3p − 2, and so does the text in `graph.toml`. The library proves only
≤, which is all that the proofs of the paper use. The lower bound comes from the sequence
e₁^{[p−1]} e₂^{[p−1]} (e₁+e₂)^{[p−1]}. Proposed:

```lean
theorem sLE_rank_two {p : ℕ} (hp : p.Prime) :
    sLE p (Multiplicative (ZMod p × ZMod p)) = (3 * p - 2 : ℕ)

theorem smallDavenport_rank_two {p : ℕ} (hp : p.Prime) {j : ℕ} (hj : 1 ≤ j) :
    smallDavenport j (Multiplicative (ZMod p × ZMod p)) = j * p + p - 2
```

The second is optional: it states the first formula of the lemma for C_p² itself, while
`davenportFormula_prime_prime` states it for G(p, p, λ) with λ ≡ 1 (mod p).

### `frobenius-structure` (line 433)

Three assertions are not stated in the library.

1. Every g ∈ Q∖N belongs to a unique conjugate of C, which is also its centralizer. The listed
   `exists_colouring` gives only q cyclic subgroups of order M which cover Q∖N. It does not say that
   they are the conjugates of a complement or that they are centralizers, although its docstring
   speaks of "the `q` conjugates of a complement".
2. C_Q(h) = N for 1 ≠ h ∈ N. Only the two inclusions are there: the field `mem_ker_of_commute` and
   `commute_of_mem_N` (`Frobenius/Dihedral`).
3. Q is determined by q and M up to isomorphism.

Proposed:

```lean
theorem FrobeniusData.exists_complement (F : FrobeniusData Q M q) (hM : 0 < M) (hq : q.Prime) :
    ∃ x : Q, orderOf x = M ∧ F.cl x = 1 ∧
      (∀ g : Q, ∃ n ∈ F.N, (Subgroup.zpowers x).map (MulAut.conj g).toMonoidHom =
        (Subgroup.zpowers x).map (MulAut.conj n).toMonoidHom) ∧
      (2 ≤ M → Set.InjOn (fun n => (Subgroup.zpowers x).map (MulAut.conj n).toMonoidHom) F.N) ∧
      ∀ g ∉ F.N, ∃ n ∈ F.N,
        Subgroup.centralizer {g} = (Subgroup.zpowers x).map (MulAut.conj n).toMonoidHom ∧
        ∀ h : Q, g ∈ (Subgroup.zpowers x).map (MulAut.conj h).toMonoidHom →
          (Subgroup.zpowers x).map (MulAut.conj h).toMonoidHom = Subgroup.centralizer {g}

theorem FrobeniusData.centralizer_eq_N (F : FrobeniusData Q M q) (hq : q.Prime) {h : Q}
    (hh : h ∈ F.N) (h1 : h ≠ 1) : Subgroup.centralizer {h} = F.N

theorem FrobeniusData.nonempty_mulEquiv (F : FrobeniusData Q M q) (F' : FrobeniusData Q' M q)
    (hq : q.Prime) : Nonempty (Q ≃* Q')
```

In `exists_complement` the first two clauses about conjugates say that there are exactly q of them if
M ≥ 2, one for each element of N.

### `lem:prefix-sets` (line 453)

Listed: part (1), the second half of part (4), and a step of the proof of part (3)
(`partialSums_swap_sdiff`). The rest is in `Additive/PrefixSets`; list

* `closure_partialSums` for part (2);
* `IsMinimalZeroSum.card_le_card_closure` and `IsMinimalZeroSum.card_eq_card_closure_iff` for part (3);
* `sub_eq_univ_of_card_lt` for the first half of part (4).

### `loc:pre:completion` (line 486)

`exists_completion` gives the subsequence U. The last sentence of the corollary is not stated in the
library: if c ≥ 2, then ℓ + c_ℓ ≤ (q − 1)/2 + 2 ≤ q, where c_ℓ = ⌈(q − 1)/ℓ⌉. Proposed:

```lean
theorem FrobeniusData.card_add_ceilDiv_le (F : FrobeniusData Q M q) (hq : q.Prime) {c : ℕ}
    (hqc : q = M * c + 1) (hc : 2 ≤ c) {B : Multiset Q} (hB : IsMinimalBlock F.N B)
    (h2 : 2 ≤ B.card) :
    B.card + (q - 1) ⌈/⌉ B.card ≤ (q - 1) / 2 + 2 ∧ (q - 1) / 2 + 2 ≤ q
```

### `thm:prime-kernel-short-extraction-general` (line 550)

The last assertion, 𝖽ₖ(Q) = kq + M − 2 for k ≥ 1, is `FrobeniusData.smallDavenport_eq`
(`Frobenius/ShortExtraction`): list it.

### `def:insertion-configuration` (line 578)

The definition in the paper includes the length of a configuration. It is `insertionLength`
(`Additive/InsertionConfiguration`): list it.

### `loc:lem:moves` (line 717)

* Part (2) says that S satisfies (I_s) if b = 1, while the listed `LAs_one` says (I_s) or (II). The
  exact statement is `FrobeniusData.hasDisjoint_short` with k = A, or part (1) with no P_j: list the
  former here too.
* Part (3) is `FrobeniusData.LAs_of_not_isShortFree` (`Frobenius/Moves`): list it.
* Part (4) is the contrapositive of `FrobeniusData.hasDisjoint_isBlock_of_card_external_le`
  (`Frobenius/Moves`): list it. The bound |R| ≤ Aq − 2 follows from |E| ≥ bM + 1.

### `eq:scalar-filtration` (line 1003)

The listed declarations are the abstract principle: what follows if V_t(1 − cg) ⊆ V_{t+1} for some
scalars c, and how to obtain this from `ActsAsScalar`. The inclusion for the subspaces V_t of the paper
is obtained only inside the proof of `exists_sublist_prod_eq_one_of_hom`. The paper uses it again in
`app:cor:dimitrov`. Proposed, for g = x^u v with v ∈ A:

```lean
theorem mul_one_sub_single_mem_mixedFiltration {A X : Type*} [CommGroup A] [Group X] (j : A →* X)
    {x : X} {ξ : ℤ} (hξ0 : (ξ : ZMod p) ≠ 0) (σ : A →* A) (hσ : ∀ v, j v * x = x * j (σ v))
    (hσp : ∀ v, ∃ w, σ v = v ^ ξ * w ^ p) (t u : ℕ) (v : A) {w : MonoidAlgebra (ZMod p) X}
    (hw : w ∈ mixedFiltration (augIdeal (ZMod p) A)
      (MonoidAlgebra.mapDomainAlgHom (ZMod p) (ZMod p) j) (ξ : ZMod p)
      (MonoidAlgebra.single x 1) t) :
    w * (1 - MonoidAlgebra.single (x ^ u * j v) ((ξ : ZMod p) ^ (t * u))⁻¹) ∈
      mixedFiltration (augIdeal (ZMod p) A)
        (MonoidAlgebra.mapDomainAlgHom (ZMod p) (ZMod p) j) (ξ : ZMod p)
        (MonoidAlgebra.single x 1) (t + 1)
```

### `pp:thm:primary` (line 1022)

The listed `davenportFormula_of_primary` assumes m = r p^a with r = ord_p(λ) > 0. The paper assumes
that C_C(N) is a p-group, and deduces the form of m in the proof. In `Metacyclic/Primary`, list

* `IsSplitMetacyclic.smallDavenport_eq_of_isPGroup`, the theorem as stated in the paper;
* `IsSplitMetacyclic.exists_eq_orderOf_mul_pow`, the passage from one hypothesis to the other.

### `cl:lem:centralizer` (line 1079)

Only b < A is listed. The three formulas are in the library; list

* `smallDavenport_coordSubgroup` (`Metacyclic/Transfer`), which gives 𝖽ⱼ(W) for (t, s) = (d, p) and
  𝖽ⱼ(L) for (t, s) = (d, 1);
* `smallDavenport_quotient_zpowers` (`Metacyclic/Final`), which gives 𝖽ⱼ(L/U_p).

They are about ⟨x^d, y⟩ and ⟨x^d, y^p⟩. That these are L = C_G(N/N^p) and W = N^p D is the statement
missing in `metacyclic-groups`, point 3.

## Names to add to `graph.toml`

These exist now. The last two rows concern FAITHFUL labels, where the additions are optional.

| Label | Names |
|---|---|
| `metacyclic-groups` | `IsSplitMetacyclic.normal_coordSubgroup_iff`, `isSplitMetacyclic_metacyclicGroup` |
| `prop:kernel-reduction` | `IsSplitMetacyclic.kernel_reduction` |
| `lem:prefix-sets` | `closure_partialSums`, `IsMinimalZeroSum.card_le_card_closure`, `IsMinimalZeroSum.card_eq_card_closure_iff`, `sub_eq_univ_of_card_lt` |
| `thm:prime-kernel-short-extraction-general` | `FrobeniusData.smallDavenport_eq` |
| `def:insertion-configuration` | `insertionLength` |
| `loc:lem:moves` | `FrobeniusData.hasDisjoint_short`, `FrobeniusData.LAs_of_not_isShortFree`, `FrobeniusData.hasDisjoint_isBlock_of_card_external_le` |
| `pp:thm:primary` | `IsSplitMetacyclic.smallDavenport_eq_of_isPGroup`, `IsSplitMetacyclic.exists_eq_orderOf_mul_pow` |
| `cl:lem:centralizer` | `smallDavenport_coordSubgroup`, `smallDavenport_quotient_zpowers` |
| `def:sequences` | `hasDisjoint_iff_indexed` |
| `tr:lem:normal` | `smallDavenport_coordSubgroup` |

## Remarks

**The replaced external theorem.** At `prop:concentration` the paper cites Grynkiewicz–Marchan–Ordaz,
Theorem 2.4. The library uses the DeVos–Goddyn–Mohar theorem instead (decision D4). The proposition is
the same, so only the proof differs from the paper.

**Texts of `graph.toml` to correct.**

* `loc:def:reduced`: "more than b(M−1) terms outside N" should be "more than bM", as in the paper and
  in Lean.
* `def:H-blocks`: "(equivalently, all products)" is true if A is normal and G/A is abelian, as the
  paper says, but not in general. For A = 1 in the dihedral group of order 6, the sequence
  (s, sr, r²) has product 1 in one order and not in another.
* `eq:scalar-filtration`: "V_t(1 − g) ⊆ V_{t+1}" omits the scalar ξ^{−tu}.
* `lem:inductive-short-packing`: in part (2) the symbols r' and s' are not defined.
* These texts promise more than the listed declarations prove: `pre:lem:ranktwo` (the equality
  3p − 2), `frobenius-structure` (centralizers, partition into complements), `metacyclic-groups`
  ("normal iff"), `cl:lem:centralizer` (the three constants).
* These texts do not mention an assertion found missing above, so the gap cannot be seen from the
  graph: `prop:kernel-reduction`, `lem:prefix-sets`, `loc:pre:completion`,
  `thm:prime-kernel-short-extraction-general`, `def:insertion-configuration` and, for L_p,
  `metacyclic-groups`.
* `eq:inductive-hypothesis` is a dependency only of `cl:lem:large-cofactor`, but
  `InductiveHypothesis` also occurs in the listed declarations of `tr:lem:normal` and
  `tr:prop:transfer`.

**Accessory labels**, noticed while reading Section 9 and not reviewed.

* `metamn`: the remark is about sequences of length q + M − 1 over Q = C_M ⋉ C_q and gives
  𝖽(Q) = q + M − 2. The title speaks of C_m ⋉ C_n.
* `cor:congruence`: it is about product-one subsequences of length divisible by r, that is 𝗌_{rℕ}(G),
  not about congruence conditions on λ.
* For four of these labels the dependencies do not agree with the proofs in the paper:

| Label | In the graph | Cited in the proof |
|---|---|---|
| `app:prop:nonsplit` | `thm:main` | `lem:inductive-short-packing`, `pre:lem:ranktwo` |
| `app:cor:dimitrov` | `app:prop:nonsplit` | `pp:thm:ordinary`, `eq:scalar-filtration` |
| `app:cor:primary-nonfaithful` | `app:prop:nonfaithful` | `pp:thm:primary`, `pp:thm:ordinary` |
| `cor:eta` | `thm:one-faithful-prime` | also `app:prop:nonfaithful` |

## Tests

All compile against `e110f95`, without `sorry` and with the three standard axioms only. The files are
not committed.

| Doubt | Result |
|---|---|
| Do the 107 listed names exist, and are they theorems or definitions? | Yes, and none is an axiom. |
| m and n not coprime | 𝖽ₖ(G(2,4,3)) = 4k follows from `thm:main`. |
| Faithful modulo n but modulo no prime divisor of n | 𝖽ₖ(G(6,21,2)) = 21k + 4. Here ord₂₁(2) = 6, ord₃(2) = 2, ord₇(2) = 3. |
| Faithful modulo one prime | For G(6,14,3): f = 14 and 𝖽ₖ = 14k + 4. |
| Trivial group, and a known value | 𝖽ₖ(1) = k − 1 for k ≥ 1, and 𝖽(S₃) = 3. |
| Degenerate values | 𝖽₀(G) = 0; 𝗌_∅(G) = ⊤; 𝗌_{≤1}(G) = ⊤ if G ≠ 1; 𝗌_L(G) ≥ 1 always. |
| Order of the factors in Ω(W)Ω(Z)⁻¹ | The images of w are the a b⁻¹ w b a⁻¹, with b from W and a from Z, as in the proof of `lem:block-insertion`. |
| Is `IsReduced` ever satisfied? | Yes, by the example after `loc:thm:dihedral`: q = 5, (A, b) = (1, 2), five reflections and three copies of a generator of N. As the paper says, (II) fails; (I_s) holds. |
| Weight and length of a configuration | Over C₄: for Z = (1,1,1,1) and W₁ = W₂ = (1,3), weight and length are both 8; for Z = W₁ = (1,3) the weight is 3 = M − 1. |
| External theorems | The forms in the paper of Cauchy–Davenport, Kemperman–Scherk and Kneser (two and several sets), and the value of 𝗌_{sh}(C_h), were derived from the library. |
| Literal forms | Also derived: `prop:kernel-reduction`, `tr:lem:normal`, `loc:int:transfer`, `tr:prop:transfer` (2), `loc:lem:multiplicity`, `cl:lem:centralizer`, `pp:thm:primary`. |

## Appendix: statements proposed, with proofs

One file, compiled as it is. The proofs are a convenience: they show that the statements are true, and
can be replaced. Each group also compiles with only Mathlib and the module below imported, so adding it
there creates no import cycle.

| Statements | Module |
|---|---|
| `mem_coordSubgroup_orderOf_iff`, `zpowers_sup_inf_coordSubgroup`, `commutator_le_iff` | `Metacyclic/Quotients` |
| `sLE_rank_two`, `smallDavenport_rank_two` | `Metacyclic/Reductions` |
| `centralizer_eq_N`, `exists_complement` | `Frobenius/Structure` |
| `card_add_ceilDiv_le` | `Frobenius/Insertion` |
| `mul_one_sub_single_mem_mixedFiltration` | `Primary/GroupAlgebraFiltration` |
| `pos_of_prime`, `exists_isSplitMetacyclic`, `N_unique`, `nonempty_mulEquiv` | a file importing `Frobenius/Structure` and `Metacyclic/Quotients` |

```lean
import Davenport

open scoped commutatorElement

namespace Davenport

/-! ### `metacyclic-groups` and `cl:lem:centralizer` -/

/-- Let `p ∣ n` and `d = ord_p(λ)`. The subgroup `L = ⟨x^d, y⟩` consists of the elements of `G`
which centralize `N/N^p`. -/
theorem IsSplitMetacyclic.mem_coordSubgroup_orderOf_iff {G : Type*} [Group G] {m n : ℕ} {lam : ℤ}
    {x y : G} (h : IsSplitMetacyclic m n lam x y) {p : ℕ} (hpn : p ∣ n) (g : G) :
    g ∈ coordSubgroup x y (orderOf (lam : ZMod p)) 1 ↔
      ∀ a ∈ Subgroup.zpowers y, g⁻¹ * a * g * a⁻¹ ∈ Subgroup.zpowers (y ^ p) := by
  obtain ⟨i, j, rfl⟩ := h.exists_pow_mul_zpow_eq g
  rw [h.pow_mul_zpow_mem_coordSubgroup_iff (h.orderOf_lam_dvd hpn) (one_dvd n)]
  have hconj : ∀ k : ℤ, (x ^ i * y ^ j)⁻¹ * y ^ k * (x ^ i * y ^ j) * (y ^ k)⁻¹ =
      y ^ (k * (lam ^ i - 1)) := by
    intro k
    calc _ = (y ^ j)⁻¹ * ((x ^ i)⁻¹ * y ^ k * x ^ i) * y ^ j * (y ^ k)⁻¹ := by group
      _ = _ := by rw [h.conj_zpow_y i k]; group
  have hmem : ∀ l : ℤ, y ^ l ∈ Subgroup.zpowers (y ^ p) ↔ (p : ℤ) ∣ l := by
    intro l
    rw [← h.coordSubgroup_left p]
    exact h.zpow_y_mem_coordSubgroup_iff dvd_rfl hpn
  constructor
  · rintro ⟨h1, -⟩ _ ⟨k, rfl⟩
    change (x ^ i * y ^ j)⁻¹ * y ^ k * (x ^ i * y ^ j) * (y ^ k)⁻¹ ∈ _
    rw [hconj, hmem]
    exact Dvd.dvd.mul_left (natCast_dvd_pow_sub_one_iff.2 h1) k
  · intro H
    have h1 := H y (Subgroup.mem_zpowers y)
    have h2 := hconj 1
    rw [zpow_one, one_mul] at h2
    rw [h2, hmem, natCast_dvd_pow_sub_one_iff] at h1
    exact ⟨h1, by simp⟩

/-- For `d ∣ m`, `N^s (C ∩ ⟨x^d, y⟩) = ⟨x^d, y^s⟩`. With `d = ord_p(λ)` and
`IsSplitMetacyclic.mem_coordSubgroup_orderOf_iff`, the case `s = 1` is `L_p = N(C ∩ L_p)` and the
case `s = p` is `W = N^p(C ∩ L_p)`. -/
theorem IsSplitMetacyclic.zpowers_sup_inf_coordSubgroup {G : Type*} [Group G] {m n : ℕ} {lam : ℤ}
    {x y : G} (h : IsSplitMetacyclic m n lam x y) {d s : ℕ} (hd : d ∣ m) :
    Subgroup.zpowers (y ^ s) ⊔ (Subgroup.zpowers x ⊓ coordSubgroup x y d 1) =
      coordSubgroup x y d s := by
  have h1 : Subgroup.zpowers x ⊓ coordSubgroup x y d 1 = Subgroup.zpowers (x ^ d) := by
    apply le_antisymm
    · rintro _ ⟨⟨i, rfl⟩, hi⟩
      obtain ⟨j, rfl⟩ := (h.zpow_x_mem_coordSubgroup_iff hd (one_dvd n)).1 hi
      exact ⟨j, by simp [zpow_mul]⟩
    · rw [Subgroup.zpowers_le]
      exact ⟨Subgroup.pow_mem _ (Subgroup.mem_zpowers x) d, pow_left_mem_coordSubgroup x y d 1⟩
  rw [h1, coordSubgroup_eq_sup, sup_comm]

/-- For `s ∣ n`: `[N, C^t] ≤ N^s` if and only if `s ∣ λ^t - 1`. With
`IsSplitMetacyclic.normal_coordSubgroup_iff` this is the criterion of Section 3 of the paper: `AB`
is normal in `G` if and only if `[N, B] ≤ A`. -/
theorem IsSplitMetacyclic.commutator_le_iff {G : Type*} [Group G] {m n : ℕ} {lam : ℤ} {x y : G}
    (h : IsSplitMetacyclic m n lam x y) {t s : ℕ} (hs : s ∣ n) :
    ⁅Subgroup.zpowers y, Subgroup.zpowers (x ^ t)⁆ ≤ Subgroup.zpowers (y ^ s) ↔
      (s : ℤ) ∣ lam ^ t - 1 := by
  have : Finite G := h.finite
  have hmem : ∀ l : ℤ, y ^ l ∈ Subgroup.zpowers (y ^ s) ↔ (s : ℤ) ∣ l := by
    intro l
    rw [← h.coordSubgroup_left s]
    exact h.zpow_y_mem_coordSubgroup_iff dvd_rfl hs
  have hcomm : ∀ (j : ℤ) (i : ℕ), ⁅y ^ j, (x ^ i)⁻¹⁆ = y ^ (j * (1 - lam ^ i)) := by
    intro j i
    rw [commutatorElement_def]
    calc y ^ j * (x ^ i)⁻¹ * (y ^ j)⁻¹ * ((x ^ i)⁻¹)⁻¹
        = y ^ j * ((x ^ i)⁻¹ * y ^ (-j) * x ^ i) := by group
      _ = _ := by rw [h.conj_zpow_y i (-j)]; group
  rw [Subgroup.commutator_le]
  constructor
  · intro H
    have h1 := H y (Subgroup.mem_zpowers y) (x ^ t)⁻¹
      (Subgroup.inv_mem _ (Subgroup.mem_zpowers _))
    have h2 := hcomm 1 t
    rw [zpow_one, one_mul] at h2
    rw [h2, hmem] at h1
    simpa using (dvd_neg.2 h1)
  · rintro hd _ ⟨j, rfl⟩ g hg
    obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.2 (Subgroup.inv_mem _ hg)
    have h3 : g = (x ^ (t * k))⁻¹ := by rw [pow_mul]; exact (inv_eq_iff_eq_inv.1 hk.symm)
    change ⁅y ^ j, g⁆ ∈ _
    rw [h3, hcomm, hmem]
    refine Dvd.dvd.mul_left ?_ j
    have h4 : lam ^ t - 1 ∣ lam ^ (t * k) - 1 := by
      rw [pow_mul]; simpa using sub_dvd_pow_sub_pow (lam ^ t) 1 k
    simpa using dvd_neg.2 (hd.trans h4)

/-! ### `pre:lem:ranktwo` -/

private theorem exists_add_of_le_add' {α : Type*} {T U V : Multiset α} (h : T ≤ U + V) :
    ∃ T₁ ≤ U, ∃ T₂ ≤ V, T = T₁ + T₂ := by
  classical
  exact ⟨T ∩ U, Multiset.inter_le_right, T - U, tsub_le_iff_left.2 h,
    by rw [add_comm, Multiset.sub_add_inter]⟩

/-- Every non-empty zero-sum subsequence of `e₁^{[p-1]} e₂^{[p-1]} (e₁+e₂)^{[p-1]}` has length
greater than `p`. -/
theorem lt_card_of_sum_eq_zero_rank_two {p : ℕ} (hp : 1 ≤ p) {T : Multiset (ZMod p × ZMod p)}
    (hT : T ≤ Multiset.replicate (p - 1) (1, 0) + Multiset.replicate (p - 1) (0, 1) +
      Multiset.replicate (p - 1) (1, 1)) (h0 : T ≠ 0) (hsum : T.sum = 0) : p < T.card := by
  obtain ⟨T₁₂, h12, T₃, h3, rfl⟩ := exists_add_of_le_add' hT
  obtain ⟨T₁, h1, T₂, h2, rfl⟩ := exists_add_of_le_add' h12
  obtain ⟨a, ha, rfl⟩ := Multiset.le_replicate_iff.1 h1
  obtain ⟨b, hb, rfl⟩ := Multiset.le_replicate_iff.1 h2
  obtain ⟨c, hc, rfl⟩ := Multiset.le_replicate_iff.1 h3
  simp only [Multiset.sum_add, Multiset.sum_replicate, Prod.smul_mk, nsmul_zero, nsmul_one,
    Prod.mk_add_mk, add_zero, zero_add, Prod.mk_eq_zero] at hsum
  have h4 : p ∣ a + c := (ZMod.natCast_eq_zero_iff _ _).1 (by push_cast; exact hsum.1)
  have h5 : p ∣ b + c := (ZMod.natCast_eq_zero_iff _ _).1 (by push_cast; exact hsum.2)
  simp only [Multiset.card_add, Multiset.card_replicate]
  have key : ∀ s, p ∣ s → s ≤ 2 * (p - 1) → s = 0 ∨ s = p := by
    rintro _ ⟨k, rfl⟩ hs
    have : k < 2 := by
      by_contra hk
      have := Nat.mul_le_mul_left p (not_lt.1 hk)
      omega
    interval_cases k <;> simp
  rcases key _ h4 (by omega) with h6 | h6
  · obtain ⟨rfl, rfl⟩ : a = 0 ∧ c = 0 := by omega
    rcases key _ h5 (by omega) with h7 | h7
    · obtain rfl : b = 0 := by omega
      simp at h0
    · omega
  · rcases key _ h5 (by omega) with h7 | h7 <;> omega

/-- `pre:lem:ranktwo`, second formula: `𝗌_{≤p}(C_p²) = 3p - 2`. -/
theorem sLE_rank_two {p : ℕ} (hp : p.Prime) :
    sLE p (Multiplicative (ZMod p × ZMod p)) = (3 * p - 2 : ℕ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hprod : ∀ T : Multiset (Multiplicative (ZMod p × ZMod p)),
      IsProductOne T ↔ T.map Multiplicative.toAdd ≠ 0 ∧ (T.map Multiplicative.toAdd).sum = 0 :=
    fun T => isProductOne_iff_of_injective_multiplicative (A := ZMod p × ZMod p)
      (f := MonoidHom.id (Multiplicative (ZMod p × ZMod p))) Function.injective_id
  apply le_antisymm
  · rw [sLE_le_natCast_iff]
    intro S hS
    obtain ⟨T, hT, h0, h1, h2⟩ := exists_short_zero_sum_rank_two (S.map Multiplicative.toAdd)
      (by rwa [Multiset.card_map])
    obtain ⟨T', hT', rfl⟩ := exists_le_map_eq _ hT
    exact ⟨T', hT', (hprod T').2 ⟨h0, h1⟩, by rwa [Multiset.card_map] at h2⟩
  · set S : Multiset (ZMod p × ZMod p) := Multiset.replicate (p - 1) (1, 0) +
      Multiset.replicate (p - 1) (0, 1) + Multiset.replicate (p - 1) (1, 1) with hS
    have h := natCast_lt_sLE_of_forall (ℓ := p)
      (S := S.map (Multiplicative.ofAdd : ZMod p × ZMod p → _)) (by
        rintro ⟨T, hT, h1, h2⟩
        rw [hprod] at h1
        have h3 : T.map Multiplicative.toAdd ≤ S := by
          have := Multiset.map_le_map (f := Multiplicative.toAdd) hT
          simpa [Multiset.map_map] using this
        have := lt_card_of_sum_eq_zero_rank_two hp.one_le h3 h1.1 h1.2
        rw [Multiset.card_map] at this
        omega)
    have hc : (S.map (Multiplicative.ofAdd : ZMod p × ZMod p → _)).card = 3 * p - 3 := by
      rw [Multiset.card_map, hS]
      simp only [Multiset.card_add, Multiset.card_replicate]
      omega
    rw [hc] at h
    have h2 := hp.two_le
    rw [show 3 * p - 2 = 3 * p - 3 + 1 by omega]
    push_cast
    exact Order.add_one_le_of_lt h

/-- `pre:lem:ranktwo`, first formula, for the group `C_p²` itself: `𝖽ⱼ(C_p²) = jp + p - 2`. -/
theorem smallDavenport_rank_two {p : ℕ} (hp : p.Prime) {j : ℕ} (hj : 1 ≤ j) :
    smallDavenport j (Multiplicative (ZMod p × ZMod p)) = j * p + p - 2 := by
  rw [← (davenportFormula_prime_prime hp (lam := 1) Int.ModEq.rfl).1 j hj]
  obtain ⟨f, hf⟩ := exists_injective_of_modEq_one hp (lam := 1) Int.ModEq.rfl
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcard : Nat.card (MetacyclicGroup p p 1) =
      Nat.card (Multiplicative (ZMod p × ZMod p)) := by
    rw [card_metacyclicGroup hp.pos hp.pos (by simp)]
    simp
  exact (smallDavenport_congr (MulEquiv.ofBijective f
    ((Nat.bijective_iff_injective_and_card f).2 ⟨hf, hcard⟩)) j).symm

namespace FrobeniusData

variable {Q : Type*} [Group Q] {M q : ℕ}

/-! ### `frobenius-structure` -/

/-- `C_Q(h) = N` for every `1 ≠ h ∈ N`. -/
theorem centralizer_eq_N (F : FrobeniusData Q M q) (hq : q.Prime) {h : Q} (hh : h ∈ F.N)
    (h1 : h ≠ 1) : Subgroup.centralizer {h} = F.N := by
  have := F.isCyclic_N hq
  ext g
  rw [Subgroup.mem_centralizer_singleton_iff]
  refine ⟨fun hg => F.mem_ker_of_commute h hh h1 g hg, fun hg => ?_⟩
  exact congrArg Subtype.val ((IsCyclic.commGroup (α := F.N)).mul_comm ⟨g, hg⟩ ⟨h, hh⟩)

/-- Let `C = ⟨x⟩` be a complement of `N`. The conjugates of `C` are the `nCn⁻¹` with `n ∈ N`, which
are pairwise distinct if `M ≥ 2`. Every element `g ∉ N` belongs to exactly one of them, which is
the centralizer of `g`. -/
theorem exists_complement (F : FrobeniusData Q M q) (hM : 0 < M) (hq : q.Prime) :
    ∃ x : Q, orderOf x = M ∧ F.cl x = 1 ∧
      (∀ g : Q, ∃ n ∈ F.N, (Subgroup.zpowers x).map (MulAut.conj g).toMonoidHom =
        (Subgroup.zpowers x).map (MulAut.conj n).toMonoidHom) ∧
      (2 ≤ M → Set.InjOn (fun n => (Subgroup.zpowers x).map (MulAut.conj n).toMonoidHom) F.N) ∧
      ∀ g ∉ F.N, ∃ n ∈ F.N,
        Subgroup.centralizer {g} = (Subgroup.zpowers x).map (MulAut.conj n).toMonoidHom ∧
        ∀ h : Q, g ∈ (Subgroup.zpowers x).map (MulAut.conj h).toMonoidHom →
          (Subgroup.zpowers x).map (MulAut.conj h).toMonoidHom = Subgroup.centralizer {g} := by
  have : NeZero M := ⟨hM.ne'⟩
  obtain ⟨x, hx1, hxM⟩ := F.exists_cl_eq_one
  have hcl : ∀ g : Q, F.cl g = F.cl (x ^ (F.cl g).val) := by
    intro g
    rw [F.cl_pow, hx1, nsmul_eq_mul, mul_one, ZMod.natCast_val, ZMod.cast_id]
  have hcomm : ∀ a b : ℤ, Commute (x ^ a) (x ^ b) := fun a b =>
    ((Commute.refl x).zpow_left a).zpow_right b
  have key : ∀ (h g : Q), g ∉ F.N → g ∈ (Subgroup.zpowers x).map (MulAut.conj h).toMonoidHom →
      (Subgroup.zpowers x).map (MulAut.conj h).toMonoidHom = Subgroup.centralizer {g} := by
    rintro h _ hg ⟨_, ⟨a, rfl⟩, rfl⟩
    change h * x ^ a * h⁻¹ ∉ F.N at hg
    have ha : x ^ a ∉ F.N := fun h0 => hg (F.cls.normal_ker.conj_mem _ h0 h)
    ext z
    rw [Subgroup.mem_centralizer_singleton_iff]
    change _ ↔ z * (h * x ^ a * h⁻¹) = h * x ^ a * h⁻¹ * z
    constructor
    · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
      change h * x ^ b * h⁻¹ * (h * x ^ a * h⁻¹) = h * x ^ a * h⁻¹ * (h * x ^ b * h⁻¹)
      calc _ = h * (x ^ b * x ^ a) * h⁻¹ := by group
        _ = h * (x ^ a * x ^ b) * h⁻¹ := by rw [(hcomm b a).eq]
        _ = _ := by group
    · intro hz
      set w := h⁻¹ * z * h with hw
      have h1 : Commute (x ^ a) w := by
        change x ^ a * w = w * x ^ a
        calc x ^ a * (h⁻¹ * z * h) = h⁻¹ * (h * x ^ a * h⁻¹ * z) * h := by group
          _ = h⁻¹ * (z * (h * x ^ a * h⁻¹)) * h := by rw [hz]
          _ = _ := by rw [hw]; group
      have h2 : w * (x ^ (F.cl w).val)⁻¹ = 1 := by
        by_contra h0
        refine ha (F.mem_ker_of_commute _ ?_ h0 _ (h1.mul_right ?_))
        · rw [F.mem_N_iff, F.cl_mul, F.cl_inv, ← hcl w, add_neg_cancel]
        · simp
      refine ⟨x ^ (F.cl w).val, ⟨(F.cl w).val, zpow_natCast _ _⟩, ?_⟩
      change h * x ^ (F.cl w).val * h⁻¹ = z
      rw [← mul_inv_eq_one.1 h2, hw]
      group
  refine ⟨x, hxM, hx1, fun g => ?_, fun hM2 n hn n' hn' h => ?_, fun g hg => ?_⟩
  · set k := (F.cl g).val with hk
    have h1 : ∀ a : ℤ, (x ^ k)⁻¹ * x ^ a * x ^ k = x ^ a := by
      intro a
      rw [← zpow_natCast, ← zpow_neg, ← zpow_add, ← zpow_add]
      congr 1
      ring
    have h2 : ∀ a : ℤ, g * (x ^ k)⁻¹ * x ^ a * (g * (x ^ k)⁻¹)⁻¹ = g * x ^ a * g⁻¹ := by
      intro a
      calc _ = g * ((x ^ k)⁻¹ * x ^ a * x ^ k) * g⁻¹ := by group
        _ = _ := by rw [h1]
    refine ⟨g * (x ^ k)⁻¹,
      by rw [F.mem_N_iff, F.cl_mul, F.cl_inv, ← hcl g, add_neg_cancel], ?_⟩
    ext z
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨x ^ a, ⟨a, rfl⟩, h2 a⟩
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨x ^ a, ⟨a, rfl⟩, (h2 a).symm⟩
  · have : Fact (1 < M) := ⟨hM2⟩
    have hx : x ∉ F.N := by rw [F.mem_N_iff, hx1]; exact one_ne_zero
    have h1 : n * x * n⁻¹ ∈ (Subgroup.zpowers x).map (MulAut.conj n).toMonoidHom :=
      ⟨x, Subgroup.mem_zpowers x, rfl⟩
    rw [show (Subgroup.zpowers x).map (MulAut.conj n).toMonoidHom =
      (Subgroup.zpowers x).map (MulAut.conj n').toMonoidHom from h] at h1
    obtain ⟨_, ⟨a, rfl⟩, h2⟩ := h1
    change n' * x ^ a * n'⁻¹ = n * x * n⁻¹ at h2
    have h3 : x ^ a = n'⁻¹ * n * x * (n'⁻¹ * n)⁻¹ := by
      calc x ^ a = n'⁻¹ * (n' * x ^ a * n'⁻¹) * n' := by group
        _ = _ := by rw [h2]; group
    have h4 : x = x ^ a := by
      refine F.eq_of_commute_of_cl_eq hx ((Commute.refl x).zpow_right a) ?_
      rw [h3, F.cl_mul, F.cl_mul, F.cl_inv, add_neg_cancel_comm]
    have h5 : n'⁻¹ * n = 1 := by
      by_contra h0
      refine hx (F.mem_ker_of_commute _ (F.N.mul_mem (F.N.inv_mem hn') hn) h0 x ?_)
      change x * (n'⁻¹ * n) = n'⁻¹ * n * x
      nth_rewrite 1 [h4, h3]
      group
    exact (inv_mul_eq_one.1 h5).symm
  · have hxk : x ^ (F.cl g).val ∉ F.N := by
      rw [F.mem_N_iff, ← hcl, ← F.mem_N_iff]
      exact hg
    obtain ⟨n, hn, hgn⟩ := F.exists_conj_eq_of_cl_eq hq.pos hxk (hcl g)
    have hmem : g ∈ (Subgroup.zpowers x).map (MulAut.conj n⁻¹).toMonoidHom := by
      refine ⟨x ^ (F.cl g).val, ⟨(F.cl g).val, zpow_natCast _ _⟩, ?_⟩
      change n⁻¹ * x ^ (F.cl g).val * (n⁻¹)⁻¹ = g
      rw [inv_inv, ← hgn]
    exact ⟨n⁻¹, F.N.inv_mem hn, (key _ _ hg hmem).symm, fun h hh => key h g hg hh⟩

/-! ### `loc:pre:completion` -/

/-- `loc:pre:completion`, last sentence: if `q = Mc + 1` with `c ≥ 2` and `B` is a minimal `N`-block
of length `ℓ ≥ 2`, then `ℓ + ⌈(q-1)/ℓ⌉ ≤ (q-1)/2 + 2 ≤ q`. -/
theorem card_add_ceilDiv_le (F : FrobeniusData Q M q) (hq : q.Prime) {c : ℕ} (hqc : q = M * c + 1)
    (hc : 2 ≤ c) {B : Multiset Q} (hB : IsMinimalBlock F.N B) (h2 : 2 ≤ B.card) :
    B.card + (q - 1) ⌈/⌉ B.card ≤ (q - 1) / 2 + 2 ∧ (q - 1) / 2 + 2 ≤ q := by
  have hM : NeZero M := ⟨by rintro rfl; simp at hqc; exact hq.one_lt.ne' hqc⟩
  have hBM : B.card ≤ M := by
    obtain ⟨l, rfl⟩ := Quot.exists_rep B
    have h3 := Finset.card_le_univ (partialSums (l.map F.cl))
    rw [F.card_partialSums_map_cl hB, ZMod.card] at h3
    simpa using h3
  have h4 : M * 2 ≤ M * c := Nat.mul_le_mul_left M hc
  obtain ⟨v, hv⟩ : ∃ v, q - 1 = 2 * v := by
    rcases hq.eq_two_or_odd' with h | ⟨t, ht⟩
    · omega
    · exact ⟨t, by omega⟩
  rw [show (q - 1) / 2 = v by omega]
  refine ⟨?_, by omega⟩
  have h5 : (q - 1) ⌈/⌉ B.card ≤ v + 2 - B.card := by
    rw [ceilDiv_le_iff_le_smul (by omega), smul_eq_mul, hv]
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le h2
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show B.card ≤ v by omega)
    rw [he, ha, show 2 + a + e + 2 - (2 + a) = e + 2 by omega]
    nlinarith [Nat.zero_le (a * e)]
  omega

end FrobeniusData

/-! ### `eq:scalar-filtration` -/

/-- `eq:scalar-filtration`: `V_t (1 - ξ^{-tu} g) ⊆ V_{t+1}` for `g = x^u v`, `v ∈ A`, where
`V_t = ∑_{i+j ≥ t} P_j(x) I^i`. -/
theorem mul_one_sub_single_mem_mixedFiltration {p : ℕ} [Fact p.Prime] {A X : Type*} [CommGroup A]
    [Group X] (j : A →* X) {x : X} {ξ : ℤ} (hξ0 : (ξ : ZMod p) ≠ 0) (σ : A →* A)
    (hσ : ∀ v, j v * x = x * j (σ v)) (hσp : ∀ v, ∃ w, σ v = v ^ ξ * w ^ p) (t u : ℕ) (v : A)
    {w : MonoidAlgebra (ZMod p) X}
    (hw : w ∈ mixedFiltration (augIdeal (ZMod p) A)
      (MonoidAlgebra.mapDomainAlgHom (ZMod p) (ZMod p) j) (ξ : ZMod p)
      (MonoidAlgebra.single x 1) t) :
    w * (1 - MonoidAlgebra.single (x ^ u * j v) ((ξ : ZMod p) ^ (t * u))⁻¹) ∈
      mixedFiltration (augIdeal (ZMod p) A)
        (MonoidAlgebra.mapDomainAlgHom (ZMod p) (ZMod p) j) (ξ : ZMod p)
        (MonoidAlgebra.single x 1) (t + 1) := by
  set φ : MonoidAlgebra (ZMod p) A →ₐ[ZMod p] MonoidAlgebra (ZMod p) X :=
    MonoidAlgebra.mapDomainAlgHom (ZMod p) (ZMod p) j with hφ
  set z : MonoidAlgebra (ZMod p) X := MonoidAlgebra.single x 1 with hz
  set V := mixedFiltration (augIdeal (ZMod p) A) φ (ξ : ZMod p) z with hVdef
  have hV : Antitone V := mixedFiltration_antitone
  have hφsingle (v : A) (c : ZMod p) :
      φ (MonoidAlgebra.single v c) = MonoidAlgebra.single (j v) c := by simp [hφ]
  have hact_x : ActsAsScalar V z (ξ : ZMod p) := by
    refine actsAsScalar_self (σ := MonoidAlgebra.mapDomainAlgHom (ZMod p) (ZMod p) σ)
      (fun a => ?_) fun i a ha => mapDomain_sub_smul_mem σ hσp i ha
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a₁ a₂ h₁ h₂ => simp only [map_add, add_mul, mul_add, h₁, h₂]
    | single v c =>
      have hσsingle : MonoidAlgebra.mapDomainAlgHom (ZMod p) (ZMod p) σ (MonoidAlgebra.single v c) =
          MonoidAlgebra.single (σ v) c := by simp
      rw [hσsingle, hφsingle, hφsingle, hz, MonoidAlgebra.single_mul_single,
        MonoidAlgebra.single_mul_single, hσ, mul_one, one_mul]
  have hact_A : ActsAsScalar V (MonoidAlgebra.single (j v) 1) 1 := by
    rw [← hφsingle]
    exact actsAsScalar_of_sub_one_mem (single_sub_one_mem_augIdeal v)
  have hg : ActsAsScalar V (MonoidAlgebra.single (x ^ u * j v) 1) ((ξ : ZMod p) ^ u) := by
    have := (hact_x.pow hV u).mul hV hact_A
    rwa [hz, MonoidAlgebra.single_pow, one_pow, MonoidAlgebra.single_mul_single, mul_one,
      mul_one] at this
  have := hg.mul_one_sub_single_mem (pow_ne_zero u hξ0) hw
  rwa [← pow_mul, mul_comm u t] at this

namespace FrobeniusData

/-! ### `FrobeniusData` and the groups `C_M ⋉ C_q` -/

variable {Q : Type*} [Group Q] {M q : ℕ}

/-- The hypothesis `0 < M` used in the library is redundant when `q` is prime. -/
theorem pos_of_prime (F : FrobeniusData Q M q) (hq : q.Prime) : 0 < M := by
  have : Finite F.N := F.finite_N hq.pos
  have hf : Function.Injective fun i : ZMod M =>
      (MulAut.conjNormal (F.cl_surjective i).choose : MulAut F.N) := by
    intro i j hij
    have h := (F.conjNormal_eq_iff hq).1 hij
    rwa [(F.cl_surjective i).choose_spec, (F.cl_surjective j).choose_spec] at h
  have hfin : Finite (ZMod M) := Finite.of_injective _ hf
  rcases Nat.eq_zero_or_pos M with rfl | h
  · have : Finite ℤ := hfin
    exact (not_finite ℤ).elim
  · exact h

/-- If `q` is prime, a group with a `FrobeniusData Q M q` has type `(M, q, λ)` with `ord_q(λ) = M`,
that is `Q = C_M ⋉ C_q` with faithful action, and `N` is its subgroup of order `q`. The converse is
`IsSplitMetacyclic.exists_frobeniusData`. -/
theorem exists_isSplitMetacyclic (F : FrobeniusData Q M q) (hq : q.Prime) :
    ∃ (x y : Q) (lam : ℤ), IsSplitMetacyclic M q lam x y ∧ orderOf (lam : ZMod q) = M ∧
      Subgroup.zpowers y = F.N := by
  have hM := F.pos_of_prime hq
  have : Finite Q := F.finite hM hq.pos
  have := F.isCyclic_N hq
  obtain ⟨c, hc1, hcM⟩ := F.exists_cl_eq_one
  have hdisj : ∀ g ∈ F.N, g ∈ Subgroup.zpowers c → g = 1 := by
    intro g hg hgc
    obtain ⟨k, rfl⟩ := mem_powers_iff_mem_zpowers.2 hgc
    have h1 := F.mem_N_iff.1 hg
    simp only [F.cl_pow, hc1, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at h1
    exact orderOf_dvd_iff_pow_eq_one.1 (hcM ▸ h1)
  have hcomp : F.N.IsComplement' (Subgroup.zpowers c) := by
    refine Subgroup.isComplement'_of_card_mul_and_disjoint ?_ ?_
    · rw [F.natCard_N, Nat.card_zpowers, hcM, F.natCard_eq, mul_comm]
    · rw [Subgroup.disjoint_def]
      exact fun {g} => hdisj g
  obtain ⟨x, y, lam, hy, hx, h⟩ := Davenport.exists_isSplitMetacyclic F.N _ hcomp
  rw [Nat.card_zpowers, hcM, F.natCard_N] at h
  refine ⟨x, y, lam, h, h.orderOf_eq_of_faithful dvd_rfl fun g hg hcomm => ?_, hy⟩
  have hy1 : y ≠ 1 := by
    rintro rfl
    exact hq.one_lt.ne (orderOf_one.symm.trans h.orderOf_y)
  have hyN : y ∈ F.N := hy ▸ Subgroup.mem_zpowers y
  refine hdisj g (F.mem_ker_of_commute y hyN hy1 g ?_) (hx ▸ hg)
  have h1 := hcomm y (by rw [Nat.div_self hq.pos, pow_one]; exact Subgroup.mem_zpowers y)
  calc g * y = g * (g⁻¹ * y * g) := by rw [h1]
    _ = y * g := by group

/-- The kernel is determined by the group. -/
theorem N_unique (F F' : FrobeniusData Q M q) (hq : q.Prime) : F.N = F'.N := by
  have hM := F.pos_of_prime hq
  have key : ∀ F F' : FrobeniusData Q M q, F'.N ≤ F.N := by
    intro F F' g hg
    have h1 : addOrderOf (F.cl g) ∣ M := by simpa using addOrderOf_dvd_natCard (F.cl g)
    have h2 : addOrderOf (F.cl g) ∣ q := by
      refine addOrderOf_dvd_of_nsmul_eq_zero ?_
      have h := pow_card_eq_one' (x := (⟨g, hg⟩ : F'.N))
      rw [F'.natCard_N] at h
      rw [← F.cl_pow, show g ^ q = 1 from congrArg Subtype.val h, F.cl_one]
    have h3 : ¬ q ∣ M := fun h => by
      have h4 := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) (F.dvd_sub_one hM hq)
      have h5 := Nat.le_of_dvd hM h
      have h6 := hq.pos
      omega
    rcases (Nat.dvd_prime hq).1 h2 with h4 | h4
    · exact F.mem_N_iff.2 (AddMonoid.addOrderOf_eq_one_iff.1 h4)
    · exact absurd (h4 ▸ h1) h3
  exact le_antisymm (key F' F) (key F F')

/-- `Q` is determined by `q` and `M` up to isomorphism (Section 4 of the paper). -/
theorem nonempty_mulEquiv {Q' : Type*} [Group Q'] (F : FrobeniusData Q M q)
    (F' : FrobeniusData Q' M q) (hq : q.Prime) : Nonempty (Q ≃* Q') := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨x, y, lam, h, hord, -⟩ := F.exists_isSplitMetacyclic hq
  obtain ⟨x', y', lam', h', hord', -⟩ := F'.exists_isSplitMetacyclic hq
  have hM : 0 < M := h.pos_left
  have : NeZero M := ⟨hM.ne'⟩
  have : Finite Q := h.finite
  -- `λ'` is a power of `λ` modulo `q`, with exponent `j` coprime to `M`: replace `x` with `x ^ j`
  have hprim : IsPrimitiveRoot (lam : ZMod q) M := hord ▸ IsPrimitiveRoot.orderOf _
  have hprim' : IsPrimitiveRoot (lam' : ZMod q) M := hord' ▸ IsPrimitiveRoot.orderOf _
  obtain ⟨j, -, hj⟩ := hprim.eq_pow_of_pow_eq_one hprim'.pow_eq_one
  have hcop : Nat.gcd M j = 1 := ((hprim.pow_iff_coprime hM j).1 (hj ▸ hprim')).symm
  have hz : Subgroup.zpowers (x ^ j) = Subgroup.zpowers x := by
    refine Subgroup.eq_of_le_of_card_ge
      (Subgroup.zpowers_le.2 (Subgroup.pow_mem _ (Subgroup.mem_zpowers x) j)) ?_
    rw [Nat.card_zpowers, Nat.card_zpowers, orderOf_pow, h.orderOf_x, hcop, Nat.div_one]
  have h2 : IsSplitMetacyclic M q lam' (x ^ j) y :=
    { pos_left := hM
      pos_right := hq.pos
      orderOf_x := by rw [orderOf_pow, h.orderOf_x, hcop, Nat.div_one]
      orderOf_y := h.orderOf_y
      conj_y := by
        have h3 := h.conj_zpow_y j 1
        rw [zpow_one, one_mul] at h3
        rw [h3, h.zpow_y_eq_zpow_iff, ← ZMod.intCast_eq_intCast_iff]
        push_cast
        exact hj
      inf_eq_bot := hz ▸ h.inf_eq_bot
      sup_eq_top := hz ▸ h.sup_eq_top }
  exact ⟨h2.mulEquiv.symm.trans h'.mulEquiv⟩

end FrobeniusData

end Davenport
```

## Second round (commit 07e11bd)

The twelve INCOMPLETE labels are now complete and faithful. The statements judged in the first round
are still there; two of them are stronger than before (`davenportFormula_prime_prime`, where `≤` has
become `=`, and `FrobeniusData.exists_colouring`, without the hypothesis `0 < M`). The 135 declarations
listed for the 53 labels exist and use only `propext`, `Classical.choice` and `Quot.sound`.

| Label | Verdict | Reason |
|---|---|---|
| `metacyclic-groups` (345) | FAITHFUL | Both criteria of normality are equivalences, the types of AB and G/AB are given, and L_p = ⟨x^d, y⟩ = N(C ∩ L_p) |
| `prop:kernel-reduction` (197) | FAITHFUL | `kernel_reduction` gives the extraction and the value of 𝖽ₖ for every k ≥ 1 |
| `pre:lem:ranktwo` (308) | FAITHFUL | Both equalities for C_p ⊕ C_p |
| `frobenius-structure` (433) | FAITHFUL | Any complement of N; unique conjugate, equal to the centralizer; C_Q(h) = N; `FrobeniusData Q M q` is the same as Q ≅ C_M ⋉ C_q with faithful action, and Q is unique up to isomorphism |
| `lem:prefix-sets` (453) | FAITHFUL | All four assertions |
| `loc:pre:completion` (486) | FAITHFUL | Both assertions; the first one also for ℓ = 1 |
| `thm:prime-kernel-short-extraction-general` (550) | FAITHFUL | The bound for 𝗌_{≤q}, the extraction, and 𝖽ₖ(Q) = kq + M − 2 |
| `def:insertion-configuration` (578) | FAITHFUL | Configuration, weight and length |
| `loc:lem:moves` (717) | FAITHFUL | All four assertions; (2) is `hasDisjoint_short` with k = A, and (4) is the contrapositive of `hasDisjoint_isBlock_of_card_external_le` |
| `eq:scalar-filtration` (1003) | FAITHFUL | `groupFiltration` is the V_t of the paper: I proved in Lean that it is the span of the P_j(x)T^𝐢 with 0 ≤ j < m, 0 ≤ i_ν < p^{b_ν} and j + \|𝐢\| ≥ t. The scalar is ξ^{−tu}, and V_{m+δ} = 0 |
| `pp:thm:primary` (1022) | FAITHFUL | C_C(N) a p-group is the hypothesis, as in the paper; m = r p^a is `exists_eq_orderOf_mul_pow` |
| `cl:lem:centralizer` (1079) | FAITHFUL | b < A and the three formulas, for L = C_G(N/N^p), D = C ∩ L and W = N^p D |

One name to add: `one_mem_mixedFiltration` to `eq:scalar-filtration`, for "1 ∈ V_0".

### `graph.toml`

`deps`: nothing is wrong. Some definitions are used in a proof and not listed (`def:short-extraction`,
`def:insertion-configuration` and `loc:def:reduced` are listed by no label), which changes no state.

`latex`: two corrections.

* `frobenius-structure`: "the q conjugates of C" is false for M = 1. Add "M ≥ 2", as in the paper.
* `eq:insertion-partial-sums`: "ordered N-blocks" is narrower than the paper and than Lean, where the
  formula holds for all ordered sequences over Q.

`statement`: `DEPENDENCIES.md` prints these texts as the statements of the labels, and eight of them omit
a hypothesis of the paper. The Lean statements have it. Either complete the texts or say at the head of
the table that they are abbreviated.

| Label | Omitted | The text as it stands |
|---|---|---|
| `tr:lem:normal` | C faithful on N | False: in G(2,9,1), ⟨x, y³⟩ ≅ C₆ has 𝖽 = 5, and the formula gives 3 |
| `tr:prop:transfer` | C faithful on N, the inductive hypothesis; d ≥ 2 in (2) | (1) is false: for G(6,2,1) and p = 2, 𝖽₂ ≥ 11, and the formula gives 8 |
| `cl:lem:centralizer` | C faithful on N, the inductive hypothesis, n not a prime power | b < A is false: for G(6,9,2) and p = 3, b = A = 3 |
| `cl:lem:large-cofactor` | C faithful on N, the inductive hypothesis | False: G(6,143,−1), with p = 11 and d = 2, has 𝖽 ≥ 428, and the formula gives 147 |
| `loc:pre:completion` | ℓ ≥ 2 | The last inequality is false for ℓ = 1 and q ≥ 5 |
| `lem:block-insertion` | In (2), no w_j is 1; and "at least \|N\| − 1" | (2) is false: N = C₂, Z = (g), W₁ = (1) |
| `loc:thm:main` | M ≥ 4 | Includes M = 3, q = 7, A = b − 1, b ≥ 4, which the paper does not state |
| `tr:prop:local-input` | A ≥ b for (3,7); d ≥ 4 and A ≥ d − 2 for q = d + 1; d ≥ 4, A ≥ b − 1 and (A−b−d+2)q + b(d+1) − 2 ≥ 0 for q = 2d + 1, 3d + 1 | Claims more than the paper |

The first six were checked in Lean. Less important: `thm:phase-lemma` and `prop:phase-three-factors` are
about sequences over C_M ∖ {0}; `thm:Kneser` needs a finite abelian group; `pp:thm:ordinary` does not say
what X, r, a and b_ν are; `thm:EGZ` does not mention 𝗌_{{kn}}(C_n) = (k+1)n − 1, and "inside a coset" is
not in the theorem of the paper.

### `Challenge/Further.lean`

The file has 13 theorems, all of them in `Audit/comparator/further.json`. I covered the five of the
introduction and of Sections 1–8, all FAITHFUL:

| Theorem | Paper | Reason |
|---|---|---|
| `phase_lemma` | `thm:phase-lemma` (620) | Both directions, M ≥ 2 |
| `FrobeniusData.local_input` | `tr:prop:local-input` (416) | The three cases; the last sentence, "if A ≥ b + d − 2", follows (tested) |
| `orderedDavenport_eq_and_smallDavenport_eq_of_frattini` | `pp:thm:ordinary` (926) | Slightly more general: s = 0 and b_ν = 0 are allowed |
| `orderedDavenport_eq_card_add_smallDavenport` | Introduction, 119–123 | Both equalities; it gives the statement for A ⋊[φ] C with ker φ a p-group (tested) |
| `fInv_holomorph` | Introduction, 101–105 | Every group of prime order, p = 2 included |

The other eight belong to Section 9 and are in `2026-12-27_semantic_review_section9.md`:
`bass_multiwise_nonfaithful`, `bass_multiwise_prime_pow_iff`, `bass_multiwise_quotient_center`,
`isLeast_dvd_card_of_faithful`, `short_constants_exponent`, `smallDavenport_of_nonsplit`,
`sLE_le_of_nonsplit`, `orderedDavenport_eq_loewyLength`. None is left out. Elaborated on its own, the file
gives the same statements and definitions as the library.

### After 07e11bd

At 41cf334 the statements above are the same, and all the tests of this round pass. Two names were added
there to the 53 labels, both FAITHFUL: `insertionWeight_lt_iff` (`thm:phase-lemma` as in the introduction,
lines 108–115) and `smallDavenport_one_of_primary` (Olson's formula for 𝖽(A)). The Lean files of these
tests are not in the repository.

## Third round (commit cc4bef2)

### The new names in the `lean` lists

FAITHFUL (part): the declaration is one part of the statement of the paper. FAITHFUL (general): it contains
the statement of the paper as a special case.

| Label | Name | Verdict | What it says |
|---|---|---|---|
| `thm:one-faithful-prime` | `IsSplitMetacyclic.hasDisjoint_short_of_one_faithful_prime` | FAITHFUL | The whole theorem |
| | `IsSplitMetacyclic.sLE_le_of_one_faithful_prime` | FAITHFUL (part) | The case k = 1, as 𝗌_{≤n}(G) ≤ n + m − 1 |
| | `IsSplitMetacyclic.smallDavenport_eq_of_one_faithful_prime` | Consequence | 𝖽ₖ(G) = kn + m − 2 is not in Theorem 1.2. It follows from the theorem and from (1), and it is the last assertion of Proposition 2.4 for r = q |
| `cor:short-constants` | `IsSplitMetacyclic.fInv_eq_of_one_faithful_prime` | FAITHFUL (part) | f(G) = n |
| | `IsSplitMetacyclic.sLE_eq_of_one_faithful_prime` | FAITHFUL (part) | 𝗌_{≤n}(G) = n + m − 1 |
| `prop:kernel-reduction` | `IsSplitMetacyclic.sLE_le_of_dvd_right` | FAITHFUL (part) | The case k = 1, as 𝗌_{≤n}(G) ≤ n + m − 1: the display in the proof |
| `pre:lem:ranktwo` | `hasDisjoint_zero_sum_rank_two` | FAITHFUL (part) | The upper bound for 𝖽ⱼ(C_p²), in additive notation |
| | `exists_short_zero_sum_rank_two` | FAITHFUL (part) | The upper bound for 𝗌_{≤p}(C_p²), in additive notation |
| `prop:phase-three-factors` | `exists_insertionConfiguration_of_three_factors` | FAITHFUL (general) | Any finite abelian group, with \|V\| a multiple of \|⟨V⟩\|; over C_M this follows from \|V\| = M |
| `pp:thm:ordinary` | `exists_sublist_prod_eq_one_of_hom` | FAITHFUL (part, general) | The upper bound for D_ord(X); A → X can be any homomorphism |
| `eq:scalar-filtration` | `one_mem_mixedFiltration` | FAITHFUL (part) | 1 ∈ V_0 |
| `thm:Kneser` | `Finset.card_add_stabilizer_add_le` | FAITHFUL (general) | Theorem 2.6, for finite subsets of any abelian group |
| `cauchy-davenport` | `cauchy_davenport_minOrder_mul` | FAITHFUL (part, general) | Two sets, in any group; in C_q the least order of an element ≠ 1 is q |
| `frobenius-structure` | `IsSplitMetacyclic.exists_frobeniusData_quotient` | FAITHFUL, to other lines | It is the sentence "G/W ≃ C_d ⋉ C_p, with faithful action" of lines 411 and 1029, not an assertion of line 433. Its hypothesis of normality always holds |

For the last one I propose a sentence in the `latex` of `frobenius-structure`: "If $p\mid n$ is a prime and
$d=\operatorname{ord}_p(\lambda)\ge2$, then the quotient of $G(m,n,\lambda)$ by $\langle x^d,y^p\rangle$ is such
a group $C_d\ltimes C_p$, and its subgroup of order $p$ is the image of $\langle x^d,y\rangle$."

### The `statement` texts

The texts corrected after the second round are right. Reading all 53 again I found four more which omit a
hypothesis of the paper and are false as they stand (checked in Lean). They were already there in the second
round, and I had missed them. The Lean statements have the hypotheses.

| Label | Omitted | Counterexample | Beginning proposed |
|---|---|---|---|
| `metacyclic-groups` | t ∣ m, s ∣ n; p ∣ n prime | In G(2,3,2), ⟨x, y²⟩ is the whole group, hence normal, but 2 ∤ λ − 1 | "Order mn. For t ∣ m and s ∣ n, ⟨x^t,y^s⟩ has type …; for a prime p ∣ n, C_G(N/N^p) = …" |
| `frobenius-structure` | q prime, M ≥ 2, faithful action | C₂ × C₃ has M ∣ q − 1, but C_Q(h) = Q for h ∈ N | "Q = C_M ⋉ C_q with q prime, M ≥ 2 and faithful action, N its subgroup of order q: …" |
| `lem:prefix-sets` | X zero-sum, over a finite abelian group Γ | (2) fails for X = (g), g ≠ 0, since 𝒫(X) = {0} | "X a zero-sum sequence over a finite abelian group Γ, A, B ⊆ Γ: (1) …" |
| `cauchy-davenport` | p prime | A₁ = A₂ = {0, 2} in C₄ have a sum of 2 elements, less than 3 | "… for non-empty subsets of C_p, p prime" |

Notation: in `thm:EGZ`, 𝗌_{sh}(C_h) should be 𝗌_{{sh}}(C_h), because the index is the set {sh}. Optional: in
`def:short-extraction`, "(∞ if there is none)", as in the paper.

The head of `DEPENDENCIES.md` says that for KERNEL VERIFIED "all the declarations are in `Davenport/`". This is
not exact for `cauchy-davenport`, `thm:Kneser` and `devos-goddyn-mohar`, which list names of Mathlib or PaperLib.

### The `ref` field

I checked all the nodes. For the 55 which are labels of the source, `ref` and `line` agree with a compilation
of the source and with a separate count of its environments. The other 8 are in the section given. The only
numbered item without a node is (4), `eq:cost`, the inequality in the statement of Corollary 6.4.

## Fourth round (commit `f226bcd`)

| Point | Object | Verdict |
|---|---|---|
| 1 | `isLeast_fInv` (165) | FAITHFUL |
| 1 | `smallDavenport_le_add_mul_fInv`, `sLE_fInv_mul_fInv_le`, `smallDavenport_le_fInv_mul_add`, `fInv_le_fInv_mul_fInv` (193) | FAITHFUL |
| 1 | `card_partialSums_replicate` (586) | FAITHFUL |
| 1 | `one_faithful_prime_of_prime_pow` (706) | FAITHFUL |
| 2 | `exists_orderOf_eq_mul_pow_iff` (1020) and the new sentence in the `statement` of `pp:thm:ordinary` | FAITHFUL, to the second sentence of the comment |
| 3 | `FrobeniusData.exists_isProductOne_le_of_maximal_block` (441) | FAITHFUL |
| 4 | `davenportFormula_of_nonfaithful` (1224) | FAITHFUL |
| 5 | `statement` and `latex` of the accessory nodes, except the next one | FAITHFUL; `metamn` with a remark |
| 5 | `statement` of `unlabelled-remarks` | NOT FAITHFUL: the last clause omits a hypothesis |
| 6 | "What is not formalized", the four items of the list | true; the first and the third WITH REMARK |
| 6 | "What is not formalized", last paragraph | NOT FAITHFUL |

No Lean statement has to be changed; the texts to be corrected are in points 5 and 6. "Test" refers to the last
section of `Tests/SemanticChecksLabels.lean`.

### 1–4. The ten statements

* `isLeast_fInv`. The equality is between values in ℕ∞, so that no ℓ with 𝗌_{≤ℓ}(G) = ∞ is in the set.
* Line 193. For k = 0 the first inequality says 0 ≤ 𝖽(G), because of the truncated subtraction; the paper has
  k ≥ 1. The first inequality of the second display, 𝖽(G) + 1 ≤ 𝗌_{≤f(A)f(G/A)}(G), is
  `smallDavenport_add_one_le_sLE`.
* `card_partialSums_replicate`. The hypothesis 0 < k says that W is not empty, as in
  `def:insertion-configuration`. The other two claims of line 586 are `card_partialSums_le_card_sub` and
  `IsMinimalZeroSum.card_partialSums`.
* `one_faithful_prime_of_prime_pow`. M ≥ 1 follows from M ∣ q − 1. The first assertion, ord_q(λ) = M, is the
  faithfulness of the action on the subgroup of order q.
* `exists_orderOf_eq_mul_pow_iff`. It does not assume that X is a semidirect product; A ≠ 1 is implicit in the
  paper, where s ≥ 1 and b_ν ≥ 1. The two claims of the first sentence of the comment are not in it: see point 6.
  Test `comment_ordinary` has the whole comment, with Φ(A) as the Frattini subgroup.
* `exists_isProductOne_le_of_maximal_block`. "Maximal" is for inclusion, which is the weaker hypothesis. The
  last assertion of the remark, 𝖽(Q) = q + M − 2, follows from it as in the paper (test
  `smallDavenport_of_maximal_block`).
* `davenportFormula_of_nonfaithful`. The number m / ord_n(λ) is |C_C(N)|; a test states it with C_C(N).

### 5. The accessory nodes

I read the eleven texts literally, with the conventions of the main nodes: k ≥ 1 (`def:constants`), and
C_M ⋉ C_q is the group with q prime, M ≥ 2 and faithful action (`frobenius-structure`).

* **`unlabelled-remarks`, `statement`.** The last clause, "thm:one-faithful-prime for C_M ⋉ C_{q^e}, M ∣ q − 1",
  omits ord_{q^e}(λ) = M. As it stands it is false: C₂ × C₃ = G(2,3,1) has M = 2 ∣ q − 1, but 𝖽 = 5 and not 3,
  and a sequence of length 4 need not have a product-one subsequence of length at most 3 (test). In the
  previous clause W must be non-empty. The `latex` has all the hypotheses and is right. Replace the text from
  "|𝒫(W)| = ord(b)" to the end by

  > |𝒫(W)| = ord(b) if W is non-empty and zero-sum with all terms equal to b; if q is prime, e ≥ 1, M ∣ q − 1 and
  > ord_{q^e}(λ) = M, then ord_q(λ) = M, so that thm:one-faithful-prime applies to C_M ⋉_λ C_{q^e} and
  > 𝖽ₖ = kq^e + M − 2

* **`metamn`, `statement`.** Right with the conventions above, but it does not say over which group S is.
  Optional: "If S is a sequence over Q = C_M ⋉ C_q, |S| = q + M − 1 and W is a maximal N-block of S, then …;
  hence 𝖽(Q) = q + M − 2. …".

### 6. "What is not formalized"

The four items are true. For the second: the lower bound p + 1 ≤ e(Hol(C_p)) is the inequality f < e, since
f = p. For the fourth: the tests have the sequences of the paper and the bounds for both of them; I added that
the sequence of line 892 is reduced.

**First item.** Section 7 also quotes results on another invariant: line 923 mentions that D_ord is known for
generalized dihedral groups, and this is not in the library. Replace "in Section 9" by "in Sections 7 and 9".

**Third item.** The words in quotation marks are not in the paper. Line 107 gives G(6,14,3) as an example in a
class larger than that of Frobenius groups. Proposed text:

> * The notion of a Frobenius group. Line 107 implies that `G(6,14,3)` is not a Frobenius group: the library proves that
>   the centre is not trivial; the statement itself, with the usual definition, is in
>   `Tests/SemanticChecksSection9.lean`.

**Last paragraph.** I extracted from the source all the text outside proofs and labelled environments, and
looked for each claim in the library. The paragraph is not true, for two reasons.

1. Seven claims are neither in the library nor among the exceptions of the list. All of them are true, and now
   they are tests. Four have some content: lines 479, 706 (the order of the kernel), 850, 1020 (the kernel of
   the action on A/Φ(A)). Three are immediate: lines 382 (longer sequences), 414, 484. The third referee had
   already remarked that line 850 follows from its tests.
2. The files and the nodes named are not all. Claims of the introduction and of Section 9 are also in
   `Metacyclic/Basic.lean`, `Primary/Olson.lean`, `Metacyclic/NonFaithfulPrimary.lean`,
   `Metacyclic/Congruence.lean`, `Metacyclic/NonSplit.lean` and `Primary/LoewyLength.lean`; there are claims in
   Sections 3, 4 and 6 too; and many claims are listed by the node of a label, or by no node.

Proposed text:

> The other claims which the paper makes without a label are in the library, except for those below. The table in the
> fourth round of `Audit/reports/2026-12-27_semantic_review_labels.md` gives the declaration for each of them, and the
> node of the graph which lists it, if there is one. The exceptions are proved in `Tests/SemanticChecksLabels.lean`:
>
> * the conclusions of the local alternative hold also for longer sequences (line 382), the conditions on `A` in
>   `tr:prop:local-input` are preserved when `A` increases (line 414), and `c_M = c` (line 484);
> * `Ω(V)` consists of the multiplications by the elements of `λ^{𝒫(V)}` (line 479); the library has the consequence
>   `eq:insertion-partial-sums`;
> * the kernel of the restriction `Aut(C_{q^e}) → Aut(C_q)` has order `q^{e-1}` (line 706); the library uses only that
>   `ord_{q^e}(λ) / ord_q(λ)` is a power of `q`;
> * for `M = 2` the group `Q` is a dihedral group of order `2q` (line 850);
> * in `pp:thm:ordinary` the kernel of the action of `⟨x⟩` on `A/Φ(A)` is `⟨x^r⟩` (line 1020).

As an alternative, the four theorems with some content can be moved to the library, and the list reduced to
the first item.

Claims without a label, section by section. Definitions, announcements of labelled results and quotations of
the literature which are not in the library are left out; among the last there is that faithfulness cannot be
dropped (65, 1222), for which `Tests/SemanticChecksSection9.lean` has the example G(2,3,1). Section 8 has no
such claim. A dash in the last column means that no node lists the declaration. Line 59 is the case r = 1 of
the theorem given, and line 140 the case of a trivial P (tests); the sequence of line 249 is in the proof of
the theorem given.

| Section | Line | Claim | Declaration | Node |
|---|---|---|---|---|
| 1 | 55–57 | G = NC, N ≃ C_n normal, C ≃ C_m, N ∩ C = 1 | `isSplitMetacyclic_metacyclicGroup`, `IsSplitMetacyclic.normal_zpowers_y` | `metacyclic-groups` |
|  | 57 | The action is faithful iff ord_n(λ) = m | `IsSplitMetacyclic.faithful_iff` | `introduction-remarks` |
|  | 59 | The sequence x^{[m−1]}y^{[kn−1]}, for `eq:intro-lower` | `IsSplitMetacyclic.not_hasDisjoint_dvd_card` | — |
|  | 78 | Equivalent form of the conjecture of Babu et al. | `IsSplitMetacyclic.fInv_eq_iff` | `introduction-remarks` |
|  | 101–105 | f(Hol(C_p)) = p | `fInv_holomorph` | `holomorph` |
|  | 107 | The group G(6,14,3) | `nonempty_metacyclicGroup_six_fourteen_mulEquiv`, `fInv_metacyclicGroup_six_fourteen`, `smallDavenport_metacyclicGroup_six_fourteen` | `introduction-remarks` |
|  | 111–115 | `thm:phase-lemma` in the form of the introduction | `insertionWeight_lt_iff` | `thm:phase-lemma` |
|  | 119–123 | D_ord(C ⋉ A) = 𝖽(C ⋉ A) + 1 = \|C\| + 𝖽(A) | `orderedDavenport_eq_card_add_smallDavenport` | `pp:thm:ordinary` |
|  | 124 | The case of split metacyclic groups | `IsSplitMetacyclic.orderedDavenport_eq_of_isPGroup` | `app:cor:primary-nonfaithful` |
| 2 | 140 | 𝖽ₖ(G) + 1 is the least length forcing k disjoint product-one subsequences | `isLeast_smallDavenport_add_one` | — |
|  | 158 | A-blocks and product-one sequences over G/A; π(B) ⊆ A if G/A is abelian; the case A = 1 | `isBlock_iff_isProductOne_map`, `IsBlock.prodSet_subset`, `isBlock_bot` | — |
|  | 164 | 𝗌_{≤ℓ}(G) ≥ 𝖽(G) + 1, and 𝗌_{≤ℓ}(G) does not increase with ℓ | `smallDavenport_add_one_le_sLE`, `sLE_anti` | — |
|  | 165 | f(G) as a minimum | `isLeast_fInv` | `unlabelled-remarks` |
|  | 168 | 𝗌_{≤n}(C_n) = n | `sLE_natCard_of_isCyclic` | `eq:cyclic-multiwise` |
|  | 170 | From blocks to product-one subsequences, with the bound ℓℓ′ | `isProductOne_sum_map`, `HasDisjoint.of_blocks_card_le` | — |
|  | 193 | The bounds in terms of f | `smallDavenport_le_add_mul_fInv`, `sLE_fInv_mul_fInv_le`, `smallDavenport_le_fInv_mul_add`, `fInv_le_fInv_mul_fInv` | `unlabelled-remarks` |
|  | 211–215 | Cauchy–Davenport for r subsets | `min_card_le_card_sum` | `cauchy-davenport` |
|  | 234 | Kneser's theorem for t subsets | `kneser_prod_stabilizer` | `thm:Kneser` |
|  | 249 | The sequence 0^{[sh−1]}g^{[h−1]}, for `thm:EGZ` | `sInv_singleton_mul` | `thm:EGZ` |
|  | 335 | The partition of a Frobenius group | `FrobeniusData.existsUnique_mem_conj_smul`, `FrobeniusData.exists_colouring` | `frobenius-structure` |
| 3 | 346 | Types and normality of AB, type of G/AB | `IsSplitMetacyclic.coordSubgroup_type`, `IsSplitMetacyclic.normal_coordSubgroup_iff`, `IsSplitMetacyclic.normal_coordSubgroup_iff_commutator_le`, `IsSplitMetacyclic.quotient_type` | `metacyclic-groups` |
|  | 348 | L_p = N(C ∩ L_p) | `IsSplitMetacyclic.mem_coordSubgroup_orderOf_iff`, `IsSplitMetacyclic.zpowers_sup_inf_coordSubgroup` | `metacyclic-groups` |
|  | 382 | LA_s(A,b) implies LA(A,b) | `FrobeniusData.LAs.LA` | `loc:def:alternative` |
|  | 382 | (I_s) holds for b = 1 | `FrobeniusData.hasDisjoint_short` | `thm:prime-kernel-short-extraction-general`, `loc:lem:moves` |
|  | 382 | The conclusions of LA and LA_s hold also for longer sequences | **not in the library**; test | — |
|  | 382 | The length is the best possible; (I) may fail for b > 1 | `Tests/SemanticChecks.lean` | — |
|  | 414 | The conditions on A in `tr:prop:local-input` are preserved when A increases | **not in the library**; test | — |
| 4 | 433 | Q is determined by q and M | `FrobeniusData.nonempty_mulEquiv` | `frobenius-structure` |
|  | 437 | Conjugates of C, centralizers, orders | `FrobeniusData.existsUnique_mem_conj_smul`, `FrobeniusData.conj_smul_eq_centralizer`, `FrobeniusData.orderOf_eq_addOrderOf_cl`, `FrobeniusData.centralizer_eq_N` | `frobenius-structure` |
|  | 477 | A minimal N-block in E has length between 2 and M; if M, its terms have the same generating class | `FrobeniusData.two_le_card_of_isBlock`, `FrobeniusData.card_le_of_isMinimalBlock`, `FrobeniusData.LocalCore.exists_forall_cl_eq` | — |
|  | 479 | Ω(V) consists of the multiplications by the elements of λ^{𝒫(V)} | **not in the library**; test `Omega_eq`. The consequence `eq:insertion-partial-sums` is | — |
|  | 484 | c_M = c | **not in the library**; test | — |
| 5 | 586 | The j-th summand of the weight is at least \|𝒫(W_j)\| | `card_partialSums_le_card_sub` | — |
|  | 586 | \|𝒫(W_j)\| = \|W_j\| if W_j is minimal | `IsMinimalZeroSum.card_partialSums` | `lem:prefix-sets` |
|  | 586 | \|𝒫(W_j)\| = ord(b) if W_j is homogeneous | `card_partialSums_replicate` | `unlabelled-remarks` |
|  | 706 | The case of C_M ⋉ C_{q^e} | `one_faithful_prime_of_prime_pow` | `unlabelled-remarks` |
|  | 706 | The kernel of Aut(C_{q^e}) → Aut(C_q) has order q^{e−1} | **not in the library**; test `card_ker_restriction` | — |
| 6 | 748 | Total saving (b−1)(q−M) is enough | `FrobeniusData.hasDisjoint_short_of_saving` | `loc:lem:moves` |
|  | 850 | For M = 2, Q is a dihedral group of order 2q | **not in the library**; test `nonempty_mulEquiv_dihedralGroup` | — |
|  | 892 | (II) may fail, even for a reduced sequence | `Tests/SemanticChecks.lean`; that the sequence is reduced: test | — |
| 7 | 923 | 𝖽(X) + 1 ≤ D_ord(X) | `smallDavenport_one_add_one_le_orderedDavenport` | — |
|  | 1020 | The kernel of the action of ⟨x⟩ on A/Φ(A) is ⟨x^r⟩ | **not in the library**; test `comment_ordinary` | — |
|  | 1020 | x^r induces on A an automorphism of p-power order | `pow_mem_centralizer_of_pow_eq_one` | — |
|  | 1020 | ord(x) = rα iff the kernel on A is a p-group | `exists_orderOf_eq_mul_pow_iff` | `pp:thm:ordinary` |
| 9 | 1308 | The case gcd(n,r) = 1 | `isLeast_dvd_card_of_coprime` | `cor:congruence` |
|  | 1328 | f(G) ≤ e(G) ≤ 𝖽(G) + 1 | `fInv_le_eInv`, `eInv_le` | `holomorph` |
|  | 1332–1336 | Hol(C_p) | `smallDavenport_holomorph`, `fInv_holomorph`, `fInv_lt_eInv_lt_holomorph` | `holomorph` |
|  | 1373–1377 | The case \|N\| = exp(G) | `nonsplit_hypotheses_of_natCard_eq_exponent`, `smallDavenport_of_natCard_eq_exponent` | `app:prop:nonsplit` |
|  | 1381 | D_ord(G) ≤ L(G) | `orderedDavenport_le_loewyLength` | `app:cor:dimitrov` |

### Checks performed

* `lake build Tests`: completed, without warnings in `Tests/SemanticChecksLabels.lean`, which has no `sorry`. The
  file now imports `Tests.SemanticChecks`, for the dihedral group.
* The ten statements and the six theorems added to the tests use only `propext`, `Classical.choice` and
  `Quot.sound`.
* All the names in the table exist, and the last column was computed from `Audit/graph.toml`.

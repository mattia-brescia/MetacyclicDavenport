# Semantic review of the frozen definitions and of the Challenge (27 December 2026)

Question: do the frozen Lean statements say what arXiv:2612.37532v1 says, for all the values of the
parameters which the paper allows? The reviewer is an agent which did not write the statements.

Reviewed at commit `e5e0bd0`. During the review `Davenport/Additive/InsertionConfiguration.lean` was changed
twice on `main`: a type annotation (`8d28ec1`) and an added import (`fdec99a`). Its version at `7fe2738`, which
contains both, was reviewed too. The other files listed here are the same at `7fe2738`.

| File | SHA-256 |
|---|---|
| `Challenge/Main.lean` | `6a6248999135bbd777bbcf9a803c2861a1891bb14688ece201726393087328dd` |
| `Davenport/Sequences/Defs.lean` | `983f2469058e6bd1cd4fc468f91cc89fd0407b209cc343e20faf1f51048033b7` |
| `Davenport/Sequences/PartialProducts.lean` | `2232994781508a8b688c735ef2d9a2cb8d5c1875b23c2577eba6fdc18f6a4d98` |
| `Davenport/Invariants/Defs.lean` | `680a97f76b9f343176dbc8bac928f3112270fd0b6f30aa3b8f680678ccb79818` |
| `Davenport/Metacyclic/Defs.lean` | `a6101948d0e2c95ec921544c6d12c934213ec448e90ab3acce5b5a1b8e5c4f96` |
| `Davenport/Frobenius/Defs.lean` | `afd93ccb00b082d431de0a2a444286f446619ab0ebc4355db2d3e4b66c23e6b2` |
| `Davenport/Additive/InsertionConfiguration.lean` | `0ca89caf4bb34cecf5af95e2437d2bba5fe67be074654c2d7baec44243d16b4a` |
| the same file at `7fe2738` | `f86cb9c31f36a93ee553d5071e41ca5027eb594347591836e671e60c097593f3` |
| `sources/arXiv-2612.37532v1/Bass_multiwise.tex` | `ee0af69f20275f9f6e020642c2e4b7a152d72d359e3b7920d71119ea3cdf39a2` |

## Outcome

* **No declaration is NOT FAITHFUL.** All seven theorem statements of the Challenge are FAITHFUL.
* Four definitions are FAITHFUL WITH REMARK: `smallDavenport`, `FrobeniusData`, `LA`, `LAs`. They say
  what the paper says on the paper's domain, and they are also defined outside it; the remarks give
  the hypotheses which a theorem has to carry.
* One documentation error (a wrong section number).
* The nine definitions repeated in the Challenge are identical to those of the library.

The evidence is in `Tests/SemanticChecks.lean`, written for this review. Names in `code` below, when they
are not declarations under review, are theorems of that file, in the namespace
`Davenport.SemanticChecks`; "example" refers to an anonymous one.

## Challenge/Main.lean

The definitions `prodSet`, `IsProductOne`, `HasDisjoint`, `smallDavenport`, `sInv`, `sLE`, `fInv`,
`metacyclicRels`, `MetacyclicGroup` are judged in the next section. I compared them with the library as
kernel terms, reading the two compiled modules: universe parameters, types and values coincide for all
nine.

**`bass_multiwise`** (`thm:main`): FAITHFUL. The hypotheses are `0 < m`, `0 < n`, `λ^m ≡ 1 (mod n)`,
`ord_n(λ) = m`, `k ≥ 1`, and nothing else: neither coprimality nor `m ≥ 2`. The third follows from the
fourth and is the standing assumption of the paper. `orderOf (lam : ZMod n) = m` is faithfulness of the
action (`faithful_iff`), also for `n = 1`, where it forces `m = 1`. Since `kn + m ≥ 2`, the subtraction in
`k * n + m - 2` never truncates; the value is `0` only for `k = m = n = 1`, and there it is the true
value. The left side is a genuine maximum (`isGreatest_smallDavenport`), so the statement cannot hold
through a junk value. The conclusion is proved in the test file, for every `k ≥ 1`, for
`(m,n,λ) = (1,1,0)`, `(2,3,-1)` and the non-coprime `(2,4,-1)`, and the inequality `≥` for all parameters.

**`bass_multiwise_internal`** (`thm:main`, for `G = NC`): FAITHFUL. It is equivalent to `bass_multiwise`:
`internal_of_bassMultiwise` (in every universe) and `bassMultiwise_of_internal`.

**`one_faithful_prime`** (`thm:one-faithful-prime`): FAITHFUL. `q` is any prime divisor of `n` with
`ord_q(λ) = m`; here `λ^m ≡ 1 (mod n)` is needed and is present. The subsequences are non-empty because
product-one sequences are, their length is at most `n` (not `q`), and `kn + m - 1 ≥ 1` does not truncate.
The example `G(6,14,3)` of the introduction satisfies the hypotheses with `q = 7`, and `G(3,9,4)`
satisfies those of Theorem 1.1 only (examples).

**`one_faithful_prime_internal`** ("`C` acts faithfully on some subgroup of prime order of `N`"):
FAITHFUL. It is equivalent to `one_faithful_prime`: `internal_of_oneFaithfulPrime` (in every universe) and
`oneFaithfulPrime_of_internal`.

**`short_constants`** (`cor:short-constants`): FAITHFUL. `f(G) = n` is positive, so the infimum is attained;
`𝗌_{≤n}(G)` is compared in `ℕ∞` with the natural number `n + m - 1 ≥ 1`, so it is finite and attained
(`isLeast_of_sInv_eq`). It follows from `one_faithful_prime` as formalized, by the argument of the paper
(`shortConstants_of_oneFaithfulPrime`).

**`isGreatest_smallDavenport`** (sanity statement: the "largest length" exists): FAITHFUL, and proved in the
test file with the same type.

**`card_metacyclicGroup`** (sanity statement: order `mn`): FAITHFUL, and proved in the test file with the
same type (`card_presented`). It does not require `ord_n(λ) = m`, as in the paper.

The propositions `BassMultiwise`, `BassMultiwiseInternal`, `OneFaithfulPrime`, `OneFaithfulPrimeInternal`,
`ShortConstants` of the test file coincide, as kernel terms, with the types of the five theorems of the
Challenge.

## Davenport/Sequences/Defs.lean

**`prodSet`** (`π(S)`, Section 2): FAITHFUL. The lists whose multiset is `S` are the orderings of `S`, so
the set is computed by the permutations of any one of them (`mem_prodSet_coe`). `π` of the empty sequence is
`{1}`. Two non-commuting elements have two products (example).

**`IsProductOne`** (Sections 1 and 2): FAITHFUL. Non-empty, and some ordering has product `1`. The empty
sequence is excluded, as in the paper.

**`HasDisjoint`** ("`k` pairwise disjoint subsequences"): FAITHFUL. The paper's notion is by occurrences of
terms. `hasDisjoint_iff_disjoint_indices` proves that, for `S = f(1) ⋯ f(r)`, `HasDisjoint P k S` holds if
and only if there are `k` pairwise disjoint sets of indices whose subsequences satisfy `P`. Equal
subsequences on different occurrences are allowed: four copies of an involution contain two disjoint
product-one subsequences, three copies do not (example).

**`IsBlock`** (`def:H-blocks`): FAITHFUL, for every subgroup, normal or not. The two remarks of the paper
after the definition are proved: `1`-blocks are the product-one sequences (example), and for `A` normal a
block is a sequence with product-one image in `G/A` (`isBlock_iff_map`).

**`IsMinimalBlock`** (`def:H-blocks`): FAITHFUL. All the proper subsequences are tested; the empty one needs
no exclusion, because it is not a block. In the group of order 6 two distinct reflections form a minimal
block, two rotations a block which is not minimal (examples).

## Davenport/Sequences/PartialProducts.lean

**`partialProds`, `partialSums`** (`𝒫(X)`, Section 4.1): FAITHFUL. `mem_partialProds`: the elements are `1`
and the products of the first `i` terms with `i < ℓ`; the total product is excluded, the empty one
included. For the empty sequence, which the paper does not consider, the set is `{1}`.

**`Omega`** (`Ω(V)`, Section 2.4): FAITHFUL. `mem_Omega`: its elements are the automorphisms `w ↦ b⁻¹wb`,
with `b` a proper partial product of `V`, the empty one included. The paper's automorphisms act on the
right, Mathlib's on the left; the translation of `Ω(W)Ω(Z)⁻¹` into `(Omega N Z)⁻¹ * Omega N W` given in the
module docstring is right (`mem_inv_Omega_mul_Omega`), and with it part (1) of `lem:block-insertion` holds
for one inserted block in every group (`insertion_mem_prodSet`). `N` is not required to be abelian.

## Davenport/Invariants/Defs.lean

**`smallDavenport`** (`𝖽ₖ(G)`, Section 1): FAITHFUL WITH REMARK. For `G` finite and `k ≥ 1`, the paper's
domain, the supremum is a maximum (`isGreatest_smallDavenport`). It is not increased by one. Remark:
outside this domain the value may be the junk value `0`, for `k = 0` (`smallDavenport_zero`) and for
infinite groups such as `ℤ` (`smallDavenport_int`). Every theorem needs `[Finite G]`, or parameters which
imply it, and `1 ≤ k`; the statements of the Challenge have them. Without these hypotheses, a *positive*
value is still a maximum (`isGreatest_of_smallDavenport_ne_zero`).

**`sInv`** (`𝗌_L(G)`, `def:short-extraction`): FAITHFUL. A finite value is a minimum and is positive
(`isLeast_of_sInv_eq`); the value is `⊤` exactly when there is no such integer (`sInv_eq_top_iff`). `s = 0`
is not excluded in the definition but never belongs to the set, because of the empty sequence. An element
`0` of `L` has no effect. There are no junk values.

**`sLE`** (`𝗌_{≤ℓ}(G)`, `def:short-extraction`): FAITHFUL. `sLE 2` of the dihedral group of order 6 is `⊤`,
`sLE 3` is `4` (examples).

**`fInv`** (`f(G)`, Section 1): FAITHFUL. For `G` finite the infimum is attained (`isLeast_fInv`), so the
junk value `0` does not occur. The relation `f(G) = min{ℓ ≥ 1 : 𝗌_{≤ℓ}(G) = 𝖽(G) + 1}` of Section 2.1 is
proved for the Lean definitions (`fInv_eq_min`).

**`orderedDavenport`** (`D_ord(X)`, Section 7): FAITHFUL. Subsequences keep the order. For `G` finite the
value is one more than the largest length of an ordered sequence without non-empty subsequences of product
`1` (`orderedDavenport_spec`). It is `4` for the dihedral group of order 6, as in `pp:thm:ordinary`
(example). The order matters: for the group `(C₂ × C₂) ⋊ C₄` of order 16, where a generator of `C₄` exchanges
the two coordinates, `D_ord ≥ 7` (example), while `𝖽 + 1 = 6` by a separate computation (`dati/`, see
below). This does not contradict `pp:thm:ordinary`, whose hypothesis excludes this group: the action on
`A/Φ(A)` is not scalar.

## Davenport/Metacyclic/Defs.lean

**`metacyclicRels`, `MetacyclicGroup`** (Section 1): FAITHFUL. The presentation is literally that of the
paper, with `y^x = x⁻¹yx = y^λ`. For all `m, n ≥ 1` and `λ^m ≡ 1 (mod n)` the generators have orders exactly
`m` and `n`, `⟨x⟩ ∩ ⟨y⟩ = 1`, and the order of the group is `mn` (`isSplitMetacyclic_presented`,
`card_presented`): the presentation does not collapse, also for `m = 1`, `n = 1` and `(m,n) ≠ 1`. The
convention is visible in `G(3,7,2)`, where the two generators satisfy `x⁻¹yx = y²` and `xyx⁻¹ = y⁴ ≠ y²`
(example).

**`IsSplitMetacyclic`**: FAITHFUL. The generators of the presented group satisfy it, for `m, n ≥ 1` and
`λ^m ≡ 1 (mod n)` (`isSplitMetacyclic_presented`); conversely, if `x, y` in `G` satisfy it, there is an
isomorphism from `G(m,n,λ)` to `G` mapping the generators to `x, y` (`exists_mulEquiv`). The condition
`λ^m ≡ 1 (mod n)` is not a field; it follows (`lam_modEq`). The groups of the internal versions of the
theorems are of this kind (`exists_isSplitMetacyclic`). The dihedral groups of order `2n`, with `λ = -1`, are
examples for every `n ≥ 1` (`isSplitMetacyclic_dihedral`), hence with `m` and `n` not coprime for `n` even.

## Davenport/Frobenius/Defs.lean

**`FrobeniusData`** (`Q = C_M ⋉ C_q`, Sections 3 to 6): FAITHFUL WITH REMARK. For `q` prime,
`Nonempty (FrobeniusData Q M q)` holds if and only if `Q` is split metacyclic of type `(M,q,λ)` with
`ord_q(λ) = M` (`nonempty_frobeniusData_iff`): no more and no fewer groups. `M ≥ 1` and `M ∣ q - 1` are
consequences. `N` is the subgroup of order `q` and does not depend on the data (`N_unique`), and for a
suitable generator `x` of a complement the class of `x` is `1`, which is the identification of Section 4
(`split_of_frobeniusData`). Remarks:

1. *Primality of `q` is not in the structure.* It has to be a hypothesis of every theorem which needs it.
   There are data with `q = 9`, with `q = 1`, with `q = 0` (infinite kernel), and with `q = 4` and a
   non-cyclic kernel, on a group `(C₂ × C₂) ⋊ C₃` of order 12 (examples).
2. *`M = 1` is allowed*, and then `Q = C_q`. This is right for `thm:prime-kernel-short-extraction-general`,
   which allows `M = 1`; everywhere else the paper assumes `M ≥ 2`.

**`FrobeniusData.N`**: FAITHFUL, by the preceding item.

**`FrobeniusData.LA`, `FrobeniusData.LAs`** (`LA(A,b)`, `LA_s(A,b)`, `loc:def:alternative`): FAITHFUL WITH
REMARK. The length `Aq + bM - 1`, the numbers `A + b - 1` and `Aq + b - 1` and the bound `q` on the length are
those of the paper: for `(M,q) = (2,5)` and `(A,b) = (1,2)` they are `8`, `2`, `6`, `5`, and the definitions
unfold to exactly these numbers (example, by `Iff.rfl`). In the group of order 6 the tests prove
`LA_s(A,1)` for every `A ≥ 1`, and `LA_s(1,2)` (`dihedral_three_LAs_one_two`), where neither (I) nor (II) alone
is enough (example). The paper's claim that the length is best possible is proved for all `A, b ≥ 1` and `q`
prime (`not_hasDisjoint_extremalSeq`, example): the length in the definitions is therefore not too small.
That it is not too large cannot be seen from the truth of the statement, because a greater length gives a
weaker one: this rests on the example with `(2,5)` and on reading. Remark: the paper assumes `A, b ≥ 1`, `q`
prime and `M ≥ 2`; the definitions do not. With `A, b, q, M ≥ 1` no subtraction truncates.

**`IsShortFree`** (Section 2): FAITHFUL. The example of the paper after `loc:thm:dihedral` (`q = 5`,
`(A,b) = (1,2)`) is `2`-short-free and not `3`-short-free, has length `Aq + bM - 1 = 8`, does not contain
`Aq + b - 1 = 6` disjoint `N`-blocks, and contains `A + b - 1 = 2` disjoint short product-one subsequences
(examples).

## Davenport/Additive/InsertionConfiguration.lean

**`IsInsertionConfiguration`** (`def:insertion-configuration`): FAITHFUL, in both versions. `Z` and all the
`W_j` are non-empty, ordered and zero-sum, and put one after the other they form a subsequence of `V`
(`isInsertionConfiguration_iff`, for all parameters); `ℓ = 0` is allowed. The group is any commutative group,
which contains the case of the paper (finite cyclic groups). The two versions differ in the field `le`. In the
one of `e5e0bd0` Lean reads `W.map fun w => (w : Multiset A)` as a coercion of the whole list `W`, made with the
operations of the list monad; since `8d28ec1`, with `fun w : List A`, it is a plain `List.map`. The meaning
is the same: `isInsertionConfiguration_iff` holds for both, with the same proof. No other reviewed definition
or statement contains such a coercion (checked on the compiled terms).

**`insertionWeight`, `insertionLength`** (`def:insertion-configuration`): FAITHFUL. The weight counts
differences `𝒫(Z) - 𝒫(W_j)`, not sums and not the set-theoretic difference (examples). The configuration
`(1^{[4]}; 1 3, 1 3)` of Section 5.3 has weight and length `8`, as the paper says (example). The import added at
`fdec99a` changes only the instances with which the sum in `ℕ` is written: in both versions the weight is
`∑ⱼ |𝒫(Z) - 𝒫(W_j)|` by `rfl`.

## Defects

No semantic defect was found, hence no counterexample and no correction of a definition is proposed.

1. Documentation, minor. The module docstring of `Davenport/Sequences/PartialProducts.lean` says that `Ω(V)`
   is the set "of Section 2.5". It is Section 2.4 (*Products of blocks in an abelian normal subgroup*); 2.5 is
   *Two useful Davenport bounds*. Correction: replace `2.5` by `2.4`. It is a frozen file, so the change is
   left to the orchestrator.
2. Not semantic, already solved. The field `le` of `IsInsertionConfiguration` contained the hidden coercion
   described above. The file is among those which `AGENTS.md` declares frozen, and at `7fe2738` the changes of
   `8d28ec1` and `fdec99a` are not mentioned in `DECISIONS.md`: they should be recorded there.
3. Documentation, already solved. At `e5e0bd0` some docstrings refer to things which did not exist
   (`README.md`, `Challenge/README.md`, `vendor/README.md`, `hasDisjoint_iff_indexed`,
   `mem_inv_Omega_mul_Omega`, and `isGreatest_smallDavenport` as a theorem of the library). All of them exist
   on `main` at `7fe2738`.

## The tests

`lake build Tests.SemanticChecks` compiles the file, 2210 lines, in about 12 seconds without warnings. It
contains no `sorry`, no `native_decide` and no added axiom: all its declarations together depend on `propext`,
`Classical.choice` and `Quot.sound` only. Finite cases are proved by `decide`, some by `decide +kernel`.

To see whether the file detects wrong definitions, I changed the definitions one at a time in a temporary
copy, 42 changes in all, and compiled the unchanged test file against each of them. It fails to compile every
time. Since a proof can also fail when its statement is still true, the table gives, for every change, a
statement of the file which is *false* for the changed definition. That it is false was checked by hand, not in
Lean; for the changes of `LA` and `LAs` also by exhaustion in the group of order 6. The two rows marked (*) are different: there the changed property is weaker than the right one, so it
holds whenever the right one does, and no test on its truth can detect the change. The example with
`(M,q) = (2,5)` detects it, because its proof `Iff.rfl` requires the same numbers and the same bound.

| Definition | Change | Statement which becomes false |
|---|---|---|
| `IsProductOne` | the empty sequence is allowed | example on the empty sequence |
| `prodSet` | the products of the subsequences are included | `mem_prodSet_coe` |
| `HasDisjoint` | the members need not be disjoint | example: three copies of an involution |
| `HasDisjoint` | the members must be different as sequences | example: four copies of an involution |
| `HasDisjoint` | the members must exhaust `S` | `hasDisjoint_zero` |
| `IsBlock` | the empty block is allowed | example: `1`-blocks are the product-one sequences |
| `IsBlock` | all the products must be in `A` | the same example |
| `IsMinimalBlock` | subsequences shorter by one term are not tested | example: two rotations |
| `partialProds` | the total product is included | example: `𝒫(1 2) = {0, 1}` in `ℤ/6` |
| `partialProds` | the empty product is excluded | the same example |
| `Omega` | `w ↦ bwb⁻¹` instead of `w ↦ b⁻¹wb` | `mem_Omega` |
| `Omega` | the total product is included | `mem_Omega` |
| `smallDavenport` | the value is increased by one | `isGreatest_smallDavenport` |
| `sLE` | lengths less than `ℓ` | `values_dihedral_three` |
| `fInv` | sequences of length `𝖽(G)` | `values_dihedral_three` |
| `fInv` | length less than `t` | `values_dihedral_three` |
| `orderedDavenport` | the terms may be reordered | example of order 16 (with the computed value of `𝖽`) |
| `orderedDavenport` | the terms must be consecutive | example: `D_ord = 4` in order 6 (it would be `6`) |
| `metacyclicRels` | `xyx⁻¹ = y^λ` | `isSplitMetacyclic_presented`, example `G(3,7,2)` |
| `metacyclicRels` | `m` and `n` exchanged | `isSplitMetacyclic_presented` |
| `IsSplitMetacyclic` | `xyx⁻¹ = y^λ` | `isSplitMetacyclic_presented` |
| `IsSplitMetacyclic` | `⟨y⟩ ∩ ⟨x⟩ = 1` is dropped | `isComplement'` |
| `IsSplitMetacyclic` | `⟨y⟩⟨x⟩ = G` is dropped | `isComplement'` |
| `FrobeniusData` | the condition on commuting elements is dropped | `split_of_frobeniusData` |
| `FrobeniusData` | surjectivity is dropped | `split_of_frobeniusData` |
| `FrobeniusData` | the order of the kernel only divides `q` | `split_of_frobeniusData` |
| `LA` | the length is increased by one | (*) |
| `LA` | the length is decreased by one | example: `LA(A,1)` in order 6 |
| `LA` | one more product-one subsequence | example: `LA(A,1)` in order 6 |
| `LA` | one more block | example: `LA_s(A,b)` implies `LA(A,b)` (false for `(1,2)` in order 6) |
| `LAs` | `M` and `q` exchanged in the length | example: `LA_s(A,1)` in order 6 |
| `LAs` | one more product-one subsequence | example: `LA_s(A,1)` in order 6 |
| `LAs` | one more block | `dihedral_three_LAs_one_two` |
| `LAs` | no bound on the length of the subsequences | (*) |
| `IsShortFree` | length less than `u` | example: `2`-short-free, not `3`-short-free |
| `insertionWeight` | sums instead of differences | example: `1 2 4` in `ℤ/7` |
| `insertionWeight` | the set-theoretic difference | example: weight and length `8` |
| `insertionLength` | the length of `Z` is omitted | example: weight and length `8` |
| `IsInsertionConfiguration` | `Z` may be empty | example: `ℓ = 0` |
| `IsInsertionConfiguration` | the members need not be disjoint | example: `1^{[5]} 3^{[2]}` |
| `IsInsertionConfiguration` | the `W_j` need not be zero-sum | example: `ℓ = 0` |
| `IsInsertionConfiguration` | `Z` need not be zero-sum | example: `ℓ = 0` |

After this run I added `isInsertionConfiguration_iff` to the test file, which cannot make a failing file
compile, and I repeated the seven changes of `InsertionConfiguration.lean` with the final file and with the
definitions of `main` at `8d28ec1`: again none is accepted. The final file compiles with the definitions of
`e5e0bd0` and with those of `main` at `7fe2738`.

The program and its outputs are in `dati/2026-12-27-mutazioni-definizioni/`, the exhaustive check of `LA` and
`LAs` in `dati/2026-12-27-costanti-gruppi-piccoli/`.

## Not checked

* The main theorems themselves, beyond the cases listed above: the review is about what they say. For
  `k = 1` a separate exhaustive program computed `𝖽(G)` and `𝗌_{≤n}(G)` from the multiplication table of
  `G(m,n,λ)` and found the values of the paper for all the faithful actions with `(m,n)` equal to `(1,n)`,
  `n ≤ 6`, `(2,3)`, `(2,4)`, `(2,5)`, `(2,6)`, `(2,7)`, `(2,8)`, `(4,5)`, `(3,7)`, `(3,9)`; and `f(G) = n` in
  the same cases except `(2,8)`, `(4,5)`, `(3,7)`, `(3,9)`, where `f` was not computed. The program, and the
  one which gives `𝖽 + 1 = 6` for the group of order 16 above, are in
  `dati/2026-12-27-costanti-gruppi-piccoli/`. None of these values is proved in Lean, except those for
  `(1,1)`, `(2,3)` and `(2,4)`.
* `LA(A,b)` and `LA_s(A,b)` for `b ≥ 2`, except `(A,b) = (1,2)` in the group of order 6.
* `eq:insertion-partial-sums` and `lem:block-insertion` for several blocks: I checked the definitions they
  use, not the formal versions of these statements, which are proved elsewhere in the library.
* The theorems of the library and of the skeletons which use these definitions. In particular I did not
  check that those on `FrobeniusData`, `LA` and `LAs` carry `q.Prime`, `1 ≤ A`, `1 ≤ b` and, where the paper
  has it, `2 ≤ M`.
* The sentence of the docstring of `Davenport/Metacyclic/Defs.lean` according to which `IsSplitMetacyclic`
  passes to the subgroups `⟨x^t, y^s⟩` and to the quotients. On `main` it is the content of
  `coordSubgroup_type` and `quotient_type`, for `t ∣ m`, `s ∣ n` and, for the quotient, `⟨x^t, y^s⟩` normal; I
  read these two statements and not their proofs.
* `Challenge/Further.lean`, added to `main` during the review.
* `lake comparator` was not run: its configuration is not on this branch. The comparison of the definitions
  described above was made with a separate script.

# How to read `Challenge/Main.lean` without knowing Lean

The machines check that the theorems of `Challenge/Main.lean` are proved. Whether these theorems are those of the
paper can only be judged by reading them. The file has 140 lines, nine definitions and seven statements; this page
explains the notation and says where a mistake could hide.

## Notation

`theorem name (hypotheses) : conclusion := sorry` is a statement; `sorry` stands for the proof, which is in the library.
`{m n : ℕ}` means "for all natural numbers `m`, `n`"; `(hm : 0 < m)` is a hypothesis, and `hm` only its name.

| In the file | Meaning |
|---|---|
| `S : Multiset G` | a finite sequence over `G`, up to the order of the terms; `0` is the empty sequence |
| `S.card`, `T ≤ S`, `F.sum` | length; `T` is a subsequence of `S`, with multiplicities; concatenation of the sequences in `F` |
| `l : List G`, `l.prod` | a sequence with an order; the product of its terms in that order |
| `(l : Multiset G) = S` | `l` is an ordering of `S` |
| `fun T => A ∧ B` | the property "`A` and `B`" of `T` |
| `sSup X`, `sInf X` for `X ⊆ ℕ` | supremum and infimum; by convention `0` if `X` is not bounded above, respectively if it is empty |
| `ℕ∞`, `⨅ s ∈ X, s` | the natural numbers with `∞`; the least element of `X`, `∞` if `X` is empty |
| `lam ^ m ≡ 1 [ZMOD n]` | `λ^m ≡ 1 (mod n)`, with `λ` an integer |
| `orderOf (lam : ZMod n) = m` | `ord_n(λ) = m`; by convention the order is `0` if no positive power is `1` |
| `Nat.card G` | the order of `G` |
| `PresentedGroup R` | the group with the relations `R` on the generators `FreeGroup.of 0`, `FreeGroup.of 1` |
| `N.IsComplement' C` | every element of `G` is in a unique way the product of an element of `N` and one of `C` |
| `a - b` in `ℕ` | the difference, or `0` if `a < b` |

## What to check

1. **`prodSet`, `IsProductOne`**: the products are taken in all the orders, and the empty sequence is not product-one.
2. **`HasDisjoint`**: `k` sequences whose concatenation is a subsequence of `S`. So they use different occurrences of the
   terms; two of them can be equal if `S` has enough terms.
3. **`smallDavenport`**: the largest length of a sequence without `k` disjoint product-one subsequences, *not* increased
   by one. The convention on `sSup` could hide something: `isGreatest_smallDavenport` says that for a finite group and
   `k ≥ 1` the maximum exists and is this number.
4. **`sInv`, `sLE`, `fInv`**: `𝗌_L(G)`, `𝗌_{≤ℓ}(G)` and `f(G)`, with the words of Section 1.
5. **`metacyclicRels`**: the third relation is `x⁻¹yx = y^λ`, the convention of the paper; `card_metacyclicGroup` says that
   the group has order `mn`, hence that the presentation has not collapsed.
6. **The hypotheses**: `m, n ≥ 1`, `λ^m ≡ 1 (mod n)`, `k ≥ 1`, and `ord_n(λ) = m` in Theorem 1.1; `ord_q(λ) = m` for a
   prime `q ∣ n` in Theorem 1.2. Nothing is assumed on `gcd(m,n)`, nor, in Theorem 1.1, on the action modulo the
   prime divisors of `n`.
7. **The subtractions**: `kn + m - 2`, `kn + m - 1` and `n + m - 1` are never truncated, because `kn + m ≥ 2`.
8. **The forms `_internal`**: `G = NC` with `N` normal cyclic, `C` a cyclic complement, and only the identity of `C`
   centralizes `N` (in Theorem 1.2, a subgroup `P ≤ N` of prime order).

`Challenge/Further.lean` and `Challenge/Labels.lean` contain the other statements in the same notation;
`Audit/reports/` contains the comparison with the paper made by the reviewers, label by label.

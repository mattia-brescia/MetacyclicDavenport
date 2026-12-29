# Plan

## Done

1. Core definitions and their API; the pilot (`eq:intro-lower`, `eq:cyclic-multiwise`,
   `lem:inductive-short-packing`, `lem:block-insertion`).
2. Additive tools, concentration, `thm:phase-lemma`, group algebra.
3. Frobenius groups, structural reductions, local alternative, primary case.
4. `cl:lem:centralizer`, `cl:lem:large-cofactor`, `thm:main`, `thm:one-faithful-prime`; Section 9; the
   remarks of the introduction.
5. Semantic review of all the statements, comparator, verification from a clean checkout, blueprint, report.

## What could come next, in the order in which it seems useful

Each point waits for a decision of the author, or for a new session.

1. **Release**: the steps are in `docs/RELEASE.md`.
2. **Version 2 of the paper**, submitted to arXiv on 29 December 2026: done. `docs/DIFFERENCES.md` says which proofs it takes from
   the library. The library states and proves version 1, and `sources/` keeps that version.
3. **General metacyclic groups**. The tools
   which are already general are listed in `docs/REPORT.md`, Section 5. Missing: a type for the metacyclic groups
   with `x^m = y^s`, to be modelled on `IsSplitMetacyclic` (elements `x`, `y` with their orders and relations, closed
   under coordinate subgroups and quotients); the large Davenport constant. New statements start as skeletons
   (`AGENTS.md`).
4. **Contributions to Mathlib** (`docs/MATHLIB.md`), if the author wants to follow them personally: Olson's theorem for
   abelian `p`-groups is the most natural one.
5. **Maintenance**: the longest proofs (`Additive/PhaseLemma.lean`, `Frobenius/ShortExtraction.lean`,
   `Transfer/LargeCofactor.lean`) could be divided further; a new version of Lean or Mathlib is a decision to be
   recorded in `DECISIONS.md`, followed by the whole of `docs/VERIFY.md`.

## Mathematical notes used in the formalization

* **Concentration from DeVos–Goddyn–Mohar.** `T` over `C_M`, `q ≡ 1 (mod M)`, `q > M`, `|T| = q+M-1`,
  multiplicities `≤ q`, `0 ∉ X := Σ_q(T)`. With `H = Stab X`: `|X| ≥ |H|(1 - q + Σ_Q min(q, v_Q(T)))`.
  `H = 0` gives `|X| ≥ M`, impossible; `H = C_M` impossible. So `H = J` is proper and non-trivial.
  Since `X ∩ H = ∅`, `|X/H| ≤ t - 1`, `t = [C_M:H]`, hence `Σ_Q min(q, v_Q) ≤ q + t - 2`. Not all
  `v_Q ≤ q` (the sum would be `q+M-1`); not two `v_Q ≥ q` (`2q > q+t-2`). So exactly one coset has
  more than `q` terms and the others have at most `t - 2` in all. That coset is not `H`, otherwise
  `q` of its terms have sum in `H ∩ X`.
* **Kemperman–Scherk for `r` sets** follows from the two-set case by induction.
* **Group algebra** (`pp:thm:ordinary`, upper bound) without bases: `V_t = Σ_j P_j(x) I^{(t-j)⁺}`,
  `I` the augmentation ideal of `𝔽_p[A]`; only `1 ∈ V_0`, `V_t(1 - ξ^{-tu}g) ⊆ V_{t+1}` and
  `V_{m+δ} = 0` are needed, not the directness of the sum. `I^{δ+1} = 0` from `(y_ν-1)^{p^{b_ν}} = 0`.
* **`pre:lem:ranktwo`**: `D(C_p²) = 2p-1`, `D(C_p³) = 3p-2` are cases of `pp:thm:ordinary` with `x = 1`.
  For `𝗌_{≤p}(C_p²) ≤ 3p-2` append a coordinate `1`: a zero-sum subsequence of length `p` or `2p`;
  one of length `2p > D(C_p²)` splits, and one part has length `≤ p`. `𝖽_j` by induction on `j`.
* **Coordinate subgroups in numbers.** `⟨x^t,y^s⟩` has type `(m/t, n/s, λ^t)`, is normal iff
  `s ∣ λ^t - 1`, and then the quotient has type `(t, s, λ)`. In `tr:lem:normal`, if `h` is the order
  of the kernel, `h ∣ gcd(s, n/s)` and `sh ∣ λ^{th} - 1`.
* **`loc:thm:dihedral` without graphs.** Induction on the labels `z₁,…,z_r`: a set of `r+1` elements
  of `Q∖N`, built by adding `g zᵢ`, such that every even subset can be paired with disjoint label
  sets `W = W₊ + W₋` and `g' = g · ΠW₊ · (ΠW₋)⁻¹`. Remove the last vertex: if it is in the subset and
  its parent is too, pair them; otherwise replace it by its parent.
* **Completion** (`loc:pre:completion`): it is stated for any `c'` with `q-1 ≤ c'·ℓ`; the paper's
  `c_ℓ = ⌈(q-1)/ℓ⌉` is the special case.

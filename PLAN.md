# Plan

## Order of work

1. Core API: `Sequences/Basic`, `Sequences/Indexed`, `Invariants/Basic`, `Invariants/Cyclic`.
2. Pilot: `eq:intro-lower`, `eq:cyclic-multiwise`, `lem:inductive-short-packing`,
   `lem:block-insertion`. In parallel the three nuclei which do not depend on the core:
   additive tools and concentration; `thm:phase-lemma`; group algebra (`pp:thm:ordinary`).
3. Statement stubs of every remaining node in `Skeleton/`, semantic review, freeze.
4. Frobenius sections, structural reductions, local alternative, primary case (parallel).
5. `cl:lem:centralizer`, `cl:lem:large-cofactor`, `thm:main`; then corollaries and Section 9.
6. Comparator, clean-checkout verification, blueprint, report.

## Mathematical notes for the formalization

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
* **Completion** (`loc:pre:completion`): state it for any `c'` with `q-1 ≤ c'·ℓ`; the paper's
  `c_ℓ = ⌈(q-1)/ℓ⌉` is the special case.

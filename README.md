# DavenportLean

A Lean 4 library on product-one sequences over finite groups, and the formalization of

> M. Brescia, *Bass' conjecture and the multiwise Davenport constants of split metacyclic groups*,
> arXiv:2612.37532v1.

For a finite group `G`, the `k`-th small Davenport constant `𝖽ₖ(G)` is the largest length of a sequence
over `G` which does not contain `k` pairwise disjoint non-empty subsequences whose terms can be ordered
with product `1`. The main theorem says that

```
𝖽ₖ(C_m ⋉ C_n) = kn + m − 2      for every k ≥ 1,
```

whenever `C_m` acts faithfully on `C_n`; for `k = 1` this is the small Davenport constant part of a
conjecture of Bass. The orders `m` and `n` need not be coprime.

**State of the work.** All the numbered statements of the paper are proved in Lean, without `sorry` and with
the three standard axioms only. The proof is accepted by the kernel of Lean and by the independent checkers
distributed with it, and the statements have been compared with the paper by reviewers who had not written
them. See [docs/REPORT.md](docs/REPORT.md) for the report, [DEPENDENCIES.md](DEPENDENCIES.md) for the
correspondence between the paper and the Lean declarations, [STATUS.md](STATUS.md) for what is left to do.

## What to read

* [Challenge/Main.lean](Challenge/Main.lean): the statements, with all their definitions, in one file
  which depends only on Mathlib.
* [Challenge/Further.lean](Challenge/Further.lean): the other main results of the paper, in the same form.
* [Showcase.lean](Showcase.lean): the same theorems as proved by the library, and their axioms.
* [DEPENDENCIES.md](DEPENDENCIES.md): for every label of the paper, its number, the Lean names, the state.
* [docs/DIFFERENCES.md](docs/DIFFERENCES.md): where the formalized proofs differ from those of the paper.
* `blueprint/`: the text of the paper with the state of every result, the graph of the dependencies and links to
  the Lean statements and proofs. `scripts/build_blueprint.sh` generates `blueprint/web/index.html`.
* `Davenport/`: the library.

| Directory | Contents |
|---|---|
| `Sequences/` | product sets, blocks, disjoint subsequences, ordered partial products |
| `Invariants/` | `𝖽ₖ(G)`, `𝗌_L(G)`, `𝗌_{≤ℓ}(G)`, `f(G)`, ordered constant; functoriality; cyclic groups |
| `Additive/` | Cauchy–Davenport, Kneser, Kemperman–Scherk, Erdős–Ginzburg–Ziv; zero-sum sequences of length `M` over `C_M` |
| `Transfer/` | passage to normal subgroups and quotients; insertion of blocks |
| `Frobenius/` | groups with kernel of prime order; short subsequences; the local alternative |
| `Primary/` | group algebras and the ordered Davenport constant; Olson's theorem |
| `Metacyclic/` | split metacyclic groups, coordinate subgroups, reductions; the final theorems; Section 9 |

The definitions and the results of the first four directories are about arbitrary finite groups.

## Verification

```
lake exe cache get          # Mathlib, precompiled
lake build Davenport Challenge Tests
scripts/check.sh            # integrity of sources and statements, forbidden words, axioms, dependencies
lake comparator --paranoid  # statements, axioms, kernels (Linux; see docs/VERIFY.md for macOS)
```

The complete procedure is in [docs/VERIFY.md](docs/VERIFY.md); in a clean checkout, `scripts/verify.sh` performs all
the steps which a machine can do.

## Provenance

The mathematics is that of the paper; where a proof has been changed the docstring says so, and
[docs/DIFFERENCES.md](docs/DIFFERENCES.md) lists the changes. The Lean code was written with Anthropic's Claude, used
as a system of agents under the author's mandate; see [docs/AI.md](docs/AI.md). Three theorems from the
literature (Kneser, Kemperman, DeVos–Goddyn–Mohar) come from an Apache-2.0 library included in `vendor/`.

The repository is private and has no licence yet.

# MetacyclicDavenport

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25755664.svg)](https://doi.org/10.5281/zenodo.25755664)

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
distributed with it, and the statements have been compared with the paper by AI agents who had not written
them; the author has read and approved those of the main theorems ([docs/AI.md](docs/AI.md)). The statements are those of version 1 of the paper, and no error was found in its proofs. In some places the
formalization takes another route, because it is simpler or better suited to Lean:
[docs/DIFFERENCES.md](docs/DIFFERENCES.md) describes these places.

See [docs/REPORT.md](docs/REPORT.md) for the report, [DEPENDENCIES.md](DEPENDENCIES.md) for the
correspondence between the paper and the Lean declarations, [STATUS.md](STATUS.md) for what is left to do.

## What to read

* [Challenge/Main.lean](Challenge/Main.lean): the statements, with all their definitions, in one file
  which depends only on Mathlib. [docs/READING.md](docs/READING.md) explains it to those who do not know Lean.
* [Challenge/Further.lean](Challenge/Further.lean): the other main results of the paper, in the same form.
* [Challenge/Labels.lean](Challenge/Labels.lean): all the statements of the paper, each with its label and its number.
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

The definitions are given for arbitrary groups or monoids. The results of the first two directories are about
arbitrary finite groups, except those on cyclic groups; those of `Additive/` are about abelian groups; those of
`Transfer/` are about a finite group with a normal subgroup, sometimes with a Frobenius group as quotient.

## Verification

In a clean checkout, in which nothing has been compiled:

```
scripts/verify.sh
```

It downloads Mathlib and performs all the steps which a machine can do: the statements of the Challenge are compared
with those of the library, the proofs are checked by the kernel of Lean and by other checkers, the axioms are listed.
[docs/VERIFY.md](docs/VERIFY.md) says what each step proves and what remains to be trusted. To use the library:

```
lake exe cache get          # Mathlib, precompiled
lake build
```

The name of the Lake package is `DavenportLean`, the first name of the project; the library is imported as `Davenport`.

## Provenance

The mathematics is that of the paper; where a proof has been changed the docstring says so, and
[docs/DIFFERENCES.md](docs/DIFFERENCES.md) lists the changes. The Lean code was written with Anthropic's Claude, used
as a system of agents under the author's mandate; see [docs/AI.md](docs/AI.md). Three theorems from the
literature (Kneser, Kemperman, DeVos–Goddyn–Mohar) come from an Apache-2.0 library included in `vendor/`.

## Licence and citation

The library, the scripts and the documentation are released under the [Apache License 2.0](LICENSE), the licence of
Mathlib; so are the files of `vendor/`, by their own authors. The paper in `sources/`, and its text in
`blueprint/src/content.tex`, adapted by adding links to the Lean declarations, notes and new entries, are distributed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), the licence of the paper on arXiv.

To cite the library see [CITATION.cff](CITATION.cff); please cite the paper too. Zenodo archives the releases: version 1.0.0
is [doi:10.5281/zenodo.25755665](https://doi.org/10.5281/zenodo.25755665), and
[doi:10.5281/zenodo.25755664](https://doi.org/10.5281/zenodo.25755664) always leads to the latest version.

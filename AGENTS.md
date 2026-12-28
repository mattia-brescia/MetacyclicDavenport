# Rules for every agent working on MetacyclicDavenport

Goal: a Lean 4 formalization, checked by the kernel and faithful to the paper, of
arXiv:2612.37532v1 (`sources/arXiv-2612.37532v1/Bass_multiwise.tex`, read-only). The only
mathematical inputs are that file and the published literature it cites. Unpublished notes, old
masters and the other repositories of the author are **not** inputs.

## What nobody may do

1. Change a frozen statement or a definition it depends on: everything in `Challenge/`, and every
   `Defs.lean` file, `Davenport/Sequences/PartialProducts.lean` and
   `Davenport/Additive/InsertionConfiguration.lean`. If one of them looks wrong or awkward, stop and
   report it to the orchestrator with the paper's label and the reason. The statement of a declaration
   listed in `Audit/graph.toml` has been reviewed too: if it changes, the node loses its state and needs
   a new review (`scripts/graph.py` finds out by itself).
2. Weaken a statement you were assigned, or add hypotheses to it. If it is false or cannot be proved
   as written, report a precise counterexample or obstacle. A silent change is the worst outcome.
3. Leave in `Davenport/` anything by which a proof avoids the kernel or assumes something (`sorry`, `axiom`,
   `native_decide`, `opaque`, `unsafe`, `implemented_by`, …), code run during the compilation (`run_cmd`, `macro`,
   `elab`, `initialize`, …), anything which changes the meaning of the usual notation (`notation`, `instance`,
   `local`, `attribute`), or an import of `Skeleton`, `Wip`, `Tests` or `Challenge`. The complete list is in
   `scripts/check_text.py`.
4. Edit files outside your assignment, `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, or
   anything in `vendor/`, `sources/` and `.lake/packages`. Never run `lake update`, `lake clean`,
   `lake exe cache`.
5. Push, publish, or contact anything outside this machine.

## How to work

* Work only in your worktree and on your branch. Commit there, in small steps with clear messages.
  The orchestrator merges.
* Compile one file at a time: `lake env lean Davenport/X/Y.lean` while you iterate and
  `lake build Davenport.X.Y` to produce the `.olean`. Run at most one Lean process at a time, wait
  for it, and before you finish kill every process you started. No polling loops.
* Search Mathlib before proving a general fact: `grep -rn` in `.lake/packages/mathlib/Mathlib`.
  Lemmas of general interest which are missing go in the file where they are used, in a separate
  section, stated in natural generality.
* Prove difficult results through named lemmas which mirror the steps of the paper, with a docstring
  each. A proof longer than about 60 lines should be split. Do not raise `maxHeartbeats` above
  400000; if a proof needs more, split it.
* If the paper's argument can be simplified without changing the statement, do it and say so in the
  docstring. If a step of the paper seems wrong or incomplete, report the label and the exact step.

## File format

Every file in `Davenport/` starts with the copyright header, `module`, `public import …`, a module
docstring naming the labels of the paper it covers, and `@[expose] public section`, inside
`namespace Davenport`. `public import Mathlib` is acceptable during development; before the merge
`scripts/minimize_imports.py FILE` replaces it with what the file uses. A theorem which
corresponds to a labelled statement of the paper carries the label in its docstring, e.g.
"`lem:block-insertion`, part (1)".

## Conventions

* Sequences are `Multiset G`, ordered sequences are `List G`; `T ≤ S` is "subsequence", `S + T`
  concatenation, `S.card` length. `prodSet S` is `π(S)`, a `Set G`: never confuse it with a product.
* `x⁻¹ * y * x = y ^ lam` (the paper's `y^x = y^λ`); `N = ⟨y⟩`, `C = ⟨x⟩`.
* `smallDavenport k G` is `𝖽ₖ(G)`, not increased by one. `sLE ℓ G : ℕ∞` is `𝗌_{≤ℓ}(G)`.
* Natural subtraction: a statement with `a - b` must make sense in `ℕ`; prefer the equivalent form
  without subtraction in auxiliary lemmas.
* Faithfulness modulo `n` is `orderOf (lam : ZMod n) = m`. It does **not** imply faithfulness modulo
  a prime divisor of `n`, and `m`, `n` need not be coprime.

## What to report at the end

The declarations proved, with file and full statement; the output of `#print axioms` for each main
one; anything left open, with the exact goal; any change of strategy with respect to the paper; any
doubt about a statement. Report failures as failures.

## Skeletons, for a new development

The proofs of the paper were developed in parallel with this mechanism; there are no skeletons at present.

`Skeleton/X.lean` contains the statements of one nucleus, with `sorry`, so that the nuclei which
depend on it can be developed before it is proved. The names and the statements are fixed.

* The agent who proves a skeleton module writes the proofs in `Davenport/…`, with the **same names
  and the same statements**, and never imports the module it is proving.
* A file which uses statements not yet proved lives in `Wip/`, with the path it will have in
  `Davenport/`, and imports the skeleton modules it needs. When these are proved, the orchestrator moves
  the file to `Davenport/` with `scripts/promote_minimal.py`. Such a file must itself contain no `sorry`:
  the only ones are in the skeletons it imports.
* A skeleton statement which is false, or awkward to use, is reported at once with the reason.

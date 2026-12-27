# Decisions

Newest last. "Author" marks a decision of the author; the others are ordinary technical decisions of
the orchestrator, open to revision.

| # | Date | Decision |
|---|---|---|
| D1 | 2026-12-27 | Source: arXiv:2612.37532v1, sha256 `ee0af69f…39a2`; the local copy `01_Bass_multiwise.tex` is byte-identical to the file in the arXiv e-print. |
| D2 | 2026-12-27 | Lean v4.37.1 and Mathlib `58f6e1ab` (tag v4.37.1), the last stable release. elan from Homebrew. No automatic updates. |
| D3 | 2026-12-27 | Kneser, Kemperman and DeVos–Goddyn–Mohar are not in Mathlib. They are vendored byte-identical from google-deepmind/formal-papers, commit `a83cc06f`, Apache-2.0, as the library `PaperLib` (`vendor/formal-papers`). `#print axioms`: only the three standard axioms. That project also has "megatheorems" backed by axioms: nothing else may be vendored without the same check. |
| D4 | 2026-12-27 | `prop:concentration` cites Grynkiewicz–Marchan–Ordaz, Thm 2.4. We prove the same proposition from the DeVos–Goddyn–Mohar theorem for sequences instead (derivation in PLAN.md). The statement is unchanged; only the external input differs. To be mentioned to the author. |
| D5 | 2026-12-27 | Sequences are `Multiset G`, ordered sequences `List G`; disjoint families are multisets of multisets with sum `≤ S`. Equivalence with indexed occurrences is a theorem, not the definition. |
| D6 | 2026-12-27 | Internal description `IsSplitMetacyclic m n lam x y` for all inductions (closed under `⟨x^t,y^s⟩` and quotients, same universe); the presentation `MetacyclicGroup` appears only in the final statements. |
| D7 | 2026-12-27 | `FrobeniusData Q M q` (surjection onto `Multiplicative (ZMod M)`, kernel of order `q`, centralizer condition) replaces a fixed model of `C_M ⋉ C_q`. |
| D8 | 2026-12-27 | Provisional stubs live in `Skeleton/`, code depending on them in `Wip/`; `Davenport/` never contains `sorry`. Same names, so promotion is a change of import. |
| D9 | 2026-12-27 | Files use the `module` system with `@[expose] public section`. |
| D10 | 2026-12-27 | `davenportFormula_of_primary` (the numerical form of `pp:thm:primary`) has the hypothesis `0 < r`: with `r = 0`, i.e. `ord_p(λ) = 0` in Lean when `p ∣ λ`, the skeleton statement was false (counterexample in commit `1b471ef`). The theorem in the words of the paper has no such hypothesis. The standing assumptions `M ≥ 2`, `A, b ≥ 1`, `q` prime are hypotheses of the theorems, not fields of `FrobeniusData`, `LA`, `LAs`. |
| D11 | 2026-12-27 | Every file imports only what it uses: `public import` for what occurs in statements and definitions, `import` for what occurs in proofs. `scripts/minimize_imports.py` computes the imports, `scripts/promote_minimal.py` does it for a new file. |
| D12 | 2026-12-27 | Two changes to the frozen file `Additive/InsertionConfiguration.lean`, both without effect on the meaning. `8d28ec1`: type annotation in `IsInsertionConfiguration.le`, because the coercion of `W` elaborated as a monadic bind. `fdec99a`: one import more than necessary, because the comparator compares instance paths syntactically and `insertionWeight` has to elaborate as in `Challenge/Further.lean`; the import must stay. Both precede the freezing. |
| D13 | 2026-12-27 | `Challenge/Further.lean` contains the other main results, and `Audit/comparator/further.json` is its configuration. |
| D14 | 2026-12-27 | Where a formalized proof differs from that of the paper, the difference is recorded in `docs/DIFFERENCES.md`. |
| D15 | 2026-12-27 | After the semantic review of the labels, the assertions of the paper which had no counterpart were added: `sLE_rank_two`, `smallDavenport_rank_two` (`pre:lem:ranktwo` with equality), `groupFiltration` (the `V_t` of the paper), `FrobeniusData.card_add_ceilDiv_le` (last sentence of `loc:pre:completion`), complements and centralizers in `Frobenius/Structure.lean`, centralizer of `N/N^r` in `Metacyclic/Quotients.lean`, and `nonempty_frobeniusData_iff`, which says that `FrobeniusData Q M q` describes exactly the groups `C_M ⋉ C_q` with faithful action. No frozen statement changed. |
| D16 | 2026-12-27 | Computations are archived in `dati/`, with one record each. The records contain absolute paths and the name of the machine: they are to be removed before any publication. |
| D17 | 2026-12-27 | After the semantic review of Section 9 and of the introduction, the claims without a label which were missing were added: the invariant `e(G)` with `f(G) ≤ e(G) ≤ 𝖽(G) + 1`, the constants of `Hol(C_p)`, the strict inequalities for `p ≥ 5` (proved without the results of Babu et al.), the centre of `G(6,14,3)`, and `thm:phase-lemma` in the form of the introduction. |
| D18 | 2026-12-27 | A semantic review is bound to what was reviewed. `scripts/graph.py` computes for every declaration of the graph a fingerprint of its type and of all the definitions of the library on which the type depends; `Audit/reviewed.json` keeps the fingerprint of the reviewed form and the commit. A node is SEMANTICALLY REVIEWED only if it has a verdict in `Audit/graph.toml` and all its declarations still have the recorded fingerprint. |
| D19 | 2026-12-27 | The dependencies in `Audit/graph.toml` are those of the Lean proofs, and `scripts/graph_deps.py` compares them with the constants which occur in the terms. Labels which the paper quotes in a proof and the formalized proof does not use directly are in the field `paper_only`. The field `ref` is the number of the statement in the PDF. |
| D20 | 2026-12-27 | The forms in which a statement is used in other proofs (for `IsSplitMetacyclic`, for one side only, …) are listed in the graph next to the main declaration, and are reviewed with it. |
| D21 | 2026-12-27 | After the second round on Section 9, the claims made in the running text of Sections 2, 5 and 7 and the argument of the remark `metamn` were added to the library, from proofs written by the third reviewer; the second reviewer judged their statements. The rest of what the library does not state is listed at the end of `docs/DIFFERENCES.md`. |
| D22 | 2026-12-27 | In the verification (`docs/VERIFY.md`, `scripts/verify.sh`, CI) the comparator runs before any other build, as its documentation requires. |

Open for the author: licence of the library (Apache-2.0 would match Mathlib and the vendored files);
nothing is published until then.

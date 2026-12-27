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

Open for the author: licence of the library (Apache-2.0 would match Mathlib and the vendored files);
nothing is published until then.

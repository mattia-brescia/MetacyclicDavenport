# Third-party files

`formal-papers/` contains six files of the library `PaperLib` of
[google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers), commit
`a83cc06f548cf3e81555fba2de928e8d66fbe8e5`, licence Apache-2.0 (`formal-papers/LICENSE`). They are
byte-identical to the originals and are never edited.

| File | Used for |
|---|---|
| `Kneser.lean` | Kneser's theorem (`thm:Kneser`) |
| `TupleSubproduct.lean`, `SubproductChainStep.lean`, `SubproductChain.lean`, `SubproductStabilizer.lean` | the theorem of DeVos, Goddyn and Mohar, used in `prop:concentration` |
| `KempermanProduct.lean` | Kemperman's inequality, from which `scherk` follows |

The upstream project also contains statements backed by axioms ("megatheorems"). The six files above do
not depend on them: `#print axioms` gives only the three standard axioms for every theorem we use, and
the comparator checks it again for the final theorems. Nothing else may be vendored without the same
check.

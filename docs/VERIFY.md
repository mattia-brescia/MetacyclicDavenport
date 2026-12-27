# Independent verification

There are two different questions: whether the proofs are correct, which is decided by machines, and whether the
statements say what the paper says, which is a matter of reading. The table says how each part of the library is
covered.

| What | Is it proved? | Does it say what the paper says? |
|---|---|---|
| The 7 theorems of `Challenge/Main.lean` (Theorems 1.1, 1.2, Corollary 1.3) | comparator | read this file: 140 lines, which depend only on Mathlib |
| The 13 theorems of `Challenge/Further.lean` (other main results) | comparator | read this file and the previous one |
| All the labels of the paper: `Challenge/Labels.lean` | comparator | read this file, or the reviews in `Audit/reports/`, which concern the same statements |
| The rest of the library, and the files of other authors in `vendor/` | `lake check` | no statement of the paper |

## Procedure

1. **Clean checkout.** Clone the repository in a new directory; do not copy `.lake`.
2. **Toolchain.** Install `elan`; the file `lean-toolchain` selects Lean v4.37.1. `lake-manifest.json` fixes every
   dependency by commit (Mathlib `58f6e1ab`). The scripts need Python 3.11 or later. On Linux install also
   `bubblewrap`, which isolates the code to be checked; it needs unprivileged user namespaces, which some systems
   forbid (Ubuntu from 24.04 on: `sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0`). To see that the
   sandbox works on your machine: `Audit/sandbox.sh`. On a Mac there is no sandbox, but there is a way to have one,
   [below](#linux-on-a-mac).
3. **Read the statements** of the Challenge, and compare them with the paper in `sources/`; [READING.md](READING.md)
   explains the notation.
4. **Run the machines**: `scripts/verify.sh`. The last line must be `Everything is in order.` It does the following,
   and one can do the same by hand:

   * `scripts/check_text.py`, before any code of the library is run: original files of the paper and of `vendor/`;
     approved versions of the Challenge; configurations of the comparator which name all the theorems of the Challenge
     and only the three standard axioms; no unknown library and no option which concerns the kernel in the configuration
     of Lake; in the Lean files, no word or attribute of a list of those by which a proof could avoid the kernel, code
     could be run during the compilation, or a notation could change its meaning; every label of the paper in
     `Challenge/Labels.lean`.
   * `lake exe cache get`, which downloads the compiled files of Mathlib, and `scripts/check_packages.py`: Mathlib is at
     the commit to which GitHub assigns the tag `v4.37.1`, the other packages at the commits which it requires.
   * `lake comparator --paranoid`, and the same with `--config=Audit/comparator/further.json` and with
     `--config=Audit/comparator/labels.json`: the library proves exactly the statements of the three files of the
     Challenge, with the axioms `propext`, `Classical.choice`, `Quot.sound` only, and the proofs, with everything they use
     in Mathlib, are accepted by the kernel of Lean and by the independent checkers distributed with it. The verdict must
     be `Your solution is okay!`.
   * `lake check --paranoid`: every declaration of the library and of the files on which it depends, Mathlib included,
     is accepted by the same checkers, and no other axiom is used.
   * `lake build Davenport Challenge Tests` and `scripts/check.sh`: the tests of the definitions compile; no reviewed
     statement has changed; the dependencies declared in the graph are those of the proofs. The only declarations which
     use `sorry` are those of the Challenge.

   **Each of these runs needs a tree of its own, in which nothing of the project has been compiled.** The comparator
   compiles the Challenge before the library, and would not notice that a compiled file already there is not the one
   which corresponds to the source. The script makes a copy for each run.
5. **Tests of the definitions.** `Tests/` contains small computations with the definitions (not needed for the
   proofs) which would fail if a definition did not mean what it should. The three files `SemanticChecks*.lean`
   were written by the reviewers of the statements.

## Linux on a Mac

With [Lima](https://lima-vm.io) (`brew install lima`) and the virtual machine described in `scripts/linux.yaml`, which
does not see the files of the Mac:

```bash
limactl start --name=lean --tty=false scripts/linux.yaml
git bundle create /tmp/repo.bundle main
limactl copy /tmp/repo.bundle lean:repo.bundle
limactl shell --workdir /home/lean/work lean bash -lc 'git clone -b main ../repo.bundle checkout'
limactl shell --workdir /home/lean/work/checkout lean bash -lc Audit/sandbox.sh
limactl shell --workdir /home/lean/work/checkout lean bash -lc 'scripts/verify.sh --parallel'
limactl delete --force lean
```

The machine is made for a Mac with at least 24 GB of memory; `cpus` and `memory` can be changed in the file.

Measured on a Mac with 18 cores and 24 GB: `scripts/verify.sh` takes 36 minutes on macOS, and with `--parallel`
44 minutes in this machine, with a peak of 8 GB of memory in use by the programs. Of the four runs made at the same
time, the comparators took 12, 14 and 13 minutes, `lake check --paranoid` 41.

## What has to be trusted

* The kernel of Lean, or one of the independent checkers (with `--paranoid`, `lean4lean`, `nanoda`, `con-leche` and
  `con-ron` are run besides the kernel of Lean).
* The release of Lean in `lean-toolchain`, and the release of Mathlib with the same number, as far as the definitions are
  concerned (the proofs are checked again): the compiled files which are downloaded have to correspond to its sources.
* `lakefile.toml`, which decides from which file each module is compiled (`Challenge.Main` too), and the configurations
  of the comparator. `scripts/check_text.py` examines them.
* The scripts of this repository, and the records on which they rely: the table of `Challenge/README.md`, the files
  `SHA256SUMS`, `Audit/graph.toml`, `Audit/reviewed.json`. Whoever alters the library can alter them too: to verify a
  version which one does not trust, take them from a version which one has examined, or do the same things by hand.
* The definitions of Mathlib which occur in the Challenge: `Multiset`, `List`, `PresentedGroup`, `ZMod`,
  `orderOf`, `Nat.card`, `sSup`, `iInf`, …
* That the statements of the Challenge say what the paper says; for the other labels, the reviews.
* **Without a sandbox, that is on macOS** (option `--inadvisably-no-sandbox`): that the library does not tamper with the
  verification while it is compiled. It contains no code which is run during the compilation. `scripts/check_text.py`
  looks for it, but no list of words is complete: a verdict which does not depend on the good faith of the authors needs
  Linux, where the comparator and `lake check` compile the library in a sandbox. It has been obtained:
  `Audit/reports/2026-12-27_linux_verification.txt`. The last step, the build with `scripts/check.sh`, has no sandbox
  in any case: it is there to notice mistakes.

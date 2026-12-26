# Steiner ring augmentation

Verification supplement for *A (3/2 + ε)-Approximation for Steiner Ring Augmentation* by Runtao Xie.

The Lean 3 development contains **225 named theorems and lemmas in 32 modules**. Its main result is conditional. Given the construction data in [Main.lean](src/Main.lean), the search stops after at most 10N/ε accepted exchanges. Its selected links cover all lifts of the dangerous intervals and cost at most (3/2 + 7ε/10) OPT. Separate results establish the potential barrier and the limiting ratio on the tight family in the formal state model.

Read [the precise scope](SCOPE.md) or [中文逐条说明](SCOPE.zh.md) alongside the [theorem index](INDEX.md). The full construction from an arbitrary input graph and the complete polynomial-time algorithm remain outside the Lean proof.

## Replaying the supplied proof objects

Use Python 3.10 or later and the standalone **leanchecker** from [Lean 3.51.1](https://github.com/leanprover-community/lean/releases/tag/v3.51.1). Run these commands from the repository root. On Windows use the executables with the .exe extension.

    python -B replay.py --checker /path/to/lean-3.51.1/bin/leanchecker

The script checks the source and export hashes, finds all 225 names in the proof export, inspects its axioms, and invokes the checker. Expect **checked 9681 declarations**. This larger number includes library dependencies. The stored export uses only classical.choice, propext and quot.sound. The [audit input](evidence/Audit.lean) and [build record](evidence/report.json) give the exact inventory. Replay needs neither mathlib nor an internet connection.

## Rebuilding from source

Use the same Lean release and [mathlib3 at commit 65a1391](https://github.com/leanprover-community/mathlib3/tree/65a1391a0106c9204fe45bc73a039f056558cb83). The mathlib directory should contain src/data/real/basic.olean. To prepare it from archives, save the [source](https://codeload.github.com/leanprover-community/mathlib3/tar.gz/65a1391a0106c9204fe45bc73a039f056558cb83) as deps/mathlib.tar.gz and the [compiled cache](https://oleanstorage.blob.core.windows.net/mathlib/65a1391a0106c9204fe45bc73a039f056558cb83.tar.xz) as deps/mathlib.tar.xz. The extraction script checks both digests before using the corresponding archive.

    python -B unpack_lib.py deps
    python -B verify.py --lean /path/to/lean-3.51.1/bin/lean --mathlib deps/mathlib --strict --output rebuild

The second command builds fresh copies of the source modules, reimports them at trust level zero, inspects the dependencies, exports all named proofs and runs the independent checker. Rebuilding connects the source text to the kernel objects. The serial order of a new export may vary. Compare the theorem index, axiom list and checker result.

## Finite tests

The independent stress tests use the Python standard library. Run with assertions enabled.

    python -B tests/adversarial.py

The [recorded results](tests/adversarial.json) cover all pairs of disjoint alternating directed cycles on their combined ordered vertex set of size at most eight, all four-vertex hyperlink families for every admissible terminal tree rooted at zero, and additional nested and seeded examples. They test 8,583 exchanges of two tails, 174,024 residue choices and 144,335 boundary merges. They also give a counterexample to omitting the local-root flag. The counts include repeated subproblems across instances.

For the other tests install the pinned Z3 bindings in a Python environment. Use an unmodified Lean 3.51.1 installation with its standard library available.

    python -m pip install -r tests/requirements.txt
    python -B tests/check.py --lean /path/to/lean-3.51.1/bin/lean --output replay

This suite checks the 30 theorems of [PaperCore.lean](src/PaperCore.lean), already included among the 225, then runs [55 implications and five negative controls](tests/formal_results.json), replays the [SMT-LIB formulas](tests/obligations.smt2), and runs [finite comparisons](tests/results.json) for the initialization, normalization, optimizer and tight instances. These tests do not extend the scope of the Lean theorems.

The repository contains proof sources, scripts and evidence. The accompanying paper is distributed separately. OpenAI Codex assisted in developing the proofs, tests and documentation.

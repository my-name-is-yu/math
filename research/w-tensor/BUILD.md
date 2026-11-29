# Reproduction record

When the three research units were combined into one repository, the verifier `./verify` was renamed `./verify-w-tensor` without other changes. The record below uses the new name for the run that was made under the old one.

The publication audit started from commit `3ce756d3deb2ab26ca29d8a0dd97bdfe1638bacd` on `research/w-tensor-rank`. It ran the repository verifier on an Apple silicon Mac (arm64, 10 logical CPUs, 16 GiB memory, macOS 27.0.1). For the benchmark the project had no previous `.lake`, installed proof objects, or cached Mathlib binaries. Each of the nine Git dependencies was fetched at the full commit ID in the Lake manifest. The Lean release and the Python virtual environment were freshly installed. These setup downloads are separate from the wall time for `./verify-w-tensor`. During the build, Lake fetched the ProofWidgets v0.0.57 release archive selected by that dependency. Its observed SHA-256 was `fc6fa33a1272b7e2ec38a2b6427ea7645557e79a9338828ace91bf7403449f8e`. Mathlib was compiled from source.

## Outcome

On November 29, 2026 the complete `./verify-w-tensor` returned exit code **0** in **2,932.79 seconds (48 min 53 s)**. The clean `lake build` took 2,722.119 seconds. Re-elaboration of the 52 local proof files took another 169.414 seconds. The 27 Python checks took 39.354 seconds and included a separate Lean readout that matched all 840 entries of the four displayed tensors. The final C++20 checker validated all 158 recorded minima, including its RREF coverage. Timing used `LEAN_NUM_THREADS=5` while other checks were running on the same machine.

Lean emitted nine linter messages about unused section variables and tactic simplifications during the individual elaborations. The three ordinary-rank equalities, general binary-product equality, and three numerical applications each reported exactly `[propext, Classical.choice, Quot.sound]`.

## Environment

| Item | Version or source |
| --- | --- |
| Lean and Lake | Official Lean 4.19.0 macOS arm64 release, Lean commit `6caaee842e94`. The downloaded `lean-4.19.0-darwin_aarch64.tar.zst` had SHA-256 `94d4246fd90a152a4819419498d3e45c941a31638a57a0a8e32561494ab6cea7`. |
| Mathlib | `c44e0c8ee63ca166450922a373c7409c5d26b00b`. All eight transitive Git checkouts also matched [lake-manifest.json](../../lake-manifest.json). |
| Arithmetic checks | CPython 3.12.14, mpmath 1.3.0, SymPy 1.14.0, python-flint 0.8.0. |
| Compiler and shell | Apple Clang 21.0.0 (C++20), Bash 3.2.57. |

## Kernel and source checks

The verifier elaborates the project files individually after the Lake build. It requires axiom reports for 115 named results, including the three numerical instances of the general theorem, and checks the axiom names in all printed reports. [AXIOMS.txt](AXIOMS.txt) records all 142 distinct reports in theorem-name order. To compare it with another run from the repository root, use Bash with the required Python packages active.

```sh
set -o pipefail
./verify-w-tensor 2>&1 | tee verify.log
LC_ALL=C grep "^'WTensor[.]" verify.log | LC_ALL=C sort -u | diff - research/w-tensor/AXIOMS.txt
```

A source scan of all 53 project Lean files, including the component reader, found zero occurrences of the tokens `sorry`, `admit`, `sorryAx`, `native_decide` and `axiom`. The word `constant` occurs in comments and as the name of a local fact proved in `BinaryDegree.lean`. There are no project axiom declarations.

## Licensing and citation

The source and verification scripts use MIT. The documentation and coefficient tables use CC BY 4.0. Both license texts accompany the [license notice](../../LICENSE). The organization-style author and both license identifiers in [CITATION.cff](../../CITATION.cff) validate against the [CFF 1.2.0 schema](https://github.com/citation-file-format/citation-file-format/blob/1.2.0/schema.json). Cite the revision examined, since both research branches share the repository URL.

The pinned Lean release and Mathlib contain Apache-2.0 notices. Seven of the eight transitive Lean packages do as well. `Cli` uses MIT. The pinned mpmath and SymPy distributions carry BSD licenses. The macOS python-flint wheel carries MIT and includes notices for its FLINT, GMP and MPFR libraries (LGPL-3.0-or-later in this wheel). Their original license files remain with the downloaded packages.

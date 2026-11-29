# Sources and redistribution

The [MIT license](../../LICENSE) covers the contributors’ software and documentation. The [citation metadata](../../CITATION.cff) identifies the polynomial-multiplication artifact. Include the Git commit used for the verification when citing a result.

| Input | Origin and version | What the repository distributes |
|---|---|---|
| Six-, seven- and eight-term coefficient matrices | Çalık, Dworkin, Dykas and Peralta, *Searching for Best Karatsuba Recurrences* (2019), §§4.1–4.3. [Author copy](https://tsapps.nist.gov/publication/get_pdf.cfm?pub_id=928663) | `nist6.txt`, `nist7.txt`, `nist8.txt` are transcriptions of the numerical entries. The associated two-input XOR schedules are this project's constructions. |
| Six-term subspace certificate | Chengu Wang, commit `9db3d215267932ba3e8801a10655a2d538ed13d8`. [Upstream data](https://github.com/wcgbg/tensor-rank-lower-bound/tree/9db3d215267932ba3e8801a10655a2d538ed13d8/certs/full) | The two objects in `proofs/wang/` have the sizes and SHA-256 object IDs in the upstream Git LFS pointers. The suite verifies both [hashes](proofs/wang/SHA256SUMS). Wang's [MIT notice](proofs/wang/LICENSE) accompanies them. |
| 12- and 16-term base circuits | Find–Peralta circuit collection, distributed by the authors. [Catalogue, §6](https://www.cs.yale.edu/homes/peralta/CircuitStuff/CMT.html) · [Archive](https://www.cs.yale.edu/homes/peralta/CircuitStuff/BinPolMult.tar.gz) | The verifier downloads the archive and reads `BinPolMult/s_12_m_6.opt.rem` and `s_16_m_6.opt.rem` (207 and 349 gates). SHA-256 `b2b6047cc6e191eac58be51284a1dd8b1954a277d4d76884925f89e3c5f3cf1c`. On 2026-11-29 the archive README identified the authors’ sites, and neither the archive nor its catalogue specified a redistribution license. The checkout includes the independent reader and the composition results. |

## Verification software

- [Lean 4.19.0](https://github.com/leanprover/lean4/releases/tag/v4.19.0) and its standard library use Apache-2.0. The release contains a separate `LICENSES` for its bundled software. The verifier checks the Linux release archive SHA-256 and the executable's Git hash `6caaee842e9495688c1567e78c0e68dbb96942aa`. This artifact has no Mathlib dependency.
- [PySAT 1.8.dev24](https://pypi.org/project/python-sat/1.8.dev24/) and [six 1.17.0](https://pypi.org/project/six/1.17.0/) are pinned in [requirements-verify.txt](requirements-verify.txt). PySAT's source distribution SHA-256 is `7fd36768f70774d3489d64efa6483dd6279a61e8c9dbd90000e2dc6e76c398cd`. Its `LICENSE.txt` covers the wrapper under MIT. The suite invokes Glucose 4.1 and CaDiCaL 1.9.5 through this distribution. For the former, the solver's `core/Solver.cc` includes the MiniSat notice and the Glucose-Syrup terms for competitive events. For the latter, `cadical-rel-1.9.5/LICENSE` contains the MIT notice.
- [drat-trim](https://github.com/marijnheule/drat-trim/tree/2e3b2dc0ecf938addbd779d42877b6ed69d9a985) is fetched as a single C source file with SHA-256 `d834b649f437e091597f5347f259b9f681087f89ca0844d0cee250a1a1a0c2ee` and compiled locally. The upstream [MIT license](https://github.com/marijnheule/drat-trim/blob/2e3b2dc0ecf938addbd779d42877b6ed69d9a985/LICENSE) identifies the authors.

## Reproduce in a fresh Linux container

From the repository root, this uses the Python image and operating system of the publication check. The source mount is read-only. The script creates its package environment, proof binaries and Lean object files under the container's temporary directory.

```sh
docker run --rm -v "$PWD:/artifact:ro" -w /artifact \
  python:3.12.14-bookworm@sha256:dbbe4ceb97851e2e5fa83798b239811f871cb743b259ba3563737349f6bcfaa0 \
  bash -ec 'apt-get update -qq && apt-get install -y --no-install-recommends zstd && ./research/poly8/verify_all.sh'
```

The standard command downloads the official Lean archive matching the container architecture (Linux x86-64 or AArch64), the pinned proof tools and the checked Yale archive.

On 2026-11-29 the full command exited successfully in **43 min 27 s** on a fresh Debian 12 AArch64 container with Python 3.12.14, GCC 12.2.0, zstd 1.5.4 and Lean 4.19.0. The VM exposed ten logical CPUs. The container started without a preinstalled Lean, Python proof packages, compiled checkers or project build artifacts. The caller set `PYTHONOPTIMIZE=1` to test that the script enables assertions. The verifier fetched its own dependencies and inputs.

| Stage | Wall time |
|---|---:|
| Dependency setup and Lean, including all 45 axiom reports | 124 s |
| Coefficients and gate counts | 7 s |
| SAT proof certificates | 15 s |
| Existing rank certificates | 1,140 s |
| Existing finite-span checks | 928 s |
| Independent reconstruction from the rank argument | 393 s |

The read-only snapshot was based on PR #1 at `d3483e820c9671f722818a33ff0cce6c14f15508` plus the publication changes. After verification, every one of the 148 non-Markdown files under `research/poly8/` matched the working copy. The preceding run of the original checkout also passed in 35 min 29 s. These local timings include concurrent research builds on the host.

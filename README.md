<img src="assets/icon.svg" width="64" height="64" alt="">

# Math

The repository contains research units with Lean proofs and exact finite certificates, and a collection of [problems and proofs](research/problems/README.md). The original three units label their claims by verification method. The collection links the mathematical arguments and the checks supplied for each topic.

AI was used to derive these results, write the proofs and implement the checkers. **The work has not undergone human peer review.** Each unit cites the earlier work we know of, including work found after first publication, and lists what could not be checked.

## Results

### 1. Where quadratic circuits stop being optimal for quadratic Boolean maps

Count only AND gates in XOR–AND circuits over F₂. Mirwald and Schnorr proved that circuits whose gates all have degree at most two are optimal for one and two quadratic outputs, and Boyar and Find record the general question as open. Y. Obuchi published the first counterexample, a five-output map with six versus seven AND gates, on 2026-11-25. Independently of it, this unit finds a different five-output example and a **four-output map on six inputs that needs six AND gates in an unrestricted circuit and seven when every gate must have degree at most two**. For three outputs it finds no difference on six or seven inputs, and it shows that no difference occurs below six AND gates (written proof). Taking k disjoint copies of a five-output example gives a difference of at least k (Lean).

The counterexample can be checked in about ten seconds with Python alone:

```sh
./research/mul5/four-output-gap/verify.sh --python-only
```

[Unit README](research/mul5/README.md) · [The counterexample](research/mul5/four-output-gap/README.md)

### 2. Ordinary tensor rank of products of W tensors and of binary forms

With every tensor mode kept separate, **R(W⊗W) = 8, R(I₂⊗W⊗W) = 16 and R(W⊗W⊗W) = 20** in characteristic zero, and the three lower bounds hold over every field (Lean). The first value is known (Christandl–Jensen–Zuiddam and Chen–Friedland) and is reproduced in Lean. The second was posed by Chen and Friedland as an open problem, and they bounded the third between 16 and 20. Zhu and Nie had determined the partially symmetric value 20 of the third, where each block reuses one vector. More generally, for products of nonzero binary forms over an algebraically closed field of characteristic zero, the ordinary rank equals the partially symmetric rank and is given by an explicit formula (Lean). The partially symmetric formula was previously known for monomials. The lower-bound argument adapts the moment method of Zhu and Nie.

[Unit README](research/w-tensor/README.md) · [What the Lean statements say](research/w-tensor/STATEMENTS.md)

### 3. Binary polynomial multiplication

The general bilinear rank of multiplying two six-term polynomials over F₂ is **17**. For seven terms it is 21 or 22, and for eight terms between 23 and 26. For every block length m, M(8m) ≤ 26·M(m) + 133m − 36 gates (Lean), against the published 147m − 40, with similar improvements for six and seven blocks.

[Unit README](research/poly8/README.md) · [Rank proofs](research/poly8/RANK.md)

## Verification levels

| Label | Meaning |
|---|---|
| **L** | The statement is checked by the Lean kernel. Only the standard axioms `propext`, `Classical.choice` and `Quot.sound` are used. |
| **C** | An exact finite computation, replayed by a checker that is independent of the search that produced it. |
| **P** | A written proof only. Not machine-checked. |

Each unit has a `CLAIMS.md` that assigns one of these labels to every claim. A Lean proof establishes the formal statement as written. The units explain how those statements correspond to the mathematical claims. Searches that ended without a result are recorded in the research logs and are not claims.

## Reproduce

All commands run from the repository root on Linux. Each unit pins its own toolchain.

| Unit | Command | Needs | Observed time |
|---|---|---|---|
| Quadratic circuits | `./research/mul5/verify.sh` | Python ≥ 3.10, C++20, Lean 4.35.0-rc3 | see [unit README](research/mul5/README.md#reproduce) |
| Tensor rank | `./verify-w-tensor` | Python 3.12, C++20, Elan (Lean 4.19.0, Mathlib built from pinned source) | about 49 minutes |
| Polynomial multiplication | `./research/poly8/verify_all.sh` | Python 3.12, C/C++20, curl, zstd | about 43 minutes |

The Lake project at the repository root (`lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `requirements.txt`, `verify-w-tensor`) belongs to the tensor-rank unit. The other two units install or locate their own Lean and do not use it.

Pull requests and pushes to main run four finite-certificate suites in parallel. To reproduce them locally, run `./verify-certificates` with Python 3.12 and a C++20 compiler, or pass `mul5`, `w-tensor`, `poly8`, or `problems` to select a suite. These checks cover selected explicit witnesses, enumerations, and identities. General theorems and lower bounds can require the written arguments, Lean builds, and other checks linked in each unit. Start the corresponding [full verification workflow](.github/workflows) manually to replay its formal checks.

## Layout

```text
research/mul5/       quadratic XOR–AND circuits; also the Mul₅ working record
research/w-tensor/   tensor rank of W products and binary form products
research/poly8/      bilinear rank and XOR circuits for binary polynomial multiplication
lakefile.toml …      Lean project of the tensor-rank unit
```

The three earlier units retain their original research logs, some of which are in Japanese.

## License and citation

Code is under the MIT License. Documentation and data tables are licensed per unit as stated in [LICENSE](LICENSE). Third-party material keeps its own notices. To cite the repository, use [CITATION.cff](CITATION.cff) and name the archived version you verified.

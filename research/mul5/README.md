# Quadratic XOR–AND circuits are not always optimal for quadratic maps

In an XOR–AND circuit over F₂, XOR gates and constants are free and only AND gates are counted. For a map whose outputs are all quadratic, write

- **M** for the least number of AND gates in an unrestricted circuit, and
- **Q** for the least number when every gate must compute a function of degree at most two (a *quadratic circuit*).

Mirwald and Schnorr proved M = Q for one and for two outputs. Boyar and Find record the general case as open: "It is still not known whether this is true for (n, m)-functions in general." Y. Obuchi gave the first negative answer, a five-output map on six inputs with M = 6 and Q = 7 ([Obuchi 2026a](https://doi.org/10.5281/zenodo.24525440), 2026-11-25). This unit found a different example independently and studies where and by how much the two values differ. [Mirwald–Schnorr](https://doi.org/10.1016/0304-3975(92)90235-8) · [Boyar–Find, §4](https://arxiv.org/abs/1407.6169)

## The counterexample

Take six inputs a, b, c, d, e, f. Addition is XOR and x² = x.

```text
u = a(b+d)          v = (a+c)d          w = (a+b+c)(a+d) + a
P = u+w             Q₀ = u+v
p = P+e             q = Q₀+f
h = pq              h_R = (p+a)(q+d)    h_T = (p+b)(q+c)
R = h+h_R           T = h+h_T
```

The outputs are **(P, Q₀, R, T+u)**. These six products compute them, so M ≤ 6. The gates h, h_R and h_T have degree four, but their parts of degree three and four coincide and cancel in R and T. The same mechanism, several high-degree gates sharing one high part, drives Obuchi's earlier example, where three cubic gates share their cubic part ([Obuchi 2026a](https://doi.org/10.5281/zenodo.24525440)). All four outputs are quadratic:

```text
P    = ac + bd + cd
Q₀   = ab + cd
R    = ab + ad + af + bd + cd + de
T+u  = ac + ad + bc + bf + cd + ce
```

**M = 6 and Q = 7.** No six products of affine functions span these four forms, and a quadratic circuit can always be rewritten as the same number of affine products. [Construction, proof and checkers](four-output-gap/README.md)

Our first example, a five-output map on six inputs, has the same values, M = 6 and Q = 7. For that map both exact values are proved in Lean in a circuit model. It is not equivalent to Obuchi's five-output map under invertible linear substitution of the inputs: its nonzero quadratic forms have alternating ranks 2 and 4 only, while Obuchi's include rank 6. [Five-output example](transfer-gap/README.md)

## Results and how each is verified

**L** is a statement checked by the Lean kernel. **C** is an exact finite computation replayed by a checker that is independent of the search that found it. **P** is a written proof only. The P items have not been machine-checked and have not been independently audited. Treat them as claims with proofs offered for scrutiny.

| Result | Level | Where |
|---|---|---|
| Four-output map: M = 6, Q = 7 | C. Both circuits and the high-degree cancellation are also L. | [four-output-gap](four-output-gap/CLAIMS.md) |
| Five-output map: M = 6, Q = 7 | L in the circuit model, and C independently | [transfer-gap](transfer-gap/CLAIMS.md) |
| A quadratic circuit can be flattened to the same number of affine products, for any number of inputs. Not new: Boyar–Find note that the two conventions give the same minimum, and Obuchi 2026a, §6 proves it for any number of inputs. Formalized here. | L | `Semantic.flatten`, [seven-input-lifts](seven-input-lifts/CLAIMS.md) |
| k disjoint copies of the five-output map: M ≤ 6k and Q = 7k, so the difference is at least k | L (`FiveBlock.quantitative_gap`) | [direct/kernel](transfer-followup/direct/kernel/README.md) |
| Circuits of high-degree rank one: all quadratic outputs can be computed with k+b−2 affine products, where b counts the gates that create high degree from two quadratic factors | L | [rank-one-budget](rank-one-budget/CLAIMS.md) |
| Every quadratic map with three independent outputs on six inputs has M = Q | C | [triple-transfer](triple-transfer/CLAIMS.md) |
| The same for three outputs on seven inputs | C with a written reduction (P) | [seven-input-lifts](seven-input-lifts/CLAIMS.md) |
| All 15 three-output projections of the four-output map have M = Q | C | [four-output-gap](four-output-gap/CLAIMS.md) |
| An eight-input, six-output map with M = 8 and Q = 9 whose circuit has high-degree rank two | C with a written reduction (P) | [small-budget](small-budget/README.md) |
| M ≤ 5 implies Q = M for any number of inputs and outputs, so six AND gates is the smallest budget with a gap | **P**, with a C enumeration of 27,340 spaces | [small-budget/STRUCTURE.md](small-budget/STRUCTURE.md) |
| Q ≤ s − r + f(r) for a circuit with s AND gates and high-degree rank r, with f explicit and independent of the numbers of inputs and outputs | **P** | [small-budget/ADDITIVE.md](small-budget/ADDITIVE.md) |
| Sharper bounds for rank one and rank two | **P** | [small-budget/UPPER.md](small-budget/UPPER.md) |
| Unrestricted lower bound M ≥ 6k for k copies of the five-output map | **P** | [DIRECT-SUM.md](transfer-followup/direct/DIRECT-SUM.md) |

The complete register, including the finite checks behind each row, is [CLAIMS.md](CLAIMS.md) (in Japanese). Each package directory has its own register in English.

## Open questions

- **How large can Q/M be?** The explicit examples here give 7/6, and the direct sums keep the ratio at 7/6 while the difference grows. Obuchi shows by counting that for almost every bilinear map in dimension n = 4^N with N ≥ 9 the ratio is at least n^0.2075/12 ([Obuchi 2026b](https://doi.org/10.5281/zenodo.24560511), 2026-11-26), so Q/M is unbounded. No explicit family with a ratio above 7/6 is known to us.
- **Three outputs.** Transfer holds for one and two outputs and fails for four. For three outputs no gap exists on up to seven inputs, and the general case is open.
- **Five-term binary polynomial multiplication (Mul₅).** See below.

## Mul₅ working record

This research started from the question whether Mul₅, the product of two five-term binary polynomials, needs 13 AND gates in an unrestricted circuit. That question is still open here. What is established:

- **11 ≤ MC(Mul₅) ≤ 13** (L). The upper circuit and the lower bound 9 for Mul₄ come from Gregory Morse's pinned repository. The reduction to 11 is proved locally.
- Every quadratic circuit for Mul₅ needs 13 AND gates (L), proved through a projection to GF(32) without Morse's capacity theorem. [FIELD32.md](FIELD32.md)
- Several families of 11- and 12-gate circuits are excluded, with written reductions. [four-births](four-births/README.md) · [terminal-flags](terminal-flags/README.md) · [field-code](field-code/README.md) · [transfer-followup/mul5](transfer-followup/mul5/MUL5.md)

The files in this directory that are not listed under "Results" above belong to this record. [Dependencies on the upstream code and their verification level](DEPENDENCIES.md) · [Dated research log (Japanese)](RESULTS.md) · [Summary notes (Japanese)](NOTES.ja.md)

## Reproduce

All commands run from the repository root.

The counterexample alone needs Python 3.10 or later and takes about ten seconds:

```sh
./research/mul5/four-output-gap/verify.sh --python-only
```

The same check with the Lean truth-table declarations needs Lean 4.35.0-rc3 on the `PATH`:

```sh
./research/mul5/four-output-gap/verify.sh
./research/mul5/transfer-gap/verify.sh
```

The main suite needs Bash, Git, Python 3.10 or later, a C++20 compiler and Lean 4.35.0-rc3. On first use it fetches Morse's repository at a pinned commit together with its dependencies.

```sh
./research/mul5/verify.sh              # counterexamples, main finite checks and Lean lemmas
./research/mul5/verify.sh --full       # adds the Mul₅ diagnostics and the upstream Mul₄ proof
./research/mul5/verify.sh --python-only
```

Two further commands cover results that the main suite does not run:

```sh
./research/mul5/transfer-followup/verify.sh                 # independent recheck, direct sums, shifts
./research/mul5/transfer-followup/direct/kernel/verify.sh   # Lean 4.19.0 with Mathlib: the k-copy theorem
```

[CI workflow](../../.github/workflows/mul5-verify.yml)

## Prior work and limits

The definitions of quadratic circuits and the open question follow Boyar and Find. The transfer theorems for one and two quadratic forms are due to Mirwald and Schnorr. The 13-gate circuit for Mul₅, the Boolean ANF library, the basic circuit and restriction types and the lower bound for Mul₄ are taken from Morse's code at a pinned commit. [Morse, pinned source](https://github.com/GregoryMorse/unrestricted-boolean-mul/tree/68dede67a4fdc23325bb0a6ecafb084777d4cefe) · [Literature notes](transfer-followup/LITERATURE.md)

The first explicit separation between M and Q is Y. Obuchi's five-output example on six inputs, also with six versus seven AND gates, published on 2026-11-25 ("Six AND Gates Beat Seven", [doi:10.5281/zenodo.24525440](https://doi.org/10.5281/zenodo.24525440); its Lean formalization was added on 2026-11-26). We learned of it after publishing; our examples were found without knowledge of it. A follow-up note proves a polynomial gap for almost every bilinear map, without an explicit map ("Bilinear Maps in Fewer AND Gates than Rank", [doi:10.5281/zenodo.24560511](https://doi.org/10.5281/zenodo.24560511)). The four-output map, the three-output transfer results, the minimal budget of six and the high-degree rank bounds in this unit are not in those notes. Magnus Find's doctoral thesis could not be consulted.

AI was used to derive these results, write the proofs and implement the checkers. The work has not undergone human peer review. [MIT License](LICENSE) · [Upstream license](LICENSE-MORSE) · [Citation metadata](../../CITATION.cff)

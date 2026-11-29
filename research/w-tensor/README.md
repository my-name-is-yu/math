# Ordinary tensor rank of products of binary forms

Write $W=e_1\otimes e_0\otimes e_0+e_0\otimes e_1\otimes e_0+e_0\otimes e_0\otimes e_1$ and $I_2=e_0\otimes e_0+e_1\otimes e_1$. Ordinary rank counts the fewest pure tensors in an exact sum. Each summand may use a different vector in **every original mode**.

| Tensor | Independent binary modes | Ordinary rank in characteristic zero | What was known over ℂ |
|---|---:|---:|---|
| $W\otimes W$ | 6 | **8** | Chen–Friedland, Theorem 10 |
| $I_2\otimes W\otimes W$ | 8 | **16** | Chen–Friedland posed this rank as Open Problem 16(3) |
| $W\otimes W\otimes W$ | 9 | **20** | Chen–Friedland proved 16–20 and supplied the 20-term construction. Zhu–Nie determined the partially symmetric rank 20 |

The lower bounds 8, 16 and 20 hold over every field. The exact upper constructions have rational coefficients. Over ℂ both the eight-mode tensor and the nine-mode cube have border rank eight. Approximate decompositions with small residuals therefore cannot establish their ordinary ranks. Merging indices also changes rank. For example the fully grouped three-mode square has rank seven. [Statement audit](STATEMENTS.md) · [Literature and version history](PRIOR_WORK.md)

## General theorem

Let $F_i$ be a finite, nonempty family of nonzero binary forms of positive degree over an algebraically closed field of characteristic zero. Write $c_i$ for the least degree of a nonzero homogeneous apolar relation and $r_i$ for the symmetric rank of $F_i$. Then

$$
R_{\mathrm{ord}}\!\left(\bigotimes_i F_i\right)
=R_{\mathrm{ps}}\!\left(\bigotimes_i F_i\right)
=\prod_i c_i+\sum_i(r_i-c_i)\prod_{j\ne i}c_j .
$$

The partially symmetric value was already known for products of binary monomials (Zhu–Nie, Theorem 8.1 of the companion manuscript), and Behr's Theorem 5.2 gives the partially symmetric lower bound for two complex binary forms. What is new here is the lower bound for ordinary decompositions, and hence the equality of the two ranks, for any finite family of forms. [Comparison](PRIOR_WORK.md)

A partially symmetric summand repeats a vector within each form’s block of modes. The theorem constructs a decomposition of this type with the displayed length and proves that every ordinary decomposition needs at least this many terms. For $W$, the pair $(c,r)$ is $(2,3)$, giving $2+(3-2)=3$ for one copy and $4+2+2=8$ for two. The balanced Dicke tensor of degree four and weight two has $(c,r)=(3,3)$ and rank three. [Definitions and component checks](STATEMENTS.md) · [Lean theorem](lean/BinaryAssembly.lean)

Zhu–Nie use moments of one vector per symmetric block to prove a partially symmetric lower bound. We take their weighted evaluation and diagonal specialization argument and put the left and right tests on different original modes. This makes the polynomial moment identities valid for unrelated vectors within a block. Each summand still contributes a matrix of rank at most one. The nine-page author version and the sixteen-page companion manuscript have different theorem numbers. [Version-specific comparison](PRIOR_WORK.md) · [Derivation](LOWER_RECHECK.md)

## What to verify

| Evidence | Claims and scope |
|---|---|
| **L · Lean kernel** | The three exact ranks in the table, their field-independent lower bounds, and the general equality under its stated hypotheses. |
| **C · Exact finite check** | The rational decompositions of lengths 8, 16 and 20 match all 64, 256 and 512 entries. This independently verifies their upper bounds. |
| **P · Written proof** | The general identity-factor argument, the grouped-mode deductions, the deductions giving ranks 9 and 18 over $\mathbb F_2$, and the interval 19–21 for $\mathrm{MM}_2\otimes W$ have written steps. These full deductions await formal verification. Their individual coefficient checks, enumerations and formal lemmas carry the C or L labels specified in the register. |

The [claim register](CLAIMS.md) lists the exact scope of each check. For the lower bound, read the [independent derivation](LOWER_RECHECK.md) alongside the [original proof](EXACT_RANK.md). It explains which moments are supplied by ordinary tensor coordinates and why each diagonal block is invertible. The [dated notebook](archive/RESULTS.md) preserves the earlier direction counts and support cases.

## Reproduce

Use a checkout of the revision you intend to cite. From the repository root, this quick check uses Python’s standard library to compare every entry of the three explicit rational decompositions.

```sh
python3 -B research/w-tensor/check_upper_certificates.py
```

For the full suite install Elan, Git, Bash, Python 3.12 and a C++20 compiler, then run

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
./verify-w-tensor
```

**Observed time.** A clean arm64 macOS build with Mathlib compiled from its locked source took **48 min 53 s** for `./verify-w-tensor`, including **45 min 22 s** for `lake build`. The pinned toolchain installation and source downloads preceded this timing. The [axiom transcript](AXIOMS.txt) records all 142 reports.

Lean 4.19.0 and the Mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b` are pinned. The full command builds the modules, records their axiom dependencies and runs the exact arithmetic checkers. See the [build record](BUILD.md), [toolchain](../../lean-toolchain), [dependency manifest](../../lake-manifest.json) and [CI workflow](../../.github/workflows/w-tensor-verify.yml).

AI was used to derive these results, implement the proofs and carry out the independent checks. The work has not undergone human peer review. [Code and text licenses](../../LICENSE) · [Citation metadata](../../CITATION.cff)

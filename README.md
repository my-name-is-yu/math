# Ordinary ranks of separate-mode W tensors

The ordinary tensor ranks over the complex numbers are

| Tensor | Separate modes | Rank |
|---|---:|---:|
| $W_3\otimes W_3$ | 6 | 8 |
| $I_2\otimes W_3\otimes W_3$ | 8 | 16 |
| $W_3\otimes W_3\otimes W_3$ | 9 | 20 |

The Lean kernel checks the lower bounds over **every field** and the exact ranks over **every field of characteristic zero**. Separate rational coefficient tables are checked by an independent Python verifier. The rank is the minimum length of a sum of elementary tensors with one vector for each original mode. The [Lean definition](research/w-tensor/lean/OrdinaryRank.lean) proves that this minimum exists for finite-dimensional tensors with at least one mode.

The middle value answers Chen–Friedland's Open Problem 16(3). Their Lemma 15 then gives a nine-mode lower bound of 17. Here the formal proof gives the nine-mode lower bound of 20 directly. [Chen–Friedland, arXiv:1708.08578v2](https://arxiv.org/abs/1708.08578v2)

A uniform Lean equality also covers products of Dicke tensors having the same smaller exponent $n≥1$. For any number $m$ of blocks of degrees $2n+δ_i$, both the separate-mode ordinary rank and the partially symmetric rank equal $(n+1+\sum_iδ_i)(n+1)^{m-1}$ over algebraically closed fields of characteristic zero. The proof counts distinct ordered tuples and checks one weight per tuple for every coefficient. [Verification levels and scope](research/w-tensor/CLAIMS.md)

For two binary forms of degrees $d_1,d_2≥3n$, with arbitrary weight entries through $n≥1$, nonzero weight-$n$ entries and higher entries zero, Lean also checks equality of both ranks at $(n+1)(d_1+d_2-3n+1)$. This includes forms with several independent lower coefficients. The common weights come from their coefficients. [Node and weight proof](research/w-tensor/BINARY_FIBER_POINTS.md)

## Reproduce

Install Elan, Git, Bash, Python 3.12, and a C++20 compiler. Run these commands from a checkout.

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
./verify
```

The first run fetches and builds the locked Lean dependencies. The [toolchain file](lean-toolchain) selects Lean 4.19.0 and the [manifest](lake-manifest.json) pins Mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b` and all transitive dependencies. Mathlib uses Apache 2.0. The new symbolic discriminant check uses python-flint 0.8.0, whose distribution includes its MIT license and the notices for its bundled numerical libraries. [Pinned python-flint source](https://github.com/flintlib/python-flint/tree/4920921499af6a70c70b8465f65f5015257b472d)

The source build requires no Mathlib binary cache. The [CI workflow](.github/workflows/verify.yml) uses the same verification command.

See the [claims and verification levels](research/w-tensor/CLAIMS.md), [research log](research/w-tensor/RESULTS.md), and [independent review notes](research/w-tensor/FRESH_REVIEW.md). See [LICENSE](LICENSE) for the code and documentation licenses and [CITATION.cff](CITATION.cff) for citation metadata.

## Relation to prior work

Zhu–Nie use test functions on the points in a symmetric-block decomposition and reciprocal specialization of their moment matrices. We place the left and right tests on different original modes. The known coefficient comparison is multilinear in the original mode indices, even for a decomposition with unrelated vectors in the modes of a block. Lean uses homogeneous hinge coordinates, clears all denominators, and evaluates the polynomial blocks at specified points. It proves the resulting matrix factors through one column for each summand. [Zhu–Nie, 16-page revision at b60a62d](https://github.com/erenup/w-tensor-product-rank/blob/b60a62dd7fc4595fa82dafdd56649e462440b38f/paper/main.pdf)

The nine-page author-hosted manuscript addresses the partially symmetric lower bound. The copy checked on November 28, 2026 has SHA-256 `80dc9692a85cabe629255ef48c7e73948f6702f0252d72dbf006dde0edd3f3c4`. The pinned 16-page PDF has SHA-256 `668d6d3cfa6790d3b2900ded04097b6400b58323811ee3071b361abad4eda482`. [Zhu–Nie, author-hosted manuscript](https://katewenqizhu.github.io/assets/pdf/tensor-rank/2026-11/tr29-paper.pdf)

Chen–Friedland already prove the square rank and give the 20-term cube construction via equation (17). An upper-bound framework for products of W tensors also appears in Canino–Casarotti–Santarsiero, Theorem 1.1 and Corollary 1.2. [Chen–Friedland v2](https://arxiv.org/pdf/1708.08578v2) · [Canino–Casarotti–Santarsiero v1](https://arxiv.org/html/2512.05828v1)

## Scope

Grouped modes change the problem. The three-mode Kronecker square has rank 7, and the three-mode Kronecker cube has rank 16. The [Dicke formula](research/w-tensor/DICKE.md), [nine-slot grouping table](research/w-tensor/CUBE_GROUPING.md), and [binary-form product bounds](research/w-tensor/BINARY_FORMS.md) are accompanied by written proofs and separately checked examples. The core finite-field lower bounds can be strict, since a matching upper-bound decomposition may require field elements unavailable in the original field.

For arbitrary nonzero complex binary forms, a [written residue proof](research/w-tensor/BINARY_EQUALITY.md) attains the ordinary-rank lower bound with partially symmetric terms. A symbolic certificate covers the whole two-double-root octic stratum times a cubic W, with 16 terms for every value of both octic parameters. Lean certifies the lower bound 16 over every field for all $a,b$, giving exact complex rank 16 across the entire normalized parameter plane with machine checks on both sides. Further root-indexed decompositions use 17, 34 and 40 terms. [Coefficient tables](research/w-tensor/certificates/binary_residue.py)

An independent algebraic proof expresses every binary coefficient by the top coefficient of a monic remainder. Lean checks the tensor-product interpolation and the passage from local residues over shared parameter values to an ordinary decomposition. For any finite nonempty list of nonzero binary forms of positive degrees, Lean proves the full ordinary lower bound $\prod_i c_i+\sum_i(r_i-c_i)\prod_{j\ne i}c_j$ over an algebraically closed field of characteristic zero. Here $c_i$ is the least degree of an apolar relation and $r_i$ the symmetric rank of one form. The proof starts with the original coefficients and permits unrelated vectors in every slot. [Formal statement](research/w-tensor/lean/BinaryRank.lean) · [Block proof and common parameter](research/w-tensor/BINARY_GRAM.md) For two identical octics with two double roots, two disjoint 32-point decompositions each use only 20 values of the common parameter. Two exact checkers recover all 65,536 entries. A written corollary answers the binary case of Ballico et al.'s Question 7.4 on uniqueness of the minimum cactus scheme. On the upper-bound side, Lean also proves that the affine common-parameter fiber has length $N$ for normalized pencils with one pole location per block. Over an algebraically closed characteristic-zero field, Lean also splits the actual fiber algebra as $K^N$ for generic cuts of normalized basepoint-free pencils. Lean chooses the pole locations and obtains distinct ordered points in the original affine coordinates. From the input coefficients it constructs a polynomial numerator for every test and proves that its constant term recovers the input moment. A strict degree bound throughout the input box suffices for the same weights to recover all entries. The general upper bound remains P because the uniform degree comparison and the final rank assembly are still written. [Source product and exact example](research/w-tensor/BINARY_FIBER_POINTS.md) [Cover degree](research/w-tensor/BINARY_COVER.md) [Quadrature lemma](research/w-tensor/QUADRATURE.md) · [Corollary and source](research/w-tensor/BINARY_SUPPORTS.md) · [Verification levels](research/w-tensor/CLAIMS.md)

This research used AI to develop the mathematics, write the verification code, and review the arguments. It has not undergone human peer review. The claim register specifies the evidence attached to each result.

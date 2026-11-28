# Claims and verification

**L** means that the pinned Lean kernel checked the stated result. **C** means that the specified independent certificate or finite computation is reproducible. **P** denotes a written proof. Timings are wall-clock seconds with Python 3.12.14 and a warm Lean dependency cache on the development machine. All commands below are relative to the repository root. [Reproduction and setup](../../README.md)

## L · Ordinary rank

Let `Basis m` be the finite coordinate set for mode `m`. A tensor is a function `((m : Mode) → Basis m) → K`. Its ordinary rank is the least natural number `r` satisfying this Lean predicate.

```lean
∃ factor : Fin r → ∀ m, Basis m → K,
  ∀ p, T p = ∑ s, ∏ m, factor s m (p m)
```

The definitions `WTensor.OrdinaryTensor`, `WTensor.HasOrdinaryDecomposition`, and `WTensor.ordinaryRank` are in [OrdinaryRank.lean](lean/OrdinaryRank.lean). `WTensor.has_coordinate_decomposition` proves existence of the minimum for every nonempty finite mode set with finite bases. `WTensor.ordinaryRankAtLeast_iff` identifies a bound on the minimum with a bound on the length of every such decomposition. The $W_3$ products have $3m$ independent binary coordinates. The $I_2$ products add two independent binary coordinates and take the product with their Kronecker delta.

| Claim | Modes | Field | Lean theorem in namespace `WTensor` |
|---|---:|---|---|
| $R(W_3)\ge 3$ | 3 | Any field | `ordinaryRank_W_ge_3` |
| $R(I_2\otimes W_3)\ge 6$ | 5 | Any field | `ordinaryRank_I2W_ge_6` |
| $R(W_3^{\otimes2})\ge 8$ | 6 | Any field | `ordinaryRank_WW_ge_8` |
| $R(I_2\otimes W_3^{\otimes2})\ge16$ | 8 | Any field | `ordinaryRank_I2WW_ge_16` |
| $R(W_3^{\otimes3})\ge20$ | 9 | Any field | `ordinaryRank_WWW_ge_20` |
| $R(W_3^{\otimes2})=8$ | 6 | Characteristic zero | `ordinaryRank_WW_eq_8` |
| $R(I_2\otimes W_3^{\otimes2})=16$ | 8 | Characteristic zero | `ordinaryRank_I2WW_eq_16` |
| $R(W_3^{\otimes3})=20$ | 9 | Characteristic zero | `ordinaryRank_WWW_eq_20` |

```sh
lake build
lake env lean research/w-tensor/lean/FieldExtension.lean
lake env lean research/w-tensor/lean/RationalUpper.lean
```

The kernel reports the following axioms.

```text
'WTensor.ordinaryRank_W_ge_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'WTensor.ordinaryRank_I2W_ge_6' depends on axioms: [propext, Classical.choice, Quot.sound]
'WTensor.ordinaryRank_WW_ge_8' depends on axioms: [propext, Classical.choice, Quot.sound]
'WTensor.ordinaryRank_I2WW_ge_16' depends on axioms: [propext, Classical.choice, Quot.sound]
'WTensor.ordinaryRank_WWW_ge_20' depends on axioms: [propext, Classical.choice, Quot.sound]
'WTensor.ordinaryRank_WW_eq_8' depends on axioms: [propext, Classical.choice, Quot.sound]
'WTensor.ordinaryRank_I2WW_eq_16' depends on axioms: [propext, Classical.choice, Quot.sound]
'WTensor.ordinaryRank_WWW_eq_20' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The lower proof applies coefficient comparison to arbitrary factors, identifies all Gram blocks, clears the polynomial denominators, and proves that the three block families force the claimed rank budget. Over a finite field the same decomposition maps into an infinite field with the same length. The equalities use the cubic perturbation identities for $W$ and the 20-term Chen–Friedland identity, then cast their rational coefficients into the field. [Lower-bound proof code](lean/MomentCertificate.lean) · [Field extension](lean/FieldExtension.lean) · [Exact upper-bound proof code](lean/RationalUpper.lean)

## C · Independent exact computations

| Checked claim | Command | Time |
|---|---|---:|
| The separate-mode 8-, 16-, and 20-term rational tables reproduce every one of the 64, 256 and 512 coordinates | `python3 -B research/w-tensor/check_upper_certificates.py` | 0.12 s |
| The binary-field candidate coverage consists of all 97,155 three-dimensional and 200,787 four-dimensional subspaces, reduced to 158 eligible left spaces. The minima over their free assignments all equal 9. | Build and run the RREF checker below | 1.54 s build + 0.40 s check |
| The concrete quintics $W_5+e_1^{\otimes5}$ and $D_{5,2}+e_0^{\otimes5}$ times $W_3$ each have an 11-term construction and exact sample Gram block ranks $(6,2,3)$. | `python3 -B research/w-tensor/check_binary_quintic.py` | 1.53 s |
| All 203 labelled partitions of two $W_3$ copies have the stated incidence counts. The grouped-square control is a seven-term decomposition checked on all 64 coordinates. | `python3 -B research/w-tensor/check_grouped.py` | 0.04 s |
| All 21,147 nine-slot partitions lie in 162 orbits and compress to 70 types. The incidence checks identify 48 types admitting the direct moment coloring. | `python3 -B research/w-tensor/check_cube_grouping.py` | 0.08 s |
| Rank-one upper decompositions for all 70 compressed nine-slot types recover all 15,773 entries. | `python3 -B research/w-tensor/check_cube_grouping_upper.py` | 1.70 s |
| The literature's 16-term upper bound for the three-mode Kronecker cube is verified on all 512 entries over $\mathbb Q(i)$. | `python3 -B research/w-tensor/check_kronecker_cube.py` | 0.56 s |
| The six upper tables over $\mathbb F_3$ and $\mathbb F_4$ reproduce all coefficients. Together with L lower bounds these give ranks 8 and 16 over both fields, rank 20 for the $\mathbb F_4$ cube, and 20–21 for the $\mathbb F_3$ cube. | `python3 -B research/w-tensor/check_finite_upper.py` | 0.06 s |

```sh
c++ -O3 -std=c++20 -Wall -Wextra -Werror research/w-tensor/check_f2_pair_certificate.cc -o /tmp/w2-f2-check
/tmp/w2-f2-check research/w-tensor/certificates/f2_pair_spans.txt
```

The [rational table](certificates/rational_upper.json) and [binary-field minima](certificates/f2_pair_spans.txt) are plain text. The checker for the latter enumerates reduced row echelon bases and compares the count in each dimension to the Gaussian binomial coefficient. The choice of dimensions and the ordinary-rank conclusions for $\mathbb F_2$ use the written reductions below.

## P · Written proofs

| Claim and scope | Reason this remains P |
|---|---|
| Formula for separate-mode $I_k$ times arbitrary-degree $W_{d_i}$, and the general Dicke formula, with complex partially symmetric equality. [W formula](EXACT_RANK.md) · [Dicke formula](DICKE.md) | The Lean development covers cubic $W_3$ blocks. The varying numbers of hinges, balanced Dicke blocks, and corrected right tests in the general formulas remain written. |
| The grouping criterion, all ranks for two-copy groupings, and the interval $17\le R(W_3\otimes(W_3\boxtimes W_3))\le20$, over $\mathbb C$. [Grouping](GROUPED.md) | The grouped-coordinate extension and the two-slice reduction remain written. The incidence count and seven-term witness have separate C entries. |
| Rank intervals for every nine-slot grouping, the two-term elimination criterion, and the grouped-square one-hinge lower bound 6 above border rank 4. [Cube groupings](CUBE_GROUPING.md) | Mode restrictions and the uniform rank argument use the written proofs. Orbit enumeration, the sample Gram blocks, and the upper bounds from published coefficient tables have exact checks. |
| Rational interpolation for arbitrary-degree $W_d$ products, including the stated sufficient finite-field size. Binary-field ranks 9 and 18 for the square and identity-stabilized square, and the cube interval 23–27. [Coefficient fields](FIELDS.md) | The general interpolation, Sylvester dimension reduction, and rank transfer to the identity-stabilized tensor remain written. The binary-field enumeration has a separate C entry. |
| Classification of the complex ranks of a binary quartic or quintic times $W_3$, with equality of ordinary and partially symmetric rank. [Binary quintics](BINARY_QUINTICS.md) | The uniform lower bounds for the two repeated-cubic strata and the generic square-free perturbations are written. The two explicit constructions have independent C checks. |
| Dimension-comparison and substitution bounds on the ancillary tensor families. [Earlier lower bound](LOWER_BOUND.md) · [Method](METHOD.md) | The exact matrix and contraction identities have individual verifiers. The reductions involving arbitrary decompositions remain written. |

The register excludes negative search results. The unresolved general binary-form product and mixed grouped cube are recorded as open cases in their research notes.

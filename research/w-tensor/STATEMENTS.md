# Which tensor ranks does Lean prove?

The 8, 16 and 20 in the main table are ranks of tensors with six, eight and nine independent binary modes. All three equalities hold over every field of characteristic zero. The formula for general binary forms additionally assumes algebraic closure. The definitions and theorem statements below were read at revision `3ce756d`. All Lean names use the namespace `WTensor`.

## Arrays, summands and minima

Fix bases indexed by finite sets $B_m$ for a finite nonempty set of modes $M$. Write $p=(p_m)_{m\in M}$ for a full coordinate. For binary modes label `false` and `true` by 0 and 1. In a degree-$d$ symmetric tensor write $f_j$ for the value of **each** coordinate of Hamming weight $j$. Thus the associated homogeneous polynomial in characteristic zero is $\sum_{j=0}^d\binom dj f_j X^{d-j}Y^j$.

| Lean declaration | Mathematical content |
|---|---|
| `OrdinaryTensor K Basis` | The array $T\colon\prod_m B_m\to K$. In fixed finite bases these entries determine the tensor. The formal type itself also accepts arbitrary index sets. [Source](lean/OrdinaryRank.lean) |
| `HasOrdinaryDecomposition T r` | There exist vectors $v_{s,m}\in K^{B_m}$, one for every pair $(s,m)$, such that $T(p)=\sum_{s=1}^r\prod_m v_{s,m}(p_m)$ for **every** $p$. The choice of vectors precedes the quantifier over coordinates. Vectors at two different modes are independent, even inside the same symmetric block. A scalar weight can be included in one factor. Zero terms permit padding. [Source](lean/OrdinaryRank.lean) |
| `ordinaryRank T`, `OrdinaryRankAtLeast T n` | The first is the infimum of the feasible lengths in $\mathbb N$. The second means every feasible length is at least $n$. `has_coordinate_decomposition` places each entry in its own coordinate-basis term, so the set of lengths is inhabited. `ordinaryRankAtLeast_iff` uses attainment of this minimum. [Source](lean/OrdinaryRank.lean) |
| `BinaryForm`, `BinaryForm.moment`, `BinaryForm.product` | A form consists of $d$ and $(f_0,\ldots,f_d)$. Its functional $L(P)=\sum_{j=0}^d f_j[X^j]P$ returns $f_j$ on $X^j$. A family has one slot $(i,j)$ for each $0\le j<d_i$ and entry $\prod_i f_{i,\operatorname{wt}(p_i)}$. This follows because `bitPower` is $1$ at 0 and $X$ at 1. [Form definitions](lean/BinaryRank.lean) · [Bit convention](lean/BinaryProduct.lean) |
| `BinaryForm.HasPowers F r`, `BinaryForm.symmetricRank F` | $F=\sum_s w_s v_s^{\otimes d}$, with $w_s\in K$, $v_s\in K^2$, as an equality on every binary coordinate. The symmetric rank is the least feasible $r$. A vector with first component zero is allowed. `symmetricRank_attained` supplies a minimizing decomposition under the general theorem's hypotheses. [Source](lean/BinaryRank.lean) |
| `BinaryForm.HasProductPowers fs r`, `BinaryForm.productPowerRank fs` | There exist weights $w_s$ and vectors $v_{s,i}$ such that, on every original coordinate, the product tensor equals $\sum_s w_s\prod_i\prod_{j<d_i}v_{s,i}(p_{i,j})$. The vector repeats within each block and may vary between blocks and terms. One weight serves all coordinates of a term. `productPowerRank` is the infimum of these lengths. `.ordinary` absorbs each weight in one fixed slot. [Source](lean/BinaryAssembly.lean) |
| `BinaryBlock.HasBlockPowers bs r`, `BinaryBlock.blockPowerRank bs` | The same weighted decomposition for a chart with an explicitly labelled slot set of size $2n+\text{passive}+\text{hinges}$ in each block. Its target uses the chart functional on $X^{\operatorname{wt}(p_i)}$. Every labelled slot remains a mode. The top-level theorem on the input forms uses `HasProductPowers`. [Slot definitions](lean/BinaryProduct.lean) · [Predicate](lean/BinaryCyclicRank.lean) |
| `BinaryForm.annihilates`, `.relation`, `.apolarDegree` | A degree-$k$ relation is a nonzero $P=\sum_{h=0}^k p_h X^h$ with $L(PQ)=0$ whenever $\deg Q+k\le d$. For $k\le d$ this is exactly $\sum_{h=0}^k p_h f_{h+j}=0$ for $0\le j\le d-k$, by testing all monomials $Q=X^j$. Homogenizing as $\sum_h p_h U^{k-h}V^h$ accounts for relations with $\deg P<k$, including roots at infinity. The least $k$ is attained (`smallest`), and $1\le k\le\lfloor d/2\rfloor+1$ for a nonzero positive-degree form. [Source](lean/BinaryRank.lean) |

In characteristic zero, applying $\sum_h p_h\partial_X^{k-h}\partial_Y^h$ to the homogeneous polynomial above gives the coefficient at $X^{d-k-j}Y^j$ equal to $\frac{d!}{(d-k)!}\binom{d-k}{j}\sum_h p_h f_{h+j}$. For $k\le d$ the prefactor is nonzero. This identifies the formal moment equations with homogeneous apolarity in the polynomial convention. Over an algebraically closed field, each scalar weight in a single-form decomposition can also be absorbed by taking a $d$th root, so `symmetricRank` agrees with the usual Waring rank.

## Component audit

`wEntry` has values $(0,1,1,0,1,0,0,0)$ on `000` through `111`. Thus each unit entry corresponds to one choice of slot for $e_1$ in $W_3$. `powersW m` multiplies these indicators on successive triples $(i,0),(i,1),(i,2)$. `separatedIW k m` prefixes two independent modes of size $k$ and multiplies by $[a=b]$. The table gives the **entire support**, listing the zero-based integer represented by the coordinate bits from left to right, most significant first. All listed entries equal 1 and all other entries equal 0. [Target definitions](lean/OrdinaryRank.lean)

| Lean target | Entries | Positions with entry 1 |
|---|---:|---|
| `powersW 1` | 8 | 1, 2, 4 |
| `powersW 2` | 64 | 9, 10, 12, 17, 18, 20, 33, 34, 36 |
| `separatedIW 2 2` | 256 | 9, 10, 12, 17, 18, 20, 33, 34, 36, 201, 202, 204, 209, 210, 212, 225, 226, 228 |
| `powersW 3` | 512 | 73, 74, 76, 81, 82, 84, 97, 98, 100, 137, 138, 140, 145, 146, 148, 161, 162, 164, 265, 266, 268, 273, 274, 276, 289, 290, 292 |

These lists follow independently by expanding the three elementary summands of $W_3$, concatenating their bit strings in a tensor product, then prefixing `00` and `11` for the two diagonal terms of $I_2$. From the repository root, `python3 -B research/w-tensor/check_statement_examples.py` compares this elementary expansion with all 840 entries evaluated by Lean. [Checker](check_statement_examples.py) · [Lean evaluation](CheckStatementComponents.lean)

The named equalities `ordinaryRank_WW_eq_8`, `ordinaryRank_I2WW_eq_16` and `ordinaryRank_WWW_eq_20` take precisely the last three target functions. Their lower bounds start with an arbitrary decomposition over any field. Its vectors map coordinatewise into the infinite extension $K(t)$ with their term count preserved. For the matching upper bounds, the formal code transports rational decompositions into any characteristic-zero field. [Lower bounds](lean/FieldExtension.lean) · [Exact equalities](lean/RationalUpper.lean)

## Quantifiers of the general theorem

`BinaryCover.binary_product_equality` assumes a field $K$ with `IsAlgClosed K` and `CharZero K`, a finite nonempty index type $I$ with decidable equality, and a family $F_i$ satisfying $d_i>0$ and $F_i.\mathrm{entry}\ne0$ for each $i$. The last condition means at least one entry of **each form** is nonzero. Repeated forms are allowed. Any finite mathematical index set admits the equality test used here. The caller gives only the form entries and these hypotheses. The proof constructs the charts, parameters and common weights. [Theorem and construction](lean/BinaryAssembly.lean)

Set $c_i$ equal to the least apolar degree and $r_i$ equal to the symmetric rank. Define

$$
N=\prod_i c_i+\sum_i (r_i-c_i)\prod_{j\ne i}c_j.
$$

Lean uses natural-number subtraction. To see $r_i\ge c_i$ directly, take a minimizing power decomposition. The product of $r_i$ homogeneous linear polynomials, one vanishing at each summand's projective point, annihilates the form. A zero summand can be dropped. When $r_i>d_i$, the apolar-degree bound in the table already gives the inequality. Thus the differences have their ordinary integer meaning.

The conclusion is the conjunction `HasProductPowers fs N`, `ordinaryRank (BinaryForm.product fs) = N` and `productPowerRank fs = N`. The first gives actual common weights and vectors. The second excludes **all** shorter decompositions with independent vectors. The last identifies the minimum under repeated vectors. The finite nonempty family and positive degree provide at least one mode in which to place each scalar weight. [Formal statement](lean/BinaryAssembly.lean) · [Ordinary lower bound](lean/BinaryRank.lean)

### Three concrete substitutions over $\mathbb C$

| Family | Weights with entry 1, all other entries 0 | $(c_i,r_i)$ | $N$ |
|---|---|---|---:|
| $W_3$ | weight 1 in degree 3 | $(2,3)$ | $2+(3-2)=3$ |
| $W_3\otimes W_3$ | weight 1 in each degree-3 block | $(2,3),(2,3)$ | $4+2+2=8$ |
| $D_{4,2}$ | weight 2 in degree 4 | $(3,3)$ | $3+(3-3)=3$ |

For $W_3$, the degree-one catalecticant has independent columns. In degree two its kernel is spanned by the homogeneous polynomial $V^2$. Two distinct projective power summands would give a relation with two distinct roots. Proportional summands combine into one. Three powers suffice by the identity $3X^2Y=((X+Y)^3-(X-Y)^3)/2-Y^3$ for the associated cubic. For $D_{4,2}$ the degree-two catalecticant is the invertible three-by-three reversal matrix, and in degree three the kernel is nonzero. A three-power decomposition assigns the vectors $(1,\zeta^j)$ weights $\zeta^{-2j}/3$, $0\le j<3$, for a primitive cube root $\zeta$. Summing at weight $h\in\{0,\ldots,4\}$ gives $[h=2]$. The fields, degrees and nonzero entries in these three examples satisfy every hypothesis of the general equality.

The declarations `WTensor.StatementExamples.single_w`, `square_w` and `dicke_four_two` apply `binary_product_equality` to those entry arrays. Lean proves the intrinsic $c_i$ from the Dicke apolar chart, identifies the single-form $r_i$ with the previously proved one-block Dicke rank by reindexing the same power decompositions, and evaluates the formula. The file also checks the cubic entry function against `powersW` and the quartic against the weight-two indicator. Run `lake env lean research/w-tensor/lean/StatementExamples.lean` after `lake build`. Each of the three declarations prints `[propext, Classical.choice, Quot.sound]`. The component checker also computes the low-degree catalecticants and verifies the three-node root-of-unity filters with exact arithmetic. [Lean applications](lean/StatementExamples.lean) · [Independent finite checks](check_statement_examples.py)

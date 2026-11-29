# Claims and verification

**L** means that the pinned Lean kernel checked the stated result. **C** means that the specified independent certificate or finite computation is reproducible. **P** denotes a written proof. Timings are wall-clock seconds with Python 3.12.14 and a warm Lean dependency cache on the development machine. All commands below are relative to the repository root. [Reproduction and setup](../../README.md)

The [statement audit](STATEMENTS.md) spells out the mathematical definitions, the fields in each theorem, the nonzero coordinates and the three test cases. The [lower-bound rederivation](LOWER_RECHECK.md) traces the argument from an arbitrary exact decomposition. The [cold build record](BUILD.md) includes the [142 kernel axiom reports](AXIOMS.txt).

## L · Ordinary and partially symmetric ranks of arbitrary binary products

For every finite nonempty family of nonzero binary forms of positive degrees over an algebraically closed field of characteristic zero, the ordinary and partially symmetric ranks both equal
\[
  \prod_i c_i+\sum_i(r_i-c_i)\prod_{j\ne i}c_j.
\]
Here $c_i$ is the least homogeneous apolar degree and $r_i$ is the single-form symmetric rank. The kernel also proves attainment with one weight per summand and one binary vector per block in that summand. The theorem starts with the original input entries. `WTensor.BinaryForm.HasProductPowers` specifies the partially symmetric decomposition. `WTensor.ordinaryRank` permits independent vectors in every original slot.

```text
'WTensor.BinaryCover.binary_product_equality' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`WTensor.BinaryCover.source_affine_nodes`, `WTensor.BinaryCover.polynomial_box_rule`, `WTensor.BinaryCover.source_product_powers` and `WTensor.BinaryForm.gap_alternative` print the same axioms. Reproduce with `lake build BinaryAssembly` or `./verify-w-tensor`. [Formal equality](lean/BinaryAssembly.lean) · [Degree proof and exceptional cases](BINARY_FIBER_POINTS.md)

## L · Degree at infinity for source pencils

For every field, every list of source pencils, every nonzero cut parameter and every monomial in the closed input degree box, the observed adjugate numerator has degree strictly smaller than the determinant of multiplication by the cut. Over an algebraically closed field of characteristic zero, a single set of weights on a generic split cut recovers all the source moments simultaneously. Repeated pencils and the boundary exponents are included. At the top corner the next coefficient equals the negative of the determinant leading coefficient times the middle moment divided by the nonzero cut parameter. The `WTensor.BinaryCover` theorems `adjugate_response`, `source_numerator_degree`, `source_weights` and `corner_coefficient` each print `[propext, Classical.choice, Quot.sound]`. Reproduce with `lake build BinaryDegree`. [Proof](lean/BinaryDegree.lean)

## L · Binary-product upper bounds and their scope

Over an algebraically closed field of characteristic zero, for any positive $c$ and any $m≥1$, take all $m$ covers $z_i^c=t$. If $L_i(0)≠0$ and $\deg L_i≤δ_i$, the final equation $t\prod z_i^{δ_i}+a\prod L_i(z_i)=0$ has exactly $(c+\sum_i δ_i)c^{m-1}$ distinct ordered solutions for all parameters outside a finite set. The same parameter works on every sheet, including when the polynomials repeat or have multiple roots. The proof constructs the entire set of solutions. `WTensor.BinaryCover.repeated_cyclic_points`, `WTensor.BinaryCover.simultaneous_sheet_roots` and `WTensor.BinaryBlock.cofinite_separable_pencil` each print `[propext, Classical.choice, Quot.sound]`. [Lean proof](lean/BinarySheets.lean)

For $L_i=1$ a single weight per node reproduces every coefficient through degrees $2(c-1)+δ_i$ with target weight $c-1$ in each block. No choice depends on the coordinate being verified. `WTensor.BinaryCover.repeated_monomial_weights`, `WTensor.BinaryCover.character_congruences` and `WTensor.BinaryCover.no_alias` each print `[propext, Classical.choice, Quot.sound]`. [Weight identity](lean/BinaryCharacters.lean)

For $m≥1$, $n≥1$, and $δ_i≥0$, the product of the degree-$2n+δ_i$ Dicke tensors of weight $n$ has ordinary and partially symmetric rank $(n+1+\sum_iδ_i)(n+1)^{m-1}$. The result is over every algebraically closed field of characteristic zero, with all original modes separate. `WTensor.BinaryBlock.repeated_dicke_rank` also gives attainment in the explicit predicate `HasBlockPowers`. Its axiom report is `[propext, Classical.choice, Quot.sound]`. [Rank definitions and equality](lean/BinaryCyclicRank.lean)

The product of two binary forms of degrees $2n+δ_i$ with arbitrary coefficients through weight $n$, nonzero weight-$n$ entries, and higher entries zero has ordinary and partially symmetric ranks $(n+1)(n+1+δ_1+δ_2)$ when $n≥1$ and both $δ_i≥n$. The weights are derived from the original input jets, including repeated forms, over every algebraically closed characteristic-zero field. `WTensor.BinaryBlock.jet_pair_rank`, `WTensor.BinaryCover.jet_pair_weights`, `WTensor.BinaryCover.jet_sheet_rule`, `WTensor.BinaryCover.sheet_quotient_coeff` and `WTensor.BinaryCover.diagonal_average` each print `[propext, Classical.choice, Quot.sound]`. [Construction and proof](BINARY_FIBER_POINTS.md)

For general coprime input pencils, the affine fiber product over the base line is reduced. The graph of $yE=x$ over a reduced ring with $(x,y)=(1)$ is the localization at $y$ and its further localizations are reduced. `WTensor.BinaryCover.grid_detects`, `pencilOf_goodTimes`, `coordinateRing_reduced`, `graphEquivAway` and `graph_localization_reduced` (all in that namespace) print `[propext, Classical.choice, Quot.sound]`. The closed-fiber result for normalized basepoint-free charts is stated below. [Lean](lean/BinaryReduced.lean)

For arbitrary univariate pencils in characteristic zero, outside a finite exceptional set every solution on simple sheets with nonzero denominator is transverse to the final cut. Repeated pencils and coincident branch values are permitted. The theorem excludes stationary points by differentiating over finite extensions of the rational parameter field and eliminating the critical incidence. For a finite reduced algebra over an algebraically closed field, the dimension counts distinct evaluations. An invertible specialized matrix annihilating the generator differences at each point suffices for reducedness. The respective `WTensor.BinaryCover` theorems `parameter_derivation`, `generic_transverse`, `finite_extension_eliminant`, `no_points_off_eliminant`, `cofinite_transverse`, `reduced_of_point_matrices` and `split_reduced_algebra` print `[propext, Classical.choice, Quot.sound]`. [Transversality](lean/BinaryCritical.lean) · [Point counting](lean/BinaryPointCount.lean)

For any finite list of normalized coprime pencils in characteristic zero over an algebraically closed field, assume the numerator and the chosen denominator have no common zero on the affine fiber product. For all but finitely many cut parameters the **actual finite fiber algebra** is isomorphic over the ground field to its $N$-fold product, with $N=\prod c_i+\sum_i δ_i\prod_{j\ne i}c_j$. Thus its length counts distinct full points even when several have the same base time. The pole-choice lemma finds pole locations avoiding common zeros from $\gcd(g_i,L_i)=1$ and nonzero $q_i,L_i$. For pencils derived from binary-form coefficients, the degree theorem proves the common-weight rule. The `WTensor.BinaryCover` theorems `good_base_times`, `avoid_base_times`, `choose_poles`, `reduced_transverse_cut`, `cofinite_split_cut`, `presentation_image` and `normalized_cut_points` print `[propext, Classical.choice, Quot.sound]`. [Normalized cut theorem](lean/BinaryPresentation.lean) · [Pole choice](lean/BinaryCut.lean)

The splitting yields an injection of $N$ **ordered tuples without the base coordinate** for a nonempty normalized list. A common weight for all tested coefficients exists exactly when every linear relation among tests in the split algebra annihilates the target. One finite sufficient test takes the polynomial adjugate of multiplication by the cut. Reduce each observed numerator modulo its determinant, then compare the constant terms with the input times the denominator at zero. The determinant may have repeated roots. For apolar data the local moment row through weight $2n$ stays constant over the polynomial base. Over the rational function field, a matrix regular at infinity shifted by a nonzero multiple of $t$ has strictly proper response to any bounded forcing. The `WTensor.BinaryCover` theorems `normalized_distinct_tuples`, `split_separates`, `common_weights_iff`, `weights_of_adjugate`, `constant_pencil_moments`, `stable_apolar_row`, `proper_response`, `zero_polynomial_response` and `regular_fraction` print `[propext, Classical.choice, Quot.sound]`. [Adjugate test](lean/BinaryAdjugate.lean) · [Stable rows](lean/BinaryStableMoments.lean)

For every nonempty list of affine blocks with monic $g_i$, $\deg q_i<\deg g_i$, $q_i(0)\ne0$, $L_i\ne0$ of degree at most $δ_i$, and $g_i$ coprime to both $q_i,L_i$, Lean chooses the poles from the input, translates coordinates, and produces $N$ distinct ordered solutions in the **original** coordinates for all but finitely many cut parameters. No basepoint test is left as an input hypothesis. In the generic algebra, bounded inverse-coordinate multiplication and bounded middle-power row and column imply strict properness throughout the full exponent box. `WTensor.BinaryCover.pencil_family_points` and `WTensor.BinaryCover.degree_box_response` print `[propext, Classical.choice, Quot.sound]`. [Pole selection and transport](lean/BinaryRecenter.lean) · [Degree bound](lean/BinaryBox.lean)

Starting with the original coefficient list of any nonzero binary form of positive degree, Lean constructs a translated pencil with numerator $L=1$, degree data, and a coordinate change recovering any original test. For the product algebra of any finite list, the central determinant is one, the constant term of each adjugate numerator recovers the input moment, and the observed row multiplied by the middle power is constant. Multiplication by each inverse coordinate is regular at infinity in the **actual** generic product algebra. One weight per point, obtained by applying the remainder functional to a lift of its idempotent, represents that functional on every element simultaneously. For the source list, the degree theorem proves the hypothesis of the adjugate test throughout the closed input box. [Source construction](lean/BinaryInputPencil.lean) · [Product rule](lean/BinaryInputProduct.lean) · [Proof scope and sample](BINARY_FIBER_POINTS.md)

Each of the following names, prefixed by `WTensor.BinaryCover.`, printed `[propext, Classical.choice, Quot.sound]`: `input_pencil`, `InputPencil.original_test`, `InputPencil.stable`, `InputPencil.at_zero`, `numerator_one_cut`, `generic_left_matrix`, `generic_inverse`, `pencil_inverse_regular`, `original_product_at_zero`, `constant_product_middle`, `source_inverse_regular`, `source_det_at_zero`, `adjugate_idempotent_weights`, `source_product_rule`, `source_numerator_at_zero`, and `source_weights_of_degree`. Reproduce these results with `lake build BinaryInputProduct` or run `./verify-w-tensor` for the full register.

## L · Ordinary rank

Let `Basis m` be the finite coordinate set for mode `m`. A tensor is a function `((m : Mode) → Basis m) → K`. Its ordinary rank is the least natural number `r` satisfying this Lean predicate.

```lean
∃ factor : Fin r → ∀ m, Basis m → K,
  ∀ p, T p = ∑ s, ∏ m, factor s m (p m)
```

The definitions `WTensor.OrdinaryTensor`, `WTensor.HasOrdinaryDecomposition`, and `WTensor.ordinaryRank` are in [OrdinaryRank.lean](lean/OrdinaryRank.lean). `WTensor.has_coordinate_decomposition` proves existence of the minimum for every nonempty finite mode set with finite bases. `WTensor.ordinaryRankAtLeast_iff` identifies a bound on the minimum with a bound on the length of every such decomposition. The $W_3$ products have $3m$ independent binary coordinates. The $I_2$ products add two independent binary coordinates and take the product with their Kronecker delta.

| Claim | Modes | Field | Lean theorem in namespace `WTensor` |
|---|---:|---|---|
| $R(F_{a,b}\otimes W_3)\ge16$ for every $a,b$, where octic entries by weight are $(a,1,0,0,0,0,0,1,b)$ | 11 | Any field | `ordinaryRank_octic_W_ge_16` (specialization `ordinaryRank_octic_opposite_W_ge_16`) |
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
lake env lean research/w-tensor/lean/OcticRestriction.lean
lake env lean research/w-tensor/lean/RationalUpper.lean
```

The kernel reports the following axioms.

```text
'WTensor.ordinaryRank_octic_W_ge_16' depends on axioms: [propext, Classical.choice, Quot.sound]
'WTensor.ordinaryRank_octic_opposite_W_ge_16' depends on axioms: [propext, Classical.choice, Quot.sound]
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

The separate [octic restriction](lean/OcticRestriction.lean) splits each eleven-mode atom by its first flag. The two resulting eight-mode pieces have identical right Gram rows, so the Gram matrix still factors through the original number of atoms. Together with the C upper table this gives ordinary and partially symmetric rank 16 on the entire complex parameter plane.

### Auxiliary Lean checks

These files check the local terms of Chen–Friedland's contraction and the earlier determinant calculation. The full transfer by Lemma 15 is written in [CONTRACTIONS.md](CONTRACTIONS.md). The exact ordinary-rank conclusions above use the polynomial proof in the Lean package.

```sh
lake env lean research/w-tensor/Contraction.lean
lake env lean research/w-tensor/Specialization.lean
```

```text
'WTensor.contraction_coordinates' depends on axioms: [propext]
'WTensor.contraction_det' depends on axioms: [propext]
'WTensor.cofactor_kills' does not depend on any axioms
'WTensor.cofactor_det_ne_zero' depends on axioms: [propext]
'WTensor.contract_cons_of_killed' depends on axioms: [Quot.sound]
'WTensor.comparison_bound' depends on axioms: [propext, Quot.sound]
'WTensor.determinant_nonzero_before_specialization' depends on axioms: [propext]
'WTensor.specialized_u_extra_det' depends on axioms: [propext, Quot.sound]
```

### L · Lower bound for arbitrary binary forms

For a finite nonempty family of nonzero binary forms of positive degrees over an algebraically closed field of characteristic zero, write $c_i$ for the least nonzero homogeneous apolar relation degree and $r_i$ for the single-form symmetric rank. The ordinary product rank with all modes separate is at least $\prod_i c_i+\sum_i(r_i-c_i)\prod_{j\ne i}c_j$. The input consists of the original binary coefficient lists. The theorem constructs the chart, row tests and a common parameter for each arbitrary decomposition. The minimum defining each $r_i$ is attained, including forms whose decomposition uses a point at infinity. The matching upper bound is proved by the source-pencil construction in [BinaryAssembly.lean](lean/BinaryAssembly.lean). The alternative residue proof in [BINARY_EQUALITY.md](BINARY_EQUALITY.md) has level P. [Intrinsic theorem and definitions](lean/BinaryRank.lean) · [Gram proof](BINARY_GRAM.md)

Reproduce with `lake build BinaryRank` and `./verify-w-tensor`. The proof includes the following kernel reports.

```text
'WTensor.HingeTests.common_parameters' depends on axioms: [propext, Classical.choice, Quot.sound]
'WTensor.HingeTests.block_gram_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'WTensor.HingeTests.atom_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
'WTensor.BinaryBlock.separated_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
'WTensor.BinaryBlock.binary_product_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
'WTensor.BinaryBlock.ApolarChart.hankel_det' depends on axioms: [propext, Classical.choice, Quot.sound]
'WTensor.BinaryBlock.ordinaryRank_binary_product_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
'WTensor.BinaryBlock.ApolarChart.complementary_nodes' depends on axioms: [propext, Classical.choice, Quot.sound]
'WTensor.BinaryBlock.nodes_of_separable_apolar' depends on axioms: [propext, Classical.choice, Quot.sound]
'WTensor.BinaryForm.symmetricRank_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'WTensor.BinaryForm.exists_normal' depends on axioms: [propext, Classical.choice, Quot.sound]
'WTensor.BinaryForm.ordinaryRank_product_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### L · Coordinate algebra and degree of the projected norm

For separate monic point equations $z_i^{c_i}=\sum_{j<c_i}a_{ij}(t)z_i^j$ with affine coefficients and $\deg_t a_{i0}=1$, take a numerator $L_i$ of degree at most $\delta_i$ and pole factor $z_i^{\delta_i}$. For every nonzero scalar $e$, the determinant of multiplication by $\prod_i L_i-e t\prod_i z_i^{\delta_i}$ on the monomial-coordinate module has degree $N=C+\sum_i\delta_i C/c_i$. Here $C=\prod_i c_i$. The quotient by the final equation in the tensor product of the monic polynomial algebras has dimension $N$ over the ground field, even when it contains nilpotents. The chart lemma puts a coprime point pencil in this form while avoiding a prescribed finite set of base values. The later modules [BinaryPresentation.lean](lean/BinaryPresentation.lean) and [BinaryDegree.lean](lean/BinaryDegree.lean) prove distinct points for the normalized cuts and common weights for the pencils of the source forms, respectively. Reproduce with `lake build BinaryPencilChart` or `./verify-w-tensor`. [Coordinate ring](lean/BinaryFiberAlgebra.lean) · [Degree calculation and limits](BINARY_COVER.md)

```text
'WTensor.BinaryCover.NormData.eliminant_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'WTensor.BinaryCover.shift_clear' depends on axioms: [propext, Classical.choice, Quot.sound]
'WTensor.BinaryCover.projected_norm_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'WTensor.BinaryCover.polynomial_cokernel_dimension' depends on axioms: [propext, Classical.choice, Quot.sound]
'WTensor.BinaryCover.pencil_cokernel_dimension' depends on axioms: [propext, Classical.choice, Quot.sound]
'WTensor.BinaryCover.algebra_fiber_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'WTensor.BinaryCover.fiber_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'WTensor.BinaryCover.pencilOf_equation' depends on axioms: [propext, Classical.choice, Quot.sound]
'WTensor.BinaryCover.point_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### General binary-form proof steps

After `lake build`, run `lake env lean research/w-tensor/lean/BinaryQuadrature.lean` and `lake env lean research/w-tensor/lean/BinaryHankel.lean`. The kernel checks the following individual statements. For the common-parameter statement the input includes cleared Bézout certificates for generic separability. The algebraic curve construction supplying good fibers and the resulting general rank equality have separate P entries. [Quadrature](lean/BinaryQuadrature.lean) · [Finite Hankel recurrences and first derivatives](lean/BinaryHankel.lean) · [Use in the argument](QUADRATURE.md)

```text
'WTensor.minimal_recurrence_hankel' depends on axioms: [propext, Classical.choice, Quot.sound]
'WTensor.hankel_slices_from_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound]
'WTensor.first_jet_remainder' depends on axioms: [propext, Classical.choice, Quot.sound]
'WTensor.repeated_root_hinge_pairing' depends on axioms: [propext, Classical.choice, Quot.sound]
'WTensor.simple_product_fiber' depends on axioms: [propext, Classical.choice, Quot.sound]
'WTensor.decomposition_of_fiber_residues' depends on axioms: [propext, Classical.choice, Quot.sound]
'WTensor.proper_fraction_at_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'WTensor.distinct_hinge_minors' depends on axioms: [propext, Classical.choice, Quot.sound]
'WTensor.common_simple_fibers' depends on axioms: [propext, Classical.choice, Quot.sound]
'WTensor.kernel_of_full_contraction' depends on axioms: [propext, Classical.choice, Quot.sound]
'WTensor.fiberCoefficient_detects' depends on axioms: [propext, Classical.choice, Quot.sound]
'WTensor.fiberCoefficient_map' depends on axioms: [propext, Classical.choice, Quot.sound]
'WTensor.fiberCoefficient_nodes' depends on axioms: [propext, Classical.choice, Quot.sound]
'WTensor.ordinaryDecomposition_groupMap' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## C · Independent exact computations

| Checked claim | Command | Time |
|---|---|---:|
| Two identical sextics with weight entries $(3,2,1,0,0,0,0)$ have a 21-term algebraic table. All 4,096 entries, simple nodes, and Gram block ranks $(9,3,3,3,3)$ are checked by rational matrices. [Certificate](certificates/cyclic_sextics.json) | `python3 -B research/w-tensor/check_cyclic_sextics.py` | 0.18 s |
| Two pairs of affine pencils give identical determinant and resultant polynomials. Degrees 13 and 8 correspond to 13 and 6 distinct base values respectively. A single-pencil fiber has length 2 at both tested parameters and has just one geometric point at the critical parameter. | `python3 -B research/w-tensor/check_binary_cover.py` | 0.50 s |
| For a degree $(6,5,2)$ product with 13 separated modes, an 84-term nonsymmetric rational decomposition yields one common Gram matrix with block ranks $(18,6,6,6)$. All 8,192 coordinates and all off-diagonal entries are checked. | `python3 -B research/w-tensor/check_binary_gram.py` | 0.12 s |
| Normalized input pencils have strict numerator degrees on all 51 monomials in five controls. Bordered determinants also check the top-corner coefficient. | `python3 -B research/w-tensor/check_source_degree.py` | 1.50 s |
| The affine quadrature checker derives Jacobian weights and certifies the separate cubic cube (20 tuples) and two identical-octic tables (32 tuples each) by all 64 or 81 block-weight classes. | `python3 -B research/w-tensor/check_quadrature.py` | 0.58 s |
| Two disjoint 32-term tables for the product of identical octics each cover 65,536 entries over 20 projected parameter values. The first gives exact Gram block ranks $(16,4,4,4,4)$. The two specified catalecticants have the recorded ideal kernels. [Input](certificates/repeated_octic.py) | `python3 -B research/w-tensor/check_repeated_fibers.py` | 0.92 s |
| The separate-mode 8-, 16-, and 20-term rational tables reproduce every one of the 64, 256 and 512 coordinates | `python3 -B research/w-tensor/check_upper_certificates.py` | 0.12 s |
| The binary-field candidate coverage consists of all 97,155 three-dimensional and 200,787 four-dimensional subspaces, reduced to 158 eligible left spaces. The minima over their free assignments all equal 9. | Build and run the RREF checker below | 1.54 s build + 0.40 s check |
| The concrete quintics $W_5+e_1^{\otimes5}$ and $D_{5,2}+e_0^{\otimes5}$ times $W_3$ each have an 11-term construction and exact sample Gram block ranks $(6,2,3)$. | `python3 -B research/w-tensor/check_binary_quintic.py` | 1.53 s |
| The degree-seven and degree-eight two-double-root products with $W_3$ admit exact 14- and 16-term tables. Their sample Gram block ranks are $(8,2,4)$ and $(8,2,2,4)$. | `python3 -B research/w-tensor/check_binary_forms.py` | 11.33 s |
| For every complex $a,b$, the normalized two-double-root octic $(a,1,0,0,0,0,0,1,b)$ times $W_3$ has the 16-term table (3). All 36 weight classes (2,048 entries) and the nonvanishing discriminant coefficient covering all parameter values are polynomial identities. Two triple-root tables have 17 and 40 terms (2,048 and 16,384 entries). A pair of octics of different multiplicity types has a 34-term table (65,536 entries). Three sample Gram matrices have ranks 16, 17 and 34. [Tables and proof](BINARY_EQUALITY.md) | `python3 -B research/w-tensor/check_binary_residue.py` | 20.17 s |
| All 203 labelled partitions of two $W_3$ copies have the stated incidence counts. The grouped-square control is a seven-term decomposition checked on all 64 coordinates. | `python3 -B research/w-tensor/check_grouped.py` | 0.04 s |
| All 21,147 nine-slot partitions lie in 162 orbits and compress to 70 types. The incidence checks identify 48 types admitting the direct moment coloring. | `python3 -B research/w-tensor/check_cube_grouping.py` | 0.08 s |
| Rank-one upper decompositions for all 70 compressed nine-slot types recover all 15,773 entries. | `python3 -B research/w-tensor/check_cube_grouping_upper.py` | 1.70 s |
| The recorded mixed-root quintic and cubic have an 11-node common-weight decomposition over $\overline{\mathbb Q}$. All 256 coefficients, 24 proper rational functions, and Gram block ranks $(6,2,3)$ agree. [Coefficient table](certificates/binary_response.json) | `python3 -B research/w-tensor/check_binary_response.py` | 0.79 s |
| The literature's 16-term upper bound for the three-mode Kronecker cube is verified on all 512 entries over $\mathbb Q(i)$. | `python3 -B research/w-tensor/check_kronecker_cube.py` | 0.56 s |
| The six upper tables over $\mathbb F_3$ and $\mathbb F_4$ reproduce all coefficients. Together with L lower bounds these give ranks 8 and 16 over both fields, rank 20 for the $\mathbb F_4$ cube, and 20–21 for the $\mathbb F_3$ cube. | `python3 -B research/w-tensor/check_finite_upper.py` | 0.06 s |
| Finite direction-table counts (971 tables and 79 excluded by the recorded support checks) | `python3 -B research/w-tensor/count_directions.py` and `python3 -B research/w-tensor/check_zero_supports.py` | 0.48 s and 0.70 s |
| Binary-field four-mode $D_{4,2}$ admits a five-term decomposition and no combination of at most four distinct nonzero pure terms | `python3 -B research/w-tensor/field_and_koszul_audit.py` | 0.41 s |
| The sampled Dicke identities and exact cyclotomic decompositions in four, seven, and eight modes | `python3 -B research/w-tensor/dicke_audit.py` | 2.36 s |
| The specified Koszul tests have rank 12 and the split-path matrix has rank 8 | `python3 -B research/w-tensor/check_mm_w_koszul.py` | 0.36 s |

```sh
c++ -O3 -std=c++20 -Wall -Wextra -Werror research/w-tensor/check_f2_pair_certificate.cc -o /tmp/w2-f2-check
/tmp/w2-f2-check research/w-tensor/certificates/f2_pair_spans.txt
```

The [rational table](certificates/rational_upper.json) and [binary-field minima](certificates/f2_pair_spans.txt) are plain text. The checker for the latter enumerates reduced row echelon bases and compares the count in each dimension to the Gaussian binomial coefficient. The choice of dimensions and the ordinary-rank conclusions for $\mathbb F_2$ use the written reductions below.

## P · Written proofs

| Claim and scope | Reason this remains P |
|---|---|
| The [common-parameter quadrature lemma](QUADRATURE.md) with coprime binary inputs, including repeated covers and shared critical values, produces the stated number of distinct tuples with one set of weights for all coefficients. | The degree of the map on the normalization and the multivariate specialization argument are written. Core algebraic identities are L and the listed tables are C. |
| For binary forms in the range of Question 7.4 of Ballico et al., the product has a unique minimum cactus scheme. Minimum reduced supports of arbitrary decomposable binary forms on the Segre–Veronese are unique precisely under the stated criterion. [Schemes and supports](BINARY_SUPPORTS.md) | The kernel argument for sections on arbitrary finite schemes and the general count of disjoint optimal reduced supports are written. Only the linear-algebra implication is L and the two example kernels are C. |
| Formula for separate-mode $I_k$ times arbitrary-degree $W_{d_i}$, and the general Dicke formula, with complex partially symmetric equality. [W formula](EXACT_RANK.md) · [Dicke formula](DICKE.md) | The cubic cases are L. The general binary-product equality is L. The full identity-factor theorem and its Dicke parameter specialization are written. |
| The grouping criterion, all ranks for two-copy groupings, and the interval $17\le R(W_3\otimes(W_3\boxtimes W_3))\le20$, over $\mathbb C$. [Grouping](GROUPED.md) | The grouped-coordinate extension and the two-slice reduction remain written. The incidence count and seven-term witness have separate C entries. |
| Rank intervals for every nine-slot grouping, the two-term elimination criterion, and the grouped-square one-hinge lower bound 6 above border rank 4. [Cube groupings](CUBE_GROUPING.md) | Mode restrictions and the uniform rank argument use the written proofs. Orbit enumeration, the sample Gram blocks, and the upper bounds from published coefficient tables have exact checks. |
| Rational interpolation for arbitrary-degree $W_d$ products, including the stated sufficient finite-field size. Binary-field ranks 9 and 18 for the square and identity-stabilized square, and the cube interval 23–27. [Coefficient fields](FIELDS.md) | The general interpolation, Sylvester dimension reduction, and rank transfer to the identity-stabilized tensor remain written. The binary-field enumeration has a separate C entry. |
| Classification of the complex ranks of a binary quartic or quintic times $W_3$, with equality of ordinary and partially symmetric rank. [Binary quintics](BINARY_QUINTICS.md) | The intrinsic equality is L. Identifying each stratum's parameters uses written arguments. The two explicit constructions have independent C checks. |
| The earlier construction under the linear pencil condition, including the one-hinge criterion. [Binary forms](BINARY_FORMS.md) | The lower bound and all Gram blocks are L. The general upper constructions under the pencil hypothesis are written. The septic rank 14 and octic rank 16 use separately checked upper tables and sample Gram matrices. |
| A repeated minimal apolar relation with $d_i+2-2c_i>c_i$ obstructs the earlier linear pencil construction. [Obstruction](BINARY_EQUALITY.md) | The obstruction and the alternative residue proof are written. The intrinsic rank equality has a separate L entry above. |
| Dimension-comparison and substitution bounds on the ancillary tensor families. [Earlier lower bound](LOWER_BOUND.md) · [Method](METHOD.md) | The exact matrix and contraction identities have individual verifiers. The reductions involving arbitrary decompositions remain written. |
| The two-direction and small multi-direction restrictions, exclusion of the unique three-by-four support, and the first two comparison rungs. [Directions](archive/DIRECTIONS.md) · [Zero supports](archive/ZERO_SUPPORTS.md) · [Matrix functionals](archive/MATRIX_FUNCTIONALS.md) | The geometric reductions and exceptional configurations are written. The main rank exclusions also follow from the L theorem. |
| Dichotomy of real and complex ranks for $D_{4,2}$, perturbations of $D_{5,2}$, and a family of inequivalent minimal square decompositions. [Dicke](DICKE.md) · [Method](METHOD.md) | The arguments apply to continuous families. The checks cover the listed explicit examples. |

The register excludes negative search results. The mixed grouped cube remains open in its research note. The binary-product equality is L under its stated field and input hypotheses.

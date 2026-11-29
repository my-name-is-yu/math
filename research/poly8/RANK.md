# General rank of small binary polynomial products

For the complete six-term proof, start at [Exact rank 17](#exact-rank-17). The seven-term proof ends with the [pair-sum exclusion](#excluding-twenty-products-by-pair-sums). The [independent replay](independent/README.md) rebuilds both exclusions from the public numerical data.

For full multiplication `Pₙ`, let `H` be spanned by the `2n−1` matrices
`Hₖ[i,j] = [i+j=k]`. A rank-one product family works precisely when its span
contains `H`. For `P₆`, the ambient dimension is 36, `dim H=11`, and there
are `63²=3,969` nonzero rank-one matrices. They occupy 3,765 nonzero quotient
classes in the chosen projection. Selecting five classes by raw subsets would
test up to 6,287,669,304,191,253 subsets before rank and occupancy tests.
A 200,000-leaf pilot took 0.129 s. Direct extrapolation of that upper count
at the pilot rate exceeds a century of one-core time. Search below uses
structural conditions and bounded jobs.

## Small-case check and residual codes

A rank-`r` decomposition induces the binary linear code
`a ↦ (uₛ(a))ₛ`. The map is injective because multiplication by every nonzero
`a` is injective. The number of terms surviving any nonzero `a` is at least
the rank of the resulting linear map, which for equal input lengths is `n`.
The same argument holds on the right and for multiplication in a field.
Padding with zero coordinates is valid for this lower-bound argument.

For a binary linear code `[l,k,d]` of actual minimum distance `d`, puncture
the support of a minimum word. The kernel consists of 0 and that word. Each
surviving coset has a representative with at most floor(`d/2`) ones on the
punctured positions, so the residual has parameters
`[l−d,k−1,≥ceil(d/2)]`. At `[12,5,≥5]` the case `d≥6` would give, after
zero padding if necessary, a `[6,4,≥3]` code, in which disjoint radius-one
balls would require `7·16>64` words. Thus `d=5`. The residual is
`[7,4,≥3]`; any parity check has all seven distinct nonzero 3-bit columns.
Up to column permutation it is the residual used in `verify_rank5.py`. Fix
the minimum word `11111 0000000`, lift each of the four prescribed residual
basis words, and add the minimum word to make position five zero if necessary.
The 16 remaining bits are free. The independent checker excludes all
65,536 lifts, so the tensor rank of `P₅` is at least 13. The 225-coefficient
[construction](fixtures/p5-r13.txt) attains it.

For `[16,6,≥7]`, the same puncturing gives `[9,5,≥4]` after padding.
Its 4-bit parity-check columns would form a nine-element subset of
`F₂⁴ \ {0}` with no three distinct elements summing to zero. Such a set
and its translate by any member are disjoint, so it has at most eight
elements. `minimum_word_cases.py` independently checks all 5,005 sets of
nine columns. Therefore a rank-16 `P₆` algorithm has a weight-six word on
each side. For such an input polynomial `a`, the six output vectors of the
six surviving products span the six-dimensional space `a·F₂[x]_{<6}`.
They lie in that space individually and form a basis.

## SAT encodings and division into cases

The general coefficient encoding `bilinear_sat.py` uses all 396 equations
independently in the left, right, and output variables of each term. The
following steps give the coverage argument.

1. In a coefficient table of minimum rank the product matrices are linearly
   independent. If there are fewer than the budget, a rank-one basis for its
   span can be padded independently up to the budget. The three rank-one
   points in `H` are the products of evaluation at `0,1,∞`. Any rank-one
   basis spanning `H` can be changed to contain them by basis exchange.
   All three remain in the pool after the symmetries below. Reorder the other
   products lexicographically. The coefficient identities determine the
   corresponding output forms using the new basis.
2. Restricting one input to each of the three kernels of evaluation
   multiplies an `(n−1)`-term polynomial by the corresponding degree-one
   homogeneous factor. The nine ordered pairs of these hyperplanes therefore
   carry `Pₙ₋₁` after multiplication by the two factors. For `P₆` at most
   three products can vanish under each such restriction. The code distance
   and the intersection of the supports of any two nonzero inputs are further
   necessary conditions. A product surviving a rectangular restriction is
   counted once.
3. For a monic polynomial `f` of degree at most six, reduce all output
   vectors modulo `f`. Both inputs surject onto the quotient and so the
   number of nonzero output vectors is at least its rank. The option
   `--modular` uses the Alder–Strassen bound `2 deg f − t` (`t` distinct
   irreducible factors), the binary Griesmer bound for fields, the code
   obstruction above for degree five fields, and the published rank11 for
   `F₂[x]/(x⁵)`. In degree six an assumed `[14,6,6]` code punctures to
   `[8,5,≥3]` and radius-one balls rule it out. The quotient bounds are
   applied only when both inputs are long enough.
4. The two actions on input polynomials are reversal at degree `n−1` and
   substitution `x↦x+1`. Apply the same action to both input factors and
   the corresponding action at degree `2n−2` to the output. These actions
   are invertible and preserve the coefficient tensor. Their inverses act
   on the linear forms and preserve each word's number of active products.
   Input exchange also preserves the tensor. For the left minimum word, the
   first two actions already cover all 63 nonzero inputs by 15 orbits.
   `minimum_word_cases.py` checks the actions on every elementary input pair,
   their involutions, and the orbit partition. Word numbers are masks in
   increasing coefficient order. The cubes overlap when a circuit has more
   than one eligible minimum word. Thus the union, rather than the sum of
   disjoint counts, is the relevant coverage.
5. In a cube for word `a`, enforce exactly six active terms, and send every
   active output vector into `a·F₂[x]_{<6}` by polynomial-remainder and
   degree conditions. To subdivide a hard cube, `--left-activity` fixes a
   16-bit mask of six active positions. Three positions are fixed by the
   anchors, so the number of subcubes is
   `binom(13,6−number_of_active_anchors)` and is at most 1,716.
   `--asym-min 3` uses the finite cases in the next section.

The alternative `quotient_sat.py` uses at most five quotient basis rows and
eliminates the other eight non-anchor rows to `H`. Equality of entries
within each antidiagonal gives coordinates for the quotient by `H`.
A basis of the quotient rows can be chosen greedily in the sorted product
order. Each dependent row uses earlier basis products, and the two groups
are separately sorted. The eliminated rows lie in `H`, and their eight
coordinates modulo the three anchor products must form a basis. This is
enforced by testing every nonzero functional on the eight coordinates.
Every model produces a span containing `H`; the code reconstructs and
independently checks a coefficient table. The 3-term tests exercise both
encodings with positive rank6 and negative rank5 cases.

The 5×6 rank15 subproblem is also useful. Forcing the top-degree corner
product into a basis for a rank-16 `P₆) algorithm allows that one term to
be removed by restricting the first input to degree less than five. A
lower bound of 16 for the resulting 5×6 tensor would therefore prove 17
for `P₆`. The published Wang bounds for the applicable restrictions are
available to the full coefficient encoding via its
`--wang` option.

[Wang v11](https://arxiv.org/abs/2603.07280v11) ·
[Covanov Table 3](https://arxiv.org/abs/1705.07728v3) ·
[Alder–Strassen](https://doi.org/10.1016/0304-3975(81)90056-9)

## Complete cases for the dimension of the antisymmetric image

For the span `P` of the product matrices, write
`a(P)=dim{X+Xᵀ : X∈P}`. Since `H` is symmetric, a 16-product
decomposition has `a(P)≤5`. A rank-one matrix `uvᵀ` has zero image
exactly when `u=v`. Its nonzero image determines the two-dimensional
space of its forms `span(u,v)`. In that space each nonzero image has
exactly six ordered rank-one representatives.

- Dimension 0 leads to the full 63-product symmetric pool.
- In a single nonzero image group, only the parity-even combinations can
  contribute to the symmetric kernel. Two different representatives have
  sum spanned by at most two square products except when they are transposes.
  The six representatives split into three transpose pairs. A set of two
  representatives either has the square replacement or contributes the fixed
  symmetric element `uvᵀ+vuᵀ`, at cost two. A set of size at least three
  has its entire symmetric part contained in the three-square span. These
  facts reduce dimension 1 to 651 choices of a fixed element and the
  symmetric pool projected along it.
- In dimension 2 with two distinct nonzero images, the symmetric kernel
  is the sum of the kernels of the two groups and the square span. If both
  groups are transpose pairs the two fixed elements cost four. Otherwise
  at least one group can be replaced by at most its own number of squares,
  reducing to the preceding dimensions. The two-fixed-element test has
  211,575 cases.
- With three distinct nonzero images in a two-dimensional subspace, the
  underlying planes share a line and span a three-space. If the first two
  planes had zero intersection, their sum image would have rank four. The
  three images are equivalent, under a basis in the three-space starting
  with the common line, to `e₁∧e₂,e₁∧e₃,e₁∧(e₂+e₃)`. In this local
  space a group of at least six products has its symmetric part inside a
  span of six squares. For three through five products the complete local
  catalogue has 20 cases (19 at size three, one at size four) where the
  symmetric kernel needs to be carried as a fixed space of cost equal to
  the number of products used. Embedding these in each 3-space and line
  gives 195,300 cases. The other terms can be taken from the square pool.

The direct C++ checker enumerates independent quotient bases using all raw
indices with low pivots. It does not use the searcher's canonical greedy
pruning. At a leaf it tests containment of the original projected targets.
The finite checks prove that the supplied pools admit none of the stipulated
spans. An independent catalogue check tests the rank-one anchors and all
nine restrictions in sizes 2 through 6, all 211,575 pairs of wedges, and the
20 local templates. The replacement and basis-exchange arguments are stated
above. Çalık et al. §4.1 report a search for 16 symmetric products and
conjecture that the general rank is 17. The present symmetric exclusion is
reproducible and the wider two-dimensional antisymmetric condition includes
left/right-independent terms. [Çalık et al. §4.1](https://tsapps.nist.gov/publication/get_pdf.cfm?pub_id=928663)

| Family at budget 16 | Cases | Independent quotient leaves | Status |
| --- | ---: | ---: | --- |
| symmetric | 1 | 3,426,880 | exhaustive exclusion |
| one image direction | 651 | 16,635,058 | exhaustive exclusion |
| two directions, two occupied classes | 211,575 | 13,772,892 | exhaustive exclusion |
| two directions, three occupied classes | 195,300 | 12,056,041 | exhaustive exclusion |

## Reproduction

```sh
python3 -B verify_rank5.py
python3 -B verify.py --self-test fixtures/p5-r13.txt nist6.txt
python3 -B minimum_word_cases.py 6
python3 -B verify_normalization.py
g++ -std=c++20 -O3 verify_rank_span.cpp -o /tmp/poly8-verify-span
python3 -B rank_span_cases.py symmetric 6 16 | /tmp/poly8-verify-span
python3 -B rank_span_cases.py wedge 6 16 | /tmp/poly8-verify-span
python3 -B asymmetric_cases.py pair 6 16 | /tmp/poly8-verify-span
python3 -B asymmetric_cases.py pencil 6 16 | /tmp/poly8-verify-span
python3 -B rank6_batch.py .rank-runs/min-500k --conflicts 500000 --seconds 240 --jobs 3 --drat-trim /path/to/drat-trim
```

The batch records the exact CNF, solver log, and either a checked proof, a
checked witness, or a limit status per case. The current run outcomes are in
[RESULTS.md](archive/RESULTS.md).

## Exact rank 17

**Theorem.** The general bilinear rank of six-term full polynomial
multiplication over F₂ is 17. The two input linear forms in each term can
be chosen independently. The upper coefficient table is `nist6.txt`.

The lower bound uses the capacity-and-profile approach of D’Ambrosio and
Wang, specialized to the first and second factors of polynomial
multiplication. Starting with Wang's certified table for the full product,
we add an output-space argument for individual nonzero inputs. No
convergence or conflict limit enters this exclusion.
[Wang v11](https://arxiv.org/abs/2603.07280v11) ·
[Wang v2, §2 and §4](https://arxiv.org/abs/2609.06725v2)

1. **Verify the restriction bounds.** `verify_wang_p6.py` independently
   rebuilds the restricted polynomial tensors and replays 547 orbit
   records, covering all 2,825 subspaces of the first dual input. For
   121 of the records the bound follows directly from a flattening,
   including the 105 that were originally labeled forced-product. Three
   records restrict one more dimension. At a backtracking leaf, if
   $s$ selected first forms are in the space of imposed constraints,
   a restriction removes those $s$ terms, so the already verified
   bound on the restricted tensor plus $s$ is a lower bound for that
   branch. The checker visits the complete tree of non-increasing lists
   of nonzero representative forms, with repetition, up to the claimed
   rank minus one. A shorter decomposition can be padded by zero terms
   for this argument. It checks all 108,043 leaves against the ranks
   previously checked for strictly larger constraint spaces. It expands
   the symmetries directly and looks up the actual constraint spaces. This certifies
   rank at least 16 before the new calculation.
2. **Find all one-sided profiles.** Suppose there is a 16-term
   decomposition. Normalize it to contain the three rank-one evaluation
   products by the basis exchange above. The capacity of a dual
   subspace $E$ is $16-L(E)$, because a term with first form in
   $E$ disappears when the input is restricted to $E^\perp$.
   In particular, the point capacities are 1 at all non-anchor forms
   and 2 at the three anchors. The symmetry action is transitive on each
   size of the subset of duplicated anchors. Thus independently on
   either side there are four choices to check for that size.
3. **Check coverage and filter the profiles.** `profile_enumerate.cpp`
   found the list in `proofs/rank6-profiles.txt` in 147 ascending-prefix
   jobs and one immediately contradictory duplicate-anchor job.
   `verify_profiles.cpp` checks the same complete list by descending
   enumeration and popcount on the actual selected set, using the
   separately replayed capacity table. It verifies that all allowed
   choices appear exactly once. The verified counts for zero, one, two,
   and three duplicated anchors are 3,042, 102, 5, and 0. Before
   capacity pruning there are
   `binom(60,13)+binom(60,12)+binom(60,11)+binom(60,10)` subsets after
   the anchor normalization. The descending checker visits 69,041,039
   nodes in total.
4. **Use the available output spaces.** For every nonzero $a$, let
   $I(a)$ be the active term indices and $V=\mathbb F_2[x]_{<6}$.
   The output span of those indices contains $aV$. If $|I(a)|=6$,
   their output span equals $aV$. Thus an output vector for index
   $s$ must lie in the intersection of $aV$ over the weight-six
   inputs with $s\in I(a)$. It is nonzero by minimality. The 3,149
   enumerated profiles expand to 3,363 oriented profiles in 578
   orbits. In 548 orbits one of these intersections has no nonzero
   vector. In 29 more an $aV$ is absent from the span of all available
   vectors for $I(a)$. One orbit remains. Input exchange gives the
   same restriction for the right profile.
5. **Check the two relative orientations.** The remaining left profile
   can be fixed to one representative. The right profile has both
   possible images in the orbit. For each orientation and each pair
   of forms acting nontrivially on $x$ and $1$, every output allowed
   by both sides has zero $x$-coefficient. Thus all 16 terms together
   give zero at coefficient $(i,j,k)=(1,0,1)$, whereas $x\cdot1=x$.
   The independent checker verifies this coefficient directly and allows
   every possible pairing of the two profile lists. The Lean module
   `Rank6Last.lean` independently checks the tight spaces and this
   coefficient obstruction for both profiles. Separately
   `profile_pair_sat.py` encodes the full coefficient equations with
   exactly one matching and output choice per term. Both residual
   CNFs are UNSAT and their DRAT is replayed by drat-trim.

The retained first profile is
`1 2 11 13 14 21 28 29 32 36 39 46 48 52 55 63`. Its other
oriented profile is
`1 3 9 11 14 16 28 29 32 42 44 46 52 57 59 63`.
The input masks here place the constant coefficient in the least
significant bit.

```sh
g++ -std=c++20 -O3 -march=native verify_profiles.cpp -o /tmp/verify-poly6-profiles
python3 -B verify_rank6.py /tmp/verify-poly6-profiles --survivors /tmp/poly6-survivors.txt
python3 -B profile_pair_sat.py /tmp/poly6-survivors.txt /tmp/poly6-pair-proofs
for proof in /tmp/poly6-pair-proofs/*.drat; do
  drat-trim "${proof%.drat}.cnf" "$proof" -w
done
```

The exact checker requires Python's standard library and a C++20 compiler.
The separate pair DRAT replay adds pinned PySAT and drat-trim. The included
Wang certificates are distributed under their original MIT license.
[Upstream proof commit](https://github.com/wcgbg/tensor-rank-lower-bound/tree/9db3d215267932ba3e8801a10655a2d538ed13d8/certs/full) ·
[Upstream license](proofs/wang/LICENSE)

## Transfer to seven-term restrictions

Let $E$ be a constraint subspace in the left dual of $P_7$, and write
$S=E^\perp$. Choose distinct rational evaluation places $p,q\in\{0,1,\infty\}$.
In the span of the output slices of multiplication restricted to $S$,
each available evaluation is a rank-one matrix. The points $p$ and $q$
give independent such matrices if both are nonzero on $S$, because
their right evaluation forms are independent. Basis exchange includes
each available one among the products. Restricting the left input to
the kernel at $p$ and the right input to the kernel at $q$ removes
these products. Dividing the two inputs by their respective homogeneous
linear factors identifies the remaining tensor with a left restriction
of $P_6$, with output multiplied by the product of the factors.

For the full $P_7$ this gives $17+2=19$ from the rank proof here.
For $6\times7$ use only the right restriction and one evaluation
product to obtain $17+1=18$. Across the P7 restriction spaces, the
same argument gives a one-unit gain over Wang v11 at exactly 594 entries
using the original six-term table at the other constraints. The
improvements by codimension are 3 at 1, 42 at 3, 300 at 4, and 249 at 5.
The full seven-term bound remains 19 in this comparison.

```sh
python3 -B transfer_rank_bounds.py
curl -fsSL 'https://media.githubusercontent.com/media/wcgbg/tensor-rank-lower-bound/9db3d215267932ba3e8801a10655a2d538ed13d8/certs/full/cert_full_q02_n07.pb.txt' -o /tmp/wang-p7.pb.txt
python3 -B transfer_rank_bounds.py --wang-p7 /tmp/wang-p7.pb.txt
```

## Seven-term lower bound by restriction profiles

Let $S$ be a subspace of the seven-dimensional left input. Let $H_S$ be the
span of the thirteen coefficient matrices of multiplication on
$S\times \mathbb F_2[x]_{<7}$, with the listed polynomial basis of $S$
as row coordinates. A budget $r$ is feasible exactly when $H_S$ lies in
the span of at most $r$ rank-one matrices. For the sizes used below, any
such basis can be extended to $r$ independent rank-one matrices in the
ambient matrix space. Basis exchange then includes any supplied independent
rank-one matrices in $H_S$. The checker recomputes their membership, rank,
and independence. This fixes some left forms, possibly with multiplicity,
while leaving the right forms independent.

For each proper subspace $D$ of $S$, a left form in its annihilator
kills its term on $D$. If $L(D)$ has already been proved, the total number
of forms in that annihilator is at most $r-L(D)$. These inequalities apply
simultaneously to the same multiset. The initial bound is the dimension of
the product span $D\cdot\mathbb F_2[x]_{<7}$. For a plane, the three
nonzero inputs each give an injective map of rank seven. Each nonzero left
form is active on two of those inputs, so $2r\ge21$.

The certificate proceeds by increasing input dimension. At each record
the verifier subtracts the forced multiplicities and enumerates subsets
of the remaining slots down to the required cardinality. Each form has
one slot for every occurrence allowed by its point bound. This covers
every multiset. After a slot is chosen, a saturated inequality removes
its remaining slots. Only a fully exhausted search proves the bound.
Reversal and substitution by $x+1$ carry checked bounds to the actual
image subspaces. The verifier checks both transformations on every pair
of monomials and checks their invertibility. Missing records can only
weaken a bound.

| Left input dimension | Verified representatives | Descending checker nodes |
| ---: | ---: | ---: |
| 3 | 2,086 | 1,283 |
| 4 | 2,086 | 5,778 |
| 5 | 494 | 177,657 |
| 6 | 31 | 206 |
| 7 | 1 | 1 |

All 124 hyperplanes defined by non-evaluation forms have restricted rank at least 19. The three evaluation kernels
have rank at least 18. At budget 19 the point capacities on either
input are therefore zero at 124 forms and one at three forms. Their
sum is three. This rules out every 19-term profile, before any pairing
of left and right forms. The NIST 22-product certificate satisfies all
637 coefficients. The standalone lower-bound check takes about six seconds
and uses no external rank table.

```sh
cd research/poly8
python3 -B verify_rank7.py proofs/rank7-restrictions.txt --self-test
python3 -B verify.py --self-test nist7.txt
```

Using this intermediate seven-term lower bound, the same two-place restriction gives $R(P_8)\ge22$. The left restriction at zero and the right restriction at infinity discard two independent evaluation products and leave an isomorphic copy of $P_7$. The elementary identities for both restrictions are checked by `transfer_rank_bounds.py`.

## Six by seven and the form of a twenty-term algorithm

For the ordinary rectangular product on six left and seven right coefficients
the general rank is at least 19. The proof uses the following checks.

1. Embed the six-dimensional left input into $P_7$ by $a\mapsto xa$.
   Multiplication by $x$ on the output is injective, so the seven-term
   certificate supplies lower bounds for restrictions of this rectangle.
2. For 67 additional representatives compute the actual output span $H$
   after restriction and partition all rank-one matrices by their coset
   modulo $H$. To test budget $r$, set $s=r-\dim H$. An independent family
   of at most $r$ rank-one matrices can be extended up to $r$ within the
   ambient matrix space. A successful space of dimension $r$ projects onto
   an $s$-dimensional quotient. All rank-one points in the zero coset span
   a known space $Z$. A nonzero coset contributes at most the rank of its
   points modulo $Z$. Among the at most $2^s-1$ nonzero cosets, at least
   one must meet the resulting average weight. After choosing one, group
   the remaining cosets in pairs modulo that direction and add their
   weights as upper bounds. For two remaining dimensions the cosets are
   $a,b,a+b$ and the checker tries their two heaviest occupied members.
   Each possible terminal span is tested by Gaussian elimination on its
   actual matrices. This strengthens the lower bound on 360 domains.
3. At budget 18 the left forms at the three evaluation points have
   capacity two and the other 60 forms have capacity one. Basis exchange
   fixes the three evaluation products. Reversal and translation permute
   all subsets of evaluation points of the same size, as checked in the
   replay. Independent ascending and descending enumerations give 2,108
   profiles with no repeated evaluation and 265 with one. There are zero
   with two or three. The descending verifier checks 215,410,896 nodes.
4. Suppose a left subspace $D$ activates exactly $h=\dim(D\cdot V)$ terms.
   Their restricted product matrices must form a basis for its $h$-dimensional
   coefficient matrix space. Their output vectors must also span $D\cdot V$
   and form a basis there. Thus for each active left form $u$ the right form
   $v$ satisfies $(u|_D)\otimes v\in H_D$, and its output belongs to
   $D\cdot V$. Intersect these necessary spaces for every tight $D$. If
   $u$ occurs $j$ times, each intersection must have dimension at least
   $j$. The independent checker tests all 127 possible right forms directly
   against the restricted coefficient matrices. It eliminates 1,436
   profiles on the right and 937 on the output side. The order of these
   tests determines the counts for the two reasons.

If a $P_7$ algorithm of rank 20 contains two products with the same left
form $u$, restricting to $\ker u$ gives at most 18 products. At an
evaluation point this restricted tensor is the rectangular product just
checked. Every other hyperplane also has rank at least 19. Thus the left
forms are pairwise distinct. The same argument applies independently to
the right. More generally, in the span of a rank-20 product basis any two
independent rank-one matrices can be included by basis exchange. Therefore
the *entire set* of its rank-one points projects injectively to each input
factor.

```sh
cd research/poly8
g++ -std=c++20 -O3 -march=native rank7_quotient.cpp -o /tmp/poly7-quotient
g++ -std=c++20 -O3 -march=native verify_profiles.cpp -o /tmp/poly7-profiles
python3 -B verify_rect67.py /tmp/poly7-quotient /tmp/poly7-profiles
```

## Excluding twenty products by pair sums

Assume a normalized rank-20 product basis for $P_7$. The rectangular result
and the other 124 hyperplane bounds make its twenty left forms distinct.
Three are the evaluations at zero, one and infinity. Write $A$ for the
remaining 17. For every dual subspace $E$ its capacity is
$20-L(E^\perp)-|E\cap\{1,64,127\}|$. These bounds hold simultaneously
and also hold independently on the right.

A supplement to the first certificate raises the bounds at 1,172 orbit
representatives by searching all possible quotient spaces as above. It
raises 18 further bounds by the one-sided multiset checker. The verifier
reconstructs every forbidden subset of at most four forms from the resulting
capacities. Among distinct non-evaluation forms exactly one zero-sum triple
survives, $\{54,91,109\}$, along with 1,004 possible zero-sum quadruples.
These counts describe necessary conditions. Reversal and translation
partition the quadruples into 187 explicitly verified orbits.

There are $\binom{17}{2}=136$ unordered pairs in $A$. The sums are nonzero.
A sum in $A$ must be one of the three elements of the allowed triple.
Thus there are at most $127-17+3=113$ different sums. A value of
multiplicity $m$ produces $\binom m2\ge m-1$ pair collisions, giving at
least 23 collisions. Two different pairs with the same sum have four
distinct vertices. Every resulting zero-sum quadruple accounts for exactly
three collisions. Hence $A$ contains at least eight allowed quadruples.
At least two intersect because eight disjoint quadruples need 32 vertices.

The independent C++ checker fixes one member of an intersecting pair at
each orbit representative. It tries every intersecting second quadruple,
then completes their union in descending order. Appending $x$ rules out a
future vertex $x+a$ when the triple is forbidden, and $x+a+b$ when the
quadruple is forbidden. This enumerates a superset of every admissible
completion. It exhausts 27,372 valid seeds and 816,744,522 descending nodes
without a 17-set. A separate ascending search used connected components
with at least four quadruples and checked 154,586,818 nodes, also returning
zero. The packaged checker uses only the intersecting-pair argument.

This proves $21\le R(P_7)\le22$. Applying the two-place restriction to
$P_8$ gives $R(P_8)\ge23$. The corresponding one-place restriction gives
$R(7\times8)\ge22$. The coefficient identities for that transfer are
checked in widths two through eight. No new eight-term construction is
needed for this consequence.

```sh
cd research/poly8
g++ -std=c++20 -O3 -march=native rank7_quotient.cpp -o /tmp/poly7-quotient
g++ -std=c++20 -O3 -march=native verify_rank7_sets.cpp -o /tmp/poly7-sets
python3 -B verify_rank7_sums.py /tmp/poly7-quotient --set-checker /tmp/poly7-sets
python3 -B verify.py --self-test nist7.txt
```

The separate rectangular replay is required for the distinctness step.
The repository verification command runs it before this check. To split
the final set search, use `--emit /tmp/poly7-sets.in` and pass disjoint
half-open orbit-index ranges to the binary, covering $[0,187)$.

### Fixed profile pairs at 21 products

The file `proofs/rank7-21-profiles.txt` lists sixteen 21-slot input
profiles. For each ordered pair, the witness file supplies a basis of a
three-dimensional left input space for each of the six right orientations.
The checker enumerates all $16^2\cdot6=1,536$ cases. To build a restricted
problem, it projects the left forms to the indicated domain and counts the
slots with nonzero projection. For each distinct nonzero projected form
it permits the outer product with **every** right form of the specified
profile. A true decomposition would span the restricted output slices
with at most the active-slot count from this pool. The quotient-space
checker exhausts the candidate spaces and rejects all 1,536 cases. This
allows arbitrary output vectors and all matchings between the two inputs.
Two restrictions of the known 22-slot scheme pass the same test.

```sh
cd research/poly8
g++ -std=c++20 -O3 rank_span.cpp -o /tmp/poly7-profile-span
python3 -B verify_rank7_pairs.py /tmp/poly7-profile-span
```

These sixteen profiles sample the one-sided search at 21 products. Their
exclusion as pairs leaves the general seven-term interval at 21–22.

### One marked product with arbitrary right factors

A decomposition having a left profile $F$ must assign a nonzero right form
$v$ to every occurrence of each $u$ in $F$. On a left input domain $D$,
write $a$ for the number of slots that are still active and $H_D$ for the
span of the coefficient matrices. The active products must span a space
containing both $H_D$ and $(u|_D)\otimes v$. Thus, if these augmented
targets cannot be covered by $a$ rank-one matrices, this particular $v$ is
excluded. The domain may depend on $v$.

For each of the sixteen saved left profiles, the certificate marks one
left form and partitions its 127 possible right partners among domain
witnesses. Every test permits **all 889 rank-one matrices** on the
three-by-seven restricted input. The checker independently enumerates
the quotient spaces without a search budget. All 2,032 tests are
infeasible. Consequently every one of these sixteen left profiles is
impossible with arbitrary right forms and arbitrary outputs. The sixteen
profiles do not exhaust the general rank-21 problem.

The file format is a profile index, the marked left form, three binary
polynomial basis vectors in decimal, and a hexadecimal mask with bit $v$
set for each right form covered by the row. The checker verifies that the
masks partition exactly 1 through 127, using the same marked form on all
rows of a profile. It also accepts three restrictions of the known 22-term
scheme and checks 27 decisions at two terms against direct enumeration
of the subsets of nine candidate products.

```sh
cd research/poly8
g++ -std=c++20 -O3 rank_span.cpp -o /tmp/poly7-profile-span
python3 -B verify_rank7_marked.py /tmp/poly7-profile-span
```

### Kernel checks for normalization and transfer

`RankExchange.lean` represents a binary matrix by its packed bits.
`exchange_many` replaces generators by prescribed independent members of
their span, preserving the span and the total count. The remaining
generators belong to the original list. The four concrete normalization
theorems compute the convolution slices and force the zero, infinity and
one evaluation products at 6×6, 6×7, 7×7 and 8×8.

`RankTransfer.lean` keeps rows 1–7 and columns 0–6 of each 8×8 matrix.
This projection preserves XOR, sends every outer product to an outer
product or zero, and its image of the output slices covers the 7×7
slices. The normalized zero and infinity products both vanish.
`eight_to_seven` constructs a 7-term scheme of budget $r$ from any
8-term scheme of budget $r+2$. Its specialization `eight_excludes_22`
takes the 7-term exclusion of budget 20 as its premise. The exhaustive
finite proof of that premise remains a C-level claim.

### Independent replay of the 1,239 quotient exclusions

The Python audit orders occupied cosets modulo the target by decreasing
rank contribution modulo the zero class. For a candidate quotient flat,
choose its first occupied generator outside the span already selected.
Every still missing coset has contribution at most that of this
generator. If the resulting upper bound on the number of independent
products falls short of the budget, no completion of this branch is
needed. Otherwise the verifier builds both halves of the extended flat
explicitly. At full dimension it checks target containment by binary
elimination. Padding to the budget is valid because all rank-one matrices
are available and the elementary matrices span the ambient space. The
Python audit uses the original cosets throughout. The C++ verifier
groups cosets after projecting along a chosen direction.

```sh
cd research/poly8
python3 -B verify_rank7_flats.py
```

### All single asymmetric products at widths three through eight

Let $H$ be the span of the convolution output slices. If a scheme uses
$M=u\otimes v$ with $u\ne v$, its product span contains $H+\langle M\rangle$.
Every rank-one matrix in this augmented space lies either in $H$ or in
the single coset $M+H$. Any independent family of rank-one elements in the
augmented space can be forced simultaneously by basis exchange. This
gives a way to normalize the remaining search after marking one product.

At each checked width from 3 through 8, the span of these rank-one
elements has dimension 5 for **18** ordered pairs. They are the unequal
ordered pairs in the three planes obtained from $\{1,2,3\}$ by variable
translation and coefficient reversal. The dimension is 6 for **six**
ordered pairs, formed from the two coordinate forms of reduction modulo
$x^2+x+1$ and their sum. Every other asymmetric pair gives dimension 4.
At seven terms the latter count is 15,978 and the quadratic plane has
forms 54, 91 and 109. The dimensions count independent matrices inside
the augmented space. The separate rank bounds concern the whole tensor.

`verify_marked_classes.py` enumerates every rank-one matrix, groups by
adjacent differences along anti-diagonals, and compares the partition
against direct elimination of the output slices. It checks the
exceptional pairs themselves. The three-term calibration at budget 6
accepts marked pair (3,5) with a coefficient-checked scheme. Marked pair
(1,2) at the same budget gives a checked DRAT. The full verifier runs
both controls.

```sh
cd research/poly8
python3 -B verify_marked_classes.py
python3 -B bilinear_sat.py 7 21 --mark-product 54 91 --conflicts 20000
```


### Repeat-aware conditions on a partial seven-term profile

The sixteen marked-slot certificates yield 45 rules on a projected left
form and an active-slot budget. Two profiles satisfy every one-slot test
through dimension three. An input-pair obstruction and a 20-comparison
DRAT certificate exclude their respective joint completions. The
scope, count formula and reproduction commands are given in
[Reusable restrictions on left profiles](PROFILE_CUTS.md).


## Seven-term constructions and shared CRT outputs

Three certified 22-product schemes supply residuals. The complete checks
give a necessary condition on every 21-product algorithm in nine output
coordinate frames, including independent input factors. The structured
five-slot test checks 78,960,960 labelled pairings in each of the two
representative frames. [Proof, counts and reproduction](RESIDUALS.md)

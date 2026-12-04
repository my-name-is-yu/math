# The Correction Modulo 8 and Two Four-Point Patterns

Let $R$ be a commutative ring with identity and let $A\in R^{N\times N}$. For a set of rows $S$, read the rows in increasing order and replace each column index by its rank within $\sigma(S)$. Denote the resulting permutation by $\mathrm{std}_S\sigma$. Let $\mathrm{occ}_\tau$ count the $k$-element subsets $S$ for which $\mathrm{std}_S\sigma=\tau$. Define $W_\tau$ by multiplying this count by $\operatorname{sgn}(\sigma)\prod_i a_{i,\sigma(i)}$ and summing over $\sigma$. For each $S$, form the restricted determinant by arranging the rows of $S$ into a chain in the order $\tau^{-1}(1),\ldots,\tau^{-1}(k)$. Summing these restricted determinants over all $S$ gives $W_\tau$. Thus $\sum_{\tau\in S_k}W_\tau=\binom Nk\det A$. This includes the cases $k=0$ and $k>N$. chains, sum_W

Let $c_t(\tau)$ be the number of ways to choose $t$ distinct inversion edges whose endpoints cover every point of $\tau$. For all $N,t,\sigma$,
$$
\binom{\mathrm{inv}(\sigma)}t
 =\sum_{k=0}^{2t}\sum_{\tau\in S_k}c_t(\tau)\,\mathrm{occ}_\tau(\sigma).
$$
The chosen edges uniquely determine their endpoint set $S$. For a fixed $S$, mapping the endpoints of each edge to their ranks gives a bijection with sets of inversion edges of $\mathrm{std}_S\sigma$ that cover every point. The Lean result `fiber` expresses this bijection as an equality of cardinalities. choose_patterns, layer_W

For $t=2$, the coefficient on three points is $\binom{\mathrm{inv}(\tau)}2$, and on four points it is the number $\mathrm{pm}(\tau)$ of perfect matchings in the inversion graph. The three-point patterns with odd coefficients are 231, 312, 321, and the four-point patterns with odd coefficients are **2143, 2413, 2431, 3142, 3241, 4132, 4213, 4321**. Writing $Q$ for the four-point list and $T$ for the three-point list, we obtain
$$
 \mathrm{per}(A)\equiv \det A-2W_{21}(A)
       +4\left(\sum_{\tau\in T} W_\tau(A)+\sum_{\tau\in Q}W_\tau(A)\right)\pmod8.
$$
It suffices to compute $W_{21}$ modulo 4 and the remaining correction terms modulo 2. Lean proves the identity with all coefficients retained over any commutative ring in which $2^3=0$. choose_two, permanent_patterns_eight

**A counterexample concerning the order of aggregation.** Both matrices below have determinant 1 and $W_{21}=4$. The second layer is 6 for the matrix on the left and 5 for the matrix on the right.
$$
 \begin{pmatrix}0&0&1&0\\1&1&0&1\\1&0&1&0\\1&1&0&0\end{pmatrix},
 \qquad
 \begin{pmatrix}1&1&1&1\\1&1&0&1\\1&0&1&0\\1&1&0&0\end{pmatrix}.
$$
Consequently, no function of $(\det A,W_{21}(A))$ alone returns the parity of the second layer for every 0/1 input. This is consistent with the fact that, for each individual permutation, its inversion count determines the corresponding binomial coefficient. carry_example

## 3. Membership in and Separation from Tree Spaces

In an Even-Zohar–Leng corner tree, each nonroot vertex is assigned one of four quadrants relative to its parent. The original paper allows distinct vertices to map to the same point. Here, the “$k$-point component” is the coefficient vector for maps that use $k$ distinct points. Coincident images contribute to components that use fewer points. This distinction specifies how to apply the results on quasilinear time for a single permutation and on rational dimension 23 for four points. [Even-Zohar–Leng, §§2–4](https://arxiv.org/html/1911.01414v3)

| Homogeneous degree and tree shapes | Dimension over the rationals | Dimension modulo 2 | Membership of the second-layer coefficients in that degree |
|---|---:|---:|---|
| All three-point trees | 6 | 5 | In the span over both fields |
| Four-point stars | 14 | 4 | Outside the span over both fields |
| Four-point stars and paths | 23 | 19 | In the span over both fields |

We enumerated every undirected tree shape in each degree and every quadrant assignment to its edges. Changes of root or vertex labels can be absorbed by reversing edge orientations and permuting variables. For the rational computation, we performed elimination over the integers and removed common factors. We performed a separate elimination modulo 2. The distinction between these coefficient vectors persists for the weighted polynomials. When the matrix size equals the degree, evaluating at a permutation matrix recovers a single coefficient up to a known sign (`on_perm`). Of the coefficient vectors for individual four-point patterns, eight lie in the full tree space over the rationals, and four lie in it modulo 2 (1234, 2143, 3412, 4321). The dimension calculations use this homogeneous, injective definition. Enumerator and results

**The two path terms have integer coefficients.** Write the two inversions as $(a,b),(c,d)$, with row inequalities $a<b,\ c<d,\ a<c$ and column inequalities $\sigma(a)>\sigma(b),\ \sigma(c)>\sigma(d)$. The four points are distinct. Splitting into the cases $\sigma(a)<\sigma(c)$ and $\sigma(a)>\sigma(c)$ gives two quadrant assignments on the path $b-a-c-d$. Each perfect matching is counted exactly once, in one of the two cases. The formula requires no division by 2. The same counting argument applies to the three-point component by taking the shared endpoint of the two edges as the center. path_formula

**Separation from stars.** On four-point coefficient vectors $f$, define
$$
 \ell(f)=f(1234)-f(1243)-f(2134)+f(2143).
$$
For every star, $\ell=0$. Swapping the two column values within an adjacent pair that excludes the center preserves every comparison between the center and a leaf and reverses the sign in the alternating sum. For the perfect-matching coefficient vector, $\ell(\mathrm{pm})=1$. Lean verifies the separation modulo 2. dual_stars, dual_pm

The same test applies in a broader finite model. We allow separate comparison forests for the rows and columns, with arbitrary edge orientations. We use configurations for which a single contraction tree guarantees that the usual joins involve at most three indices in each bit band of §4. The contraction tree may be chosen separately for each permutation of the inverse-matrix factors and each order in which the bands occur. We examined the 55 classes of four-point forest pairs under simultaneous relabeling and matrix transposition, and included both transpose orientations in the coefficient space computation. The vectors for the orientations that admit this guarantee span a space of dimension **21** both over the rationals and modulo 2. Each of these vectors satisfies $\ell=0$ over the integers. Thus no integer linear combination in this model yields the four-point correction. This test uses fixed forest shapes. Input-dependent cancellations and methods that replace a factor with a different expression during contraction fall outside its scope. Forest enumeration and separation tests over the integers and modulo 2

**The residual consists of two explicit patterns.** Modulo 2, the coefficient vector obtained by subtracting $W_{2143}+W_{4321}$ from the four-point correction lies in the 21-dimensional space above. We verified on all 24 permutations that this vector is the sum of eight oriented forest-pair vectors. We also proved the weighted identity in Lean for matrices modulo 2 of arbitrary size. A separate script checked that each of the eight contractions takes cubic time. Thus, for arbitrary matrices modulo 2, evaluating the four-point correction in $\widetilde O(N^3)$ time is equivalent to evaluating this two-term sum in the same time. The residual counts selections of four points in which the first two and the last two points in row order each form a descending pair, and the column intervals of the two pairs are disjoint. Their left-to-right order determines which of the two patterns occurs. Eight predicates and weighted_residual, and independent reconstruction of the coefficients

**The reduction back to the permanent modulo 8 also uses one query.** Lift the input matrix $A$ modulo 2 to a 0/1 integer matrix $\widehat A$. Subtract $\det\widehat A-2W_{21}(\widehat A)$ from the permanent oracle’s answer. The standard representative of the result modulo 8 is either 0 or 4. Dividing this representative by 4 as an integer gives the parity of the second layer. Subtracting the three-point correction and the values of the eight forest pairs leaves $W_{2143}(A)+W_{4321}(A)$. The reduction in the other direction follows by substitution into the formula in §2. Thus, when inputs are given as residues modulo 8, the two problems reduce to each other with $\widetilde O(N^3)$ additional time and one query. The identities are proved in Lean, and the reduction, including its time bound, is derived in the text.

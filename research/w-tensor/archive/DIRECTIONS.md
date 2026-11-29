# Direction counts and shared structure in eight-term contractions

**Historical research record.** This note preserves an earlier stage of the work. See the [current claim register](../CLAIMS.md) for theorem statements and verification levels.

Write $T=W\otimes W$, which has six modes and $R(T)=8$. This follows from the eight-term certificate and the $k=1$ case of [the lower bound](../LOWER_BOUND.md). Assume $U$ has a decomposition with $r\le15$ nonzero terms

$$
U=\sum_{\nu=1}^r a_\nu\otimes b_\nu\otimes x_\nu,
$$

where $x_\nu$ is pure in the six remaining modes. Group terms by the projective directions of $a_\nu$ and $b_\nu$. Let $n_{ij}$ be the number in row $i$ and column $j$, with row and column totals $r_i,c_j$.

## Two directions in one identity mode

The span of the directions in either identity mode is two-dimensional, as follows by contracting $U$ there against any nonzero linear functional. If there are just two directions in the first mode, contract against a functional killing the first direction. The surviving second row represents $b\otimes T$ for a nonzero $b$ in the other identity mode. Its rank is 8, by the upper bound for a rank-one factor and contraction of $b$ against a functional with value 1. Exchanging the two directions gives the same bound on the first row. These rows are disjoint, so $r\ge16$. Exchanging the two identity modes proves the corresponding column statement.

## Two-mode contractions

Fix nonzero $\alpha_i,\beta_j$ with kernels the row and column directions $i,j$. Their contraction produces $I_2(\alpha_i,\beta_j)T$, with support of cardinality

$$
s_{ij}=r-r_i-c_j+n_{ij}.
$$

For a fixed $i$, the coefficient can vanish for at most one $j$, and conversely, since $I_2$ is nondegenerate. Thus the exceptional pairs form a partial matching. If the coefficient is nonzero, $s_{ij}\ge8$. One-mode contractions also give $r_i,c_j\le r-8$.

The lower bound limits the count search to $r=15$. By relabeling rows and columns we can extend the exceptional matching artificially to a full diagonal of length $\min(m,n)$. We test the resulting weaker inequalities on all off-diagonal entries. A table surviving this test is a candidate under necessary conditions.

- **$3\times3$.** The sum of the six off-diagonal $s_{ij}$ equals $3r-\sum_i n_{ii}\le45$. It must be at least 48. This also rules out any partial exceptional matching.
- **$3\times4$.** On the unmatched column, $2(15-c_4)=\sum_i s_{i4}\ge24$, so $c_4\le3$. For each paired column $j\le3$, $\sum_{i\ne j}s_{ij}=15+r_j-c_j-n_{jj}\ge16$. Summing gives $c_4-\sum_i n_{ii}\ge3$. Consequently $c_4=3$, all diagonal cells vanish, $c_i=r_i-1$, and all nine nonexceptional counts are exactly 8. The equations now give $n_{i4}=r_i-4$ and $n_{ij}=r_i+r_j-8$ for $i\ne j\le3$. The sum in row $i$ is $2r_i-5$, so all $r_i=5$. The paired-column entries are 2 off the diagonal, and $n_{i4}=1$. Each diagonal pair has $s_{ii}=6$, so all three exceptional pairs must be genuine.
- **$4\times4$.** The integer enumeration gives 971 tables up to simultaneous row-and-column permutations after aligning the exceptional matching. Each one has at least three off-diagonal contractions of size 8. The same table can encode different choices of artificial alignment when the actual matching is partial. The [enumerator](../count_directions.py) uses integer multiplicities only.

## What a common eight-term support implies

For each nonzero two-mode contraction with $s_{ij}=8$, normalize its coefficient on $T$ to 1. Its eight $x_\nu$ are linearly independent, because a dependence would let us delete at least one term from a decomposition of $T$.

Let $P_\nu=a_\nu b_\nu^t$. If $\operatorname{span}\{P_\nu\}$ has dimension 4, the matrices killed in a tight contraction must span its three-dimensional kernel hyperplane. Indeed, a linear functional annihilating those matrices and $I_2$ gives a relation among the eight surviving $x_\nu$, hence vanishes on every $P_\nu$. Each of the two arms of that hyperplane is the two-dimensional space for fixed row or fixed column. Their intersection is the central matrix line. The span test in the enumerator requires both arms to have support and at least three independent matrix directions in their union. All 971 tables pass.

For the $3\times4$ and $4\times4$ cases, full matrix span follows for a hypothetical rank-15 decomposition. Otherwise a nonzero linear functional annihilates all $P_\nu$ and $I_2$, since applying a functional on the tail taking value 1 on $T$ shows $I_2\in\operatorname{span}\{P_\nu\}$. Its vanishing set on rank-one matrices is either a row and column, or the graph of a projectivity. In the first case, separately killing the row or the column leaves two disjoint arms of at least eight terms each. In the second case each row meets exactly one occupied column and vice versa, excluding $3\times4$. With four occupied cells of sizes $h_1\ge h_2\ge h_3\ge h_4>0$ totaling 15, we have $h_1+h_3\ge8$, since $h_1+h_3\ge h_2+h_4$. Both pairs $(1,2)$ and $(1,3)$ would then have to give exceptional contractions on killing row 1 and the column of the second cell. A row has only one such column.

In the unique $3\times4$ table, contracting with $\beta_4$ keeps three blocks of four tails in rows 1, 2 and 3. Let $D_i$ be the four-term sum of row $i$ with the $\beta_4$ coefficients absorbed, and let $V_i$ span its four tails. The spans $V_i,V_j$ are disjoint for $i\ne j$, because killing the third row gives eight independent terms. For each pair $i,j$, $T$ is a linear combination of $D_i,D_j$ with both coefficients nonzero. Thus the three projective directions $[D_i]$ are distinct points on one projective line through $[T]$, and each $D_i$ has rank exactly 4 by $R(T)=8$. Moreover a genuine diagonal contraction gives an exact six-term relation among the tails: it uses the four terms in cells $(i,j),(j,i)$ on the other two rows, plus their two terms from column 4.

## Shared tangent planes in the $W$ modes

A further constraint comes from the equality conditions of the contraction comparison at $k=1,r=8$. In a tight $I_2$-contraction support, choose a pivot active in both triples. Pick its non-$e_0$ modes $C,F$, and let $D$ be either remaining mode of the first triple. After contracting in $F$ to kill that pivot, the $C,D$ products of the surviving terms span a three-dimensional space containing

$$
L=\langle e_0\otimes e_0,e_0\otimes e_1+e_1\otimes e_0\rangle.
$$

Indeed, the complementary product span in $E,G,H$ has dimension at least 6 after contracting $C$, the matrix after contracting $F$ has rank 2, and the dimension comparison gives equality in the lower bound $3$ for the $C,D$ span. Its annihilator is generated by one equation of the form

$$
\lambda\,c_1d_1+\mu(c_0d_1-c_1d_0)=0,
\qquad (\lambda,\mu)\ne(0,0).
$$

For $\mu\ne0$ the surviving directions in the pair lie on the graph of a projectivity fixing $[e_0]$. For $\mu=0$ they lie on the union where one of the two directions is $[e_0]$. If two normalized eight-term contractions share such a pivot and their common tails surviving its $F$-contraction span three dimensions in $C,D$, both supports must satisfy the *same* equation. A non-special direction in a $W$ mode has multiplicity at most two in each eight-term support, since the invertible contraction killing that direction leaves a five-mode tensor of rank 6 by the matrix pencil.

The $r=15,k=2$ comparison also gives tangent planes with an identity mode retained. In the notation of [the lower bound](../LOWER_BOUND.md), let $V\subset A\otimes C\otimes D$ be the six-dimensional span after the $F$-contraction. Under the quotient by $A\otimes L$, its image $K\subset A\otimes((C\otimes D)/L)$ has dimension 2. The projections of the surviving pure terms span $K$. The $A$-factors of those with nonzero projection must span $A$. Otherwise project $A$ by their proper span. All remaining projective $C,D$ pairs in $L$ are proportional to $e_0\otimes e_0$, so the projected pure terms could not span the image of $A\otimes L$.

Choose two projected products $a_1\otimes d_1,a_2\otimes d_2$ with independent $a_1,a_2$; they form a basis of $K$. If $d_1,d_2$ are proportional, $V=A\otimes L'$ for a three-dimensional $L'$ containing $L$. Otherwise the only nonzero pure directions in $K$ are the two basis directions. Each corresponds to a plane $L_i'$ containing $L$, and any surviving term on a different $A$-direction must have $C,D$ both proportional to $e_0$. The same argument works with $A,B$ exchanged. It relates surviving tails to the occupied identity directions using their coordinates over $\mathbb C$.

The zero-support comparison in [ZERO_SUPPORTS.md](ZERO_SUPPORTS.md) excludes the $3\times4$ table and 79 of the 971 $4\times4$ tables. The separate [moment proof](../EXACT_RANK.md) settles the rank for all direction counts.

# Reductions for Inversion Weights

## Primary Sources and Scope of Comparison

Hung–Kuo study the same quantity used here, $D_A(q)=\sum_\sigma q^{\mathrm{inv}(\sigma)}\prod_i a_{i,\sigma(i)}$. Theorem 3.3 establishes Mod₃P-hardness at cube roots of unity for both exact evaluation on binary matrices and evaluation of the squared absolute value. Theorem 3.9 gives a reduction via congruences for prime powers $p^k$, and Theorem 3.10 gives PH ⊆ BPP^ModₚP ⊆ BPP^O for odd primes $p$. Theorem 3.11 concerns an oracle for which the order can vary, so its quantification differs from that of a theorem for fixed order 6. We establish a #P reduction for exact values. Extensions to approximation or absolute values remain unverified, and priority has yet to be established. [Hung–Kuo, §3](https://arxiv.org/pdf/2302.08083)

Yang’s Theorem 1(2) gives a product formula for block triangular matrices, and Theorem 2 gives the generating function for inversion counts over all permutations. Bapat–Lal study matrix inequalities for the same interpolation. We cite no complexity dichotomy from these works. The α-permanent weights permutations by their number of cycles, a different statistic. [Yang, original paper](https://www.fq.math.ca/Scanned/29-2/yang.pdf) · [Bapat–Lal, original paper](https://doi.org/10.1016/0024-3795(94)90497-9)

Theorem 4.1 of Fahssi’s 2026 manuscript gives a cubic-time evaluation algorithm for lower Hessenberg matrices. This result restricts the support of the input. Section 3 of the same manuscript treats transformations by entrywise masks. The #P-hardness claim in the talk description did not establish whether a theorem covers every fixed root of unity. Our account of Hung–Kuo is limited to the statements in the manuscript cited above. The search did not identify a theorem giving the same dichotomy for binary inputs at fixed evaluation points. [Fahssi, original manuscript](https://arxiv.org/pdf/2605.24349)

The external dependency is Theorem 9 of Xia–Zhang–Zhao, which establishes that counting vertex covers in 3-regular bipartite planar graphs is #P-complete. Taking complements gives a bijection with independent sets. The reduction requires no hardness theorem for evaluating the independence polynomial at special complex points. At $q=1$, the binary permanent is covered by Valiant’s Theorem 1. [Xia–Zhang–Zhao, original paper](https://doi.org/10.1016/j.tcs.2007.05.023) · [Valiant, original paper](https://doi.org/10.1016/0304-3975(79)90044-6)

## Existing Visibility-Representation Boards

The entries below give inversion counts and their multiplicities, written as “inversion count → multiplicity,” obtained by enumerating all matchings. A matching is accepted if it avoids 321. If the graph has $v$ vertices, the support of the previous board contains all $2^v$ bit strings. The accepted strings correspond to independent sets.

|Graph|Order|Accepted|Violating|
|---|---:|---|---|
|Single edge|57|54→3|56→1|
|3-vertex path|117|112→5|114→2, 116→1|
|Triangle|214|254→4|256→3, 260→1|
|4-vertex path|177|168→8|170→5, 172→2, 174→1|

**Obstruction (prose proof).** For any $N$, the permanent of an $N\times N$ binary matrix with at most two 1s in each row and column is either zero or a power of 2. Every component of its bipartite support graph is a path or a cycle. A path has zero or one perfect matching, and a cycle has two. Consequently, an identity asserting that a single board of this kind gives $q^c I_G(q^a)$ for every graph and every $q$ fails for a single edge at $q=1$, where the right-hand side is 3.

For a representation using a fixed mask in order 3, the product of the three even-permutation terms and the product of the three odd-permutation terms each use all nine mask entries exactly once. The corresponding factors in $D_q$ are $q^4$ and $q^5$, respectively. Thus a permanent mask exists exactly when $q=0,1$, and a determinant mask exists exactly when $q=0,-1$. At $q=0$, a diagonal mask suffices. This argument concerns the model in which a single mask of the same order gives an identity for every matrix input. The reductions below give the complexity lower bounds.

## The Board Identity over an Arbitrary Commutative Ring

Label the vertices $0,\ldots,n-1$ and let $E$ be a list of edges $(i,j)$ with $i<j$. Repeated edges are allowed. Use $p$ pairs of stages indexed in time by $t=0,\ldots,L-1$, where $L=2p+1$. The columns are ordered lexicographically by $(t,i)$. Each row $(t,i)$ is connected to columns $(t,i)$ and $(t+1\bmod L,i)$. Permutations supported by the board are in bijection with bit vectors $x$, where $x_i$ indicates whether the latter edge is chosen at every stage for vertex $i$. Assigning weight $z_i$ to the latter edge at time 0 gives the product $\prod_i z_i^{x_i}$.

For a pair of stages that encodes edge $(i,j)$, choose an order $O$ with $i,j$ first. In the first stage, swap only the first two entries of $O$. In the second stage, reverse $O$. An empty pair uses the natural order and its reverse. The final stage uses the natural order. Implementations may choose the rest of $O$ freely. The Lean implementation always includes one additional empty pair and counts it as part of the padding below.

$$
\begin{aligned}
\delta_{ij}(x)&=1-2x_i(1-x_j),\qquad G(x)=\sum_{i<j}\delta_{ij}(x),\\
F(x)&=\sum_i x_i+2\sum_{i<j}[x_i\lor x_j],\\
D_B(q)&=\sum_x\Big(\prod_i z_i^{x_i}\Big)
q^{(L-1)F(x)+pG(x)+\sum_{ij\in E}\delta_{ij}(x)} .
\end{aligned}
$$

On the board with natural row order, the inversion contribution within line $i$ is $(L-1)x_i$, and the contribution between lines $i$ and $j$ is $2(L-1)[x_i\lor x_j]$. Reversing just the order of the designated row pair at a stage without wraparound changes the inversion count by $\delta_{ij}$. Across the two stages in a pair, the order of every row pair is reversed once, with one additional reversal for the designated pair. The full exponent is nonnegative. Individual increments can be negative and can be handled without taking negative powers.

## Reduction for Points That Are Not Roots of Unity

Number the left side of the bipartite graph first. Encode selection by 1 on the left and by 0 on the right. The selected vertices then form an independent set exactly when $x_i\le x_j$ on every edge. Let $m≥1$ be the number of edges, set $b=2m+1$, and let $v(x)$ be the number of violations. Define
$$
 e_x=b(2F(x)+G(x))+m-2v(x),\qquad P(Y)=\sum_x Y^{e_x}.
$$
Include each edge $t$ times and pad with empty pairs up to $p=tb$. Then $D_{B_t}(q)=P(q^t)$. Since $m-2v(x)\in[-m,m]$, the number of independent sets is the sum of the coefficients whose exponents satisfy $e_x\equiv m\pmod b$. The board for $t=1$ has order $u=n(2b+1)$, so $P$ has degree at most $D=\binom u2$. Interpolate at the distinct points indexed by $t=1,\ldots,D+1$. The largest board has order $n(2b(D+1)+1)$ and support degree 2. For an edgeless graph, return $2^n$ directly. The Lean interpolation uses the simpler bound $D=u^2$. Over a fixed number field, the interpolation points and values have polynomial bit length. The numerators and denominators in the interpolation also have polynomial bit length, as follows by bounding the minors of a Vandermonde matrix of polynomial dimension using their sums of products.

**For $q=2,1/2$, one binary board suffices (checked against the prose proof).** Set $t=n+1, B=2^t$. Each coefficient $[Y^j]P(Y)$ is at most $2^n<B$, so it can be read directly from the $j$th base-$B$ digit of $P(B)$. For $q=1/2$, read the $(D-j)$th base-$B$ digit of $B^DP(1/B)$, where $D$ is the degree bound above. In both cases, a single enlarged board yields the coefficients without carries. The numerator and denominator of the exact rational output have polynomial bit length. Evaluating the actual binary boards for a single edge, a 3-vertex path, and a 4-cycle yielded counts of 3, 5, and 7, respectively.

## Reduction for Roots of Unity

Suppose $q^d=1$ and $a=q^2\ne1$, and take $p$ to be a multiple of $d$. The term $(L-1)F+pG$ vanishes modulo $d$. After extracting the prefactor $q^m$, the factor for each edge is $a^{-x_i(1-x_j)}$. Assigning vertex $i$ weight $a^{\mathrm{out}(i)}z_i$ gives
$$
 q^{-m}D_B(q)=\sum_x\prod_i z_i^{x_i}\prod_{ij\in E}a^{x_i x_j}.
$$
Replace each original edge by a path of three edges and assign weights $b,c$ to its two new vertices. Fixing the endpoint states $x,y$ and summing over the internal states gives
$$
 H_{xy}=1+b a^x+c a^y+bc a^{x+y+1}.
$$
With $c=-(1+ba)/(a(1+ba^2))$, this becomes
$$
 H_{11}=0,\quad H_{10}=(1+ba)(1-1/a),\quad
 H_{01}=b(a-1)^2/(1+ba^2),\quad
 H_{00}=\frac{(a-1)(1+ba(a+1)+b^2a^2)}{a(1+ba^2)} .
$$
The polynomial $b(1+ba)(1+ba^2)(1+ba(a+1)+b^2a^2)$ is nonzero and has degree 5. Thus one can choose an integer from $1,\ldots,6$ at which it is nonzero. On the complex unit circle, the uniform choice $b=2$ also works. The last factor is then $1+2a+6a^2$, and the absolute value of the last term is 6, exceeding the upper bound of 3 on the sum of the absolute values of the other two terms.

Multiply each endpoint’s weight by $H_{00}/H_{10}$ for each incidence as a left endpoint and by $H_{00}/H_{01}$ for each incidence as a right endpoint. The edge contribution is then $H_{00}$ for every independent endpoint state. Writing $m$ again for the number of edges of the original graph gives
$$
 D_B(q)=q^{3m}H_{00}^{m}\,\#\mathrm{IS}(G).
$$
The reduction makes one query on a board with weights in $\mathbb Q(q)$, using effectively computable constants. The modified graph has $v+2m$ vertices and $3m$ edges. Taking $p=d(3m+1)$ gives a board of order $(v+2m)(2d(3m+1)+1)$. The input need not include a visibility representation of the original graph.

### Reduction to Binary Entries by Interpolation, Including Order 4

Choose one shift edge $(r,c)$ for bit $i$. Insert $d$ rows immediately after row $r$ and $d$ columns immediately after column $c$, and connect the added rows and columns by the identity matching in their insertion order. Keep the original edge and connect row $r$ to added column $\ell$ and added row $\ell$ to column $c$. When using several gadgets, choose distinct original rows and distinct original columns. Each matching projects to a matching on the original board. There is always exactly one extension that fixes the added points. A second, swapped extension exists precisely when the matching uses the designated edge.

The fixed extension changes the inversion count by a multiple of $d$. For each original point, the $d$ points in an added block all give the same comparison, and comparisons between two added blocks occur in groups of $d^2$. A local swap exchanges two values. Exactly $\ell-1$ points lie strictly between them in both position and value, so the inversion count increases by $2\ell-1$. With several swaps, the row intervals are pairwise disjoint, as are the column intervals, so the same calculation applies to each swap in turn. The multiplier when the designated edge is used is therefore $\lambda=1+q^{2\ell-1}$. For odd order, choose $\ell=(d+1)/2$ to obtain $\lambda=2$. For even order $d>2$, choose $\ell=1$ to obtain $0<|1+q|\ne1$, since absolute value 1 would imply that $q$ is a primitive cube root of unity. In both cases the powers $\lambda^t$ are pairwise distinct.

Group the vertices that require the same weight. Starting from a 3-regular bipartite graph, there are at most $s≤16$ weight types, from the four roles consisting of the original left and right vertices and the two internal roles, combined with outdegrees from 0 to 3. If group $j$ contains $n_j$ vertices, the original sum is a polynomial of degree at most $n_j$ in that group’s weight. On every line belonging to group $j$, insert gadgets at $t_j$ distinct stages and query the entire grid of values $\lambda^{t_j}$ for $0≤t_j≤n_j$. If more stages are needed, increase $p$ while keeping it a multiple of $d$. After interpolation, substitute the target group weights. The number of queries is $\prod_j(n_j+1)≤(v+2m+1)^{16}$. Each binary board has at most three 1s in each row and column, and its order increases by at most $d(v+2m)^2$. This space-saving version, which places gadgets only at designated rows, was checked in the prose proof and in a script.

The Lean binary board inserts $d$ rows and columns immediately after every original row and column. It matches the added blocks using the permutation $T$ that shifts every line and allows swap edges only at designated rows. Its order is $(d+1)$ times that of the original weighted board. This version also has maximum support degree 3. Once the original weighted board is fixed, the widths of the added blocks and the order of the binary board are independent of the weights queried. For a 3-regular bipartite graph, numbering the original vertices first, followed by the first internal vertices of all edges and then the second internal vertices, gives exactly four roles for the compensated activities. The original left and right vertices have activities $a^3(H_{00}/H_{10})^3,\ a^3(H_{00}/H_{01})^3$, respectively, and the internal vertices have activities $ab,c$. Roles with identical values may be counted separately. The query count is at most $(v+2m+1)^4$. Lean also derives from $3v=2m$, by 3-regularity, that the board already has enough stages. The theorem below first chooses the terminal positions, the four weights, and the nonzero constants for each $q$, and then quantifies over all input graphs.

## Exact Evaluation at Fixed Points

|Fixed $q$|Conclusion|Inputs and reduction|
|---|---|---|
|0|Product of the diagonal entries, using a linear number of multiplications|Only the identity permutation has zero inversions|
|−1|Determinant, computable in polynomial time|Standard determinant algorithm|
|1|#P-hard|Published theorem for the binary permanent|
|2, 1/2, and other nonzero algebraic numbers that are not roots of unity|#P-hard|Binary boards of support degree 2. Interpolation in general, one query for 2 and 1/2|
|Primitive cube roots of unity|#P-hard|Binary boards of support degree 3. Theorem 3.3 gives the known Mod₃P-hardness result|
|Primitive fourth roots of unity $i,-i$|#P-hard|Binary boards of support degree 3. The polynomial-time algorithm below applies to binary boards of support degree 2|
|Primitive sixth and eighth roots of unity|#P-hard|The same reduction to binary entries, with the same polynomial query bound|
|Other roots of unity of order $d>2$|#P-hard|Weights in $\mathbb Q(q)$. Interpolation reduces to binary inputs|
|Fixed transcendental number|#P-hard when the polynomial is returned as its standard coefficient list|Since $\mathbb Q(q)\cong\mathbb Q(Y)$, summing the coefficients for an integer matrix gives its permanent. The bit complexity of numerical complex output is undefined without a specified finite representation|

All #P-hardness claims concern polynomial-time reductions to an oracle that returns exact values. Oracles that return only complex absolute values, samples, or approximations pose separate problems. The algebraic evaluation point is fixed, and values are returned as rational coordinates in a fixed basis of its number field. The points can be chosen effectively. Concluding from #P-hardness that a problem lies outside FP requires the assumption FP ≠ #P.

## The Fourth-Root Exception for Support Degree 2 (Prose Proof)

In the bipartite support graph of a binary board, a path has either no perfect matching or a unique one, and an even cycle has exactly two. Assign a choice bit $x_i$ to each cycle. The inversion count $d(x)$ is a multilinear quadratic polynomial with integer coefficients because each potential inversion depends on at most two bits. All mixed coefficients are even. Indeed, changing the choices on cycles relative to a reference matching amounts to composing with disjoint permutations, so $(-1)^{d(x)}$ factors into a constant sign and one sign factor for each bit. All coefficients can be recovered in polynomial time from the reference permutation and the permutations obtained by changing just one or two bits.

Thus $D_A(i)=\sum_x i^{Q(x)}$, where $Q$ is quadratic modulo 4 and its mixed coefficients are 0 or 2. Write the terms involving one variable as $x(a+2p(y))$, where $p$ is a linear parity of the remaining bits. If $a$ is odd, summing over $x$ gives the factor $(1+i^a)i^{-a p(y)}$. Expanding the parity modulo 4 gives linear terms and quadratic terms with even coefficients. If $a$ is even, the sum contributes a factor of 2 only when $p(y)=a/2\bmod 2$ and vanishes otherwise. This affine constraint can be used to eliminate another bit. When $p=0$, the sum is immediately 0 or 2. Substituting affine bit expressions preserves the same quadratic form, so the elimination can be iterated in polynomial time. The value at $-i$ follows by complex conjugation. General weighted matrices of support degree 2 allow arbitrary activities for the individual bits, so the result for binary inputs does not apply to them.

This elimination also agrees with the published polynomial-time algorithm for periodic quadratic half Gauss sums. Replacing each linear term $a_ix_i$ by $a_ix_i^2$ preserves its value on bits, and increasing $x_i$ by 2 changes the resulting polynomial by a multiple of 4. The even coefficients of the cross terms ensure this divisibility. [Classical simulation of quantum circuits by half Gauss sums, Theorems 1 and 7](https://arxiv.org/pdf/1812.00224)

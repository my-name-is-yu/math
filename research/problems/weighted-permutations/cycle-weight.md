# A Construction That Eliminates Cycle Weights

## A Board That Averages Out the Cycle Count

Place $n-1$ selection matrices after the input matrix $A$ of order $n$, and connect the last block back to the first. Order both rows and columns lexicographically by (block index, index within the block). The board has order $n^2$ ($n\ge 1$). Stage $j$ ($j=2,\ldots,n$) has width $n$. In its first $j$ rows and columns, row $i<j-1$ has weight 1 in columns $i$ and $i+1$, and row $j-1$ has weight $X^{j-1-k}$ in column $k<j$. The remaining diagonal entries are 1, and all other entries are 0. Indices start at 0.

- The choice $k$ at each stage determines the permutation that inserts the last element at position $k$. Composing the stages in order gives a permutation $\tau$ that ranges over all permutations exactly once, and the sum of the selected exponents is $\mathrm{inv}(\tau)$.
- Let $\sigma$ be the permutation in the $A$ block. The first-return map to the first block is $\tau\sigma$, so the number of cycles on the full board is $\mathrm{cyc}(\tau\sigma)$. Inversions between distinct blocks occur only when one of the edges runs from the last block back to the first, and their total is always $\Delta=(n-1)n^2$.
- Writing $W_A(\sigma)=\prod_i a_{i,\sigma(i)}$, the value of the constructed board is

$$D_{B_A(X)}(q,\alpha)=q^\Delta\sum_\sigma q^{\mathrm{inv}(\sigma)}W_A(\sigma)
\sum_\tau(qX)^{\mathrm{inv}(\tau)}\alpha^{\mathrm{cyc}(\tau\sigma)}.$$

When $qX=1$, the inner sum is independent of $\sigma$. When $qX=-1$, the identity $\mathrm{sgn}(\tau)=\mathrm{sgn}(\tau\sigma)\mathrm{sgn}(\sigma)$ leaves a factor of $\mathrm{sgn}(\sigma)$ in the outer sum. Each new label either forms a singleton cycle or is inserted into an existing cycle, which gives a product formula for the cycle-count generating function. Thus, over any field, for $q\ne 0$ and $\eta=\pm1$, we have

$$\boxed{D_{B_A(\eta/q)}(q,\alpha)=q^{(n-1)n^2}
\prod_{h=0}^{n-1}(\alpha+\eta h)\;D_A(\eta q,1).}$$

In characteristic zero, the two products have only one common zero, $\alpha=0$. If $q\notin\{0,\pm1\}$, the falling product can be used for negative integers $\alpha$, and the rising product can be used for all other nonzero values of $\alpha$. Negative integers require separate treatment when $q=1$ because the falling product yields $D_A(-1,1)$, which is the determinant. The symmetry $D_A(-q,-\alpha)=(-1)^nD_A(q,\alpha)$ applies throughout.

If entries in a number field are allowed, one evaluation on the line can be replaced by one board of order $n^2$. Even if entries are restricted to nonnegative integers, the left-hand side has degree at most $b=n(n-1)/2$ in $X$, so it can be recovered by polynomial interpolation from the $b+1$ boards with $X=0,\ldots,b$. The inputs on the line in the inversion-weight reduction may be binary. The powers of $X$ require $O(n\log(n+1))$ bits. With arithmetic in a fixed number-field basis, the required exponents of $q$ and $\alpha$, the bit lengths of the denominators, and the logarithm of the number of terms are all bounded by polynomials in the input size. The reduction is deterministic and includes interpolation and division by the nonzero factors.

### Symbolic Output for Transcendental Parameters

As in the inversion-weight reduction, pairs involving transcendental parameters can be handled if the output convention specifies a normal form over a function field. If $q$ is transcendental, take $q$ as the first element of a transcendence basis, add $\alpha$ if necessary, and choose a fixed field basis for the finite algebraic extension. The quantity $D_A(\eta q,1)$ obtained from one of the two averages is a polynomial in $q$ alone. Recover it from its coordinates in the field basis, expressed as reduced fractions, and substitute $q=\eta$ to obtain $\mathrm{per}\,A$. If $q$ is algebraic and only $\alpha$ is transcendental, the rising product can be used under the rational-function output convention with $\alpha$ as an indeterminate, reducing to the line at algebraic $q$ (if $q=-1$, apply the simultaneous sign change first). For a fixed representation and integer inputs, there are at most two variables, and the degrees and coefficient bit lengths are polynomially bounded. These corollaries concern exact symbolic output.

### Scope of the Construction for Binary Boards

For a binary input $A$, insert $d$ auxiliary wires between each pair of consecutive original wires. Set $h=d(n-1)$, let $m=n+h$ be the width, and let $L=n+2$ be the number of stages. Two wiring stages move the auxiliary wires from the end into the gaps and return them to the end at the final stage. For an insertion of length $\ell$, the moving original wire forms $2d\ell$ inversions with the auxiliary wires. Dividing the board value by the known factor $q^{(L-1)m^2+dn(n-1)}\alpha^h$ gives the inner weight $z^{\mathrm{inv}(\tau)}$, where $z=q^{1+2d}$.

If $q$ is nonzero and is not a root of unity, $d=0,\ldots,b$ gives $b+1$ distinct points, so both averages can be recovered using only binary inputs. If the order of $q$ is odd and greater than 1, a suitable $d$ gives $z=1$. If the order is congruent to 2 modulo 4 and greater than 2, a suitable $d$ gives $z=-1$. Each choice applies when its corresponding product is nonzero. If the order is divisible by 4, no odd power of $q$ equals $\pm1$. Hardness at $(i,\pm i)$ remains open for this auxiliary-wire construction with binary entries. The result for nonnegative integer inputs covers both points. The general formula for the binary version is given in prose. Its coefficients were checked on 2,120 boards covering every binary input of orders 1 through 3 and $d=0,\ldots,3$.

## Differences Observable at Small Orders

We scanned 2,500 points by taking each coordinate from the 46 roots of unity of order at most 12 together with $\pm2$ and $\pm1/2$. The Lie dimensions are for linear transformations of all $n^2$ input variables that preserve the polynomial up to scalar and that preserve it exactly, in that order. The Hessian statistic is the maximum rank of the Hessian in the ambient variables at a smooth zero. We also checked $(3,5)$ separately.

| Point | Count | Single mask | Lie dimension $n=4$ / $n=5$ | Hessian $n=4$ / $n=5$ | Dimension of the span of first partial derivatives |
|---|---:|---|---|---|---|
| Two determinant points | 2 | det | 31,30 / 49,48 | 8 / 10 | 16 / 25 |
| Two permanent points | 2 | per | 7,6 / 9,8 | 16 / 25 | 16 / 25 |
| Other points | 2496 | Neither | 7,6 / 9,8 | 16 / 25 | 16 / 25 |

For the Hessian lower bounds, we chose a smooth zero and a nonzero minor over a finite field containing the requisite primitive roots. We then lifted these to a characteristic-zero witness by solving a linear equation for $x_{00}$ in terms of the other variables. The upper bound at the determinant points follows from the rank-$n-1$ normal form. The monomial supports of the first partial derivatives are distinguished by the missing row and column. We solved the Lie conditions separately for each weight under diagonal row and column transformations. We make no claim about the classification of Lie dimensions beyond the finite grid.

Set $\varepsilon_+=(-1)^{(\mathrm{inv}+\mathrm{cyc}-n)/2}$ and $\varepsilon_-=(-1)^{(\mathrm{inv}-\mathrm{cyc}+n)/2}$. The coefficient at $(i,i)$ is $i^n\varepsilon_+$, and the coefficient at $(i,-i)$ is $i^{-n}\varepsilon_-$. Their ratio is $\mathrm{sgn}(\sigma)$. The table gives the **number of solutions** for entrywise $\pm1$ masks that reproduce $\varepsilon$ itself.

| $n$ | Reproducing $\varepsilon_+$ with per / det | Reproducing $\varepsilon_-$ with per / det |
|---|---|---|
| 2 | 4 / 4 | 4 / 4 |
| 3 | 0 / 16 | 16 / 0 |
| 4, 5, 6 | 0 / 0 | 0 / 0 |

Thus, at order 3, the masks at $(i,-i)$ are for the permanent. The obstruction from order 4 onward is already visible on four points. When two bits select whether to apply each of two disjoint row swaps, the two types of $2\times2$ coefficient tables have determinants $q^4\alpha^6(1-q^2)$ and $q^6\alpha^2(\alpha^2-1)$, respectively. If both coordinates are nonzero and $(q^2,\alpha^2)\ne(1,1)$, at least one table is invertible. Placing that table in each of $\lfloor n/4\rfloor$ independent blocks and leaving the remaining points fixed yields rank $2^{\lfloor n/4\rfloor}$. The coefficient table for a single mask factors as a product over the two sets of rows and has rank at most 1. The permutation sign factors in the same way. Hence a linear combination of determinants and permanents of the same order with constant masks requires at least $2^{\lfloor n/4\rfloor}$ masks, even when both types of terms are used. This lower bound is specific to mask representations.

## Comparison with the Earlier Board

We enumerated the accepted permutations, which correspond to independent sets in the original visual representation board. The table lists the cycle counts with multiplicity. The checking script outputs both statistics for all 36 permutations, including the rejected ones.

| Graph | Order | Accepted / Rejected | Inversion count for accepted permutations | Cycle counts for accepted permutations |
|---|---:|---|---:|---|
| One edge | 57 | 3 / 1 | 54 | 7,27,29 |
| Path on 3 vertices | 117 | 5 / 3 | 112 | 13,33,35,55,55 |
| Triangle | 214 | 4 / 4 | 254 | 44,48,50,78 |
| Path on 4 vertices | 177 | 8 / 8 | 168 | 21,41,43,63,63,63,83,85 |

Even for a single edge, there are two distinct independent-set sizes and three distinct cycle counts. The insertion board makes the sum of all cycle weights the same for each input permutation, removing the need to make the cycle counts equal across independent sets.

## Primary Sources and Results Underlying the Hardness Claims

Kimoto–Wakayama's quantum $\alpha$-determinant contains the factor $b^{n-\mathrm{cyc}(\sigma)}q^{\mathrm{inv}(\sigma)}$. Assigning commuting variables to monomials with a fixed ordering, setting $b=1/\alpha$, and multiplying the entire expression by $\alpha^n$ gives the coefficients used here. Their paper studies cyclic modules of quantum matrices. The combination of the two statistics has a precedent. In the sources we reviewed, we found no application to computational complexity of the two averages obtained using the explicit board above. Priority remains unverified. [Kimoto–Wakayama, opening definition and Proposition 3.4](https://arxiv.org/pdf/math/0606123)

For the fermionant, Mertens–Moore's Theorem 1.1 establishes #P-hardness for integers $k>2$, and Theorem 1.2 establishes $\oplus$P-hardness for $k=2$. The **#P-hardness** claim in the table above, including $k=2$, relies on de Rugy-Altherre's Theorem 1, Corollary 1, and Appendix B. Corollary 1 also covers binary matrices. The known overall factor $(-1)^n$ arising from the sign convention does not affect computational complexity. [Mertens–Moore, original paper](https://theoryofcomputing.org/articles/v009a006/v009a006.pdf) · [de Rugy-Altherre, original paper](https://arxiv.org/pdf/1309.2156)

Hardness at every fixed algebraic point on the $q$-line uses the inversion-weight reduction. We make no claim that the Hung–Kuo result alone covers every root of unity. For the ordinary permanent of a binary matrix, we use Valiant's theorem. Inversion-weight reduction · [Hung–Kuo §3](https://arxiv.org/pdf/2302.08083) · [Valiant](https://doi.org/10.1016/0304-3975(79)90044-6)

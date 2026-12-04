# First Derivatives of the Weight

## One Binary Board and Two Signs

Let $J$ be the all-ones matrix. Let $n\ge2$, and let $i,j$ be distinct labels in the upper half. Count fixed points as cycles of length 1, and define $W_s(A)=\sum_p\operatorname{sgn}(p)s(p)\prod_r A_{r,p(r)}$.

$$B(A)=\begin{pmatrix}0&A\\J&0\end{pmatrix},\qquad
W_{\rm cyc}(B(A))=(n-2)!\operatorname{per}(A),\qquad
W_{[i\sim j]}(B(A))=-(n-2)!\operatorname{per}(A).$$

1. Let $\sigma$ be the permutation from the upper half to the lower half and $\tau$ the permutation back. The return permutation on the upper half is $\rho=\tau\sigma$. The weights in the lower half are always 1. For fixed $\sigma$, as $\tau$ varies, $\rho$ ranges over all permutations exactly once.
2. The cycles on the board are obtained by doubling the lengths of the cycles of $\rho$. Whether two labels in the upper half lie in the same cycle is also preserved. The sign of the board permutation is $(-1)^n\operatorname{sgn}(\rho)$. Thus, for a statistic $f$ of the return permutation, the value on the board is $(-1)^n\operatorname{per}(A)\sum_\rho\operatorname{sgn}(\rho)f(\rho)$.
3. For the cycle count, differentiate the falling factorial $\sum_\rho\operatorname{sgn}(\rho)x^{\mathrm{cyc}(\rho)}=\prod_{h=0}^{n-1}(x-h)$ at 1. Its derivative at this simple root is $(-1)^{n-2}(n-2)!$. For the same-cycle statistic, multiply by the transposition of the two labels. The cycle count increases by 1 if the labels are in the same cycle and decreases by 1 if they are in different cycles. The sum of the signs over all permutations is 0, and multiplication by the transposition reverses the sign. Hence the signed sum of the same-cycle indicator is the negative of the signed sum of the cycle count.

The identities hold over any commutative ring. Recovery uses characteristic zero and requires exact division by the factorial. If the input is binary, then $B$ is also binary and has order $2n$. The #P-hardness claim concerns signed outputs. The hardness does not carry over directly to finite precision. For example, modulo 2, $\mathrm{cyc}\equiv n+\mathrm{inv}$ and the number of even-length cycles is congruent to $\mathrm{inv}$, so these two first moments are easy to compute modulo 2.

The signs in this report follow the convention that the weight is $\operatorname{sgn}\cdot\mathrm{cyc}$. The two statistics give values of equal magnitude and opposite sign on the same board. This identity and its use in classifying the tangent plane are separate observations.

### The Tangent Plane and General Invertible Inputs

The coefficient of $\varepsilon$ in $(q,\alpha)=(-e^{u\varepsilon},e^{v\varepsilon})$ is $uW_{\rm inv}+vW_{\rm cyc}$. For $v=0$, evaluate the first-order inversion term. For $v\ne0$, subtract $uW_{\rm inv}(B)$ from the value on $B$ and divide by $v(n-2)!$. At the other determinant point, reversing both signs simply multiplies the entire expression by $(-1)^n$. In the inversion direction, one can use the two-direction interval partition from the first-order formula and column repair for corank at most 2. Over a field, using a standard admissible matrix multiplication exponent $\omega>2$ takes $O(N^\omega)$ ring operations. Direct enumeration of complementary minors suffices to establish polynomial time. First-order formula

Although the board in the binary reduction is singular, computing $W_s/\det$ only on invertible integer matrices suffices to recover the general permanent for both $s=\mathrm{cyc}$ and the same-cycle indicator. Interpolate $W_s$ on $B+tI$, a matrix of order $N=2n$. As a polynomial in $t$, $W_s$ has degree at most $N$. The determinant is monic of degree $N$, so at least $N+1$ of any $2N+1$ distinct nonnegative integer values of $t$ give invertible matrices. At those points, multiply the ratio by the determinant and recover the value at $t=0$. This is a Turing reduction to invertible **integer** inputs.

## Marked Cycles, Two Labels, and the Inverse Matrix

Let $H(S)$ be the sum of the monomials associated with permutations of $S$ consisting of a single cycle. For a singleton, it is the corresponding diagonal entry. Let $A[T]$ denote the principal submatrix on $T$. The identity holds for arbitrary inputs.

$$W_{\rm cyc}(A)=\sum_{\emptyset\ne S\subseteq[N]}
 (-1)^{|S|-1} H(S)\det A[S^c].$$

For $W_{[i\sim j]}$, restrict the same sum to $S\supseteq\{i,j\}$. A permutation has a unique cycle to mark exactly when the two labels lie in the same cycle. If $A$ is invertible, Jacobi's identity for principal minors replaces $\det A[S^c]$ by $\det(A^{-1}[S])$ in the expression for the ratio $W_{\rm cyc}/\det A$. In general, this expression has exponentially many terms.

For $F=\det(I-XA)$ with $X=\operatorname{diag}(x_i)$, we have

$$W_{\rm cyc}(A)=(-1)^N[x_1\cdots x_N]F\log F.$$

The sign follows by differentiating $[x_1\cdots x_N]F^j=\sum_\sigma(-j)^{\mathrm{cyc}(\sigma)}W_A(\sigma)$ at $j=1$, where $W_A(\sigma)=\prod_i a_{i,\sigma(i)}$. In particular, the ordinary derivative of the $\alpha$-permanent at $\alpha=-1$ is $(-1)^{N+1}W_{\rm cyc}$.

An affine combination of the pairwise same-cycle indicators cannot in general represent $\mathrm{cyc}$. For three labels, suppose such an expression consists of a constant and three indicator terms. The identity permutation forces the constant to be 3, and the three transpositions force all three coefficients to be $-1$. The expression then predicts 0 for a 3-cycle, whose cycle count is 1. Varying the input gives the following relation. Let $A^{ij}$ be the matrix obtained by swapping rows $i$ and $j$ of $A$.

$$2W_{[i\sim j]}(A)=\det A-W_{\rm cyc}(A)-W_{\rm cyc}(A^{ij}).$$

The signed change in the cycle count thus also allows the first-order same-cycle deformation to be recovered from two evaluations of the cycle-count term.

### When Deleting Two Vertices Leaves a DAG

Assume that the remaining vertices admit a topological order after their self-loops are removed. Label the two deleted vertices 1 and 2, and extend the two paths $1\to2$ and $2\to1$ simultaneously. Their initial endpoints are $(1,2)$. Process each internal vertex $v$ in topological order. Either (a) leave $v$ unused and multiply by its loop weight $a_{vv}$, (b) extend path 1 from its endpoint $r$ to $v$ and multiply by $-a_{rv}$, or (c) do the same for path 2. Finally, close the paths from endpoints $(r,s)$ by multiplying by $-a_{r2}a_{s1}$. Each internal vertex is processed only once, so the paths are vertex-disjoint. There are no nontrivial cycles consisting only of internal vertices, and every unselected vertex contributes a self-loop. The overall sign is determined by the parity of the number of used internal vertices plus 1. There are $O(N^2)$ states, the running time is $O(N^3)$, and every internal vertex without a self-loop must be covered by one of the two paths.

## The Scope of Tractable Cycle Statistics

| Statistic $s$ | Exact evaluation over the integers | Justification |
|---|---|---|
| Number of fixed points | Polynomial time | $\sum_i a_{ii}\det A[[N]\setminus\{i\}]$ |
| Number of cycles of length $k$, for fixed $k$ | Polynomial time | Restrict the principal-minor sum above to sets of size $k$. Direct evaluation takes $O_k(N^{k+3})$. |
| Parity of the number of fixed points | Two determinant evaluations | If $A'$ is obtained by reversing the signs of the diagonal entries, then $2W=\det A-\det A'$. |
| Number of even-length cycles | #P-hard on binary inputs | Every cycle supported by $B$ has even length, so $W=W_{\rm cyc}$. |
| Total number of cycles | #P-hard on binary inputs | Reduction with a positive factorial multiplier |
| Whether two specified labels lie in the same cycle | #P-hard on binary inputs | Reduction with a negative factorial multiplier |

The parity of the number of fixed points cannot in general be expressed as a sum of functions that each depend on a fixed number of rows. Consider $m$ independent blocks of three labels, with a choice between the identity and a 3-cycle in each block. The parity of the number of fixed points is the parity of the $m$ bits or its complement, so its multilinear degree over the rationals is $m$. A term that reads at most $r$ rows depends on at most $r$ bits. When $m>r$, adding more terms cannot reach degree $m$. The two-determinant evaluation works because the sign changes on the selected diagonal entries multiply independently. The same argument applies to the parity of the number of hits in any specified set of cells. Tractable directions are closed under linear combinations with fixed scalars and include known bounded-row patterns and the known formulas for record statistics.

**There is a dichotomy for sums of polynomial functions of cycle lengths (the combinatorial argument is given in prose).** Fix $s_P(p)=\sum_{C}P(|C|)$ with $P\in\mathbb Q[X]$. After marking a cycle of length $k$, the signed sum over all permutations of the remaining labels vanishes if at least two labels remain. Thus only return cycles of lengths $n$ and $n-1$ contribute to the formula for $B$. There are $(n-1)!$ choices of marked cycle in the first case and $n(n-2)!$ in the second. On the board itself, the cycle lengths are doubled, so

$$W_{s_P}(B(A))=(n-2)!\,[nP(2n-2)-(n-1)P(2n)]\operatorname{per}(A).$$

The same coefficient formula holds for arbitrary cycle-length weights. If the bracketed expression vanishes identically, then $P(2n)/n=P(2n-2)/(n-1)$ for every $n\ge2$, so $P(X)=cX$ as a polynomial. In this case, $W_{s_P}=cN\det A$. For every other $P$, the bracketed expression is nonzero for all sufficiently large $n$. Smaller inputs can be padded with an identity block to increase their order while preserving the permanent. Hence every other $P$ gives a #P-hard problem on binary inputs. Changing the weights at finitely many lengths adds a linear combination of tractable fixed-length directions, so the same dichotomy extends to weights that are eventually polynomial.

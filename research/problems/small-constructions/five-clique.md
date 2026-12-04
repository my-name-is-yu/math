# Clique Sums in 5-Partite Graphs

## 1 Two Intermediate Tables for Five Vertices

Let the vertices be $x,y,z,b,c$, and let $A_{ij}$ be an independent $N\times N$ matrix for each edge. We may assume that $N=2^m$. For other sizes, pad the label sets and set to zero all weights incident to the added labels. Index the rows of $I$ by $(s,u)$ and its columns by $(v,w)$, and set $I_{su,vw}=[s=v][u=w]$. Setting $K=I$ in the following sum gives the 5-clique sum.

$$
\sum_{s,u,v,w,z,b,c}
 L(s,u,z,b)\,K_{su,vw}\,R(v,w,z,c)\,A_{bc}(b,c).
$$

Here $L=A_{xy}(s,u)A_{xz}(s,z)A_{xb}(s,b)A_{yb}(u,b)A_{zb}(z,b)$ and
$R=A_{yz}(w,z)A_{xc}(v,c)A_{yc}(w,c)A_{zc}(z,c)$.
The notation $L,R$ specifies the expression. The algorithm does not construct these four-index tables.

### The Folded Part

Fix a shift $f$ and set $s=p,u=q,v=q\oplus f,w=p\oplus f$. Allow an arbitrary additional factor $M_f(p,q)$. The edges $xz$ and $yz$ both become functions of $(p,z)$, so the edge $qz$ disappears. The factor $M_f$ can be absorbed into the weight of the edge $(p,q)$.

Write the remaining edge weights as $B_{ij}$. For each fixed $p$, it suffices to compute the following two matrices.

$$
 U_p(b,c)=\sum_q B_{pq}(p,q)B_{qb}(q,b)B_{qc}(q,c),\qquad
 V_p(b,c)=\sum_z B_{pz}(p,z)B_{zb}(z,b)B_{zc}(z,c).
$$

Each requires one square matrix multiplication. Multiply $U_p,V_p,B_{bc}$ entrywise, include the remaining factors $B_{pb},B_{pc}$, and sum over all indices. The cost per shift is $N^{1+\omega+o(1)}$, or $N^{3+o(1)}$ under the idealized assumption. An implementation using ordinary triple loops has exponent 4, so this step also benefits from $\omega=2$.

### The Correction Part

Let $K=\sum_\lambda d_\lambda b_\lambda b_\lambda^\top$. Each $b_\lambda$ chosen below has length $N^2$ and is supported on at most $N$ pairs $(s_j,u_j)$. For example, the left projection table is
$$
 \widetilde L_\lambda(z,b)=A_{zb}(z,b)
  \sum_j \big[b_\lambda(s_j,u_j)A_{xz}(s_j,z)\big]\,
  \big[A_{xy}(s_j,u_j)A_{xb}(s_j,b)A_{yb}(u_j,b)\big]
$$
and can be constructed by multiplying a $z\times j$ matrix by a $j\times b$ matrix. The right projection table is constructed similarly. Finally, combine $(\lambda,z)$ into a single contraction index, form $\widetilde L^\top\operatorname{diag}(d)\widetilde R$, and take its inner product with $A_{bc}$. Using square matrix multiplication separately for each $\lambda$ also gives a total cost of $|\Lambda|N^{\omega+o(1)}$ for constructing the projection tables and computing the final sum. The factor $A_{bc}$ need only be applied once, to the final $N\times N$ table.

## 2 Combining Many Swaps into One Shift

At each bit position, let $P$ swap the two bits in the pair, and let $C=I-P$. Let $W_h$ be the sum of tensor products with **$C$ in exactly $h$ positions** and $P$ in all other positions ($W_{m-h}$ in the manuscript). Every $W_h$ preserves $g=s\oplus u$ and $t=|g|$. Thus the coefficients $c_h(t)$ can be chosen separately for each distance. Fix a degree $d$ and set $T=\sum_{h=0}^d c_h(t)W_h,\ B=I-T$.

**Aggregation identity.** The contribution of $T$ is the sum of the folded computations in §1, one for each shift with $|f|\le d$. Writing $r=|f|$, the factor to apply to the edge weight is
$$
 M_f(p,q)=[\operatorname{supp}(f)\subseteq\operatorname{supp}(p\oplus q)]
 \sum_{h=r}^{d}c_h(|p\oplus q|)(-1)^{h-r}
                     \binom{|p\oplus q|-r}{h-r}.
$$
If the inclusion fails, the weight is zero. Indeed, at every position where $f$ has a 1, the bits of $p$ and $q$ must differ, and the diagonal entry $+1$ of $C$ must be used. At the other positions, the swap coefficient of $P$ is 1. The additional $h-r$ positions where the swap coefficient $-1$ of $C$ is used can be chosen only from the remaining positions where $p$ and $q$ differ. This determines both the sign and the binomial coefficient. Partial swaps with different $h$ or different fixed bit values use the same network whenever they have the same $f$. Their only difference is the weight on the existing edge $pq$. For $d=\lfloor\eta m\rfloor,\ 0<\eta<1/2$, the number of folded computations is $\sum_{r\le d}\binom mr\le N^{H_2(\eta)+o(1)}$. The $O(N^2\operatorname{poly}(m))$ cost of constructing the weights also fits within the budget for each computation.

## 3 Interpolation by Distance Between Labels

Use the one-bit orthogonal basis $e_{00},e_{11},e_{01}+e_{10},e_{01}-e_{10}$. In a tensor-product basis word, let $t$ be the total number of factors of the last two types, and let $j$ be the number of factors of the last, antisymmetric type. On the support of this basis vector, $g$ is fixed and $|g|=t$. The eigenvalue of $W_h$ is $(-1)^j(-2)^h\binom jh$. This follows because $P$ has eigenvalue $-1$ only on the last type, and $C$ has eigenvalue 2 there and zero elsewhere.

Set $d_t=\min(t,d),\ a_t=\lfloor(t-d_t)/2\rfloor$. Take the degree-$d_t$ polynomial
$$
 Q_t(X)=(-1)^{a_t}\sum_{h=0}^{d_t}(-2)^h\binom{X-a_t}{h}
       =\sum_{h=0}^{d_t} c_h(t)(-2)^h\binom Xh
$$
and set the coefficients for larger $h$ to zero. At the integer points $a_t\le j\le a_t+d_t$, the binomial theorem gives $Q_t(j)=(-1)^j$. Hence the eigenvalue $1-(-1)^jQ_t(j)$ of $B$ vanishes throughout this band. Both computations remain valid when the coefficients depend on distance. In the folded computation the distance is a function of $p,q$, and in the projection it is a scalar for each basis word. With the unnormalized basis, $d_\lambda$ is the eigenvalue divided by the squared norm of the basis vector.

The contribution of a single bit position to the score $2j-t$ is $0,0,-1,+1$, respectively. Thus the generating function counting basis words by score is exactly
$$
 (X^{-1}+2+X)^m=X^{-m}(1+X)^{2m}.
$$
Including the effects of rounding, all scores satisfying $-d-1\le 2j-t\le d$ are eliminated. Additional scores outside the band may also be eliminated, and an upper bound suffices. Summing the two binomial tails gives
$$
 |\Lambda|\le N^{2H_2((1-\eta)/2)+o(1)}.
$$
For example, one can scan all $N^2$ basis words, discard those in the band, and enumerate the nonzero entries of the remaining words within the budget. No step constructs all entries of the input tables $L,R$.

**Operation count.** With $H_2$ denoting binary entropy, the exponent in the upper bound under $\omega=2$ is
$$
 \max\{3+H_2(\eta),\quad 2+2H_2((1-\eta)/2)\}.
$$
At $\eta=47/160=0.29375$, the two terms are at most $3.873516228$ and $3.873656047$, respectively. Both are **less than 3.873657**. The factor incurred by rounding $N$ up to the next power of two does not affect the exponent. This is a count of operations over a field. It makes no claim of the same bit complexity for rational inputs of arbitrary bit length.

## 4 The Remaining Obstacle for Four Vertices

The standard upper bound for the 4-partite case is $N^{1+\omega+o(1)}$, obtained by fixing the label of one vertex and counting the remaining triangles by matrix multiplication. If one edge is missing, its endpoints can be summed out independently, and the two matrices formed on the common edge can then be paired by an inner product, giving $N^{\omega+o(1)}$. Applying the five-vertex method directly leaves $(\lambda,z,b)$ in the correction table between the three-vertex group and the one-vertex group, so it does not achieve exponent 3. With three groups of sizes $(2,1,1)$, no group contains a two-edge path to fold.

**Proposition for the two-cut scalar sharing model (proof in prose).** Recover the two equality constraints as the sum of arbitrary kernels $H,J$. For $H$, partition the edge matrices as $\{12,14,13\}\mid\{34,23,24\}$. For $J$, partition them as $\{12,34,13\}\mid\{14,23,24\}$. Each side may precompute arbitrary functions of its own inputs and reuse them as often as desired. The contribution is finally expressed as a linear combination of products of a scalar function on the left and a scalar function on the right. The minimum total number of separable products across the two cuts is **$N^3$**. In particular, there is no need to assume that each term rereads the entire input.

Write the edge-variable positions in order as $12(a,x),34(c,y),13(a,c),14(a,u),23(v,c),24(v,u)$. The kernel to be recovered is $E(x,y,v,u)=[x=v][y=u]$. The monomials in the edge variables distinguish these indices. Each separable product contributes a matrix of rank at most 1 to the coefficient matrix whose rows and columns are indexed by the left and right monomials, respectively. For arbitrary functions, the same argument applies to the evaluation matrix obtained by taking each edge matrix to have a single entry equal to 1 and all other entries zero.

- For the first cut, there is a diagonal block for each $c,u$, and the rows are repeated across values of $a$. Its rank is exactly $N\sum_u\operatorname{rank}H^{(u)}_{x\mid(v,y)}$.
- For the second cut, there is an identical block for each $a,c$. Writing $r=\operatorname{rank}J_{(x,y)\mid(v,u)}$, the rank is $N^2r$.
- With $y=u$ fixed, $E$ is the identity matrix in $x,v$, and the restriction of $J$ has rank at most $r$. For each $u$, the corresponding block for the first cut therefore has rank at least $N-r$. The sum of the ranks across the two cuts is thus at least $N^3$. Equality is attained by $H=E,J=0$.

Moreover, consider a partial Fourier sum for the first cut that assigns the coefficient $K_f(x\oplus v)$ to each block with shift $f=x\oplus u=v\oplus y$. If $s$ of the $K_f$ are nonzero, its rank is exactly $N^2s$. For fixed $u$, different $f$ occupy distinct rows and disjoint sets of columns. Each nonzero block therefore contributes rank 1. Reducing the number of frequencies while retaining every shift leaves the rank across this cut unchanged. A lower bound for general arithmetic circuits that reuse intermediate products across the bipartition remains open. Independent rank check

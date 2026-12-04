# Weights with Exceptional Row Pairs

## 1. Polarization of the Exceptional Pairs

Let the exceptional pairs be $(r_i,s_i)$, with $r_i<s_i$, and let their weights be $x_i$. List the remaining $h=n-2k$ rows in increasing order as $t_1,\ldots,t_h$. For columns $j<l$, define the upper triangular entries of the alternating matrix $B_i$ by

$$
 B_i[j,l]=A_{r_i j}A_{s_i l}+x_i A_{r_i l}A_{s_i j}
$$

and set $V[j,a]=A_{t_a j}$. Let $\rho$ be the permutation that orders the original rows as $(r_1,s_1,\ldots,r_k,s_k,t_1,\ldots,t_h)$. The answer is given by the coefficient of the monomial in which every variable occurs exactly once in the following polynomial.

$$
 P(z)=\operatorname{Pf}\begin{pmatrix}
     \sum_i z_i B_i & V\\ -V^{T} & 0
 \end{pmatrix},\qquad
 F_x(A)=\operatorname{sgn}(ρ)(-1)^{\binom h2}
 [z_1\cdots z_k]P(z).
$$

**Proof in words.** Each of the $h$ bottom vertices is matched to a distinct column vertex. The $k$ edges joining the remaining $2k$ column vertices come from the upper-left block, so $P$ is homogeneous of degree $k$. In the desired coefficient, each $B_i$ occurs once, and the two terms in each of its upper triangular entries correspond to the two ways of assigning $r_i,s_i$ to two columns. Reordering the column basis vectors in the exterior product gives the usual signs between distinct pairs, and within each pair only the reversed assignment carries the factor $x_i$. Moving the $h$ bottom basis vectors to the far right gives the sign $(-1)^{h(h-1)/2}$, and reading the input rows in the order given above gives $\operatorname{sgn}(\rho)$. Thus the coefficients agree for every permutation. Even when $n$ is odd, the matrix order $n+h$ is even.

For $k\geq 1$, fix $\epsilon_1=1$ and let the other $\epsilon_i\in\{-1,1\}$ vary. Then

$$
 [z_1\cdots z_k]P(z)
 =2^{1-k}\sum_{\epsilon_1=1}
     \left(\prod_i\epsilon_i\right)P(\epsilon).
$$

In the average over all sign vectors, only terms for which every variable has an odd exponent survive. Since the degree is $k$, every exponent must be $1$. By homogeneity, $\epsilon$ and $-\epsilon$ contribute equally. Computing each Pfaffian by alternating elimination with pivoting takes $O(2^k n^3)$ field operations in total. For $k=0$, the result is the ordinary determinant. Over a commutative ring in which $2$ is not invertible, the original coefficient identity still holds, as does the inclusion–exclusion formula obtained by evaluating at the $0/1$ indicator vectors of all subsets. The field-operation bound is stated for fields of characteristic zero.

With one exceptional pair, only **one** Pfaffian is needed. The algorithm remains polynomial-time with up to $\lfloor\log_2 n\rfloor$ exceptional pairs, and the dense weights on the other $n-2k$ rows may vary arbitrarily. For example, all exceptional weights can be set to $+1$, leaving the set of supported permutations unrestricted. Cross-checking the evaluator against the permutation sum

### Reducing the Pfaffian to Order $2k$ with One Elimination on the Input Matrix

Let $T=V^T$ be the $h\times n$ matrix of unpaired rows. If $\operatorname{rank}(T)<h$, the answer is zero by alternation in the unpaired rows. Otherwise, choose a set $I$ of $h$ independent columns and let $J$ be the remaining $2k$ columns, keeping both sets in their original order. Normalize a basis $U$ for the kernel of $T$ by setting $U[J,:]=\mathrm{Id}$ and $U[I,:]=-T[:,I]^{-1}T[:,J]$. The coefficient involving all colors satisfies

$$
 F_x(A)=\operatorname{sgn}(ρ)\operatorname{sgn}(J,I)\det T[:,I]\;
 [z_1\cdots z_k]\operatorname{Pf}\left(\sum_i z_i U^TB_iU\right).
$$

Changing the column basis to $[U,E_I]$ gives a change-of-basis determinant equal to the sign of the column order $(J,I)$ and transforms the unpaired rows into $[0,T[:,I]]$. The $h$ bottom vertices must be matched to the last $h$ columns, and the remaining alternating form gives the compressed Pfaffian. Scan the column indices $l$ in increasing order and write the rows of $U$ as vectors $U_l$. For the rows $u,v$ of color $i$, accumulate the following term at each $l$ to obtain $U^TB_iU$.

$$
 \left(v_l\sum_{j<l}u_j U_j+x_i u_l\sum_{j<l} v_j U_j\right)\wedge U_l
$$

Updating the two prefix sums suffices, at a cost of $O(nk^2)$ per color. The total cost is therefore **$O(n^3+nk^3+2^k k^3)$** field operations. In particular, **the cost is $O(n^3)$ even for $k=\lfloor\log_2 n\rfloor$**, while the lower bound below shows that the same family requires superpolynomially many masks. Independent implementation over the rationals

### Number of Evaluations of the Same Pfaffian

Consider a model that uses only a linear combination $\sum_d c_d P(v_d)$, where the evaluation points $v_d$ and coefficients $c_d$ are independent of the input matrix. If $x_i\neq -1$ for every $i$, the $2^{k-1}$ evaluations above are optimal in this model. In the first $2k$ columns, set every entry of the upper row of exceptional pair $i$ to $y_i$ and every entry of its lower row to $1$. Fix the remaining rows and columns as an identity block. The corresponding part of $B_i$ is then an alternating matrix with every strictly upper triangular entry equal to $(1+x_i)y_i$. An even-order alternating matrix with every strictly upper triangular entry equal to $1$ has Pfaffian $1$, by induction using the alternating sum in the first-row expansion. Thus, up to a constant factor, $P(v_d)$ is the $k$th power of a linear form in $y$, and the required coefficient is a nonzero constant multiple of $y_1\cdots y_k$. Over the complex numbers, this monomial has Waring rank $2^{k-1}$. This corollary applies under the stated assumptions to the number of evaluations of the fixed matrix pencil $P$ and gives no lower bound for arbitrary Pfaffian representations. [Carlini–Catalisano–Geramita, Waring rank of monomials](https://arxiv.org/abs/1110.0745)

## 2. How Many Masked Determinants Does the Same Family Require?

**Proposition.** Work over a field and suppose that $1+x_i\neq 0$ for every exceptional pair, with $n\geq 2km$ and $k,m\geq 1$. If $F_x(A)=\sum_z c_z\det(A\circ M_z)$ is a polynomial identity, then at least **$m^k$ masks** are required. The entries of each $M_z$ may be arbitrary field constants, including zero.

Allocate $2m$ rows and $2m$ consecutive columns to each exceptional pair. One designated row takes the $a_i$th odd-positioned column, and the other takes the $b_i$th even-positioned column. The remaining $m-1$ rows on each side take the unused columns on their own side in increasing order. Fix all extra rows and columns. The product of entries from each mask then factors into a function of $a$ alone and a function of $b$ alone. Divide the coefficients by the usual permutation signs and arrange them in a matrix indexed by $a$ in the rows and $b$ in the columns. Each summand has rank at most $1$.

The corresponding target matrix is the Kronecker product of $k$ comparison matrices $C_i$. The entry $C_i[a,b]$ is $1$ for $a\leq b$ and $-x_i$ for $a>b$. Taking differences of adjacent rows gives $\det C_i=(1+x_i)^{m-1}$, so the Kronecker product has full rank $m^k$. This gives the lower bound. The usual permutation sign factors on this rectangle. Interleaving the odd and even columns makes **the ordering comparison within each exceptional pair the only comparison that depends on both independent choices**, which accounts for the rank.

For the upper bound, the unused diagonal entries of the $n\times n$ comparison matrix may be chosen freely. Within each pair of adjacent rows, set the first diagonal entry to $-x_i$ and the second to $1$, making the two rows identical. The rank is then at most $\lceil n/2\rceil$. Translate each rank-one term into entrywise masks on the two designated rows and multiply the mask expansions across pairs. At most $\lceil n/2\rceil^k$ masks suffice. For even $n$ and $k=1$, exactly $n/2$ masks are required. With $k=\lfloor\log_2 n\rfloor$ and $m=\lfloor n/(2k)\rfloor$, the base-10 logarithm of the number of masks is $\Theta((\log n)^2)$, while the compressed polarization algorithm takes $O(n^3)$ field operations. Both bounds concern the same family of input matrices. Checking the rectangle on actual permutations

### When $k$ Is Unrestricted

Duplicate each column $j$ of the $k\times k$ input matrix $D$ into two adjacent columns. In the upper row of exceptional pair $i$, put $D_{ij}$ in both columns, and put $1$ in both columns in the lower row. On the resulting board of order $2k$, with exceptional pairs $(1,2),(3,4),\ldots$, we have

$$
 F_x(A)=\left(\prod_i(1+x_i)\right)\operatorname{per}(D).
$$

This identity has been verified in Lean over arbitrary commutative rings. DuplicatedColumns.weighted_inversion_reduction

If the two adjacent values in a column pair come from different row pairs, swap the values in the first such column pair. The matrix-entry weight stays the same, and only the usual sign associated with the two different row pairs changes. The surviving permutations assign whole row pairs to column pairs. Exchanging two blocks of size two is an even permutation, and summing over the two orientations within pair $i$ gives $1+x_i$. Thus, setting $x_i=0$ for every $i$ gives a single count-preserving reduction on $0/1$ inputs, and setting $x_i=1$ for every $i$ gives a single reduction in which the answer on the binary board is divided by the known factor $2^k$. The known hardness of the integer permanent is used only through this construction. This limits the simultaneous treatment of the pairs for general $k$ and is consistent with the positive result for $k=O(\log n)$. [Valiant, The complexity of computing the permanent](https://doi.org/10.1016/0304-3975(79)90044-6)

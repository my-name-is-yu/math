# Low-Rank Mixed Discriminants

## 1. Principle — Coefficient Extraction and Covariance under Changes of Basis

**Theorem 1 (Affine grid sum).** Let $K=\mathbf F_q$, let $R$ be a unital commutative $K$-algebra, and set $t=q-1$ and $D=nt$. For a polynomial $f$ over $R$, any $n\times n$ matrix $P$, and any vector $c$, if $\deg f<D+q-1$, then
$$
 \sum_{z\in K^n} f(c+Pz)=(-1)^n\det(P)^t[x_1^t\cdots x_n^t]f .
$$
The matrix $P$ may be singular, and $R$ may have zero divisors. The coefficient is taken in the formal polynomial. affine_grid_algebra

**Proof and degree bound.** The sum of the $d$th powers over the one-variable grid is nonzero precisely when $d>0$ and $t\mid d$, in which case it equals $-1$. Thus, without any degree restriction, the grid sum is $(-1)^n$ times the sum of all coefficients of the transformed polynomial whose exponents are each positive multiples of $t$. The lowest such total degree is $D$, and the next is $D+t$. For $n\ge1$, the latter degree contains the monomial $x_1^{2t}\prod_{i>1}x_i^t$, so an additional coefficient contributes even with coefficient ring $K$ and the identity basis. The degree bound is uniformly sharp in this sense. The same counterexample carries over to every nonzero $K$-algebra. In the zero ring, both sides vanish in every degree. Correction formula in all degrees · first_alias

The formal transformation law itself holds over the wider range $\deg f<D+q$:
$$
 [x_1^t\cdots x_n^t]f(c+Px)=\det(P)^t[x_1^t\cdots x_n^t]f .
$$
For the homogeneous part of degree $D$, the top graded component of the quotient $R[x]/(x_1^q,\ldots,x_n^q)$ is free of rank one over $R$. By Frobenius, linear substitution descends to this quotient. Its action on the top graded component is multiplication by $\det(P)^t$ for diagonal matrices and by $1$ for elementary shears. In Lean, we prove the identity over fields, including for singular matrices, and then obtain it over arbitrary commutative rings of characteristic $p$ by specializing the identity with indeterminate coefficients. Every monomial of degree exceeding $D$ has a factor $x_j^q$. After affine substitution, this factor contributes only a constant or a $q$th power. If the remaining factor has degree less than $D$, the target coefficient is zero. Over a nonzero coefficient ring, at degree $D+q$, translating $x_1$ by $1$ in $x_1^{2q-1}\prod_{i>1}x_i^t$ changes the target coefficient from $0$ to $1$. The two bounds differ because $z^q=z$ on the grid, so a linear contribution survives. Specialization to commutative rings · Upper bound and counterexample at the boundary

**Theorem 2 (Converse classification).** Fix a field $F$ of characteristic $p$ and an integer $n\ge2$. For an exponent vector $e$, the following property holds if and only if all its entries are equal to $p^s-1$ for some $s\ge0$: for every $P\in GL_n(F)$ there is a scalar $c_P$ such that $[x^e]f(Px)=c_P[x^e]f$ for every homogeneous polynomial $f$ of degree $|e|$. In that case the multiplier is uniquely determined and equals $\det(P)^{p^s-1}$. Testing affine substitutions on all polynomials of degree at most $|e|$ gives the same classification. In one variable, every exponent qualifies. The quantification over all $f$ excludes coefficients that happen to remain unchanged for a single $f$. classification, multiplier_unique · affine_iff_linear and low-dimensional exceptions

If the exponents are unequal, interchange two coordinates with different exponents. If the exponents are all equal to $t$ and $t+1$ is not a power of $p$, there is some $1\le j\le t$ for which $\binom{t+j}{j}\ne0\bmod p$. Apply a shear to the monomial with exponents $t+j,t-j$ in those two coordinates. The target coefficient, initially zero, becomes this binomial coefficient. For example, in characteristic $3$, the substitution $x^2\mapsto(x+y)^2$ gives $[xy]=2$.

In prior work, the Combinatorial Nullstellensatz deduces the existence of a grid point where a polynomial is nonzero from the nonvanishing of a specified coefficient, and Chevalley–Warning–type proofs use finite-field power sums to cancel low-degree contributions. Our classification asks which exponents give a single coefficient functional that is preserved up to a scalar under every invertible transformation.

## 2. Pairing a Multilinear Form with Determinants

At each site $i$, place row forms $A_{ia}$. Suppose that one evaluation of the multilinear form $p$ at a product input $(y_1,\ldots,y_k)$ returns $\sum_s p_s\prod_i y_{i,s_i}$. Let the $i$th row of $A_s$ be $A_{i,s_i}$. In characteristic $2$,
$$
 [x_1\cdots x_k]\ p\big((A_{ia}x)_{ia}\big)=\sum_s p_s\det A_s.
$$
For a fixed word $s$, the ways to choose each variable exactly once correspond to permutations. Whether the pairing can be computed without enumerating the entire coefficient array depends on how $p$ is evaluated at product inputs. Coefficient and cube sum

Suppose there are $d$ forms at each site and write $k=dm+r,\ 0\le r<d$. If the $dm$ forms at $m$ designated sites are linearly independent, include them in a dual basis. The multilinear form vanishes whenever all components at one site are zero, so omitting the all-zero word from each block leaves $(2^d-1)^m2^r$ queries. For general forms, add $t e_j$ to the $j$th row. The coordinate matrix has a monic determinant polynomial of degree $dm$, while the target pairing has degree at most $m$ because it uses only one form from each site. From $(d+1)m+1$ distinct samples, choose $m+1$ at which the coordinate matrix is invertible, and interpolate the value at $t=0$. If a small field is replaced by an extension field, the oracle must also accept product inputs over that extension. A determinant oracle extends naturally by mapping its coefficients into the extension field. Independent families · Recovery and query count

## 3. Evaluating the Mixed Discriminant from the Individual Matrix Ranks

Over a field of characteristic $2$, suppose each $T_i$ has rank at most $d\ge1$, and write $k=dm+r,\ 0\le r<d$. Then $\Delta(T)$ can be computed exactly with **$(m+1)(2^d-1)^m2^r$ determinant evaluations** in the main computation and polynomial-time preprocessing. The Lean theorem B14Algorithm.recover asserts the existence of outer-product decompositions and good interpolation samples. The construction uses any decomposition obtained by elimination. Indeed, the Cauchy–Binet expansion below holds for every decomposition, and passing its row forms to B13Exact.recover recovers the same value. The theorem B14Heterogeneous.mixed_recovery, which handles varying widths, is also existential. The prose proof establishes the deterministic running-time bound starting from the choice of decomposition and includes this connection. For small finite fields, use an extension field with polynomially many candidate interpolation points. Recovery theorem

The outer-product expansion connects this computation to §2. Write $T_i=\sum_a v_{ia}u_{ia}^{\mathsf T}$. Retaining the terms in the Cauchy–Binet expansion that use each color $i$ exactly once gives
$$
 \Delta(T)=\sum_s\det[(v_{i,s_i})^{\mathsf T}]_i\ \det[(u_{i,s_i})^{\mathsf T}]_i.
$$
This expansion holds over any commutative ring. Take the coefficient tensor of the first determinant as $p$ in §2. One product-input query then amounts to evaluating the determinant of a matrix whose rows are the corresponding linear combinations of the row vectors. The rank condition applies to the matrix in each slot after all its outer products have been summed. For example, if every matrix has rank one, the sum has a single term, giving a product of two determinants. Outer-product expansion and rank factorization · Determinant oracle

The key identity, for any $k\times k$ matrix $P$, is
$$
 \sum_{z\in\{0,1\}^k}\det[(T_i Pz)^{\mathsf T}]_i
       =\det(P)\,\Delta(T).
$$
If $Pz\in\ker T_i$, row $i$ of the determinant on the left is zero. Writing the kernel of codimension $d_i=\operatorname{rank}T_i$ in coordinates allows the entire all-zero word on those $d_i$ bits to be omitted. When the selected forms are independent, one basis suffices. When they are dependent, perturb the forms in each group by making them affine linear in a parameter $t$. The coordinate determinant has at most $dm$ bad samples, and the polynomial to be recovered has degree at most $m$. Hence $m+1$ good samples are required. For varying ranks, if the $s$ selected matrices have rank sum $D_s\le k$, the bound becomes $(s+1)2^{k-D_s}\prod_{i=1}^s(2^{d_i}-1)$. For fixed $s$, choosing the smallest ranks minimizes this bound. Vanishing on kernels and the cube sum · Recovery for varying widths

**The cycle identity is a corollary of this theorem.** Let $a_i$ be the transpose of row $i$ of the adjacency matrix. Set $T_v=a_v e_v^{\mathsf T}$ at the root $v$ and $T_i=a_i e_i^{\mathsf T}+e_i a_i^{\mathsf T}$ at every other vertex. Then $\Delta(T)$ is the sum of the weights of the directed Hamiltonian cycles. Each matrix has rank at most two. For inputs in which all matrices are symmetric, $\Delta(T)=\det[(T_i)_{jj}]_{i,j}$ holds for arbitrary ranks. In the expansion indexed by two permutations, swapping distinct permutations pairs terms that cancel. Gurvits's hardness result for exact computation in the real positive semidefinite rank-two case is compatible with the ease of computing parity on symmetric integer inputs. Cycle identity · Formula for symmetric inputs · Literature verification

In odd characteristic, use the specified coefficient $[x_1^{q-1}\cdots x_k^{q-1}]\det D(x)$ of the determinant of a matrix polynomial $D(x)$. The extension obtained by raising one side of the outer-product decomposition to the $(q-1)$st power depends on the choice of decomposition. A different specialization using diagonal matrices gives a coefficient that assigns $p-1$ columns to each row. The two specializations and the conversion to the ordinary mixed discriminant by factorials are collected in the odd-characteristic theorem, the repeated-arguments theorem, and the details and counterexamples.

## 4. Binary Input Forms

Let $K$ be a field of characteristic $2$, and suppose that each slot is given in the form $T_i=V_i U_i$, with $U_i\in\mathbf F_2^{2\times k}$ and $V_i\in K^{k\times2}$. If all entries are binary and the ranks are at most two, such a factorization can be obtained by elimination. Rank two over an extension field alone does not imply this input condition. For example, for $\omega\in\mathbf F_4\setminus\mathbf F_2$, the pair $(x_1+\omega x_2,x_3)$ takes eight distinct values on the binary cube.

Even after adding a separately chosen offset $\delta_i\in\mathbf F_2^2$ to the input of row $i$, we have
$$
 \Delta(T)=\sum_{x\in\mathbf F_2^k}\det\big[(V_i(U_ix+\delta_i))^{\mathsf T}\big]_i .
$$
Terms that use a constant term have total degree less than $k$ and vanish upon summation over the cube. This freedom lets us choose the right-hand sides of the systems of linear equations solved for the boxes. Row-wise translation

1. At a contributing point, each $U_ix+\delta_i$ is one of the three nonzero symbols. The condition that excludes one symbol can be expressed by a single affine binary equation. Cover the 27 words on three sites with five boxes, each excluding one symbol in each coordinate. The triples of excluded symbols are 000, 011, 101, 110, and 222. Use two boxes for one remaining site and three boxes for two remaining sites. Five-box cover
2. Let $q_i$ be the nonzero symbol excluded by the box, and let $\lambda_i$ be the binary linear form with kernel $\{0,q_i\}$. The condition for allowing the other two symbols is $\lambda_i(U_i x)=1+\lambda_i(\delta_i)$. This equivalence lets us instantiate the arbitrary function $f$ in good_offset with the left-hand side for each box. Lean establishes the sum of the visit counts and the existence of good offsets. This instantiation and the deterministic selection below are given in the prose proof. For independent uniform offsets, the probability that a given point lies in a given box is $2^{-k}$. Thus the expected total number of visits, counting repetitions, is the number of boxes $M$. Fix the offsets one at a time. If the equations for the first $j$ sites have $L$ solutions for a given box, its conditional expected final number of visits is $L/2^{k-j}$. The denominator is common to all four candidates for the next offset, so use binary elimination to compute and sum the numerators and choose a candidate with the smallest sum. Total visit count and existence
3. Enumerate the solutions for each box using a basis of its kernel, and add the determinant only in the first box that covers the word. The first covering product box is the tuple of first covering boxes in the three-site blocks, found by checking at most five candidates per block. There is therefore no need to scan all boxes on each visit. Regenerating the boxes keeps the amount of stored data polynomial. Since $M\le3\cdot5^{\lfloor k/3\rfloor}$, the running time is $O^*(5^{k/3})$. For every fixed $\epsilon>0$, a greedy cover on constant-length blocks gives $O^*((3/2+\epsilon)^k)$. To obtain $O^*((3/2)^k)$ with only polynomial overhead, use the box generation and first-covering-box computation from Theorem 4.3 of Li's unrefereed manuscript. Algorithm and finite-field checks

### Symmetry and the Boundary of Hardness

| Input condition | Consequence |
|---|---|
| All slots are symmetric | A single determinant of the matrix of diagonal entries, for arbitrary ranks |
| One nonsymmetric matrix of rank one, with all others alternating and of rank at most two | Computing the value over the binary field is ⊕P-complete. In general characteristic $2$, the value and the weighted directed Hamiltonian cycle sum reduce to each other with the same running-time exponent |
| The same single exception, with all other matrices of the sum-of-two-squares form $uu^t+vv^t$ | Computing the value over the binary field is again ⊕P-complete. Replace one alternating slot by two sum-of-two-squares slots using one private coordinate |
| There are $m$ sum-of-two-squares matrices, and their diagonal vectors have rank $h$ | The value is zero if $m>2h$. The hard family above already occurs at $m=2h$ |
| Every input side consists of two binary forms | The five-box algorithm applies regardless of the number of nonsymmetric matrices |

Completeness follows from a published reduction that preserves the number of directed Hamiltonian cycles and the identities in this paper. It gives no lower bound on the base of the exponential running time. The vanishing condition for sums of two squares follows because each nonzero determinant can take at most $h$ vectors from the $h$-dimensional space spanned by the $u_i+v_i$. Normalization of alternating slots · Replacement by sums of two squares · Dimension inequality · [Count-preserving reduction](https://doi.org/10.4230/LIPIcs.FUN.2024.23)

## 5. Existence Tests from the Mixed Discriminant

**Directed Hamiltonian cycles.** Choose a root and construct one matrix of rank at most two per vertex. The mixed discriminant is then the sum, over the cycles, of the products of their arc weights. With a distinct variable for each arc, distinct cycles give distinct monomials. If each arc weight is sampled independently and uniformly from a set of at least $4n$ points, the value is zero with probability at most $1/4$ when a cycle exists, and is always zero when none exists. By §3, this yields a decision algorithm with one-sided error, polynomial space, and running time $O^*((\sqrt3)^n)$.

For the decision problem on general directed graphs, Theorem 1 of the October 2026 version (v2) of Koana–Kumabe gives a one-sided-error running time of $O(1.9133^n)$. The theorem itself gives no space guarantee. Theorem 4 of Björklund–Kaski–Koutis uses polynomial space and runs in $O^*(3^{n-\alpha(G)})$ time, reaching $O^*((\sqrt3)^n)$ for bipartite directed graphs. The bound here requires no condition on the independence number of the support graph. [Koana–Kumabe, Theorem 1](https://arxiv.org/html/2609.39062v2) · [Björklund–Kaski–Koutis, Theorem 4](https://doi.org/10.4230/LIPIcs.ICALP.2017.91)

In this encoding with $n$ matrices, arc weights also enter the input forms. The binary five-box method directly improves the exponential running time for computing unweighted parity. Main theorem and error probability · Cycle manuscript

**Common bases with one element from each pair.** Partition the common ground set of two rank-$k$ representations into $k$ pairs. Index each candidate by $(i,b)$ and write its columns in the two representations as $u_{ib},v_{ib}$. Setting $T_i=\sum_b z_{ib}v_{ib}u_{ib}^{\mathsf T}$ gives
$$
 \Delta=\sum_s \det U_s\,\det V_s\prod_i z_{i,s_i}.
$$
Distinct selections give distinct monomials. Placing the labels on the output side $v$ preserves the binary input forms on the $u$ side when testing for existence. For any two representations over the same field of characteristic $2$, §3 gives $O^*((\sqrt3)^k)$ time. If one representation is binary, §4 gives $O^*(5^{k/3})$ time. Both algorithms use polynomial space. In a single trial with labels sampled independently from a set of at least $2k$ points, the false positive probability is zero and the false negative probability is at most $1/2$. The unweighted value can vanish even when several common bases exist, so the existence test uses labels. Common-basis nonvanishing equivalence and error probability · Evaluation with output-side labels

For example, suppose that in each of two pairs, both representations have candidates $e_1,e_2$. There are two ordered common bases. Setting all labels to $1$ makes both slots equal to $I_2$, and the mixed term of $\det((x_1+x_2)I_2)$ vanishes. Retaining the labels gives the target coefficient $z_{10}z_{21}+z_{11}z_{20}$. Thus, for the same input, computing the value at specified weights is deterministic, while the common-basis existence test given here uses randomization.

**An alternative cycle encoding measured by the number of arcs.** For each outgoing arc $i\to j$, use input $e_j$ and output $w_{ij}(e_i+e_j)$, with output $w_{rj}e_r$ for arcs from the root $r$. The input determinant tests whether the destinations form a bijection, and the output determinant tests whether every vertex reaches the root. Use private coordinates to split choices with multiple options into binary choices, and contract vertices of outdegree one. For $n$ vertices and $m$ arcs with all outdegrees positive, this leaves at most $m-n$ binary choices. All weights can be placed on the output side, but for dense inputs the base of the running time in the number of vertices remains $\sqrt3$. The bound expressed solely in terms of the number of arcs can also be improved by known algorithms for enumerating complete cycle covers. Cycle identity for multiple choices · One step of conversion to binary choices · Cost and counterexamples

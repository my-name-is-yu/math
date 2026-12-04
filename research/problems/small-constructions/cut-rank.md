# Computing the Cube Sum in One Pass from Cut Ranks

**Theorem (proof in prose).** Over a field of characteristic 2, the input consists of a directed graph with weighted arcs and a binary tree whose leaves are the vertices. If both $A[S,\bar S]$ and $A[\bar S,S]$ have rank at most $k$ for every subtree leaf set $S$, then the weighted sum of directed Hamiltonian cycles can be computed deterministically in
$$
 \operatorname{poly}(n)+n\,2^{12k}\operatorname{poly}(k+1)
$$
field operations. Each cycle is counted once up to rotation. The bound uses the cut ranks of the given matrix. It excludes the time needed to find an optimal binary tree.

**Two determinants.** Fix a root vertex $r$ and color every vertex red or blue, with the root colored red. Sum, over all such colorings, the product of the determinants of the induced submatrices on the two color classes. A cycle cover with $c$ cycles appears $2^{c-1}$ times. In characteristic 2, only single-cycle covers survive.

Introduce a row variable $u_i$ and a column variable $v_i$ for each vertex, and work in the commutative exterior algebra with square-zero generators. Set
$$
 \Gamma(A)=\prod_{ij}(1+A_{ij}u_iv_j).
$$
The coefficient of $\prod_{i\in X}u_i\prod_{j\in Y}v_j$ is $\det A[X,Y]$ if $|X|=|Y|$ and 0 otherwise. Use an independent exterior algebra for each color. At each vertex, add the coefficient of the local monomial consisting of the two red variables and that of the local monomial consisting of the two blue variables. At the root, take only the red coefficient. Write $\Lambda$ for the product of these local linear functionals. Applying it to the product of the two copies of $\Gamma(A)$ gives the cycle sum above.

**Variables crossing a cut.** We have $\Gamma(A+B)=\Gamma(A)\Gamma(B)$, and for a rank-one matrix,
$$
 \Gamma(ab^\mathsf T)=1+(\textstyle\sum a_i u_i)(\textstyle\sum b_j v_j).
$$
The latter identity holds because all minors of order two or higher vanish. Thus, for each color, the information crossing a cut is carried entirely by the outgoing row forms $u(a)$ and incoming column forms $v(b)$. For a subtree with leaf set $S$, choose bases of $\operatorname{col} A[S,\bar S]$ and $\operatorname{col}(A[\bar S,S]^\mathsf T)$ and interpret their vectors as linear forms in $u$ and $v$, respectively. Every choice of bases yields the same exterior space.

**Computation.** For every product $m$ of a subset of the basis forms for the two colors, the table for $S$ stores
$$
 T_S(m)=\Lambda_S\big(m\ \Gamma_{\rm red}(A[S,S])\Gamma_{\rm blue}(A[S,S])\big).
$$
At a leaf, the computation has constant size and uses four variables. For a parent $S=U\sqcup V$, restricting a parent basis form to either child places it in that child's corresponding column space, since the complement of the child contains the complement of the parent. Likewise, a rank factorization of $A[U,V]$ can be expressed using the row forms of the source child and the column forms of the destination child. The same holds for the reverse direction and for both colors. For each parent monomial $m$, expand $m$ in the child forms and multiply by all the crossing factors $1+u(a)v(b)$. Multiply the coefficient of each resulting pair of child masks $(m_U,m_V)$ by $T_U(m_U)T_V(m_V)$ and sum. This gives the parent table entry. The value at the empty mask of the root is the answer.

There are at most $4k$ forms at the parent and at most $8k$ across the two children. For each parent mask, maintain $2^{8k}$ coefficients and perform successive multiplications by linear forms. Each crossing factor requires two multiplications by linear forms and one addition. This avoids the cost of multiplying two arbitrary polynomials and gives the stated bound. Bases, coordinates, and rank factorizations can be computed in polynomial time by standard elimination.

**Undirected cycles.** Remove the root vertex and order its two neighbors on the cycle by label as $s<t$. In the remaining graph, compute the weighted sum of directed Hamiltonian paths from $s$ to $t$. Specifically, replace each edge by arcs in both directions, delete the arcs leaving $t$ and entering $s$, and add just the arc $t\to s$ with weight 1. Multiply the resulting directed cycle sum by the weights of the two edges incident to the original root. This counts each undirected cycle exactly once. Deleting the root or zeroing some rows and columns of the matrix cannot increase any cut rank, and adding a single arc increases each cut rank by at most 1. Thus $O(n^2)$ calls to the algorithm with parameter $k+1$ suffice (the original graph has at least three vertices).

**Principle.** Lifting a local matrix to the exterior algebra in any basis makes all minors larger than the cut rank vanish. The table needs only products of subsets of the boundary linear forms. **Obstacle.** The cost of representing all cuts simultaneously in a single basis is replaced by small changes of basis along the binary tree. **Conditions for extension.** The same construction applies to counting problems that combine a product of a fixed number of determinants with local linear conditions at each vertex, with the cost depending on the number of colors. **Limitations.** For general inputs with large cut ranks, use the usual algorithm. This result computes the weighted sum over the field efficiently. The cut ranks after adding independent random tags require a separate analysis.

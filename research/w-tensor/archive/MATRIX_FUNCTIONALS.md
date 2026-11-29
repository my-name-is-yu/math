# Matrix hyperplanes and a small test case

**Historical research record.** This note preserves an earlier stage of the work. See the [current claim register](../CLAIMS.md) for theorem statements and verification levels.

For a decomposition of $I_2\otimes T$ with pure tails $X_\nu$, every linear functional $\phi$ on the $2\times2$ matrix space gives
$$
\sum_\nu\phi(M_\nu)X_\nu=\phi(I_2)T.
$$
This holds even when $\phi$ has bilinear rank two on the two identity modes. If $D=\dim\operatorname{span}\{M_\nu\}$, then $I_2$ lies in the span by evaluation on a tail functional taking value one on $T$. In a basis of $D$ summand matrices, omit a basis matrix with nonzero coordinate in $I_2$. A functional killing the other basis matrices and nonzero on $I_2$ gives
$$
r\ \ge\ R(T)+D-1.
$$
Any hyperplane avoiding $I_2$ likewise contains at most $r-R(T)$ summand matrices, counted with multiplicity. The two-dimensional matrix spans and the hyperplane sections by reducible bilinear forms give the separate-group bounds below.

## Five terms for $I_2\otimes W$

Since $R(W)=3$, the hyperplane inequality excludes five terms if $D=4$. If $D\le2$, there must be two independent rank-one matrix directions whose span contains $I_2$. They have distinct row directions and distinct column directions. Their line has exactly those two rank-one directions, and the coefficient of each in $I_2$ is nonzero. Thus each group needs at least three terms.

For $D=3$, the matrix points lie in a plane containing $I_2$. Its intersection with the rank-one quadric is either the union of a row and a column or the graph of a projectivity between the two direction lines. In the first case individually killing the row and the column gives disjoint groups of at least three terms each. In the graph case change the basis on one identity mode so each rank-one matrix is proportional to $a a^{\mathsf T}$. The target matrix becomes an invertible symmetric $Q$. The projective matrices $a a^{\mathsf T}$ lie on a smooth conic. Any three distinct such directions are independent and a line through $Q$ and a conic point contains at most one other conic point.

There are at most five distinct directions. If there are only three, their independence forces at least two groups of three. If there are four, a largest group and any other group account for at least $r-2$ terms. Choose the other group so their line avoids $Q$, and kill that line with a functional. The nonzero contraction has at most two terms. In the five-direction case every group is a singleton. Every pair of terms occurs together in some tight three-term support, by killing two of the other three points whose line avoids $Q$. Thus no pair of tails can differ in fewer than two modes, and no two- or three-element circuit is possible.

If $Q$ were on any occupied chord, killing that chord would give a full three-term relation, which has just been excluded. Therefore every three-element support is tight. Kill any conic point together with $Q$. The other four tails give a full-support zero relation. All of its triples are independent, so this is a circuit. It has at most two varying modes by the splitting theorem. Any triple of those four tails would therefore express $W$ with a fixed factor in one mode, which contradicts the two-dimensional one-mode flattening of $W$. This proves $R(I_2\otimes W)=6$ by the matrix-functional route. [Lovitz–Petrov, Theorem 4](https://arxiv.org/abs/2103.15633)

The next rung $I_2\otimes I_2\otimes W$ has rank 12. A grouping of the two identity legs on each side gives $I_4$ and the matrix pencil lower bound, while the product construction gives 12 terms in the original seven modes. These ranks are instances of Chen–Friedland's Theorem 5 and of the new moment proof. [Chen–Friedland, Theorem 5](https://arxiv.org/pdf/1708.08578)

# Zero contractions and the three-by-four case

**Historical research record.** This note preserves an earlier stage of the work. See the [current claim register](../CLAIMS.md) for theorem statements and verification levels.

These arguments concern the fifteen-term hypothesis for $I_2\otimes W\otimes W$ over $\mathbb C$, with all eight modes separate. They precede the direct [rank proof](../EXACT_RANK.md).

## General support constraints

Write the decomposition as $\sum_\nu M_\nu\otimes X_\nu$, where $M_\nu$ is a rank-one $2\times2$ matrix and $X_\nu$ is pure in the six $W$ modes. Any linear functional $\phi$ on the matrix space gives $\sum_\nu\phi(M_\nu)X_\nu=\phi(I_2)T$, with $T=W\otimes W$. A hyperplane avoiding $I_2$ therefore kills at most seven of the fifteen terms. A zero contraction gives a full-support relation on its surviving set.

Call a nonzero contraction with exactly eight surviving terms tight. Its tails are linearly independent. Any pair of tails in a tight support differs projectively in at least two modes: with at most one varying mode, the two terms could be merged without changing the contraction. Consequently a pair in a tight support cannot be part of a three-element circuit. Three pure tensors in a circuit lie on a Segre line. This also follows from the Lovitz–Petrov splitting theorem, which implies that a nonsplitting dependent set of $q$ pure tensors in binary modes varies in at most $q-2$ modes. Here a set splits if the spans of two nonempty complementary subfamilies intersect trivially. [Lovitz–Petrov, Theorem 4](https://arxiv.org/abs/2103.15633)

Suppose a zero support $Z$ has $q\le7$ terms and no circuit of size at most $\lfloor q/2\rfloor$. If it split, each side would support a nonzero relation, since the original relation has nonzero coefficients on every term. The smaller side could not do so. Thus $Z$ has at least $8-q$ constant projective directions among its six modes. If $Z$ meets a tight support in at least three terms, every one of these constant directions is $[e_0]$: killing any other common direction in a $W$ would leave at most five of the eight terms for $M\otimes W$, which has rank six for an invertible $M$ by the pencil bound.

## Eliminating the unique three-by-four table

The table is
$$
\begin{pmatrix}0&2&2&1\\2&0&2&1\\2&2&0&1\end{pmatrix}.
$$
Its three matched diagonal contractions give zero. For a row index $i$, let $\{j,k\}=\{1,2,3\}\setminus\{i\}$. Denote by $G_i$ the four terms in cells $(j,k)$ and $(k,j)$, and by $Y_j$ the single term in cell $(j,4)$. The diagonal $(i,i)$ has zero support $Z_i=G_i\cup\{Y_j,Y_k\}$.

To see that $Z_i$ has no circuit of length at most three, separate its terms into the two crossed cells and the two column-four terms. A subset missing any of the three groups lies in a tight support. Use row $i$ and column $4$ to kill the third group, or row $i$ and one of columns $j,k$ to kill one crossed cell. A three-element subset meeting all three groups includes a pair from the two crossed cells, which occur together in the tight column-four contraction. That pair differs in at least two modes. Thus a three-element circuit is impossible, and pairs were already covered. Since a split of $Z_i$ would have a dependent part of size at most three, $Z_i$ has at least two constant $[e_0]$ modes by the support constraints above.

The mode sets of these constants for the three $Z_i$ are disjoint. If two sets shared a mode, the union of those zero supports would force $e_0$ in at least eleven terms, since their intersection is exactly one column-four term. Contracting that mode with $e_1^*$ leaves a rank-six $I_2\otimes W$ times two pure factors. It would have at most four terms. Hence each $Z_i$ has exactly two common $[e_0]$ modes. Denote the resulting partition of the six modes by $P_1,P_2,P_3$. The terms of $G_i$ are fixed to $[e_0]$ on $P_i$, and $Y_i$ is fixed on the two pairs other than $P_i$.

For each pair $P$, let $\overline V_P$ be its two-mode space modulo $e_0\otimes e_0$. The projection of a product vector to this quotient cannot be proportional to $[e_1\otimes e_0+e_0\otimes e_1]$. Indeed, writing the vectors as $(a_0,a_1)$ and $(b_0,b_1)$, both $a_1 b_0$ and $a_0 b_1$ would be nonzero while $a_1b_1=0$. In particular the only nonzero product projections in the span of the two one-excitation classes lie on the individual axes.

Project both pairs $P_j,P_k$ away from their vacua while keeping the other pair. The surviving terms are precisely among $G_i$, since every other term is fixed to $[e_0]$ on one of the projected pairs. The two cells of $G_i$ have independent identity-mode rank-one matrix directions. Whenever the projected target is nonzero, the identity matrix belongs to their span, with nonzero coefficients on both. Isolating either direction gives its two projected terms as a nonzero multiple of the projected $W\otimes W$.

There are two partitions by type, up to relabeling the pairs and the modes inside each $W$.

- **Three cross pairs.** Each pair contains one mode from each $W$. Projecting two such pairs gives a rank-two matrix across them. In either cell of $G_i$, the two summands therefore span its row and column spaces. On each of these pairs that space is the span of the two one-excitation classes. Each projected term has zero coefficient on the two-excitation class. This holds for all $G_i$ and for all pairs, including each group's fixed pair.
- **One cross pair.** The other pairs consist of two modes of the first and two of the second $W$, respectively. Project the cross pair and one pure pair, keeping the other pure pair fixed. The projected tensor is the one-excitation sum of the pure pair times the complementary one-excitation axis of the cross pair. In each contributing cell neither of the two pure-pair projections can be proportional to that sum. They are therefore independent, since their span contains the sum. It follows that both cross-pair factors are proportional to the prescribed axis or are zero. Repeating with the other pure pair proves that every $G_i$ term has zero coefficient on the two-excitation class of the cross pair.

Finally choose any cross pair in the first case and the unique one in the second case, say $P_i$. Read the coefficient with both its slots equal to $e_1$ and all other slots equal to $e_0$. The target coefficient in the identity modes is $I_2$. Among the fifteen terms only $Y_i$ can contribute, and its matrix has rank at most one. This contradiction excludes the table, including the transpose case.

## Applying the test to the 971 four-by-four tables

The script [check_zero_supports.py](../check_zero_supports.py) uses the existing 971 tables and iterates over actual diagonal matching subsets consistent with each table. It computes all tight and zero supports. It rules out small circuits by containment in a tight support, and rules out three-element circuits whenever one of their pairs is covered. For each certified nonsplitting zero support it requires enough common $[e_0]$ modes, then assigns these modes among the six available. It tests each assignment against the rank of the target after one $W$ singular contraction, with or without an identity contraction, and after one singular contraction in each $W$.

The support constraints exclude **79 tables** and leave 892 tables on their own. Among the 5,474 table/matching pairs, 442 fail the short-relation test, six further pairs fail the common-mode constraints, and 5,026 pass these tests. These counts are over integer supports and matching patterns. The exact moment proof excludes all 15-term decompositions, including the remaining tables and larger direction counts.

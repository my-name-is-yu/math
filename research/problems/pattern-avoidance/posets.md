# The Structure of Partial Orders and the Cost of Counting

## 1. Constructing Determinants from Column Endpoints

Fix the row and column indices independently. A permutation $p$ maps rows to columns. Among the rows of the strict order, excluding the free rows, put two rows in the same twin class if they have the same strict lower set and the same strict upper set. Distinct rows in the same twin class are incomparable. The coefficient ring may be any commutative ring, and no invertibility assumption is imposed on the matrix.

For each class $S$, choose its minimum column $l_S$ and maximum column $u_S$, and require $u_S<l_T$ whenever $S<T$. On the board obtained by restricting each row to its class interval, apply inclusion–exclusion to the events that each endpoint is used by its designated class. Let $E$ be the event set, and let $A_T$ be the matrix obtained by forbidding the designated classes from using the endpoints corresponding to $T\subseteq E$. The contribution for a fixed choice of intervals is $\sum_{T\subseteq E}(-1)^{|T|}\det A_T$. Each permutation contributes for a unique choice of intervals, and the total number of determinants is at most $(4N^2)^k$. When an endpoint is both the minimum and the maximum, the two events can be treated as one. The inclusion–exclusion sum for fixed intervals is given by boundary_sum.

**Specifying only the maxima eliminates the need for inclusion–exclusion.** Suppose the comparisons are a union of directed rectangles $P=\bigcup_{t=1}^{b} L_t\times H_t$, with empty rectangles omitted. Choose a column $z_t$ for each $t$, and let $A_z$ retain only the entries $(i,j)$ satisfying all of the following conditions for every $t$.

- If $i\in L_t$, then $j\le  z_t$.
- If $j=z_t$, then $i\in L_t$.
- If $i\in H_t$, then $z_t<j$.

Every permutation uses column $z_t$ exactly once, so the second condition ensures that the maximum is attained. Thus
$$
 \operatorname{Det}_P(A)=\sum_{z\in[N]^b}\det A_z .
$$
The rectangles may overlap, and distinct rectangles may be assigned the same $z_t$. See exact_masks and cover_sum.

For each twin class with at least one strict successor, take the Cartesian product of that class with the set of all its strict successors. If there is at least one comparison, there is at least one twin class of maximal rows, so $b\le  k-1$. If distinct classes have the same successor set, their left-hand sides can be merged. One can also use the dual order by reversing the column order. The transitive closure and the twin classes can be computed in polynomial time. Over a field, ordinary elimination takes $O(N^b(N^3+bN^2))$ arithmetic operations, including the construction of the masks. When there are no comparisons, a single ordinary determinant suffices. Over an arbitrary commutative ring, a division-free determinant algorithm of polynomial size can be used.

## 2. Different Outcomes for Comatchings and Half-Graphs

| Family of comparisons | Result | Basis |
|---|---|---|
| Comatching $a_i<b_j \Leftrightarrow i\ne j$, its induced suborders, and the addition of free rows | $O(N^3)$ determinants. Over a field, $O(N^6)$ arithmetic operations | Crown.sum |
| Half-graph $a_i<b_j \Leftrightarrow i\le  j$ | Projection of the permanent of an $m\times m$ matrix to a single pure half-graph with $4m^2+2m$ rows | Half.permanent_half |
| Matching $a_i<b_j \Leftrightarrow i=j$ | Projection of the permanent of an $m\times m$ matrix to $2m$ rows | pairs_permanent from the previous cycle |
| All rows form a single chain | One product term in identity order, with a fixed sign determined by the row labels | There is exactly one linear extension |
| One chain and any number of free rows | Admits a permanent projection when the chain length is variable | PosetDetGadget |

**Comatching.** Let $L$ be the lower level and $H$ the upper level, and suppose each upper row has at most one missing predecessor in $L$. Specify the last lower row $i$, its column $j$, and a value $t$ equal to one plus the last column occupied by the remaining lower rows. Set $t=0$ if there are no remaining lower rows, and use zero-based column indices. An upper row must lie after column $j$ if $i$ is its predecessor, and must lie in a column numbered at least $t$ if $i$ is its missing predecessor. Impose the column upper bound on the remaining lower rows and, when $t>0$, reserve column $t-1$ for one of those rows. Each admissible permutation then determines a unique triple, so it suffices to sum the determinants for the individual triples. In an induced suborder, the lower and upper levels can be recovered from the outgoing and incoming comparisons of the rows involved in comparisons, and isolated rows are left free. The full comatching has $2r$ twin classes for $r\ge 3$. Thus this counterexample works for arbitrarily large sizes.

**Half-graph.** If the earlier board with alternating columns for two-element chains is used unchanged, the diagonal comparisons force the two permutations $\alpha,\beta$ to agree, and the additional comparisons force $\alpha$ to be increasing, leaving only the identity permutation. In a comatching, at the row where $\alpha(i)$ attains its maximum, $r-1$ distinct values $\beta(j)$ must all be at least that maximum, so the contribution vanishes for $r\ge 3$.

Instead, give each column representing a choice the original row $i$ as its primary key. Comparisons between distinct indices $i<j$ are satisfied automatically, while comparisons at the same $i$ force the two permutations to agree. The existing permanent projection requires auxiliary rows to represent the choices. Place them in the first $2m^2$ upper rows of the half-graph and add corresponding unit rows on the lower side, fixed to new columns preceding all the original columns. Every row now belongs to one of the two sides of the half-graph, and both weights and signs are preserved. The bijectivity of the enumerations of rows on the two sides is given by `Half.ports`, and the injectivity of the column keys by `Half.col_injective`. **Corollary from an external theorem.** Combined with Valiant’s Theorem 1 on the permanent of binary matrices over the integers, this shows that exact integer evaluation for pure half-graphs is #P-hard. [Valiant, *The complexity of computing the permanent*, Theorem 1](https://www.cs.bu.edu/faculty/gacs/courses/cs535/papers/Valiant_permanent.pdf)

## 3. A Lower Bound on the Exponent in Terms of the Number of Twin Classes

Let $[D]$ be a finite domain, $C$ a set of variables, and $J$ a set of binary constraint tables. Assume that each variable occurs at least once. The following binary board has size $N=|J|(1+8D^2)$ and at most $2|C|$ non-free twin classes.

Create one root for each table. For every value pair, construct a directed 9-cycle that starts and ends at the root and uses eight vertices dedicated to that pair, and add a self-loop at each dedicated vertex. Include the edge from the root to the first vertex only for allowed value pairs. In a perfect matching, each root selects exactly one value pair, and the unselected vertices use their self-loops. Every term has positive sign. Read each selected value using two observation rows, one lower and one upper, and require every lower row for a variable to precede every upper row for that variable. For a selected value $x$, the column key is $2x+1$ on the lower side and $2x+2$ on the upper side. Unselected lower and upper rows go to sentinel columns at the two extremes. Ties in the keys are broken by a separate fixed index. All comparisons are satisfied if and only if every occurrence of the same variable selects the same value. The matrix and column order can be constructed from the input tables in deterministic polynomial time.

The constrained determinant over the integers therefore equals the number of solutions. The comparisons form one rectangle per variable, and these rectangles are pairwise disjoint. Using one table for every pair of variables and supplying the adjacency tables for vertices of different colors preserves the number of multicolored cliques. With $h\ge 2$ colors, $k\le 2h$, and the board has $O(h^2D^2)$ rows. The equality in Lean takes general binary constraint tables as input, with cliques as a specialization. See assignment_projection and pair_board_size.

**Corollary conditional on an external theorem.** Under deterministic ETH, there is no algorithm that decides the existence of a multicolored clique in time $f(h)n^{o(h)}$ for any computable $f$. Since this problem can be solved by testing whether the integer value of the board is positive, there is no general algorithm running in time $f(k)N^{o(k)}$ in the same model. In particular, the problem is not fixed-parameter tractable when parameterized solely by the number of twin classes. This lower bound concerns exact evaluation over the integers. It makes no claim about a lower bound in characteristic 2 or the optimal absolute exponent for each fixed $k$. [Lokshtanov–Marx–Saurabh, *Lower bounds based on the Exponential Time Hypothesis*, Theorem 5.2](https://cs.bme.hu/~dmarx/papers/survey-eth-beatcs.pdf#page=18)

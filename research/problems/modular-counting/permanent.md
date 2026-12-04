# Layer Expansion and Width of the Permanent

## 1. Truncating the Second Expansion over the Integers

Index the rows starting at 0. Write each pair of a partial matching $M$ on the rows as $a<b$. The existing partial matching identity ([Sign Expansion](matching-sign.md)) expresses the sign of a permutation as a sum over matchings $M$ consisting entirely of inverted pairs. The coefficient is
$$
(-2)^{|M|}(-1)^{\sum_{(a,b)\in M}(b-a-1)}(-1)^{\#\mathrm{cross}(M)}.
$$
Two pairs cross exactly when their endpoints alternate. Multiplying each signed permutation monomial by this expression gives the permanent upon summation. Expand the last factor as $\prod_{i<j}(1-2[\mathrm{cross}(i,j)])$. Let $G$ be the undirected simple graph whose edges are the marked pairs of matching pairs, and set $t=|M|$ and $s=|E(G)|$. Each term has a factor $(-2)^{t+s}$. **Discard the terms with $t+s\ge K$ in the unlabeled integer sum.** Factor the distance-dependent sign into unary endpoint weights and a constant.

Label the pairs of each remaining $M$ and divide by $t!$. Within each pair, the selected rows $x_i$ and columns $y_i$ satisfy $x_{2i}<x_{2i+1}$ and $y_{2i}>y_{2i+1}$. For invertible $B$, with $U=B^{-1}$, the signed sum over permutations satisfying these assignments is
$$
\det B\cdot\prod_j B[x_j,y_j]\cdot\det (U[y_i,x_j])_{i,j<2t}.
$$
Repeated rows or columns give zero in the minor. When the endpoints are distinct, the crossing indicator is
$$
1-[b<c]-[d<a]-[a<c][d<b]-[c<a][b<d]\qquad(a<b,\ c<d).
$$
This expression excludes the two cases in which the pairs are disjoint and the two cases in which one pair contains the other. Use the same right-hand side when endpoints coincide. The substitution takes place **before** expanding the minor over permutations $\pi$, so any discrepancy for repeated endpoints vanishes. Thus, for each edge of $G$, each branch contains at most two comparisons between pairs. For budgeting purposes, pad to two factors with factors equal to 1. This avoids the clique on the row side that arises when the crossing signs are evaluated directly for every pair of pairs.

For each $t$, compute the entire numerator modulo $2^{K+v_2(t!)}$, divide its normalized integer representative by $2^{v_2(t!)}$, and multiply by the inverse of the odd part of $t!$. The truncation in $s$ follows from the unlabeled expression before this division. The argument requires divisibility only for the full numerator. Since $s<K$, there are $(K+2)^{O(K)}$ choices for $G$. The $5^s$ comparison branches and $(2t)!$ permutations are also absorbed into this prefactor.

For general inputs, use the column repair in explicit48.md. For a matrix of corank $d$ modulo 2, a complementary minor obtained by deleting $2t$ rows and $2t$ columns is divisible by $2^{\max(0,d-2t)}$, by the modulo-2 rank of the restriction and Smith normal form. If $d\ge2K-1$, all layers vanish. Otherwise, retain the independent columns and expand each dependent column as $(c_j+e_j')-e_j'$. The $e_j'$ are standard basis vectors whose images form a basis in the quotient by the span of the independent columns. The determinant is odd in all $2^d$ branches, so the inverse exists at the required higher precision. Lift the original input using its standard integer representatives.

## 2. Fixing Only the Row Values of High-Degree Pairs

Repeatedly select and remove a pair of residual degree at least 3 in $G$ until none remains. Fix the two row values of each of the $p$ selected pairs. If $t'=t-p$ is the number of remaining units and $s'$ is the number of remaining marked edges, then
$$
(t+s)-(t'+s')\ge4p .
$$
The only factors that read the two column values are their mutual order condition, their own $B$ entries, and the factors $U[y_i,x_{\pi(i)}]$. Summing over both column values of a fixed pair gives a single bivariate table if it has two free successor rows, a unary factor if it has one, and a constant if it has none. This elimination takes $O(N^4)$ ring operations per table. A condition on a marked edge incident to a fixed pair becomes internal to the unit at the other endpoint. Fixing all four row and column values would exceed the available budget.

Each free unit has four variables, two row variables and two column variables. The undirected multigraph formed by the $U$ factors and the bivariate tables that replace them has maximum degree at most 4. Each column slot has at most one outgoing edge. Each row slot uses its unique incoming port in the original permutation for one edge, supplied either by the original $U$ factor or by a table produced during elimination. Edges may return to the same unit. The total degree deficit is even, so add factors equal to 1 to make the multigraph 4-regular, with loops contributing 2 to the degree. We call this multigraph the wiring. The marked graph on the free units now consists only of paths, cycles, and isolated vertices. The computation also allows repeated copies of the same binary factor.

## 3. Grouping Lemma [P]

Let $l\ge4$ be any integer and set $c=1+1/l$. The free units can be partitioned into groups of bounded size so that the total number $M$ of scalar binary factors between groups satisfies $M\le c(t'+s')$. Both group size and group degree are $O(l)$. The following proof gives a construction.

Partition the marked paths and cycles into contiguous intervals. Keep each component of length at most $2l-1$ intact, and split longer components into intervals of $l$ to $2l-1$ units. For a group with $v$ units, $j$ internal marked edges, $d$ endpoints of external marked edges, and $i$ internal wiring edges, assign cost $2v-i+d$ and budget $c(v+j+d/2)$. The cost counts half the external wiring edges and half the two comparison factors for each external marked edge. The costs sum to $M$, and the budgets sum to $c(t'+s')$. For an interval of length $v\ge l$, we have $j\ge v-1$ and $d\le2$, so the cost is at most the budget. The budget minus the cost is smallest at $d=2$, where $2v+2\le2cv$.

Merge any two groups that are over budget and joined by a wiring edge. Every group over budget has $d=0$. Its internal wiring and marked edges make it connected, so $i+j\ge v-1$. Its deficit therefore satisfies
$$
0<\delta=2v-i-c(v+j)\le1-(v+j)/l<1.
$$
Every group over budget has size at most $l-1$, and a merge that first brings a group within budget produces a group of size at most $2(l-1)$. When merging stops, all $D$ external wiring edges of each group over budget lead to groups within budget. We have $D>0$ and $D/2=c(v+j)+\delta$.

**A subset of the remaining groups can suffice.** Let $b_{iH}$ be the number of wiring edges from a group $i$ over budget to a group $H$ within budget, and assign the fraction $f_{iH}=\delta_i b_{iH}/D_i$ to $H$. Attaching a group over budget to one of its neighbors reduces the total cost by at least 1. It therefore suffices to attach at least as many groups as the total deficit while bounding the increase in each receiving group.

The rounding works as follows. For each $H$, sort the fractions $f_{iH}$ in decreasing order of the load $w_i$ incurred by attaching group $i$, then pack them in order into slots of unit mass, splitting a fraction at a slot boundary if needed. Form a bipartite graph with groups over budget on the left, slots on the right, and edges for positive assignments. The fractions themselves give a fractional matching of total size $\sum_i\delta_i$. An integral maximum flow with unit capacities selects at least that many groups. The resulting integral load on $H$ is at most $\sum_i w_i f_{iH}+\max_i w_i$. Charge the first slot at most the maximum weight. The weight selected in slot $k$ is at most the fractional load in the preceding full slot. Since there are no wiring edges between groups over budget, the wiring edges internalized by different attachments are disjoint, and the cost reductions add. Keep the unattached groups as separate groups. This yields $M\le c(t'+s')$ overall. For general $l$, take $w_i=v_i$. Then $v_i\delta_i/D_i\le1/(2c)$, and $H$ has at most $4|H|$ wiring edges incident to it, so the final size is at most $(1+2/c)(2l-1)+l-1$. Each group still has at most two external marked endpoints, so its degree is at most four times its size plus 4.

**Explicit bounds for $l=4$.** Every length of at least 8 can be partitioned into intervals of lengths 4, 5, and 6. Check lengths 8 through 11, then subtract 4 inductively. Use size 7 only for an entire component, where $d=0$. The following table exhausts the possibilities for $(v,j,i,D,\delta)$ in groups over budget, using $v+j\le3$ and $i+j\ge v-1$ from above.

| v | j | i | D | δ |
|---:|---:|---:|---:|---:|
|1|0|0|4|3/4|
|2|0|1|6|1/2|
|2|1|0|8|1/4|
|3|0|2|8|1/4|

Take the load to be $w_i=D_i-2$. This bounds the net increase in external wiring edges when group $i$ is attached. In every row, $v_i\le w_i/2$, $w_i\delta_i/D_i\le3/8$, and $w_i\le6$. Thus the load added to a group of $h$ units within budget is at most $3h/2+6$. The final group has size $m\le h+(3h/2+6)/2\le15$ and intergroup degree $\Delta\le4h+2d+3h/2+6\le44$. If $h=7$, then $d=0$, and otherwise $h\le6$. If $h\le6$, then $m\le13$. The remaining groups over budget also satisfy these bounds.

## 4. From Width to Operation Counts [P]

Process the groups one at a time. Among the unprocessed groups, choose next one with the largest fraction of incident edges leading to processed groups. Multiply the contributions from isolated groups separately. At each boundary between groups, the number of crossing edges is at most $M/2+\Delta/2$. Here is a short proof. Let $V=2M$, let $r$ be the sum of the unprocessed degrees, and let $z$ be the number of crossing edges. If the next group has degree $b$, then $z'\le z+b-2bz/r$. The invariant is $(V-\Delta)z\le r(V-r)$. For $r\ge2b$, substituting the previous bound gives slack $b(\Delta-b)$. For $r<2b$, the inequalities $r-b\le\Delta$ and $z'\le r-b$ suffice. Thus $z\le M^2/(2M-\Delta)\le M/2+\Delta/2$. The last inequality follows from $\Delta\le M$ in the quotient graph with loops removed.

Split each intergroup factor $F(x,y)$ as $\sum_j [x=j] F(j,y)$ and carry one index. Suppose $A$ indices pass through the current group, $B$ run from the processed side to the group, and $C$ run from the group to the unprocessed side. The sum of products of the group tensor and the table takes $N^{A+B+C}$ operations. The **exponent** is the average of the sizes of the cuts before and after the group, plus $(B+C)/2$, so it is at most $M/2+\Delta$. First build the within-group table over all $4m$ degrees of freedom. For each variable in turn, multiply by the one-sided factors incident to it and sum out that variable, replacing it with the corresponding external indices. Process variables with no external legs first. For all other variables, the number of legs does not decrease upon conversion. The larger of the initial and final table ranks, plus one for the inner sum, gives a sufficient bound of $N^{\max(4m,\Delta)+1}$ operations.

For $l=4$, if $m\le13$, then $4m+1\le (5/8)(t'+s')+45$, since $t'\ge m$. If $m>13$, then $h=7$, and the original group contains at least six marked edges, giving $t'+s'\ge m+6$. Hence $4m+1\le(5/8)(t'+s')+48$. The ring-operation exponent, including all groups, transfers, and table construction for fixed rows, is therefore
$$
2p+\tfrac58(t'+s')+48\le\tfrac58(t+s)+48.
$$
Standard table keys have $O(K\log(N+1))$ bits, and modular arithmetic uses $O(K)$ bits of precision. Even on a sequential tape, the logarithmic factors for sorting and aggregating tables by key can be absorbed into $N^2$ and the $K$-dependent prefactor, giving the opening additive constant of 50. Computing the inverse and determinant with unit pivots takes $O_K(N^3)$ per repair branch. Handle $N=1$ directly. For general $l$, constructing and transferring the group tensors also adds $O(l)$ to the exponent, giving
$$
g(K)\le (1/2+1/(2l))K+O(l).
$$
The bounds $m\le7l-4$ on group size and $\Delta\le4m+4$ on group degree allow a bit-cost exponent of $(K-1)/2+(K-1)/(2l)+28l+2$. Take $l=\max(4,\lceil\sqrt K\rceil)$. The interval construction and assignment have size polynomial in $K$, and the fractions can be handled exactly as rational numbers. This gives the uniform bound $K/2+O(\sqrt K)$.

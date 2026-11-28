# Groupings of the nine slots of the W cube

Ranks in this note are ordinary ranks over $\mathbb C$. Each group of original slots is a single mode.

The [orbit table](certificates/cube_groupings.csv) gives bounds for all **162** orbits of the **21,147** labelled partitions, under permutation of copies and permutation of slots within each copy. There are **70** compressed incidence types. The grouping criterion directly certifies **48** types. Including the other rank arguments gives exact values for **51** types, covering **135** orbits. The remaining 19 types cover 27 orbits.

## Orbit and compression data

In the first CSV column, each three-digit word counts the slots of the three copies in one mode. For example, `001 001 001 110 110 110` is a disjoint cubic times a Kronecker square. Words are sorted, then minimized over the six permutations of digits. Two labelled partitions of the same three-digit shape differ by permutations of slots within their copies. Conversely, these permutations preserve the shape. For a fixed shape, the number of labelled partitions is $(3!)^3/\prod_B \prod_i a_{iB}!\prod_c n_c!$, where $a_{iB}$ is a digit and $n_c$ is the multiplicity of a word. Multiply by the number of distinct row permutations for the orbit size.

Compress each copy inside a mode to the span of its vacuum and its sum of one-excitation vectors. The linear inclusion on this two-dimensional space has a left inverse, so both tensors have the same rank. A copy with just one resulting mode contributes a fixed vector there, which can be removed and reinserted by local maps. The remaining mode types are the nonempty three-bit masks in the third CSV column. A copy occurs twice or three times. The disconnected pure case is the empty mask list.

The [checker](check_cube_grouping.py) generates the partitions by adjoining one slot at a time. A separate enumeration generates sorted words whose column totals are $(3,3,3)$ directly and verifies that the orbit sets agree. The checker also computes each orbit size by the factorial formula.

## Bounds in the table

1. The rank before merging the compressed modes is $2^p$ times the separate rank of $q$ cubic copies, where $p$ counts degree-two copies and $q$ counts degree-three copies. The required upper decompositions are the two terms for each $W_2$, the three terms for a single $W_3$, and the independent [rational certificates](certificates/rational_upper.json) for two and three cubic copies. A coincident pair of three-mode copies can instead use the seven terms checked in [check_grouped.py](check_grouped.py), tensored with the remaining copy.
2. For the direct moment bound, reserve a singleton hinge mode for every degree-three copy. The remaining two incident modes of every copy must lie on opposite sides of a single bipartition. The grouping theorem applies with the two legs of each $W_2$ on these two sides, identifying their product with an identity matrix up to bases. The nonempty fourth CSV column records precisely the types admitting this choice. [Grouping theorem](GROUPED.md)
3. A bipartition of the compressed modes gives a matrix flattening of rank $2^c$, with $c$ copies having an incident mode on both sides. The coefficient matrix is a Kronecker product of the flattenings of the copies. Coarsening by merging modes, or restricting a single active bit in a mode to its zero coordinate, can only decrease rank. The checker propagates bounds along both kinds of maps.
4. Two remaining active copies use the two-copy classification. Three degree-two copies forming a triangle are the $2\times2$ matrix multiplication tensor, of rank 7. The three-mode Kronecker cube has rank 16 by Zuiddam's Theorem 12. Its [coefficient table](certificates/kronecker_cube_upper.json) implements the upper construction in Chen–Chitambar–Duan–Ji–Winter and is independently checked over $\mathbb Q(i)$. [Two-copy ranks](GROUPED.md) · [Hopcroft–Kerr](https://doi.org/10.1137/0211039) · [Zuiddam, Theorem 12](https://ir.cwi.nl/pub/25695/LALG8327.pdf) · [Chen et al. v3, Theorem 4](https://arxiv.org/pdf/1003.3059v3)

The [independent upper checker](check_cube_grouping_upper.py) reconstructs the listed rank-one decompositions and verifies all 15,773 coordinates across the 70 compressed types. Its only import from the square controls is the seven-term coefficient list.

## Six modes and the two-term projection

For $W_3\otimes(W_3\boxtimes W_3)$ the interval remains **17–20**. The lower bound 17 uses the one-term projection in [GROUPED.md](GROUPED.md). The following condition permits elimination of two terms in the same grouped mode.

In that mode write their vectors $v,w$ in the $00,10,01,11$ coordinates from the pencil description. Suppose that one of $v_{11},w_{11}$ is nonzero and the two pairs $(v_{10},v_{11})$, $(w_{10},w_{11})$ are proportional in the sense that their $2\times2$ determinant is zero. Also suppose $e_{00}$ lies outside $\operatorname{span}\{v,w\}$. Then a functional $\ell_0$ annihilates both and has $\ell_0(e_{00})=1$. Its matrix slice is $A=I+aX+bY+cXY$. The second functional $\ell_1=e_{10}^*-\beta e_{11}^*$ also annihilates both, with $\beta$ the common ratio from a nonzero $11$ coordinate. Its slice is $B=X-\beta XY$. Multiplying by $A^{-1}$ sends $B$ to $X-(\beta+b)XY$, a square-zero matrix of rank two. This reduction gives the same rank-16 pencil tensored with $W_3$ as in the one-term proof. The original decomposition has at least 18 terms. Swapping $X$ and $Y$ gives the second version of the condition.

A universal lower bound 18 from this approach requires control of decompositions in which every pair fails that condition. A 19-term upper bound would also require more than pairwise fusion in the tested Chen–Friedland pencil representations. The finite parameter probe grouped the 20 terms and tested replacement by lower-rank matrices when all other factors agreed. No universal nonexistence conclusion follows from that probe.

## One test on the grouped coordinates

For the three-mode Kronecker square, choose coordinates $z_{00},z_{10}$ in one grouped mode and use the weight $z_{00}+t z_{10}$. This projects one copy onto the vacuum in that mode. The projected tensor is $W_3$ with the two legs of an invertible $W_2$ grouped into its left and right sides. Apply the local one-hinge tests to the four side coordinates, using two additional tests
\[
x_{1b}-\frac{z_{10}}{z_{00}+t z_{10}}x_{0b},\qquad b=0,1,
\]
on each side. The basic and extra blocks have generic ranks 4 and 2. This gives the lower bound 6 on the grouped square, above its border rank 4. The [checker](check_grouped.py) constructs the matrix over $\mathbb Q$ from the known seven-term decomposition and verifies the two block ranks. The projection to a single hinge leaves at most six terms in this example. The separate-hinge argument for an eight-test matrix breaks at the missing degree-two moment of the grouped hinge. There the independent coordinate $z_{11}$ cannot replace the product $z_{10}z_{01}$ on arbitrary factors. See the exact counterexample in [AUDIT.md](AUDIT.md).

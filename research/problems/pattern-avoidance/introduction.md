# What Happens to the Determinant If We Forbid Just One Pattern?

Assign three jobs to three people, one job per person. Reading the assigned job numbers in order gives six possible assignments: 123, 132, 213, 231, 312, and 321. Now forbid any three people, taken in order, from having job numbers whose relative order is middle, largest, smallest. An assignment satisfying this condition is said to **avoid 231**. With three people, only the assignment 231 is excluded. With more people, we also have to check triples in nonconsecutive positions.

Give each person–job pair a weight and use it as the corresponding matrix entry. The weight of an assignment is the product of the entries it selects. Summing these products over the allowed assignments gives the avoidance permanent. Summing them with signs determined by the parity of the permutation gives the avoidance determinant. In the three-person example, if all weights are 1, then the avoidance permanent is 5 and the avoidance determinant is −1, since 231 is an even permutation.

**For a single fixed nonempty pattern, the two sums have the same complexity boundary.** If the forbidden pattern is one of 1, 12, 21, 132, 213, 231, or 312, both sums can be computed exactly in polynomial time on arbitrary rational matrices. For every other pattern, exact evaluation of either sum is #P-hard under polynomial-time Turing reductions, even on 0/1 matrices with at most two 1s per row and per column. The distinction already appears among patterns of length 3. Forbidding 231 admits a polynomial-time algorithm, whereas forbidding 321 yields this hardness.

## Why Can We Sum Efficiently for 231?

Fix the position of the maximum value. If any value to its left exceeds any value to its right, those two values together with the maximum form a 231 pattern in the order left value, maximum, right value. Thus the positions on the left must use the contiguous interval of smaller values, and the positions on the right must use the contiguous interval of larger values. Conversely, if the assignments within both intervals avoid 231, no occurrence can span the two sides or involve the maximum.

We can therefore compute the sums of weights on the two sides separately and multiply them. For the signed sum, there are no inversions between the left and right sides, and the maximum forms one inversion with each entry on its right. If there are b entries on the right, the additional sign factor is (−1)ᵇ. Indexing subproblems by the starting row, the starting column, and the common interval length gives O(n³) subproblems. In each subproblem, at most n positions for the maximum need to be tried.

## In the Hard Cases, the Signed Sum Still Gives the Count

The reduction starts from independent sets in a graph. An independent set is a set of vertices containing no two adjacent vertices. For each vertex, the construction encodes the choice of whether to include it as a binary choice in a matrix assignment. Selecting both endpoints of an edge creates an occurrence of the forbidden pattern. The assignments that avoid the pattern are in bijection with the independent sets. Moreover, toggling the selection of a vertex acts by a cycle of odd length, so it preserves the sign of the permutation. Once the common sign is made positive, both sums on the same matrix equal the number of independent sets.

The construction must handle forbidden patterns of arbitrary length and relative order. The proof treats patterns containing a long monotone subsequence together. If the longest increasing and decreasing subsequences each have length at most 3, the pattern has length at most 9. Symmetries and a verified table cover the remaining finite set of cases.

## Scope of the Proof

The main Lean theorem states that, given a visibility representation by horizontal bars and vertical edges, there exists a sparse binary matrix with a polynomial bound on its degree such that both integer-valued sums equal the number of independent sets. The paper's complexity argument separately uses the procedure for constructing such a representation from a planar graph, its running time, and the hardness of the source counting problem. A full classification for simultaneously forbidding several patterns remains open. [Lean reduction](lean/ClassesFinal42.lean)

This work is motivated by a question of Radu Curticapean about which permutation classes allow efficient evaluation of matrix functions. Forbidding a single pattern is the case in which each class is specified by one finite pattern. [Dresden 2024 Problem Booklet, Problem 7](https://tmuetze.de/papers/booklet24.pdf#page=10)

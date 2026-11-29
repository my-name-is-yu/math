# Independent exclusion of a 20-product seven-term scheme

The two source files here were written from the arguments in [RANK.md](../RANK.md) and the headers and numerical contents of the certificates. They do not call the original search or replay code. The numerical premises from the rectangular and quotient steps have their own independent replays. Run [the complete independent check](run.sh) to include them.

## From a restriction to a multiset inequality

Fix a left polynomial domain $S$ of dimension $d$. In the ordered basis from the certificate and the monomial right basis, the matrix for output coefficient $k$ has entry $[x^{k-j}]s_i$ at row $i$, column $j$. Call their span $H$. A decomposition puts $H$ in the span of its rank-one product matrices. Conversely, choosing representations of the coefficient matrices in terms of a list of products produces the output vectors. If the minimum is at most a budget $r\le7d$, an independent list of products can be extended to length $r$ using elementary matrices. Independent rank-one matrices already in $H$ may be inserted by basis exchange.

On a proper subspace $D\subset S$, every product whose left form belongs to $D^\perp$ vanishes identically, even if several products use the same form. If the restricted product has rank at least $L(D)$, at most $r-L(D)$ occurrences can vanish. For the initial bounds, the products $s_i x^j$ span the output. Also, each nonzero input in $D$ gives an injective multiplication map on the seven right coefficients. Thus at least seven terms are active on each such input. A nonzero left form on $D$ is active on exactly half of $D$. For dimension two this gives $2r\ge21$.

[seven_bounds.py](seven_bounds.py) enumerates subspaces by reduced bases, checks the certificate anchors against $H$, and checks their rank and linear independence. It deducts these forced occurrences from **every** capacity. The residual capacity at each individual form supplies that many labelled slots. Choosing subsets of slots covers multisets, including repeated forms. When a constraint is saturated, its unused slots can be discarded in every descendant. All tests are exact, and the eight-bit or smaller form indices identify individual basis-dependent linear functionals.

The primal transformations are polynomial reversal at fixed homogeneous degree and substitution $x\mapsto x+1$. Both are invertible. The checker verifies both multiplication identities on every pair of monomials and closes the two permutations under composition (six actions). Each certified domain is expanded under these actions. Any domain without a certificate still has its elementary lower bound. Exchanging the two inputs preserves the square product by commutativity. It is unnecessary to identify the left and right lists, or to assume that their orientations agree.

| Restricted left dimension | Profile certificates checked |
| ---: | ---: |
| 3 | 2,086 |
| 4 | 2,086 |
| 5 | 494 |
| 6 | 31 |
| 7 | 1 |

The resulting ranks are at least 19 on the 124 non-evaluation hyperplanes and at least 18 on the three evaluation kernels. The [quotient replay](flats.md) checks the 1,172 additional quotient rows. The independent multiset search then verifies each of the 18 additional five-dimensional rows. The [rectangular replay](RECT.md) improves the three evaluation kernels to 19 because an evaluation kernel is a linear factor times the space of six-term inputs, with injective output multiplication by that factor. Hence a hypothetical rank-20 scheme has 20 distinct left forms: two copies of any left form would leave at most 18 products on its kernel. The same argument holds on the right. Basis exchange fixes the three distinct rational evaluation products.

## Finite exclusion after fixing the three evaluations

Write $A$ for the other 17 left forms. For every dual space $E$, remove the evaluation forms already forced in $E$ from its capacity. The bound on $|A\cap E|$ is now $20-L(E^\perp)-|E\cap\{1,64,127\}|$. The C++ checker uses those inequalities of capacity at most three to recognize admissible triples and quadruples. The Python program constructs the six dual permutations by pulling forms back along the primal action. It finds exactly one zero-sum triple, $\{54,91,109\}$, and 1,004 zero-sum quadruples. Every image of every permitted quadruple is checked for membership. There are 187 orbits.

There are 136 unordered pairs in $A$. At most $127-17+3=113$ distinct sums can occur, since a sum in $A$ lies in the sole allowed triple. The pair sums give at least $136-113=23$ collisions, since $\binom{m}{2}\ge m-1$ for multiplicity $m\ge1$. A collision uses four distinct elements, and each additive quadruple gives exactly three collisions. At least eight permitted quadruples must occur, and at least two intersect.

[seven_sets.cpp](seven_sets.cpp) takes each first quadruple up to symmetry, tries **all** intersecting second quadruples, and keeps the smallest bit set in the orbit of each feasible union. This gives 12,560 seed unions. For a capacity $c\le3$, selecting any $c$ elements in its space forbids all other elements of that space. Lookup masks implement this implication for each ordered selection of up to three forms. Starting at a seed, the completion search tries each still available next form in increasing order. Once too few remain for size 17, every continuation is impossible. These rules only discard supersets that violate a verified necessary condition. The seed argument covers every hypothetical 17-set. There are no time or node cutoffs.

From the repository root, the final component can also be reproduced separately after verifying the two dependent replays above:

```sh
python3 -B research/poly8/independent/seven_bounds.py /tmp/seven-capacities.txt
c++ -O3 -std=c++20 research/poly8/independent/seven_sets.cpp -o /tmp/seven-sets
/tmp/seven-sets < /tmp/seven-capacities.txt
```

The complete independent search at this revision visited **362,390,621** completion nodes and found **zero** feasible 17-sets. On Apple silicon under concurrent verification it took 6 min 34 s elapsed (125 s user CPU). This proves nonexistence at budget 20. Direct evaluation of the 22-term coefficient data in `nist7.txt` matches all $7\cdot7\cdot13=637$ coefficients. Rank 21 remains open.

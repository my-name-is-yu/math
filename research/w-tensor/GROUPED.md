# Which W modes can be grouped without lowering rank?

All ordinary ranks in this note are over $\mathbb C$, with each block of the stated partition treated as one mode.

## A grouping theorem

In each $W_{d_i}$ mark one left slot, one right slot and $d_i-2$ hinge slots. Merge any left slots with one another and any right slots with one another. Each hinge stays a separate mode. The two slots of $I_k$ may be included on their corresponding sides. These merges preserve the rank in [EXACT_RANK.md](EXACT_RANK.md).

It suffices to prove the lower bound for the coarsest allowed grouping with one whole left side and one whole right side. Take any decomposition in that grouping and normalize only its binary hinge factors by shearing. For a summand, let $A_S$ be the coefficient of its left vector at the bit pattern indexed by $S$, and $B_T$ the analogous right coefficient. When an identity slot is present in a side, leave that coordinate intact, so the two coefficients are vectors of length $k$. These are linear evaluations on the grouped vectors. For example, $A_{\{1,2\}}$ is an independent coordinate of the grouped factor, and all calculations use that coordinate directly.

The basic left tests are now the entries $A_S$ for all subsets of blocks. For family $(i,a)$, replace the two choices for block $i$ by the single entry $A_{S\cup\{i\}}-z_{i,a}A_S/h_{i,a}$, where $i\notin S$. Define the analogous right tests with $B_T$. Multiplying a left and a right evaluation always uses just one coefficient from each side in every expanded term. For bit patterns $S,T$ on the two sides and a set $U$ of hinge positions, coefficient comparison gives $\sum_\nu w_\nu A_{\nu,S}B_{\nu,T}^{\mathsf T}\prod_{a\in U}z_{\nu,a}=I_k\prod_i\ell_i(x_i^{[i\in S]}y_i^{[i\in T]}\prod_{a\in U_i}z_a)$. Here $w_\nu$ absorbs only the hinge normalizations. This is a multilinear coefficient identity on the grouped tensor. Even if $A_{\nu,\varnothing}$ or $B_{\nu,\varnothing}$ is zero, neither is used as a divisor. The hinge factors are ungrouped, so their denominators, square-free cancellations and reciprocal specializations work as before. Each grouped summand contributes an outer product of the evaluated left and right lists. The same invertible diagonal blocks therefore give the same rank lower bound. Grouping the original upper bound provides the reverse inequality.

This device also works with the chains of left and right bit patterns in [DICKE.md](DICKE.md), by reserving $b_i$ slots on each side in block $i$. In both proofs, the calculation is stopped by pairing the two sides in the same grouped factor or by grouping hinge slots whose products are needed as separate moments. The concrete Kronecker-square control is in [AUDIT.md](AUDIT.md).

## Every partition for two copies of $W_3$

Write $u,v$ for the numbers of blocks met by the first and second copy, and $c$ for the number of mixed blocks. Swap the copies to make $u\le v$. Within each block, the corresponding slots of one copy span the vacuum and the one-excitation sum. These vectors are linearly independent, and the contraction/compression maps have a left inverse on their span. The groupings are therefore equivalent to grouping $W_u,W_v$ by their $c$ overlaps. The triple $(u,v,c)$ determines the resulting rank. The counts refer to labelled set partitions of all six original slots.

| $u,v$ | $c$ | Rank | Number of partitions at each $c$ |
|---|---|---|---|
| $1,1$ | 0,1 | 1 | 1,1 |
| $1,2$ | 0,1 | 2 | 6,12 |
| $1,3$ | 0,1 | 3 | 2,6 |
| $2,2$ | 0,1,2 | 4 | 9,36,18 |
| $2,3$ | 0,1,2 | 6 | 6,36,36 |
| $3,3$ | 0,1,2 | 8 | 1,9,18 |
| $3,3$ | 3 | 7 | 6 |

For $u=1$, that copy is a fixed vector in one mode and can be removed or reinserted by local maps, giving rank $v$. For $(2,2)$, each compressed $W_2$ is an invertible two-mode matrix. Choose a bipartition separating the endpoints of both edges to get matrix rank four. The product upper bound is four. For $(2,3)$, any unpaired $W_2$ endpoint can be merged into a different, unused $W_3$ mode. The resulting three-mode matrix pencil has rank six by Chen–Friedland's Theorem 5, matching the product upper bound. For $(3,3)$ and $c\le2$ the grouping theorem gives eight by choosing the paired slots on the left/right sides. If $c=3$ there are three shared modes. The rank is the established ternary rank seven. The [exact checker](check_grouped.py) verifies a published seven-term decomposition and the integer enumeration of all 203 partitions. [Chen–Friedland](https://arxiv.org/pdf/1708.08578) · [Bruzda–Friedland–Życzkowski, §6.4](https://arxiv.org/abs/1912.06854)

Chen–Friedland's Open Problems 16(2) asks whether the four-mode tensor $Y$ has rank eight after merging slots $(1,4)$ and $(2,5)$. Merging only $(1,4)$ gives their five-mode $X$. Since $8\ge R(X)\ge R(Y)$, the four-mode result determines both ranks. Steffan gave a proof for both tensors in 2023, up to permutation of the slots in each copy. Christandl subsequently listed the two ranks in Example 5. [Chen–Friedland, p. 9](https://arxiv.org/pdf/1708.08578v2#page=9) · [Steffan, §2.5.1, Proposition 2.5.3](https://web.math.ku.dk/noter/filer/phd23vs.pdf) · [Christandl, Example 5](https://arxiv.org/pdf/2311.02190v2#page=8)

The grouping criterion proved above also gives rank 20 for three copies when one hinge per copy stays singleton and merges occur on the two chosen sides.

## One separate copy and a Kronecker square

For $W_3\otimes(W_3\boxtimes W_3)$ we obtain $17\le R\le20$. The upper bound groups modes in the separate 20-term cube.

In a grouped mode of $W_3\boxtimes W_3$, label the four slice positions $00,10,01,11$. After an invertible change on another mode, the slices are $I,X,Y,XY$, where $X=N\otimes I_2$, $Y=I_2\otimes N$ and $N$ is a square-zero rank-one matrix. There is a term in any decomposition with $v_{11}\ne0$ in that grouped mode, since the corresponding target slice is nonzero. Use two coordinate functionals
$$
(e_{00})^*-(v_{00}/v_{11})(e_{11})^*,\qquad
(e_{10})^*-(v_{10}/v_{11})(e_{11})^*.
$$
The two-component map kills that term. Its image on the square has slices $I-\alpha XY$ and $X-\beta XY$. The first matrix is invertible and multiplication by its inverse fixes the second. The second is $N\otimes (I_2-\beta N)$, square-zero of rank two. Thus the image is the pencil with two size-two nilpotent Jordan blocks. This is equivalent to $I_2\otimes W_3$ with one identity leg grouped with each of the two matrix legs of the pencil.

Tensoring with the retained separate $W_3$ gives a grouping allowed by the theorem above and thus has rank 16. A term was killed, so the original length is at least 17. This projection uses the grouped four-dimensional mode directly. The rank within 17–20 remains undetermined.

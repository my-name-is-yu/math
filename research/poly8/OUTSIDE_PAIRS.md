# Eight-term CRT completions with independent input factors

Every eight-term scheme with at most 25 products must have **at least four active input product matrices outside each of six CRT-local matrix spaces**. With exactly two outside, the minimum total is **26** in both representative frames. The unrestricted general rank remains between 23 and 26. These are level C results.

## Spaces and the quotient condition

The output of full eight-term multiplication has 15 coordinates. At the rational places 0, 1 and infinity take jet orders (2,2,3) or (3,3,1). At the other places use the quadratic and both cubic irreducibles over F₂. Let $E_i$ be the input forms of evaluation at place $i$, and $O_i$ its CRT output coordinates. The local input matrix space is $W=\bigoplus_i E_i\otimes E_i$. The output space is $O=\bigoplus_i O_i$. The convolution tensor belongs to $W\otimes O$. The checker verifies the direct sums, the local multiplication tables and every rank-one point in $W$. All such points are local to a single place. Hence the minimum number of local input products spanning prescribed slice spaces is the sum of the local minima, even when each product has an arbitrary output. [Local input check](RESIDUALS.md#local-input-products-with-arbitrary-outputs)

For an active outside matrix $A_s=u_s\otimes v_s$, write $q_s=A_s\bmod W\ne0$ and let $w_s\ne0$ be its output. Applying the quotient to both sides of the tensor identity gives

$$\sum_s q_s\otimes w_s=0.$$

Repeated input products can be combined by adding their outputs. A zero output can be discarded. All counts below use distinct active outside matrices. With two slots, distinct nonzero syndromes would be independent over F₂. Therefore $q_1=q_2$ and $w_1=w_2=w$. The outside contribution becomes $D\otimes w$, with $D=A_1+A_2\in W$. No relation between left and right input factors is imposed.

## Completing the pair

Write $D_i$ for the matrix block of $D$ and $H_{ij}$ for the multiplication slice of its local output coordinate $j$. If $w$ is supported only at place $i$, the targets there are $H_{ij}+w_jD_i$. At every other place $l$ the targets span the usual slices together with $D_l$. Indeed the block at $l$ has an output coordinate outside $O_l$ with coefficient $D_l$, from which its ordinary slices can be recovered. When $w$ meets two or more places this last rule applies at every place. These cases cover all 32,767 nonzero outputs.

The search enumerates all $255^2$ ordered input pairs, partitions outside matrices by their quotient syndrome, and takes unordered pairs within each part. Input exchange and translation $x\mapsto x+1$ act on the pairs. Translation interchanges the two finite rational places of equal order and permutes the cubic places. The four actions preserve the target, including the corresponding output coordinate change. Swapping slots is already absorbed by unordered pairs. Reversal and translation transport each representative to its three distinct rational-order layouts. The checker verifies both changes on all 64 input monomial pairs and on the full sets of local factors.

| Rational orders | Dimension of W | Outside matrices | Nonzero syndromes represented | Same-syndrome pairs | Orbits under the four actions |
|---|---:|---:|---:|---:|---:|
| 2,2,3 | 39 | 64,851 | 51,462 | 69,222 | 17,495 |
| 3,3,1 | 41 | 64,819 | 49,336 | 95,850 | 24,175 |

For every orbit the search minimizes the number of additional local products over the entire nonzero output space. At a place of dimension $d$ it tries all $(2^d-1)^2$ rank-one matrices, increasing the budget from the slice-space dimension to the first feasible value. The independent checker repeats every original pair with a dual coordinate map and a different subset solver. Burnside fixed counts are (69,222, 248, 342, 168) and (95,850, 406, 110, 334), in identity, transpose, translation, translated-transpose order.

| Orders | 24 additional | 25 additional | 26 additional | 27 additional |
|---|---:|---:|---:|---:|
| 2,2,3 | 69 | 58,353 | 10,800 | 0 |
| 3,3,1 | 24 | 69,778 | 24,738 | 1,310 |

One full 26-product example for each frame attains the lower bound. Their outside factor pairs, written as coefficient masks starting with the constant bit, are respectively {(1,4),(4,1)} and {(4,152),(156,4)}. Both fixtures pass all 960 coefficient identities. In the independent checker they have exactly two outside products and identical nonzero outside outputs. [2,2,3 coefficients](fixtures/p8-two-outside-223.txt) · [3,3,1 coefficients](fixtures/p8-two-outside-331.txt)

## Three outside products

For $k$ outside slots put $t=\dim\langle q_s\rangle$ and $U=\langle w_s\rangle$. Every row of the outside output coefficient matrix is in the kernel of the syndrome matrix, so $\dim U\le k-t$. Project all outputs modulo $U$. At place $i$ this kills $K_i=U\cap O_i$, of dimension $h_i$. The local tensor maps injectively on its surviving output quotient, so its projected rank is exactly the rank $R_i(K_i)$ of local multiplication modulo $K_i$. The remaining local products must pay at least $\sum_i R_i(K_i)$. Here are the independently checked minima over kernels of each dimension.

| Local algebra | $h=0$ | $h=1$ | $h=2$ | $h=3$ |
|---|---:|---:|---:|---:|
| Rational evaluation | 1 | 0 | | |
| Order-two jet | 3 | 1 | 0 | |
| Quadratic field | 3 | 2 | 0 | |
| Order-three jet | 5 | 3 | 1 | 0 |
| Cubic field (either modulus) | 6 | 5 | 3 | 0 |

In particular $R_i(0)-R_i(K_i)\le2h_i$. Since the original costs sum to 26 and $\sum_i h_i\le\dim U$, a 25-product completion needs $k+1\le 2(k-t)$, or **$k\ge 2t+1$**. For $k=2$, even projecting off the common output leaves at least 24 local products for each of the 32,767 outputs.

For $k=3$ the syndromes coincide, the outputs sum to zero and span a plane, and $\sum_i h_i=2$. Saving four local products is mandatory. Equality leaves only the top coefficient at each of two distinct jets or the top two coefficients of a single order-three jet. Each affected local multiplier must attain its quotient minimum using factors confined to the low $(d-h_i)$-square. The checker forces each factor outside this square in turn and proves its impossibility at the minimum budget.

Mask the affected matrix blocks to the entries outside their low squares. No remaining local product contributes there. For three outside matrices $A,B,C$ the two masked differences $A+C,B+C$ must therefore span exactly the two target slices of the lost output directions on these entries. This test uses all six bases of the output plane implicitly. It accepts precisely when both differences are distinct nonzero elements of the target plane.

| Orders | Same-syndrome unordered triples | Eligible output planes | Triples passing for any plane |
|---|---:|---:|---:|
| 2,2,3 | 253,766 | 4 | 0 |
| 3,3,1 | 480,446 | 3 | 0 |

The search groups masked offsets into affine cosets of the target plane. The independent checker tests the two differences directly for every unordered triple. These are exhaustive finite tests. Combining them with the zero- and one-outside classification gives the four-outside lower bound in every coordinate image.

## Reusable four-slot test

At $k=4$, all four syndromes must coincide. The four nonzero outputs sum to zero, span three dimensions, and any three are independent. The intersections $K_i$ must span this entire three-space and save at least five local products. There are 825,664 and 2,230,855 same-syndrome four-subsets in the two frames, and 141 and 106 permitted output three-spaces respectively. These counts precede any joint completion test. Existence for four or more outside terms remains open here.

## Replay

From this directory the following commands take about six seconds for both Python runs together, plus compilation. The two-bit control tests the residual criterion against direct completion on 63 small instances, including eight successes. A second control tries all 27 nonzero output assignments on each of 35 two-bit triples, including two that supply both prescribed slices. The independent checker also verifies each output quotient and forced local factor with the raw solver.

```sh
g++ -std=c++20 -O3 rank_span.cpp -o /tmp/p8-search-span
g++ -std=c++20 -O3 verify_rank_span.cpp -o /tmp/p8-audit-span
python3 -B outside_pairs.py /tmp/p8-search-span
python3 -B verify_local_inputs.py /tmp/p8-audit-span
python3 -B verify_outside_pairs.py /tmp/p8-audit-span
python3 -B verify.py --self-test fixtures/p8-two-outside-223.txt fixtures/p8-two-outside-331.txt
```

The full verification command also regenerates the two coefficient tables and compares them byte for byte.

# Local lower bounds used by the rectangular and seven-term proofs

The input gives only a polynomial basis of a left domain and its proposed lower bound. For every row, this checker constructs the full-product coefficient matrices on that basis and the seven right monomials. It generates every nonzero outer product from independent left and right binary masks. The implementation was written from RANK.md before consulting any existing checker or search code.

From `research/poly8`, run

```sh
c++ -O3 -std=c++20 independent/flats.cpp -o /tmp/poly8-independent-flats
/tmp/poly8-independent-flats proofs/rect67-quotients.txt proofs/rank7-sum-restrictions.txt
```

| Input | Excluded budgets with quotient dimension 1 | Dimension 2 | Dimension 3 | Total |
|---|---:|---:|---:|---:|
| Rectangular | 0 | 35 | 32 | 67 |
| Seven-term supplement | 3 | 85 | 1,084 | 1,172 |

**Why the search is exhaustive.** Write $H$ for the span of the target matrices and $r$ for the proposed lower bound minus one. A successful rank-one span of dimension at most $r$ can be extended to exactly $r$, since the available elementary matrices span the ambient space. Its quotient $Q$ by $H$ then has dimension $s=r-\dim H$, and the occupied cosets of rank-one matrices in $Q$ generate $Q$.

Gaussian elimination gives each matrix a canonical label modulo $H$. Let $Z$ be the span of rank-one points with label zero. Assign label $c$ the gain $w(c)=\dim(Z+\langle\text{points at } c\rangle)-\dim Z$, with zero gain for unoccupied labels. For any set of labels, the total available rank is at most $\dim Z$ plus the sum of their gains, by subadditivity in the quotient by $Z$.

Order occupied labels by decreasing gain, breaking ties by the numerical label. In a successful flat, take its earliest occupied label outside the current span at each step. Adjoining that label adds precisely the translated copy of the current span. A branch whose new half contains an even earlier occupied label cannot be this greedy enumeration of a solution. Every remaining unknown label in a solution has gain at most the chosen one. Therefore the rank upper bound on the selected span plus that gain times the number of missing labels is a valid pruning test. At full dimension eliminate the actual matrices in all the fibers. Their span belongs to the inverse image of $Q$, whose dimension is $r$. It contains $H$ exactly when its rank is $r$, since its projection already spans $Q$. An empty search hence excludes every scheme at the tested budget.

The checker compares against direct subset enumeration on all seven binary two-planes of polynomials of degree at most two with right width two. The five budgets give 35 positive and negative controls. Nine additional tests use the ordinary matrix rank of an identity matrix of size 2, 3 or 4. They include successful searches at each quotient dimension in the table. The domains in the 18 supplement rows labelled `profiles` have a different proof and are verified by the one-sided profile checker.

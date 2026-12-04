# Moment Orders Required for Bits of Inversion Statistics

Row indices start at 0. Let $I_{ij}=[\sigma(i)>\sigma(j)]\ (i<j)$. For each permutation, define the partial-matching coefficients by
$$
 c_t=\sum_{|M|=t}\varepsilon(M)\prod_{ij\in M}I_{ij},\qquad
 \sum_{t\ge0}(-2)^tc_t=\operatorname{sgn}(\sigma).
$$
The empty matching gives $c_0=1$. Set $B_k=\sum_{t<k}(-2)^tc_t$. For $k=K-1\ge2$,
$$
 c_k\bmod2 = \frac{1-2(c_1\bmod2)-B_k}{(-2)^k}\bmod2 .
$$
The numerator is divisible by $(-2)^k$ in the integers. It suffices to know $c_1\bmod2$ to determine the sign and each $c_i\bmod 2^{k+1-i} (1\le i<k)$ to determine the carries. The $k=1$ digit requires the sign and cannot be determined from $c_0$ alone. Bits of negative values are defined using floor division by positive powers of 2. In particular,
$$
 c_2\equiv\lfloor c_1/2\rfloor,\qquad
 c_3\equiv\lfloor c_2/2\rfloor+\lfloor c_1/4\rfloor\pmod2 .
$$

| Permutation | $c_1$ | $c_2$ | $c_3$ |
|---|---:|---:|---:|
| $(0,1,4,2,5,3)$ | 3 | 1 | 0 |
| $(1,0,3,2,5,4)$ | 3 | 3 | 1 |

The second bit of $c_2$ supplies all the additional information needed. Using the power sums from the preceding period, this bit can also be recovered from $p_2=c_1^2-2c_2\pmod8$ when $c_1$ is fixed. For $N<6$, no matching can have three edges, and $c_1$ determines the parity of every earlier layer. The proof in Lean includes minimality.

## Conditions for Replacing the Statistic and the Order Required for Aggregation

Let $s=b+\sum_{i<j}w_{ij}I_{ij}$. The congruence $s\equiv\mathrm{inv}\pmod2$ holds for every permutation if and only if $b\equiv0$ and $w_{ij}\equiv1\pmod2$ for all $i<j$. The identity permutation determines the constant term. Placing the values 0 and 1 in any two rows and swapping them changes only the comparison between those rows. In particular, writing $b=2a,w_{ij}=1+2v_{ij}$ gives
$$
 \mathrm{bit}_1(s)=\mathrm{bit}_1(\mathrm{inv})+a+\sum_{i<j}v_{ij}I_{ij}\pmod2.
$$
For three rows, $I_{01}-I_{02}+I_{12}\in\{0,1\}$. For four or more rows, no choice of integer coefficients that preserves the inversion parity can confine the range of $s$ to four consecutive integers. The general proof in Lean restricts to four rows and imposes no bound on the magnitudes of the coefficients. As a separate check, all 64 choices of sign coefficients for four rows were enumerated. The range has diameter 4 in 40 cases and diameter 6 in 24 cases.

**Comparison-degree theorem (Lean).** Let $r=2^j$ and $N\ge2r$. For every $s$ satisfying the conditions above, the least $d$ for which $\mathrm{bit}_j(s)\in\mathbf F_2$ can be expressed as a sum of arbitrary functions, each reading at most $d$ specified comparisons, is $r$. The lower bound is obtained by considering permutations formed by independently choosing whether to perform each of $r$ pairwise disjoint adjacent swaps. Each swap changes $s$ by an odd amount, so summing the bit over this cube gives 1. Any term that omits even one of these comparisons cancels in pairs. The upper bound follows from inversion of sums on the Boolean lattice and finite differences. Here $d$ counts the **number of comparisons** read by each term. The number of rows, the table width, and the degree of an affine representation must be assessed separately.

**Integer moment theorem (Lean).** Let $w_A(\sigma)=\prod_i A_{i,\sigma(i)}$ and $M_d(A)=\sum_\sigma w_A(\sigma)s(\sigma)^d$. The moments $M_0,\ldots,M_r$ determine the weighted sum of the $j$th bits modulo 2. This upper bound holds for any finite set, arbitrary integer weights, and any integer-valued statistic. Choose a sufficiently large multiple $u$ of $2r$ so that $s+u\ge0$. Then
$$
 \mathrm{bit}_j(s)\equiv {s+u\choose r}\pmod2.
$$
Since $r!{s+u\choose r}$ is a degree-$r$ polynomial in $s$ with integer coefficients, the sum can be computed over the integers and then divided by $r!$. The proof uses Mathlib's Lucas lemma for the parity of binomial coefficients. [Mathlib theorem](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Choose/Lucas.html#Choose.choose_modEq_choose_mod_mul_choose_div_nat)

The witnesses for signed moments are **$J_2^{\oplus r}$, the direct sum of $r$ all-ones blocks, and the zero matrix**. For $r=2$, taking the statistic to be the inversion count or $c_1$ gives $(M_0,M_1,M_2)=(0,0,2)$ for the former and $(0,0,0)$ for the latter. Each block contributes a choice between the identity and an adjacent transposition, so the signed generating function is $(1-z)^2$. In Lean, the statement of `moments_do_not_determine` uses `ordinary`, **with no separate permutation-sign factor**, and its proof explicitly chooses `signedMatrix r` and the zero matrix. Each block of `signedMatrix r` is $[[1,-1],[1,1]]$. The lemma `signed_matrix_weight` shows that its ordinary weight equals the signed weight of $J_2^{\oplus r}$. Multiplying the weight of `signedMatrix r` by the permutation sign again gives $M_0=2^r$, which rules out using it as a witness paired with the zero matrix. To extend the witnesses to larger dimensions, one can take the direct sum of each witness with the same identity matrix. This extension is given only in prose.

A formula suitable for computation modulo 8 was also obtained. For arbitrary integer weights $W_\sigma$ (which may incorporate the sign),
$$
 \sum_\sigma W_\sigma c_2(\sigma)\equiv
 \frac{\sum_\sigma W_\sigma c_1(\sigma)^2-\sum_\sigma W_\sigma c_1(\sigma)}{2}\pmod2.
$$
It suffices to know each sum on the right modulo 4. Whether $M_2$ itself can be computed efficiently remains open. The matrix pair above rules out recovery from moments of order at most one.

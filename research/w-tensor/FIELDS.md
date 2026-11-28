# Coefficient fields

## Matching upper bound for the W family over Q and R

For every choice of the $d_i\ge2$, the ordinary ranks in [EXACT_RANK.md](EXACT_RANK.md) are attained over both $\mathbb Q$ and $\mathbb R$. A rational decomposition follows from interpolation with different special values in the odd blocks.

Split each block of degree $d$ into lists of $a=\lceil d/2\rceil$ and $b=\lfloor d/2\rfloor$ slots. Define the polynomial
$$
F_d(t)=\frac{(e_0+t e_1)^{\otimes a}\otimes e_0^{\otimes b}
 -e_0^{\otimes a}\otimes(e_0-t e_1)^{\otimes b}}{t}.
$$
Its constant coefficient is $W_d$. Its degree is $q_d=a-1$. For $t\ne0$ it has at most two pure terms. Its leading coefficient is pure for odd $d$, and has at most two pure terms for even $d$. These assertions follow by expanding the two products, in any characteristic.

Put $q=\sum_i q_{d_i}$. Choose $q$ distinct nonzero samples $s_j$ in the field. Each odd block receives its own sample $p_i$ distinct from the other odd-block samples. Replace its polynomial by $H_i(s)=(s-p_i)^{q_{d_i}}F_{d_i}(s/(s-p_i))$, extended polynomially at $p_i$. For an even block put $H_i(s)=F_{d_i}(s)$. The tensor-valued polynomial $H(s)=\bigotimes_i H_i(s)$ has degree at most $q$, and $H(0)$ is a nonzero multiple of the desired tensor. Interpolate from the $q$ sampled values and the coefficient of $s^q$. The latter multiplies $\prod_j(-s_j)$ in the expression for $H(0)$, since subtracting the degree-at-most-$q-1$ interpolant leaves that leading coefficient times $\prod_j(s-s_j)$.

Every regular sample has cost at most $2^m$. At $p_i$ the factor from the designated odd block is pure, so the cost is at most $2^{m-1}$. The odd-block contribution to the highest coefficient is $F_{d_i}(1)$ and the even-block contribution is its top coefficient. Their product costs at most $2^m$. The total is $2^m(q+1)-2^{m-1}\#\{i:d_i\text{ odd}\}$, which equals the lower bound. If $q=0$, the leading coefficient is the constant tensor and no finite samples are used. Tensoring with the standard decomposition of $I_k$ preserves the equality. The same construction works whenever the field has at least $q$ nonzero elements.

The [exact checker](rational_w_upper.py) checks all entries for mixed degrees $(3,4,5)$, four cubic blocks, and examples in finite fields. The complex sources provide prior upper bounds. The rational interpolation above is a separate construction, and a matching arbitrary-degree field statement was not located in the checked sources. [Canino–Casarotti–Santarsiero](https://arxiv.org/abs/2512.05828)

## Small finite fields

- **Two $W_3$ blocks over $\mathbb F_2$.** The rank is 9, verified without a solver by [f2_w_pair_exhaustive.cc](f2_w_pair_exhaustive.cc). A triple has 27 nonzero pure tensors. Shortest additive distances in its 256-element vector space compute every three-mode rank. In a hypothetical decomposition of length at most eight, the spans of the left and right triple factors have dimensions $p,q\ge3$. The flattening across the triples has rank one, so Sylvester's inequality gives $p+q\le9$. By swapping copies, it suffices to take $p=3$ or 4. Enumerate every such pure-generated left span containing $W$, group by the pure left factors $a$, and write $\sum_a a\otimes y_a$. After choosing a left basis, the other $y_a$ are free and the basis coefficients are forced. The exact sum of the known ranks of the $y_a$ is the length of a shortest expansion with that assignment. A separate [RREF checker](check_f2_pair_certificate.cc) reads the 158 recorded minima, enumerates each reduced row echelon basis by its pivots and free entries, and checks the total number of spaces against the Gaussian binomial count. The program checks 10 assignments in dimension three and 17,571,433 in dimension four, with minimum 9 in both. The nine-term basis sum gives the upper bound.
- **$I_2\otimes W_3\otimes W_3$ over $\mathbb F_2$.** The rank is 18. A leg of the identity with exactly two directions gives two disjoint groups of at least nine terms by contracting that leg. Otherwise both legs have all three directions of $\mathbb P^1(\mathbb F_2)$. Align the matching of zero double contractions to the diagonal. The six off-diagonal survivor counts total $3r-\sum_i n_{ii}\le3r$, and each is at least nine. Thus $r\ge18$, and multiplying the two standard identity terms by the rank-nine decomposition gives 18.
- **Three $W_3$ blocks over $\mathbb F_2$.** These arguments give $23\le R\le27$. In one $W$ mode the directions with nonzero $e_1$ coefficient form two classes. Each class can be killed by an invertible-matrix contraction, so each has at most $r-18$ terms by the preceding result. Contracting by $e_1^*$ keeps both classes and leaves $W_3^{\otimes2}$ times a pure factor, so their total is at least nine. This gives $r\ge23$. The exact rank in this interval remains open in the probe.
- **Dicke $(4,2)$.** The ranks over $\mathbb C,\mathbb Q,\mathbb R,\mathbb F_2$ are $3,4,4,5$, respectively. The first three proofs are in [DICKE.md](DICKE.md). The finite-field value already appears as entry 27 of Bremner–Stavrou's Table 5 (orbit size 648). For $\mathbb F_2$, [field_and_koszul_audit.py](field_and_koszul_audit.py) enumerates disjoint pairs of subset sums of the 81 nonzero pure four-mode tensors and gives a five-term witness. Thus the field-independence proved for the $W_d$ family over $\mathbb Q,\mathbb R$ does not extend to all binary Dicke tensors. [Bremner–Stavrou, Table 5](https://arxiv.org/pdf/1112.0298)

## Fields of size three and four

A separate [table](certificates/finite_upper.json) and [checker](check_finite_upper.py) supply witnesses for the following small-field bounds. The lower bounds 8, 16 and 20 hold over both fields by the Lean theorems in [CLAIMS.md](CLAIMS.md).

| Field | $R(W_3^{\otimes2})$ | $R(I_2\otimes W_3^{\otimes2})$ | $R(W_3^{\otimes3})$ |
|---|---:|---:|---:|
| $\mathbb F_3$ | 8 | 16 | 20–21 |
| $\mathbb F_4$ | 8 | 16 | 20 |

For these certificates put $B=e_1\otimes e_1\otimes e_0$ and $F(t)=W+tB$. For each nonzero $t$ its two terms are
\[
t^{-1}(e_0+t e_1)^{\otimes2}\otimes e_0+
e_0^{\otimes2}\otimes(e_1-t^{-1}e_0).
\]
To obtain eight terms for the square, use $F(1)^{\otimes2}-B\otimes F(u)-F(v)\otimes B$ with $u+v=1$ and $uv\ne0$. Use $u=v=2$ in $\mathbb F_3$ and $u=\omega$, $v=\omega+1$ in $\mathbb F_4$, where $\omega^2=\omega+1$. The identity adds its two standard terms.

In characteristic three, expand the identity
\[
W^{\otimes3}=F(-1)^{\otimes3}
+B\otimes F(1)\otimes F(1)
+F(1)\otimes B\otimes F(1)
+F(1)\otimes F(1)\otimes B+B^{\otimes3}.
\]
This gives $8+4+4+4+1=21$ terms. For $\mathbb F_4$, use the polynomial $H(s)=\bigotimes_{p\in\mathbb F_4^\times}[(s-p)W+sB]$. Its leading coefficient is $F(1)^{\otimes3}$ and its value at zero is $W^{\otimes3}$. Summing the evaluations over $s\ne0$ gives the constant coefficient plus the leading coefficient, since the sums of $s$ and $s^2$ vanish and the sum of $s^3$ equals one. Each of those three evaluations has rank at most four. Along with the leading coefficient this gives 20 terms. The case of a 20-term $\mathbb F_3$ cube remains open in this note.

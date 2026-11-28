# Binary quartics and quintics times a cubic W tensor

All ranks in this note are over $\mathbb C$, with the original slots separate. For a symmetric binary tensor $F$ of degree $d$, write $m_j$ for its tensor entry at any bit pattern of weight $j$. These are the binomial-normalized coefficients of its homogeneous binary polynomial. A polynomial $p(z)=\sum_{i=0}^c p_i z^i$ represents its degree-$c$ apolar relation when $\sum_i p_i m_{i+j}=0$ for $0\le j\le d-c$.

The later [companion-matrix proof](BINARY_FORMS.md) recovers the repeated-cubic cases below and extends them to products in arbitrary degrees subject to its stated equality condition.

## Reduced minimal relations

The suggestion about square-free relations holds in its intended range. If the least degree of a nonzero apolar relation for a nonzero form of degree $d$ is $c\le\lfloor d/2\rfloor+1$ and there is a square-free relation of that degree, the ordinary rank and the symmetric rank are both $c$. The catalecticant using degree $c-1$ has no kernel and is a matrix flattening on the separate slots with rank $c$. To see this, first combine all input bit patterns of the same weight, which gives the domain of dimension $c$ and recovers the apolar equations. Its full column rank gives the lower bound. The symmetric upper bound comes from the $c$ roots and coefficient matching, or Sylvester's apolarity lemma. Consequently a disjoint product of such forms has ordinary and partially symmetric rank equal to the product of those $c$'s. For the lower bound take the product of the indicated flattenings, which is one bipartition of the original slots. For equal-degree generators the correct condition is existence of a square-free element in the minimal-degree space, since a choice of a single generator there need not be unique. [Binary apolarity and rank, Oneto–Ventura](https://doi.org/10.1007/s40574-025-00472-9)

The partially repeated example cannot first occur with a unique minimal cubic in degree four. If the least degree for a binary quartic is three, the apolar ideal has two coprime cubic generators, and their pencil has a square-free member over $\mathbb C$. When the least degree is at most two it has no multiplicity pattern with both a repeated root and a distinct root. For degree five the two generator degrees are three and four when the least degree is three. [Binary apolar ideal, Oneto–Ventura](https://doi.org/10.1007/s40574-025-00472-9)

For a reduced minimal relation of degree $c$ in a single form $F$, the same flattening settles the product with $W_3$ even though the cubic has a repeated minimal relation. Group the input and output of the catalecticant into two separate modes. The resulting matrix has rank $c$, so local changes and restriction carry its product with the ungrouped $W_3$ to $I_c\otimes W_3$. Chen–Friedland's Theorem 5 gives the ordinary lower bound $3c$. Taking the product of the $c$ powers for $F$ with the three symmetric powers for $W_3$ gives a partially symmetric upper bound $3c$. [Chen–Friedland v2, Theorem 5](https://arxiv.org/pdf/1708.08578v2)

## A double root and a simple root in degree five

**Proposition.** Suppose a binary quintic has a unique minimal degree-three apolar relation up to scale, with one double root and one distinct simple root. For its symmetric tensor $F$,
\[
R(F\otimes W_3)=R_{\mathrm{ps}}(F\otimes W_3)=11.
\]
Here $R_{\mathrm{ps}}$ requires the terms to be symmetric within the two prescribed blocks.

A binary change of basis puts the relation into the form $XY^2$. The equations for $m_2,m_3,m_4$ give zero. Minimal degree three requires $m_1\ne0$ and $m_5\ne0$: if $m_1=0$ the tensor is a sum of the two endpoint powers and is killed by $XY$, and if $m_5=0$ it is killed by $Y^2$. Up to scaling it is therefore
\[
 F=a e_0^{\otimes5}+W_5+c e_1^{\otimes5},\qquad c\ne0.
\]

### Lower bound by a grouped pencil

Group two slots of $F$ into a left mode and two into a right mode. The three vectors $e_0e_0$, $e_0e_1+e_1e_0$, $e_1e_1$ are independent on each side. Restrict to these three coordinates. With $x_i,y_i$ denoting linear coordinate tests on the two sides, and with the remaining binary mode sheared by $e_1\mapsto e_1+\gamma e_0$, the pencil of moments on these tests is the direct sum of a two-dimensional $W_3+a e_0^{\otimes3}$ part and a scalar point part. Thus after weighting by $h=1+t z$ the basic matrix is
\[
 B_F=
 \begin{pmatrix}
   a+\gamma+t&1&0\\
   1&0&0\\
   0&0&c(\gamma+t)
 \end{pmatrix}.
\]
As in the grouped proof in [GROUPED.md](GROUPED.md), the two side vectors are arbitrary and only the hinge is normalized. Use the extra tests $x_1-x_0 z/h$ and $y_1-y_0 z/h$. Their mixed moments with the basic lists vanish, including those with $x_2$ and $y_2$, since the point part is supported on the $(2,2)$ entry. The extra-extra moment has zero polynomial part, and multiplying the rational part by $t$ and specializing $1/t$ to zero gives the moment of $x_0y_0z$, which equals 1. Thus the first block contributes three basic tests and one extra. The independent $W_3$ has two basic tests and one extra. In the product use the pairs of families basic/basic, extra/basic and basic/extra. The weighted matrix has diagonal block sizes $6,2,3$, with nonzero determinants by the same specializations. Each summand is one outer product, giving the lower bound 11.

### Upper bound by two rank-three perturbations

Let $P=(e_0+s e_1)^{\otimes5}$ with $s\ne0$. For $F+tP$, the apolar $3\times4$ Hankel matrix has rank three at $t=0$, with kernel cubic $p_0(z)=z^2$. The minor obtained by dropping the $z^2$ column is nonzero at zero. Hence the kernel cubic $p_t(z)=g_0(t)+g_1(t)z+z^2+g_3(t)z^3$ is rational in $t$ and regular at zero. The second row of the Hankel equation gives $g_0(t)=-t s\,p_t(s)$. The third gives $c\,g_3(t)=-t s^2 p_t(s)$. In particular $g_0'(0)=-s^3$ and $g_3'(0)=-s^4/c$. The discriminant of this cubic has derivative $4s^3$ at zero, since its only degree-one term at $(g_0,g_1,g_3)=(0,0,0)$ is $-4g_0$. Thus generically in $t$ the cubic has three distinct finite roots. Matching the first three moments by a Vandermonde system yields a three-power decomposition of $F+tP$. The apolar recurrence then matches the remaining three moments.

Choose two distinct nonzero such values $u,v$, and put $\alpha=1-v/u$, so $\alpha\ne0$. Set $Q=e_1^{\otimes3}$. The identity
\[
 F\otimes W=(F+uP)\otimes(W+Q)-uP\otimes(W+\alpha Q)-(F+vP)\otimes Q
\]
gives $6+2+3=11$ terms. Indeed $W+\eta Q$ is a difference of two cubes for any $\eta\ne0$, and both quintic perturbations have three-power decompositions. The terms are partially symmetric. For the exact example $a=0,c=1,s=1$, use $u=-1/4,v=-4,\alpha=-15$. The two cubics factor as $(z+1)(z^2+1)$ and $(z-2)(z^2-3z/4-1/2)$. The [coefficient table](certificates/binary_quintic_upper.json) records the resulting 11 rank-one terms. The independent [checker](check_binary_quintic.py) reconstructs all 256 entries and verifies the exact Gram ranks $(6,2,3)$ for the supplied terms.

## A triple root in degree five

Suppose now that the unique minimal cubic has a triple root. A change of binary basis makes the relation $Y^3$. After rescaling the nonzero degree-two coefficient, write
\[
F=D_{5,2}+bW_5+a e_0^{\otimes5}.
\]
The entry with two ones is nonzero because otherwise $Y^2$ would be apolar. The remaining entries are $(m_0,\ldots,m_5)=(a,b,1,0,0,0)$.

For the lower bound, group the two left and the two right slots as above. Write $z$ for the normalized hinge coordinate and $h=1+t z$. The shear can be taken only on the hinge, preserving the three grouped coordinate tests. After the shear, the basic matrix is
\[
B_F=\begin{pmatrix}
a+(\gamma+t)b & b+\gamma+t & 1\\
b+\gamma+t & 1 & 0\\
1 & 0 & 0
\end{pmatrix}.
\]
Use the left extra $x_2-x_1 z/h$ and the right extra $y_1-y_0 z/h-(\gamma+t)y_2$. Here $x_i,y_i$ are single linear coordinate evaluations on the grouped vectors. The left extra pairs to zero with every basic right test. Before the correction, the right extra has mixed column $(\gamma+t,0,0)^{\mathsf T}$, which is $(\gamma+t)$ times the last column of $B_F$. This correction preserves the extra pairing because the left extra already pairs to zero with $y_2$. The three polynomial terms of the extra-extra pairing use only entries of weight at least three, which are zero after the hinge shear as well. The pole is $x_1y_0z^2/h$ and its normalized specialization is the moment of $x_1y_0z$, equal to 1. Pairing with the $W_3$ basic and extra families therefore again gives the block sizes $6,2,3$. The same calculation on $F$ alone gives basic rank 3 plus one extra.

The upper bound uses the same two-perturbation identity. For $P=(e_0+s e_1)^{\otimes5}$ with $s\ne0$, normalize the degree-three recurrence of $F+tP$ so that $p_t(z)=z^3+g_2(t)z^2+g_1(t)z+g_0(t)$. The $3\times3$ minor for the lower coefficients has determinant $-1$ at $t=0$, so the $g_i$ are regular at zero and vanish there. The third row gives $g_0(t)=-t s^2p_t(s)$, hence $g_0'(0)=-s^5$. The discriminant's coefficient of $t^2$ is $-27s^{10}$, since the only term of degree two in the $g_i$ is $-27g_0^2$. Thus $F+tP$ again has three distinct finite nodes for generic $t$, and the same $6+2+3$ construction applies.

For $a=1$, $b=0$, and $s=1$, use $u=-343/650$ and $v=-2197/4250$. The roots of the two cubics are $(-7/3,-7/6,7/2)$ and $(-13/4,-13/12,13/3)$. The remaining cubic shift uses $\alpha=594/29155$. The [coefficient table](certificates/binary_quintic_triple_upper.json) is over the quadratic field $\mathbb Q(\sqrt{594/29155})$. The [independent checker](check_binary_quintic.py) verifies every coefficient and the exact block ranks $(6,2,3)$.

## Classification for a quartic or quintic times W

For degree $d=4$ or $5$ there is an apolar relation in degree at most three. The possibilities below exhaust the minimal relation types. The ranks in the last column agree for the ordinary and partially symmetric definitions over $\mathbb C$.

| Least degree $c$ | Minimal relations | $R(F\otimes W_3)$ |
|---:|---|---:|
| $1,2,3$ | There is a square-free minimal relation | $3c$ |
| $2$ | The unique minimal quadratic has a double root | $2d+2$ |
| $3$ in degree 5 | The unique minimal cubic has multiplicities $2+1$ or $3$ | 11 |

A double-root minimal quadratic can be sent to $Y^2$. Up to scaling and a shear the form is $W_d$, since its only possible nonzero entries have weight zero or one, and the weight-one entry must be nonzero. The separate-mode W formula and its partially symmetric upper bound then give $2d+2$. The equal-degree apolar generators in the quartic have a square-free member as explained above. For a quintic with a repeated minimal cubic, the lower bound on $F$ alone is four from the corresponding three basic and one extra tests. Sylvester's rank formula supplies the matching four-power decomposition. [Separate-mode W formula](EXACT_RANK.md) · [Sylvester theory, Ballico–Bernardi–Christandl–Gesmundo v2, §7.1](https://arxiv.org/pdf/1803.01623v2)

The two-shift construction adapts the rank-drop identity of Ballico–Bernardi–Christandl–Gesmundo, Theorem 3.3 and Remark 3.4. Their general upper bound and the binary-monomial formulas of Zhu–Nie were checked for scope. The quartic and quintic classification above combines the known reduced and tangent cases with the two repeated-cubic cases proved here. The targeted source check did not locate the latter exact ordinary-rank results. For products of multiple non-reduced factors in higher degrees, see the [general lower bound](BINARY_FORMS.md) and [matching upper bound](BINARY_EQUALITY.md). [Ballico–Bernardi–Christandl–Gesmundo v2](https://arxiv.org/pdf/1803.01623v2) · [Zhu–Nie, pinned 16-page manuscript](https://github.com/erenup/w-tensor-product-rank/blob/b60a62dd7fc4595fa82dafdd56649e462440b38f/paper/main.pdf)

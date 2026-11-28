# Separate-mode products of binary forms

Work over $\mathbb C$. For each nonzero binary form $F_i$ of positive degree $d_i$, let $c_i$ be the least degree of a nonzero apolar relation. Let $\delta_i=d_i-2(c_i-1)$. Define $\eta_i=0$ if there is a square-free minimal relation and $\eta_i=\delta_i$ otherwise.

**Theorem.** With all original modes separate,
\[
 R\left(\bigotimes_i F_i\right)\ \ge\
 \prod_i c_i+\sum_i \eta_i\prod_{j\ne i} c_j.
 \tag{1}
\]
For a repeated block, suppose there is a symmetric tensor $P_i$ of symmetric rank at most $\delta_i$ such that $F_i+tP_i$ has symmetric rank at most $c_i$ for all but finitely many $t$. If all repeated blocks have such pencils, equality holds for both the ordinary and partially symmetric ranks. In particular this condition holds when every repeated block has $d_i=2c_i-1$. Hence any nonzero $F$ of degree $2c-1$ with least apolar degree $c$ satisfies
\[
 R(F\otimes W_3)=R_{\mathrm{ps}}(F\otimes W_3)=
 \begin{cases}
 3c & \text{if its minimal relation is square-free},\\
 3c+2 & \text{if the relation has a repeated root}.
 \end{cases}
\]
The separate square-free case follows from groupings of catalecticants. For the repeated-root case, the least-degree relation determines a matrix with a useful nilpotent Jordan chain.

## The grouped coefficient slices

Write $F$ for one factor, $d,c,\delta$ for its parameters, and $m_k$ for its original tensor entry at weight $k$. A degree-$c$ apolar relation gives a recurrence $\sum_{a=0}^c g_a m_{j+a}=0$ for $0\le j\le d-c$. A binary change of basis makes $g(z)$ monic by placing a point off its roots at infinity. The dimension count gives $c\le\lfloor d/2\rfloor+1$. If $d$ is even and $c=d/2+1$, the two equal-degree generators of the binary apolar ideal are coprime and their pencil has a square-free member. Thus $\eta>0$ precisely in the repeated case with $\delta\ge1$. [Sylvester theory, Ballico–Bernardi–Christandl–Gesmundo v2, §7.1](https://arxiv.org/pdf/1803.01623v2)

Group $c-1$ slots on each of the left and right. Project each grouped mode to the $c$ coordinates represented by one bit pattern of each weight from 0 to $c-1$. An empty group has a single scalar coordinate. Leave the $\delta$ intervening slots separate. At a hinge bit pattern of weight $\ell$, the slice is $H_\ell=(m_{a+b+\ell})_{0\le a,b<c}$.

The matrix $H_0$ is invertible. If $H_0\beta=0$, the sequence $n_j=\sum_{a=0}^{c-1}\beta_a m_{a+j}$ vanishes for $0\le j<c$. The degree-$c$ recurrence implies that it also vanishes through $j=d-c+1$: in computing $n_{j+c}$, every index $a+j+c$ stays at most $d$. Hence a nonzero $\beta$ would give an apolar relation of degree at most $c-1$. For $\delta=0$, the initial $c$ equations already give the required vanishing.

Let $J$ be the companion matrix whose first $c-1$ columns shift the standard basis by one step and whose last column is $-(g_0,\ldots,g_{c-1})^{\mathsf T}$. Shift of columns and the recurrence give $H_{\ell+1}=H_\ell J$ for $0\le\ell<\delta$. Applying $H_0^{-1}$ on the left therefore makes the slices $J^\ell$. The minimal polynomial of $J$ equals $g$, since the iterates of the first standard basis vector give the full standard basis. If $g$ has a repeated root $\lambda$, replace the one-coordinate test on each hinge by that test minus $\lambda$ times its zero-coordinate test. The new slices are $N^\ell$ with $N=J-\lambda I$. In the Jordan block for $\lambda$, choose a row $u$ and column $v$ with
\[
uN^2=0,\qquad uNv=1.
\]
For a block of size at least two, the second-to-last row and last column in the standard upper Jordan convention suffice. For a reduced factor retain $N=J$ and use just the basic tests below.

The same row has a basis-free description, useful for formal verification. Identify the companion space with $K[z]/(g)$ in its power basis. Take $v=1$ and $u(f)=f'(\lambda)$. Differentiating the monic division identity $f=(f\bmod g)+gQ$ shows that both evaluation and its first derivative descend to this quotient when $g(\lambda)=g'(\lambda)=0$. For $n=z-\lambda$ we get $u(n^2 f)=0$ and
\[
 u\!\left(n\prod_b(1+t_b n)\right)=1.
\]
These hold for any multiplicity at least two, any number of other repeated roots, and in arbitrary characteristic. Lean verifies these identities together with invertibility of $H_0$ from the finite recurrence and the exact slice identity $H_\ell=H_0J^\ell$. The [complete Gram proof](BINARY_GRAM.md) verifies the determinant comparisons for arbitrarily many blocks in Lean and derives the intrinsic lower bound from the original coefficients. [Kernel-checked statements](lean/BinaryHankel.lean)

## Rank of the weighted matrix

Take an arbitrary decomposition of the grouped, projected tensor of all the factors. In a block write $x,y$ for the two arbitrary side vectors and $z_{a,0},z_{a,1}$ for the coordinates of hinge $a$ in an atom. Use a parameter $t_a$ and weight $h_a=z_{a,0}+t_a z_{a,1}$. Put $H=\prod_a h_a$ and $\rho_a=z_{a,1}/h_a$. Work over the rational function field in all parameters. Zero hinge factors contribute zero terms, and each other denominator is a nonzero polynomial.

The weighted basic pairing in this block is
\[
B=\prod_a (I+t_a N).
\]
It is invertible, since all parameters can be set to zero in this polynomial matrix. The moment matrix pairing $Hx y^{\mathsf T}$ with $\rho_a$ is
\[
M_a=B N(I+t_aN)^{-1}.
\]
For $a\ne b$ the analogous matrix with $\rho_a\rho_b$ is
$M_{ab}=B N^2(I+t_aN)^{-1}(I+t_bN)^{-1}$.
These equalities use each hinge linearly after cancellation. Entries of $x$ and $y$ are single coordinate tests on their respective grouped modes.

For each hinge in a repeated-root block use these two extra tests:
\[
f_a=\rho_a\,u x-u M_a B^{-1}x,\qquad
g_a=\rho_a\,y^{\mathsf T}v-y^{\mathsf T}B^{-1}M_a v.
\]
Their mixed pairings with basic tests vanish by the definition of the correction. For $a\ne b$ the extra pairing is $u(M_{ab}-M_aB^{-1}M_b)v=0$, since the matrices are products of commuting functions of $N$. For the same hinge, the polynomial-moment correction is $-uM_a B^{-1}M_a v=0$ by $uN^2=0$. The term left in the atom sum has factor $z_{a,1}^2/h_a$. Multiplying by $t_a$ and setting $1/t_a=0$ gives $z_{a,1}$ at every atom, including zero when $z_{a,1}=0$. This is coefficient comparison at the fixed decomposition. The resulting scalar target pairing is $uM_a v=1$.

Across the product take the all-basic family and one family for each extra hinge, using basic tests in every other block. Weight each atom by the product of all hinge weights. On different families the pairings are known multilinear moments and vanish by the local computations. The basic diagonal block is $\bigotimes_i B_i$. In the extra diagonal block for hinge $a$ of block $i$, apply the preceding specialization to the full atom sum. The specialized block is $\bigotimes_{j\ne i} B_j$, because the recovered coefficient is multilinear on all the grouped modes. In particular, the proof does not require the unknown rational pairing before specialization to factor across the blocks. Each diagonal determinant is therefore nonzero over the common function field. The matrix rank is its size in (1), while every atom contributes just one outer product. Grouping and projecting could only lower ordinary rank, so (1) follows for the original mode list.

## Matching upper bound from pencils

First assume $d=2c-1$ for a repeated block. Put $P_s=(e_0+s e_1)^{\otimes d}$ and $v(s)=(1,s,\ldots,s^{c-1})^{\mathsf T}$. For $F+tP_s$ the lower-coefficient matrix of the monic degree-$c$ recurrence is $H_0+t v(s)v(s)^{\mathsf T}$. Solving this rank-one update gives the relation
\[
g_t(z)=g(z)-\frac{t\,g(s)}{1+t\,v(s)^{\mathsf T}H_0^{-1}v(s)}
\,v(z)^{\mathsf T}H_0^{-1}v(s).
\]
The formula follows by multiplying the proposed coefficient difference by the updated matrix. At each root $\alpha$ of $g$, the polynomial $v(\alpha)^{\mathsf T}H_0^{-1}v(s)$ in $s$ is nonzero, since its coefficient row is nonzero. Choose $s$ so that $g(s)\ne0$ and this polynomial is nonzero for every root. Then $h(z)=v(z)^{\mathsf T}H_0^{-1}v(s)$ is coprime to $g$. The pencil $g+\mu h$ has distinct roots for all but finitely many $\mu$. Indeed, a repeated finite root must be a root of $g'h-gh'$, a nonzero polynomial in characteristic zero, and each such root has at most one $\mu$. The coefficient of $z^c$ stays one. The coefficient of $h$ displayed above is a nonconstant rational function of $t$. Thus $F+tP_s$ has a square-free degree-$c$ relation for all but finitely many $t$. Its $c$ finite nodes give the $c$-power decomposition by solving the first $c$ moments and using the monic recurrence for the rest.

For each repeated block choose a $P_i$ as in the theorem. The preceding construction supplies one of rank one when there is only one hinge. Choose distinct nonzero numbers $p_i$ and replace the block by the linear polynomial
\[
H_i(q)=(q-p_i)F_i+q\beta_i P_i.
\]
Keep each reduced block constant. Use parameters $\beta_i\ne0$ avoiding the finitely many forbidden values so that the leading coefficient $F_i+\beta_i P_i$ and each regular sample at $q=p_j$ have rank at most $c_i$. At $q=p_i$ the $i$th block is a nonzero scalar multiple of $P_i$. The degree of the product polynomial is at most the number of repeated blocks. Evaluate at zero by interpolation from these samples and the leading coefficient, giving the target up to a nonzero scalar. The leading coefficient costs $\prod_i c_i$ terms. The $i$th sample costs at most $\delta_i\prod_{j\ne i}c_j$. If there are no repeated blocks, the product of the reduced decompositions already has the claimed length. These are partially symmetric decompositions.

## Small cases and literature

For $F=W_7+D_{7,6}$, the weight sequence is supported at 1 and 6. The first apolar relation is $X^2Y^2$, with two double roots. The matrix formed at weight shift 0 (rows and columns $0,\ldots,3$) and its shift by one have invertible sum, proving that no smaller apolar relation exists. With $P=(e_0+e_1)^{\otimes7}$, take $u=-1/6$ and $v=1/6$ for the two perturbations. Their four nodes have $z+1/z$ in $\{0,-1\}$ and $\{3,-4\}$, respectively. In the two-shift identity for the product with $W_3$, the cubic correction parameter is $1-v/u=2$. The independent [coefficient table](certificates/binary_septic_upper.json) gives 14 terms, and its [checker](check_binary_forms.py) verifies all 1,024 entries and Gram block ranks $(8,2,4)$. The degree-five tests appear in [Binary quintics](BINARY_QUINTICS.md).

For $F'=W_8+D_{8,7}$, the minimal relation is again $X^2Y^2$. A relation of degree at most three would be in the kernels of $H_0,H_1,H_2$, but $H_0+2H_1+H_2$ is invertible. There are now two hinges and (1) gives the lower bound 16. In this case the pencil condition also holds. Put $G=D_{8,3}+D_{8,5}$ and $P=F'+G$. The difference of the two eighth powers with vectors $(1,1)$ and $(1,-1)$, divided by 2, is $P$, of rank two. For $s\ne0$ the four-term sum
\[
\frac{(e_0+s e_1)^{\otimes8}-(e_0-s e_1)^{\otimes8}
+(e_1+s e_0)^{\otimes8}-(e_1-s e_0)^{\otimes8}}{2s}
=(1+s^6)F'+(s^2+s^4)G
\]
shows that $F'+tP$ has rank at most four for generic $t$. The parameter $t=(s^2+s^4)/(1+s^6-s^2-s^4)$ is nonconstant, so its rational map attains all but finitely many values from the allowed $s$. For the concrete upper bound, choose $s=2,3$, giving $u=4/9$ and $v=9/64$ in the two-shift identity with $W_3$. The cubic correction is $1-v/u=175/256$, giving $8+4+4=16$ terms over $\mathbb Q(\sqrt7)$. The [coefficient table](certificates/binary_octic_upper.json) is checked on all 2,048 entries, along with Gram block ranks $(8,2,2,4)$. [Checker](check_binary_forms.py)

This proof uses Sylvester's binary recurrence, the rank-drop construction of Ballico–Bernardi–Christandl–Gesmundo, and the reciprocal moment specialization strategy of Zhu–Nie. The change here is to use the companion matrix on grouped side coordinates, with one distinct original mode for each denominator. The upper construction uses interpolation along the specified pencils. The checked sources give formulas for monomials, W products, and ranks of individual binary forms. The same arbitrary-binary-product lower bound and this equality case were not located in those sources. The [common-parameter residue construction](BINARY_EQUALITY.md) supplies a matching upper bound for arbitrary binary factors, including cases in which the pencil hypothesis is impossible. [Ballico–Bernardi–Christandl–Gesmundo v2](https://arxiv.org/pdf/1803.01623v2) · [Canino–Casarotti–Santarsiero v1](https://arxiv.org/html/2512.05828v1) · [Zhu–Nie at b60a62d](https://github.com/erenup/w-tensor-product-rank/blob/b60a62dd7fc4595fa82dafdd56649e462440b38f/paper/main.pdf)

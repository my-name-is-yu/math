# Ordinary rank of disjoint binary Dicke products

Let $D_{d,b}$ be the sum of the basis tensors with exactly $b$ entries equal to $e_1$. All modes are separate. For $1\le b_i\le d_i/2$, write $\delta_i=d_i-2b_i$. The ordinary rank over $\mathbb C$ is

$$
R\left(I_k\otimes\bigotimes_i D_{d_i,b_i}\right)
=k\left[\prod_i(b_i+1)+\sum_i\delta_i\prod_{j\ne i}(b_j+1)\right].
\tag{5}
$$

The lower bound holds over any field. A pure block can be removed by contraction. For complex scalars and $k=1$, (5) proves equality of ordinary and partially symmetric rank on this family. The partially symmetric value is the one in Zhu–Nie's Theorem 8.1. [Pinned 16-page Zhu–Nie manuscript](https://github.com/erenup/w-tensor-product-rank/blob/b60a62dd7fc4595fa82dafdd56649e462440b38f/paper/main.pdf)

## Lower bound

Take a decomposition and shear each original binary mode so every local first coordinate is nonzero. Each nonzero atom excludes at most one shear value in any given mode. After normalizing those coordinates, write the coefficient functional as $\mathcal L(P)=\sum_\nu w_\nu u_\nu v_\nu^{\mathsf T}P(z_\nu)$ in the common rational function field. For polynomials multilinear in the original slots, coefficient comparison gives $\mathcal L(\prod_i P_i)=I_k\prod_i\ell_i(P_i)$. For each Dicke block the scalar factor $\ell$ in its prescribed moments has value 1 on every square-free monomial of total degree $b$ and value 0 on every such monomial of degree exceeding $b$. Indeed, shearing keeps a coefficient with $b$ ones equal to its original coefficient, and only decreases the number of ones in contributions from a basis tensor. Lower moments may depend on the individual variables. Since they are extracted from the transformed tensor they can be used as scalars.

In this block reserve $b$ distinct left variables and $b$ distinct right variables. Write $X_p$ and $Y_p$ for the products of the first $p$ variables in the respective lists, including $X_0=Y_0=1$. The remaining variables are the hinges $z_a$. Set $h_a=1+t_a z_a$, $H=\prod_a h_a$ and $\rho_a=z_a/h_a$. Let $B_{pq}=\ell(HX_pY_q)$, $0\le p,q\le b$. Its entries vanish for $p+q>b$ and equal 1 for $p+q=b$. Thus $B$ is invertible over the rational function field.

For each hinge use the extra left test
$$
f_a=X_b-X_{b-1}\rho_a.
$$
For the right test start with $Y_1-\rho_a$, then subtract its projection along the right basic tests so it pairs to zero with all $X_p$. Explicitly, solve for $c_{qa}$ by
$$
\sum_{q=0}^b B_{pq}c_{qa}=\ell\bigl(HX_p(Y_1-\rho_a)\bigr),
\qquad
g_a=Y_1-\rho_a-\sum_q c_{qa}Y_q .
$$
The right-hand side is multilinear, since each occurrence of $\rho_a$ is multiplied by $H$ and its denominator cancels. The left mixed moments $\ell(Hf_aY_q)$ vanish. For $q=0$ both terms have the same degree-$b$ moment 1, and for $q>0$ all monomials have degree greater than $b$. Therefore the adjustment of the right extra never changes a pairing with a left extra.

For $a\ne a'$, expand $Hf_a(Y_1-\rho_{a'})$. Every factor is multilinear and all monomials have at least $b+1$ distinct variables. Thus the pairing vanishes. For the same hinge, the three polynomial terms likewise vanish and the remaining term is
$$
X_{b-1}\,\frac{H}{h_a}\,\frac{z_a^2}{h_a}.
$$
Scale by $t_a$, set $u=1/t_a$ and specialize to $u=0$ after expanding over the atoms. The diagonal moment becomes $\ell(X_{b-1}(H/h_a)z_a)=1$. This uses $b$ distinct slots. The same regularity argument as in the audit applies at each fixed atom.

Take global tests of two kinds. First, use all products of basic tests. Second, for each chosen pair $(i,a)$ use the extra on block $i$ and basic tests on every other block. Their common count is the expression in brackets in (5). The mixed blocks of $G$ vanish by the calculations above, since between distinct test families all the relevant moments are multilinear. The basic diagonal is a Kronecker product of the $B_i$ and $I_k$. Each additional diagonal specializes after multiplication by its own $t_a$ to the product of the other $B_j$ and $I_k$. Each block uses its own specialization solely to prove its determinant nonzero in the common field. Thus $G$ has the full stated rank. Each original summand contributes a rank-one matrix, so its length is at least that rank. The proof is valid over an infinite field. A finite field embeds in an infinite extension, which preserves every decomposition given over the finite field.

## Matching complex construction

Let $a_i=d_i-b_i$, let $D=\operatorname{diag}(b_i+1)$, and consider the integer lattice $\Lambda=(D+\delta\mathbf1^{\mathsf T})\mathbb Z^m$. Its index is $N=\prod_i(b_i+1)+\sum_i\delta_i\prod_{j\ne i}(b_j+1)$ by multilinearity of the determinant. It meets the box $\prod_i[-a_i,b_i]$ only at zero. Indeed, for $\lambda\in\Lambda$ write $\lambda_i=(b_i+1)\mu_i+\delta_i s$, $s=\sum_i\mu_i$. If $s>0$, $\lambda_i\le b_i$ forces all $\mu_i\le0$. If $s<0$, $\lambda_i\ge-a_i$ forces all $\mu_i\ge0$. For $s=0$, all $\mu_i\le0$ and their zero sum forces $\mu=0$.

For the $N$ characters of $\mathbb Z^m/\Lambda$, take $\theta_i=\chi([e_i])$. The coefficient in block pattern with $c_i$ zeroes, of the average of the tensors
$$
\left(\prod_i\theta_i^{-a_i}\right)
\bigotimes_i(e_1+\theta_i e_0)^{\otimes d_i},
$$
is the average of $\chi([c-a])$. By the box condition and character orthogonality it is 1 at $c_i=a_i$ for all $i$, and 0 elsewhere. This gives $N$ partially symmetric terms. The identity factor multiplies the upper bound by $k$. This is Zhu–Nie's character construction written in separate tensor coordinates. [Proposition 8.2, pinned revision](https://github.com/erenup/w-tensor-product-rank/blob/b60a62dd7fc4595fa82dafdd56649e462440b38f/paper/main.pdf)

## Checks and scope

- $D_{4,2}$ has rank 3, and $D_{4,2}\otimes W_3$ has rank 9. A balanced flattening certifies the first value. Using that flattening as the spectator of $W_3$ and multiplying the upper bounds gives the second. Both are controls.
- For the unbalanced $D_{5,2}\otimes W_3$, the three blocks have dimensions 6, 2 and 3 and the exact rank is 11. The symbolic and cyclotomic checks in [dicke_audit.py](dicke_audit.py) also exercise blocks with multiple hinges and independent shears.
- $D_{5,2}$ alone has rank 4. Its balanced flattening has rank 3, and the second central difference of $(e_0+t e_1)^{\otimes5}$ gives a limit of three pure terms after scaling. Together these give border rank 3.
- Formula (5) cannot be copied wholesale to real or rational scalars. Over $\mathbb R$ and $\mathbb Q$, $D_{4,2}$ has rank 4. In a length-three decomposition the spaces of all balanced flattenings are the symmetric two-slot subspaces, so each two-slot product lies in that subspace. Thus every pair of factors is proportional, and all three summands are symmetric. The cubic apolar space of $x^2y^2$ is $\langle X^3,Y^3\rangle$, which contains no product of three distinct real linear forms. The four-term identity $(x+y)^4+(x-y)^4-2x^4-2y^4=12x^2y^2$ gives the upper bound. The real lower bound also applies over $\mathbb Q$.

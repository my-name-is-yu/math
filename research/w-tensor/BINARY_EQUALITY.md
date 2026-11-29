# Equality for products of binary forms

**Kernel-checked theorem (L).** Let each $F_i$ be a nonzero binary form of positive degree $d_i$ over $\mathbb C$. Keep all $\sum_i d_i$ binary modes separate. Write $c_i$ for the least degree of a nonzero homogeneous apolar relation, $r_i$ for the symmetric rank of $F_i$, and $C=\prod_i c_i$. Then
\[
 R_{\rm ord}\left(\bigotimes_i F_i\right)
 =R_{\rm ps}\left(\bigotimes_i F_i\right)
 = C+\sum_i(r_i-c_i)\prod_{j\ne i}c_j. \tag{1}
\]
Here a partially symmetric term uses one vector repeated in each block. An ordinary term allows a different vector in every mode. Sylvester's binary theorem gives $r_i=c_i$ if a square-free minimal relation exists and $r_i=d_i+2-c_i$ otherwise. Substituting these values gives precisely the [separate-mode lower bound](BINARY_FORMS.md). We prove the matching upper bound below. The exact calculations in this note establish upper certificates for the specified families and examples. The uniform ordinary lower bound is also L, starting with the original coefficient lists and unrestricted mode factors. The general matching upper bound is L by the [source-pencil degree proof and rank assembly](lean/BinaryAssembly.lean). The residue proof in this document remains P. The [degree of the affine cover](BINARY_COVER.md) is L. [Lean theorem](lean/BinaryRank.lean)

For two factors (1) reads $r_1r_2-(r_1-c_1)(r_2-c_2)$. In particular, for every binary $F$ over $\mathbb C$, the product with $W_3$ has ordinary and partially symmetric rank $2r(F)+c(F)$.

The [standalone quadrature lemma](QUADRATURE.md) proves the upper step algebraically by monic remainders, including exceptional coefficients and repeated covers. The [scheme-uniqueness corollary](BINARY_SUPPORTS.md) applies the basic contraction and the freedom to vary the node set.

## Why the octic pencil works only in some cases

The original rank-16 octic example used four powers to perturb $F$ and two powers for the direction of perturbation. In apolar coordinates its two independent tangent coefficients can both be scaled to one. The lower-order coefficients at the two support points remain free. The certificate below allows both to vary independently.

There is also an obstruction to the earlier *pencil hypothesis*. Suppose $F$ has a repeated minimal relation of degree $c$, put $\delta=d+2-2c$, and suppose $\delta>c$. There is no symmetric $P$ of symmetric rank at most $\delta$ with a generic $F+tP$ of symmetric rank at most $c$. Indeed, the projective closure of this line puts $P$ in the border-rank-at-most-$c$ locus (the zero direction cannot work). If $P$ had rank greater than its border rank $b\le c$, Sylvester gives $r(P)=d+2-b\ge c+\delta>\delta$. Thus $r(P)\le c$. Subadditivity using any good $t$ gives $r(F)\le 2c$, whereas $r(F)=c+\delta>2c$. A 17-term construction below attains (1) in this range.

## The common parameter and the nodes

First keep only factors with $r_i>c_i$. Reduced factors can be tensored back using $c_i$ powers each. This multiplies every term in (1) by their product. If every factor is reduced, the product of those decompositions gives (1) directly. For the rest of the proof, $C$ and products range over the retained factors and $\delta_i=r_i-c_i>0$.

In the binary dual polynomial ring, write $\operatorname{Ann}(F_i)=(g_i,h_i)$, a complete intersection with coprime homogeneous generators of degrees $c_i,r_i$. Factor $h_i=q_iL_i$ with $\deg q_i=c_i$ and $\deg L_i=\delta_i$. This is possible over $\mathbb C$ for every multiplicity pattern. The maps $t=g_i(z_i)/q_i(z_i)$ from projective lines have degree $c_i$.

Over a regular common value $t$, take all $C$ tuples of preimages. Continue this cover to the projective $t$-line and take its normalization $Y$ (allowing disconnected components). Equivalently, normalize the closures of the components of the unramified fiber product. Every component maps finitely and surjectively to the $t$-line, and the sum of the degrees is $C$. In particular, at a branch value one counts preimages with their ramification indices. We use this convention only for counting the degree of a function. The final nodes are unramified.

Choose homogeneous $K_i$ of degree $\delta_i$ with distinct simple roots. Choose their images on the $t$-line all distinct, away from $0,\infty$, every branch value, and the images of every zero of every $L_j$. Each choice excludes the preimages of finitely many points under a nonconstant map. On $Y$ form
\[
 S=\frac{\prod_i L_i(z_i)}{t\prod_i K_i(z_i)}.
\]
Its polar divisor above $t=0$ has degree $C$ since all $L_i,K_i$ are nonzero there. Each root of $K_i$ gives $\prod_{j\ne i}c_j$ further simple poles. Above $t=\infty$ every $K_i$ is nonzero and $1/t$ vanishes. These account for every pole, since $L_i/K_i$ is a rational function of homogeneous coordinates of equal degree. Every component has a pole above zero. Thus the total degree of $S$ is
\[
 N=C+\sum_i\delta_i\prod_{j\ne i}c_j.
\]
Choose a nonzero $\epsilon$ outside the finitely many critical values of $S$ on the components and the images under $S$ of the finitely many exceptional fibers of $t$ used above. The equation $S=\epsilon$ now gives $N$ distinct tuples with simple roots in the $t$ parameter on their sheets. Each tuple specifies one partially symmetric atom. It remains to produce weights valid for all coefficients simultaneously.

## The coefficient identity

Use homogeneous test polynomials $P_i$ of degree $d_i$ in the dual coordinates. In the chart $z_i$, a basis tensor entry of weight $j$ is tested by $P_i(z_i)=z_i^j$ after dehomogenization. Write $p_i=g_i-tq_i$ and $D=\prod L_i-t\epsilon\prod K_i$. First choose affine charts so the final nodes and the fibers at $0,\infty$ are finite. On an unramified fiber with $D\ne0$ define the following rational function of $t$:
\[
 A_P(t)=\sum_{p_i(z_i)=0\ \forall i}
 \frac{\prod_i P_i(z_i)}
      {D(z,t)\prod_i q_i(z_i)\,p_i'(z_i)} . \tag{2}
\]
Primes in (2) denote differentiation in the local $z_i$. The sum is invariant under permutations of the roots of each polynomial and hence rational in $t$.

For finite $t_0$ where $D$ is nonzero on its fiber, (2) is regular, including at coincident roots. To see this, use disjoint small discs around each distinct root in each projective line. Around each tuple take the product of the positively oriented boundary circles. For all nearby $t$, the sum (2) equals the sum of the integrals of
\[
 \frac{1}{(2\pi\mathrm i)^m}\,
 \frac{\prod_i P_i(z_i)\,dz_i}
      {D(z,t)\prod_i q_i(z_i)p_i(z_i)} .
\]
This follows by successive one-variable residues at a nearby simple fiber. The discs can be chosen so $D$ and all $q_i$ are nonzero on the corresponding products of closed discs. The contour integrals are holomorphic in $t$ even at a multiple root. Charts at infinity give the same differential with the usual coordinate change, since the denominator degree in $z_i$ is $d_i+2$ and $dz_i$ has a double pole at infinity. This argument allows several maps to ramify at the same $t_0$.

At zero the denominator $D$ factors, so $A_P(0)=\prod_i\lambda_i(P_i)$, where
\[
 \lambda_i(P)=\sum_{g_i(z)=0}\operatorname{Res}_z\frac{P(z)\,dz}{g_i(z)h_i(z)} .
\]
This functional is a nonzero scalar multiple of evaluation against $F_i$. It kills multiples of $g_i$ by regularity and multiples $h_iB$ with $\deg B\le c_i-2$ since $B\,dz/g_i$ has no pole at infinity. The degree-$d_i$ quotient by $(g_i,h_i)$ has dimension one. To check nonvanishing, choose $P$ with affine polynomial the remainder of $h_i z^{c_i-1}$ modulo $g_i$ and homogenize to degree $d_i$. Its residue sum equals that of $z^{c_i-1}\,dz/g_i$, namely the reciprocal of the leading coefficient of $g_i$. The discrepancy at the roots of $g_i$ is regular. Thus the scalar can be fixed using any nonzero coefficient of $F_i$.

At $t=\infty$ put $\tau=1/t$. At the roots one has $q_i=\tau g_i$ and
\[
 q_i p_i'=-g_i(q_i'-\tau g_i'),\qquad
 D=-\tau^{-1}\left(\epsilon\prod K_i-\tau\prod L_i\right).
\]
After removing the resulting factor $\tau$ from (2), the same contour argument applies to $q_i-\tau g_i$. Each $g_i$ and each $K_i$ is nonzero on the fiber $q_i=0$. Hence $A_P(t)\,dt/t$ is regular at infinity.

The only residues of $A_P(t)\,dt/t$ away from zero now come from the $N$ chosen nodes. A node on a sheet $z(t)$ contributes
\[
 \frac{\prod_i P_i(z_i)}
 {t\,\big(dD(z(t),t)/dt\big)\prod_i q_i(z_i)p_i'(z_i)} .
\]
Its denominator is nonzero and independent of every $P_i$. When nodes on distinct sheets have the same $t$ their residues add. The residue theorem on the projective $t$-line therefore expresses $\prod\lambda_i(P_i)$ as the negative sum of these weighted evaluations. After the fixed scalar normalizations this is a decomposition of $\bigotimes F_i$ for every tensor coordinate, of length $N$. This proves (1).

The result also holds over any **algebraically closed field of characteristic zero**. The coefficients generate a finitely generated extension of $\mathbb Q$ that embeds in $\mathbb C$. Existence of a decomposition of a fixed length, either ordinary or partially symmetric, is solvability of finitely many polynomial equations in the atom coordinates and weights. Over algebraically closed extensions of the coefficient field this is equivalent to the corresponding ideal being proper, by faithful flatness and the Nullstellensatz. The same observation applies to the individual symmetric ranks, and the minimal apolar degrees are matrix ranks over the coefficient field. Thus both sides of (1) transfer. The root-indexed certificates give complex decompositions even when their input polynomials have rational coefficients.

## The whole two-double-root octic stratum

Send the two supporting points to $0,\infty$, so the minimal quartic is the homogeneous $X^2Y^2$. Octic entries $m_j$ of weights $2$ through $6$ vanish. Both $m_1,m_7$ are nonzero by minimality. A diagonal change and an overall scalar normalize them to one. Conversely every sequence
\[
 (m_0,\ldots,m_8)=(a,1,0,0,0,0,0,1,b)
\]
has that minimal quartic. In degree three the coefficient equations at shifts $1,0,4,5$ successively kill the four coefficients of a putative relation. Along $b=0$, $a\ne0$, interchange of the two support points moves the zero endpoint. A diagonal transformation preserving both normalized tangent coefficients has ratio a sixth root of unity. Thus distinct values of $a^6$ already distinguish infinitely many projective binary-form orbits.

For every $a,b\in\mathbb C$ use one root-indexed coefficient table. Put
\[
 g=x^2,\quad q=1-ax+kx^2+bx^3-x^4,\quad
 A=q(x)(1+x^2),\quad B=A-g,\quad E=qB^2-g(A^2+AB+B^2).
\]
The 16 terms of $F_{a,b}\otimes W_3$ are indexed by $E(\xi)=0$:
\[
 -\frac{(e_0+\xi e_1)^{\otimes8}\otimes
          (A(\xi)e_0+B(\xi)e_1)^{\otimes3}}
        {B(\xi)^2 E'(\xi)}. \tag{3}
\]
These equations arise by eliminating $y$ from $t=x^2/q=y^2/(1+y+y^2)$ and $(1+x^2)(1-y)=t$. The choices $h=q(1+x^2)$ and $1-y^3=(1+y+y^2)(1-y)$ encode the octic and cubic moments. In homogeneous coordinates (3) remains meaningful when $A(\xi)=0$.

The checker proves integer polynomial identities in $a,b,k$. The degree of $E$ in $x$ is 16 with leading coefficient $-1$. Its $x$-discriminant as a polynomial in $k$ has degree 26 with constant leading coefficient $-404373897216$. For every pair $(a,b)$ at least one integer $k$ from 0 through 26 therefore works. A polynomial inverse for $B$ modulo $E$ is verified before specialization. For a square-free equation $E$ of degree $n$, Lagrange interpolation gives $\sum_{E(\xi)=0} f(\xi)/E'(\xi)=[x^{n-1}](f\bmod E)/\operatorname{lc}(E)$. Applying this identity verifies all 36 weight classes, covering all 2,048 separate-mode coordinates. The upper bound is C over the full parameter plane. The lower bound 16 on the full parameter plane also has the independent Lean proof below. At $(a,b,k)=(2,3,2)$ the checker also constructs the exact Gram matrix with diagonal block ranks $(8,2,2,4)$.

### A kernel-checked lower bound on the full parameter plane

Keep two octic slots as flags. Partition the six other octic slots into three disjoint ordered pairs. On a pair use the linear map
\[
 e_{00}\mapsto e_0,\qquad e_{11}\mapsto-e_0,\qquad
 e_{10}\mapsto e_1-t e_0,\qquad e_{01}\mapsto0.
\]
Use $t=0$ on the last two pairs. On the first pair use $t=a$ for first flag zero and $t=-b$ for first flag one. The octic coefficient identity yields $I_2\otimes W_3$. Contributions with unequal flags cancel. With both flags zero the all-zero coefficient left after folding is $a-t$, and with both flags one it is $-b-t$. Every single flipped output pair has coefficient one for either equal flag. The appended cubic passes through unchanged.

For $b=-a$ a single local map works for both flags. For general $a,b$ the map acts jointly on the first flag and the first pair. Split each original elementary term $s$ by the first flag into two terms $(s,l)$. The resulting exact decomposition of $I_2\otimes W_3^{\otimes2}$ can have twice the original length. Its two pieces share the second flag vector, both right vectors and both hinge vectors. Only the first flag and a left vector depend on the label. Consequently the two rows of the right Gram factor coincide for each fixed $s$. Summing the corresponding columns of the left Gram factor gives a factorization through the original number of atoms. The nonzero Gram determinant from the cubic proof forces that number to be at least 16.

Lean checks the full implication for every field and all $a,b$, including the finite-field transfer. With (3) this gives complex ordinary and partially symmetric rank 16 for every normalized parameter pair with machine verification on both sides. The binary change of basis identifying the multiplicity stratum with these normal forms is the written argument above. [Lean theorem](lean/OcticRestriction.lean) · [shared Gram rows](lean/ConcreteRanks.lean) · [axioms](CLAIMS.md)

## Four hinges and a pencil obstruction

Take the octic $J$ with weight sequence $(-1,-1,1,0,0,0,0,0,0)$. Its minimal relation is a triple root, since $z^3$ annihilates it and its order-two Hankel matrix in weights $0$ through $4$ has nonzero determinant. Thus $c=3,\delta=4$. Formula (1) gives 17 for $J\otimes W_3$ and 40 for $J\otimes W_3\otimes W_3$. The pencil obstruction above applies.

For one cubic write $x=u^2,y=u^3$, $L(x)=1+x+2x^2+x^4$ and $K=(2+x^4)(1+y)$. The 17 roots of $E=L(x)-u^6 K$ give vectors $(1,x),(1,y)$ and weights $-1/(u^8E'(u))$. For two cubics use both signs $\sigma=\pm1$. On each sheet take $E_\sigma=L(x)-u^6 K(2+\sigma y)$, vectors $(1,x),(1,y),(1,\sigma y)$, and weights $-\sigma/(2u^{11}E_\sigma'(u))$. Each equation has 20 distinct roots. These tables come from $t=x^3=y^2=u^6$ and include coincident branch values. Independent exact arithmetic verifies all 2,048 and 16,384 coordinates, respectively. The 17-term sample also gives Gram block ranks $(6,2,2,2,2,3)$. [Tables](certificates/binary_residue.py) · [checker](check_binary_residue.py)

### Two octics with different root multiplicities

Use the two-double-root octic with $(a,b)=(2,3)$ and the triple-root octic with moments $(1,-1,1,0,0,0,0,0,0)$. They have $(c,\delta)=(4,2)$ and $(3,4)$. Formula (1) gives $12+6+16=34$ in sixteen separate modes. Here both blocks have multiple hinges and the second has the pencil obstruction.

For the first map use $g=x^2$, $q=1-2x+2x^2+3x^3-x^4$, $L=1+x^2$. The second map is $y^3=t=g/q$. On that cover impose $L(1+y)=t(1+y^4)$, which is linear in $y$ after using $y^3=t$. With $A=Lq^2-g^2$, $B=q(g-Lq)$ the nodes satisfy $E=qB^3-gA^3=0$. Each root gives vectors $(1,x),(A,B)$ with weight $q^2/(gA^6 E')$. The checker verifies separability, all 81 weight classes (65,536 entries), and the exact Gram block ranks $(12,3,3,4,4,4,4)$.

## Literature and verification

Behr's Theorem 5.2 already gives the same numerical lower bound for the **partially symmetric** rank of two nonreduced binary factors. Proposition 5.3 handles a reduced factor, and Corollary 5.4 gives equality for two binary monomials. Zhu–Nie's Theorem 8.1 gives partially symmetric equality for products of binary monomials. Ballico–Bernardi–Christandl–Gesmundo discuss general rank-drop constructions and Sylvester theory. The matching residue construction for arbitrary binary forms and any number of separate blocks was not found in the sources checked. No priority claim is made. [Behr, pinned September 2026 manuscript](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/eb7c9d64f91757a82fbe9167e80ab9c1b7f36c22/references/behr-tr29-2026-09-13/manuscript/TR29_two_factor_rank.pdf) · [Zhu–Nie, pinned revision](https://github.com/erenup/w-tensor-product-rank/blob/b60a62dd7fc4595fa82dafdd56649e462440b38f/paper/main.pdf) · [Ballico et al., v2](https://arxiv.org/pdf/1803.01623v2)

Run `python3 -B research/w-tensor/check_binary_residue.py` after installing the pinned requirements. The symbolic certificates, the sample Gram matrices, and the kernel-checked uniform rank equality are listed separately in [CLAIMS.md](CLAIMS.md).

# Distinct nodes and common weights

All ranks in this note use the original binary slots. The kernel results on weights and ranks use an algebraically closed field of characteristic zero. The [claim register](CLAIMS.md) records the levels and axiom reports.

## What the general pencil argument proves

For monic $g_i$, coprime $g_i,q_i$ and $\deg q_i<\deg g_i$, each equation $g_i(z_i)-tq_i(z_i)=0$ has its full set of simple roots outside a finite set of $t$. Its Wronskian is nonzero by degree and coprimality. Taking the union of these exceptional sets allows repeated factors. At a good time, interpolation in one coordinate at a time detects every coefficient in the product power basis. A nonzero polynomial coefficient in $t$ survives at some common good time. Every nilpotent evaluates to zero, so the entire affine fiber product over the $t$-line is reduced. This proves `coordinateRing_reduced`; `pencilOf_goodTimes` verifies its local hypothesis for pencils from the binary forms.

In a reduced ring $B$, suppose $x,y$ generate the unit ideal. The graph algebra $B[E]/(yE-x)$ is isomorphic to $B[1/y]$. Indeed, $ux+vy=1$ gives $y(uE+v)=1$. Further localization, in particular inversion of nonzero parameter polynomials, preserves reducedness. These two steps are L. These localizations have different base rings from a closed fiber. The general common weight formula has a [written proof](QUADRATURE.md). [Lean](lean/BinaryReduced.lean)

For the final cut, `normalized_cut_points` now proves the splitting of the actual coordinate algebra as $K^N$ for normalized basepoint-free data over an algebraically closed field of characteristic zero. First remove the finitely many base times containing a branch or pole. Each such time carries a finite product of root sets. Basepoint freeness makes every tuple in those sets impose at most one exceptional cut parameter. Next, over the rational parameter field, differentiate the local equations and the final cut in any finite extension. The derivative of the parameter is one. The term $t\prod P_i$ is nonzero, so the derivative of the cut along the sheet is nonzero. Eliminating the critical equations produces a finite exceptional set simultaneously for every tuple.

For a remaining fiber, each polynomial secant at a point evaluates to its derivative. Multiplying the local secant denominators converts the tangent computation into a ring identity annihilating every coordinate displacement. The annihilator has nonzero value at that point. A nilpotent would have its proper annihilator contained in a maximal ideal, contradicting this identity. The finite reduced algebra splits by its maximal ideals. A separate tensor-product induction verifies that the generators and relations used here are those of the algebra whose length was computed by Smith normal form. [Critical locus](lean/BinaryCritical.lean) · [Secants](lean/BinaryMotion.lean) · [Actual algebra](lean/BinaryPresentation.lean)

## Repeated cyclic covers

Write $m$ for the number of copies of $z^c=t$. For each block let $L_i(0)\ne0$, $\deg L_i\le\delta_i$. Off a finite set of $a$, the simultaneous equations
\[
 z_i^c=t,\qquad t\prod_i z_i^{\delta_i}+a\prod_iL_i(z_i)=0
\]
have $N=(c+\sum\delta_i)c^{m-1}$ distinct ordered solutions (L). With $z=z_1$, set $z_i=\xi_i z$, where $\xi_1=1$ and $\xi_i^c=1$. Each sheet gives a monic equation of degree $D=c+\sum\delta_i$. Its two pencil generators are coprime because the lower-degree one has nonzero constant term. Exclude all the sheet critical parameters at once and exclude $z=0$. The first coordinate and the ratios recover the entire sheet label. This proof allows coincidences of $t$, of branch values, and of roots of distinct $L_i$. [Lean](lean/BinarySheets.lean)

For $L_i=1$, put $n=c-1$ and assign each tuple the weight $N^{-1}\prod_i z_i^{-n}$. For exponents $u_i=j_i-n$ a nonzero character sum requires $\sum_i u_i=kD$ and $u_i\equiv k\delta_i\pmod c$. These follow by multiplying the support by a common rotation and then rotating a single coordinate with a compensating common scale. Writing $u_i=k\delta_i+c v_i$ gives $\sum v_i=k$. Within $-c<u_i<c+\delta_i$, positive $k$ would force every $v_i\le0$, and negative $k$ every $v_i\ge0$. With $k=0$ all $v_i$ vanish. This proves the common weight identity on the entire box. The apolar certificate $g_i=X^{n+1}$ then proves both ranks equal $N$ when $n\ge1$. [Weights](lean/BinaryCharacters.lean) · [Ranks](lean/BinaryCyclicRank.lean)

## Two arbitrary jets from the original coefficients

In a block of degree $2n+\delta_i$, choose arbitrary coefficients $m_{i,0},\ldots,m_{i,n}$ with $m_{i,n}\ne0$ and all higher weights zero. Set $H_i(X)=\sum_{j=0}^n m_{i,j}X^{n-j}$. The coefficient at weight $j$ is $[X^n]X^jH_i(X)$. Over the stated field, for **two** such blocks with $n\ge1$ and $\delta_1,\delta_2\ge n$, Lean proves
\[
 R_{\rm ord}=R_{\rm partial}=(n+1)(n+1+\delta_1+\delta_2).
\]
This family includes arbitrary lower coefficients and identical inputs. Its minimum apolar polynomial has one root of multiplicity $n+1$. [Rank and definitions](lean/BinaryJetRank.lean)

Put $T=2n$, $c=n+1$ and $D=c+\delta_1+\delta_2$. From $H_i(0)\ne0$, invert $H_i$ through order $n$ to find $L_i$ of degree at most $n$, then invert $L_i$ through order $T$ to obtain $H'_i$. Bézout and monic division prove that the original moments are unchanged. On the sheet $y=\xi x$, $\xi^c=1$, the equation is $f_\xi=X^D+\kappa L_1(X)L_2(\xi X)$, where $\kappa=a\xi^{-\delta_2}$. Choose a common good $a$ as above. For each simple root $x$, let $b_{\xi,x}$ be its Lagrange basis polynomial. One weight for every coordinate is
\[
 \frac{\xi^{-n}}{c}[X^T] b_{\xi,x}(X)H'_1(X)H'_2(\xi X).
\]

To verify it, divide $X^{j+l}$ by $f_\xi$. The remainder interpolates at the nodes. Its quotient contributes a correction $\kappa$ exactly when $j+l=D+2n$. This follows by taking the coefficient at $D+2n$ in the division identity: the lower part of the divisor times the quotient has strictly smaller degree. At that exceptional exponent, the input degree bounds imply $0<l-n-\delta_2<c$, so averaging over the rotations kills the correction. At total degree $2n$, the same average picks precisely exponent $n$ in each input polynomial. This proof obtains one weight system from the input coefficients, without projecting the ordered support onto $t$. [Weight identities](lean/BinaryJetWeights.lean)

For two identical sextics of weights $(3,2,1,0,0,0,0)$, the certificate represents 21 terms by $s^3=1$ and a monic degree-seven equation in $x$, with $y=sx$. It gives the numerator of each weight over $3F'_s(x)$. The checker builds rational multiplication matrices, verifies separability and nonzero weights, tests all 4,096 entries and computes exact Gram block ranks $(9,3,3,3,3)$. The earlier double-octic control independently verifies 32 ordered nodes over 20 distinct $t$ values. [Sextic table](certificates/cyclic_sextics.json) · [Sextic checker](check_cyclic_sextics.py) · [Octic control](check_repeated_fibers.py)

## An adjugate test starting with the original coefficients

For a nonzero binary form of positive degree over an algebraically closed field of characteristic zero, the existing apolar normalization supplies a monic $g$ of degree $c=n+1$. Solving the local Hankel system gives a polynomial $q$ of degree at most $n$, coprime to $g$, such that $m(qP)=[z^n]P$ for $\deg P\le n$. Translate a point with $q(a)\ne0$ to zero. These operations preserve a recorded formula for the original coefficient functional. Choose $L=1$ and $\delta=d-2n$. Thus the numerator has no zeros and the central fiber at $t=0$ automatically avoids the cut. The family of source blocks uses all slots of the original forms. The size from this construction counts the full degree gaps. Factors with a squarefree minimum relation can instead be expanded separately in their minimum power decomposition when comparing with the sharp intrinsic rank formula. [Input pencil](lean/BinaryInputPencil.lean) · [Intrinsic lower bound](lean/BinaryRank.lean)

Write $R$ for the algebra free over $K[t]$ with ordered power basis, $D=1-\epsilon t\prod z_i^{\delta_i}$, $M$ for multiplication by $D$, and $d_M=\det M$. Take the tensor product $m$ of the local moment rows on the basis. For a test $x\in R$ form the scalar numerator $n_x=m\,\operatorname{adj}(M)[x]$. At any generic cut there is an explicit functional on the full finite quotient. Apply monic remainder modulo the monic associate of $d_M$ to $n_x$ and evaluate at zero. Here $d_M(0)=1$. If $x=Dy$, the adjugate identity gives $n_x=d_M m[y]$, so the functional is independent of the lift. For each ordered point take a polynomial lift of its coordinate idempotent in the split algebra $K^N$. The value of the functional on this lift is its weight, and the same weights reproduce the functional on **every** test. This proof uses the full split algebra, including fibers where the determinant in $t$ has repeated roots. [Idempotent weights](lean/BinaryAdjugate.lean) · [Source product rule](lean/BinaryInputProduct.lean)

The degree theorem identifies this quotient functional with the original input throughout the degree rectangle. A sufficient test compares $\deg n_x$ with $\deg d_M$ for the finitely many basis monomials $x=\prod z_i^{j_i}$, $0\le j_i\le d_i$. If all degrees are strictly smaller, the remainder leaves each numerator unchanged. The source moment rows recover every original coefficient at zero. For example, on a quintic with minimal polynomial $(z-1)^2(z+1)$ and a cubic with minimal polynomial $z^2$, all 24 rational functions are proper and the same 11 weights reproduce all 256 entries. The checker independently computes the individual input moments, the adjugate row and the traces of the supplied algebraic table. [Exact example](certificates/binary_response.json) · [Checker](check_binary_response.py)

For the uniform degree comparison, the two apolar recurrences make the local moments up to $2n_i$ constant in $t$. In the generic algebra put $Z=\prod z_i^{n_i}$ and $V=\prod z_i^{-\delta_i}$. For $Dy=x$ the element $u=Z^{-1}y$ solves
\[
 (V-\epsilon t)u=\Big(\prod_i z_i^{-(2n_i+\delta_i-j_i)}\Big)Z .
\]
Each exponent in the inverse powers is nonnegative. In the power basis $Z$ is one basis vector and $m(Z\cdot)$ is constant. Inverse-coordinate multiplication is regular at infinity. The nonarchimedean maximum-entry inequality then forces $m(y)$ to vanish at infinity. Lean checks the degree-box implication, regular inverse coordinates for the entire source list, and constancy of the tensor-product row. The following steps give the identification and the sharp rank. [Degree box](lean/BinaryBox.lean) · [Source algebra](lean/BinaryInputProduct.lean)

### Highest degree and the closed box

Let $M$ be multiplication by $D$, let $b$ be the power basis, and let $m$ be the tensor product of the input moment rows. Write $a$ for the element with coordinates $\operatorname{adj}(M)[x]_b$. Then $Da=(\det M)x$ and $m(a)=n_x$. Since $\det M(0)=1$, the element $y=a/\det M$ exists over $K(t)$ and has observed value exactly $n_x/\det M$. This uses the adjugate identity even when the determinant has multiple roots.

In the equation above for $u$, the coefficients of multiplication by $V$ are bounded at infinity, as are the coordinates of the right side. For each block, producing $z^{n_i+h}$ with $0\le h\le n_i$ can introduce terms proportional to $t\,m_i(q_i z^k)$ only for $k\le n_i-1$. The apolar choice of $q_i$ kills all these terms. Reduction by $g_i$ gives the original moments. Thus the row $m(Z\,\cdot)$ is constant in the full power basis.

If any coordinate of $u$ had a pole or a nonzero constant at infinity, take a coordinate with largest growth $t^h$, $h\ge0$. In that row the term $-\epsilon t u$ would have nonzero coefficient in degree $h+1$, while $Vu$ has growth at most $t^h$ and the right side is bounded. This contradiction forces all the coordinates of $u$ to vanish to order at least one at infinity. Therefore $m(y)=m(Zu)=O(t^{-1})$, giving $\deg n_x<\deg\det M$. The response identity, the uniform degree inequality and the simultaneous weights are L. [Lean proof](lean/BinaryDegree.lean)

At an upper face $j_i=2n_i+\delta_i$, the corresponding reverse exponent is zero and its inverse power is the identity. At the top corner the right side equals $Z$. Comparing order zero in the equation for $u$ gives the more precise coefficient
\[
 [t^{N-1}]n_{\rm corner}
 =-\frac{\operatorname{lc}(\det M)}{\epsilon}\prod_i m_i(z^{2n_i}),
 \qquad N=\deg\det M .
\]
The kernel checks this coefficient identity in `WTensor.BinaryCover.corner_coefficient`. The independent bordered-determinant control also checks it in the examples below. Repeated input factors still occupy different tensor factors over $K(t)$, so the argument needs no separation of their base parameters. With $\epsilon=0$ the strict bound already fails on the constant test of a nonzero constant moment. The common-weight theorem excludes this parameter.

### Returning to the original binary inputs

Evaluating each source coordinate at the split-algebra points gives affine nodes. Multilinearity extends the monomial rule to arbitrary tests in the degree box. Undoing the two coordinate changes factors every original bit test into one linear evaluation per slot. This gives a power decomposition counted with the full degree gap for every retained factor.

For a factor with $r_i=c_i$, take an attained minimum power sum. For all other factors the one-block Gram lower bound and the apolar chart's power sum together give $r_i-c_i=d_i-2(c_i-1)$. The sharp full-product decomposition takes the Cartesian product of the retained pencil nodes and the minimum power sums. Its length equals $\prod_i c_i+\sum_i(r_i-c_i)\prod_{j\ne i}c_j$. In the all-squarefree case the pencil family is empty and contributes a single empty product. The separate-mode lower bound gives equality of both ranks. These steps are L. [Formal assembly](lean/BinaryAssembly.lean)

The independent exact control uses the bordered determinant $-\det\left(\begin{smallmatrix}M&[x]_b\\m&0\end{smallmatrix}\right)$. For repeated cubics, a mixed-root quintic times a cubic, a squarefree quartic, and a degree-one input, the determinant degrees are 8, 11, 4 and 2. The largest numerator degrees are 7, 10, 3 and 1. A fifth control with $g=z^2,q=1,d=3$ has zero top-corner coefficient although other numerators reach degree 2. The squarefree quartic has symmetric rank 2. Retaining its full-gap pencil gives 4 points, and its direct minimum decomposition uses 2. [Exact checker](check_source_degree.py)

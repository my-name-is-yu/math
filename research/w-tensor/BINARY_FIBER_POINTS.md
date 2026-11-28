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

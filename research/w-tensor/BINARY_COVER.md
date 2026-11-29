# Degree of the common-parameter cover

Let $K$ be a field. For each block choose a monic degree-$c_i$ equation in $z_i$ whose lower coefficients have degree at most one in the base parameter $t$. Require its constant coefficient to have degree exactly one in $t$. Choose a polynomial $L_i$ of degree at most $\delta_i$ and use the pole factor $z_i^{\delta_i}$. For every $\epsilon\ne0$ impose the further equation
\[
D=\prod_i L_i(z_i)-\epsilon t\prod_i z_i^{\delta_i}=0.
\]
With $C=\prod_i c_i$, Lean proves that the resulting affine coordinate algebra has dimension over $K$ equal to
\[
N=C+\sum_i\delta_i\,C/c_i .
\]
The algebra is the tensor product over $K[t]$ of the monic one-variable quotient rings, followed by the quotient by the principal ideal $(D)$. Repeated pencils, common base values and nonreduced fibers are allowed. Over an algebraically closed field the dimension is the sum of the lengths at the geometric points. [Coordinate algebra and theorem](lean/BinaryFiberAlgebra.lean)

## Choosing the charts

Start with the point map $g/q$ of degree $c\ge1$, with $g,q$ coprime and $q\ne0$. Choose infinity away from the zeros of $g$ so its affine degree is $c$. The verified change then takes a zero of $q$ to infinity, retaining the original infinity if $\deg q<c$. Translation puts the origin over a finite base value outside any prescribed finite set. Multiplying both polynomials by the same nonzero scalar makes $g$ monic. In that chart $\deg q<c$ and $q(0)\ne0$. Thus $g-tq$ has the requested form. Indeed $q\prod_{s\in E}(g-sq)$ is a nonzero polynomial, so one translation avoids every $s$ in the finite excluded set $E$. The pole factor may now be taken to be $z^\delta$ in the construction. [Chart and polynomial equation](lean/BinaryPencilChart.lean)

## The polynomial degree

Let $Z_i$ be multiplication by $z_i$ in the monomial basis and $s_i(t)$ the constant coefficient on the right side of the monic recurrence. Expansion of the first row gives $\det Z_i=(-1)^{c_i-1}s_i$. An explicit matrix $V_i$ with affine entries satisfies $Z_i V_i=s_i I$. For $L_i(z)=\sum_j l_{ij}z^j$ put
\[
W_i=\sum_j l_{ij}s_i^j V_i^{\delta_i-j}.
\]
Its entries have degree at most $\delta_i$, and $s_i^{\delta_i}L_i(Z_i)=Z_i^{\delta_i} W_i$. Tensor these identities. Let $s=\prod s_i^{\delta_i}$, $M=\bigotimes_i L_i(Z_i)$, $P=\bigotimes_i Z_i^{\delta_i}$ and $W=\bigotimes_i W_i$. Then $sM=PW$, all entries of $W$ have degree at most $\deg s$, and $\deg\det P=\sum_i\delta_i C/c_i$. [Local companions and product calculation](lean/BinaryCover.lean)

Taking determinants in $s(M-\epsilon tP)=P(W-\epsilon t s I)$ gives the degree directly. At degree $1+\deg s$ the entrywise coefficient matrix of $W-\epsilon t s I$ is $-\epsilon\operatorname{lc}(s) I$. Its determinant is nonzero. Comparing both sides gives $\deg\det(M-\epsilon tP)=N$ including multiplicities. Over the PID $K[t]$ the Smith invariant factors of this multiplication matrix have product associated to its determinant. Their degrees sum to the $K$-dimension of its cokernel. The formal proof identifies this cokernel with the quotient by $(D)$ and allows zero divisors in the tensor product algebra. [Determinant](lean/BinaryNorm.lean) · [Smith invariants](lean/BinaryFiber.lean)

## Length, distinct points and weights

For $z=1+t$, $L=3z-4$ and $\delta=1$, the fiber dimension as a $K$-vector space is 2 for every nonzero parameter. At $\epsilon=1$ the quotient is cut out by $-(z-2)^2$ and has one geometric point. At $\epsilon=2$ it has two distinct complex points. Two identical degree-two pencils give a norm of degree 8 with six distinct base values. A pair of degrees 2 and 3 has norm degree 13 with thirteen distinct base values. Independent elimination by two resultants reproduces both determinant polynomials over $\mathbb Q$. [Exact checker](check_binary_cover.py)

Turning length into a tensor-rank bound requires reduced points and common weights. Over an algebraically closed field of characteristic zero, Lean proves that a generic normalized basepoint-free cut gives distinct point tuples. For pencils built from the input binary forms, `source_weights` supplies one set of weights for all the required moments. `binary_product_equality` uses those moments to attain the general rank formula. The alternative curve and residue argument has a written proof. [Distinct points](lean/BinaryWeightKernel.lean) · [Weights](lean/BinaryDegree.lean) · [Equality](lean/BinaryAssembly.lean) · [Residue argument](QUADRATURE.md)

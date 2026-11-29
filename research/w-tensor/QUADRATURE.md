# A common-parameter quadrature lemma for binary forms

**Written theorem (P).** Work over an algebraically closed field of characteristic zero. In block $i$ choose two coprime binary forms $g_i,q_i$ of the same degree $c_i\ge 1$, and a nonzero binary form $L_i$ of degree $\delta_i\ge0$ coprime to $g_i$. Put $h_i=q_i L_i$ and $d_i=2c_i+\delta_i-2$. The block list is finite and nonempty. Repeated blocks, shared branch values, repeated zeros within the data, and common zeros of $q_i,L_i$ are allowed.

Fix affine coordinates with the zeros of all $g_i$ in their respective charts. Define a functional on forms of degree $d_i$ by dehomogenizing the test $P$ and taking
\[
 \lambda_i(P)=\frac{[z^{c_i-1}]\big(P h_i^{-1}\bmod g_i\big)}
                       {\operatorname{lc}(g_i)}.
\]
Here the inverse is in the quotient by $g_i$, and the representative has degree less than $c_i$. There exist
\[
 N=\prod_i c_i + \sum_i \delta_i\prod_{j\ne i}c_j
\]
distinct ordered tuples of projective points and nonzero weights which compute the tensor product of these functionals by weighted evaluation, for **every** choice of the tests at once. Each point can be kept in the prescribed affine charts. Infinitely many such supports can be chosen pairwise disjoint. The lemma uses no assumption on tensor rank.

## Counting points using two maps of curves

Use $t_i=g_i/q_i:\mathbb P^1\to\mathbb P^1$. These are finite degree-$c_i$ maps. Their fiber product $X$ over $t$ is finite flat of degree $C=\prod_i c_i$. Indeed each finite map is flat over the smooth base curve (its algebra is locally torsion-free) and the fiber-product algebra is the tensor product of the finite locally free algebras. On the complement of finitely many branch values it is étale. Flatness then embeds each local algebra into its generic algebra, a product of separable fields. Thus $X$ is reduced. Normalize it to a disjoint union $Y$ of smooth projective curves. Every component maps onto the $t$-line. The sum of the degrees of the projections to the $i$th point-line is $C/c_i$, by counting the other coordinates on a generic fiber.

Choose $K_i$ homogeneous of degree $\delta_i$ whose zeros lie above finite nonzero $t$-values outside the images of **all** zeros of all $L_j$. For degree zero take a nonzero constant. This excludes only finitely many points from each projective line. The same choice can be made on repeated blocks. The $K_i$ may have multiple roots. Write $t=u/v$. On $Y$ the sections
\[
   v\prod_i L_i,\qquad u\prod_i K_i
\]
of the same line bundle have no common zero. At $u=0$ use coprimality of $g_i,L_i$, at $v=0$ use the choice of $K_i$, and elsewhere use the excluded images. Their quotient $S$ has polar divisor
\[
   \pi_t^*[0]+\sum_i\pi_i^* Z(K_i).
\]
Overlaps of pole divisors count with multiplicity. The total degree is $N$. Every component has a pole above zero, so $S$ is nonconstant and separable on each component.

Choose one scalar $\epsilon\ne0$ outside the following finite set. Exclude the branch values of **each component of $S$** and the $S$-images of the $t$-fibers over $0,\infty$, every branch value of every $t_i$, the images of the omitted affine chart points, and every zero of an $L_i$ or $K_i$ on its point-line mapped first by $t_i$. Each excluded fiber is finite. The same scalar works on all components because the union is finite and the field is infinite. Its fiber consists of $N$ distinct points, each at a place where $Y\to X$ is an isomorphism and $t$ is a local parameter. The ordered point coordinates determine $t$, so these give $N$ distinct tuples. Several tuples can have the same $t$. Fibers for different good $\epsilon$ give disjoint sets of tuples. In an affine equation $D=\prod_iL_i-t\epsilon\prod_iK_i=0$, the total derivative along the sheet is nonzero since $S-\epsilon$ vanishes simply and $t\prod K_i\ne0$.

The exclusion of base points matters. In one affine variable $g=z,q=1,L=K=z-1$, homogenized in their respective degrees, the zero of $L$ is also a zero of $K$. Here $S=1/t$ after cancellation. There is only one moving node, although $N=2$. Choosing $K$ as above removes the fixed node.

## Reproducing every coefficient

For $p_i=g_i-tq_i$, the functional on the generic fiber used here is
\[
 A_P(t)=\sum_{p_i(z_i)=0}
    \frac{P(z_1,\ldots,z_m)}{D\prod_i q_i(z_i)p_i'(z_i)} .
\]
Take $P=\prod P_i$ and extend linearly. Primes on a binary polynomial are affine $z_i$-derivatives. The sum is rational in $t$ by invariance under the Galois group. Its regularity at collisions follows from division by **monic polynomials**, which gives an algebraic alternative to a contour argument.

Fix a finite $t_0$ whose fiber avoids $D=0$. Choose affine charts containing this entire fiber. Write $a_i=\operatorname{lc}(p_i)$, a unit over the local ring $A=K[t]_{(t-t_0)}$, and $\bar p_i=p_i/a_i$. In $A[z_1,\ldots,z_m]/(\bar p_i(z_i):1\le i\le m)$ the monomials $\prod z_i^{j_i}$, $0\le j_i<c_i$, form a basis. Each $q_i$ is nonzero on the fiber, by coprimality. Multiplication by $D\prod q_i$ is invertible over $A$ because on the special fiber this element is in no maximal ideal, so the multiplication matrix has unit determinant. Monic division therefore gives an element of $A$, namely
\[
 \frac{1}{\prod_i a_i}\,
 [\prod_i z_i^{c_i-1}]\,
 \operatorname{rem}_{(\bar p_i)}\!\left(\frac{P}{D\prod_i q_i}\right).
\]
In the generic split fiber, successive Lagrange interpolations identify it with $A_P(t)$. For one monic simple equation the top coefficient of the interpolation polynomial is the sum of its values divided by the derivatives at the nodes. These successive linear functionals also work for an arbitrary residue class in the product algebra. Uniqueness of the monic remainders allows direct reduction at $t_0$, including when **several** maps ramify there. Changing an affine chart in this argument preserves the expression when the binary forms and the differential are transformed together. The homogeneous differential in each variable is $P_i(z)(z_0\,dz_1-z_1\,dz_0)/(D q_i p_i)$ with the other variables fixed and the other factors understood. The degree of its denominator in that variable is $d_i+2$. One can take all changes in $\mathrm{SL}_2$, preserving the homogeneous area form. This justifies using local charts at an omitted affine point without introducing new poles.

At $t=0$, the inverse and the basis coefficient both factorize, giving $A_P(0)=\prod_i\lambda_i(P_i)$. At infinity substitute $\tau=1/t$. On the generic root tuples,
\[
 q_i p_i'=-g_i(q_i'-\tau g_i'),\qquad
 D=-\tau^{-1}(\epsilon\prod_iK_i-\tau\prod_iL_i).
\]
For the equations $q_i-\tau g_i$, the elements $g_i$ and $K_i$ are units on the special fiber at $\tau=0$. The same monic-remainder calculation shows $A_P=O(\tau)$. In particular $A_P$ is a proper rational function.

At a node the regular maps $z_i(t)$ in the completed local ring satisfy $z_i'=q_i/p_i'$. The possible poles of $A_P(t)$ are now simple. The coefficient of $(t-b)^{-1}$ at a base value $b$ is the **sum over all nodes above $b$** of
\[
 \frac{P(z)}{\dot D\prod_i q_i p_i'},\qquad
 \dot D=\partial_tD+\sum_i(q_i/p_i')\partial_{z_i}D .
\]
The sum can vanish for a particular test. Partial fractions of a proper rational function give its value at zero as minus the sum of its pole coefficients divided by their nonzero base values. Therefore the weight at an individual tuple in the original affine coordinates is
\[
                w(z)=-\frac{1}{t\,\dot D\prod_i q_i p_i'}.
\]
All its denominators are nonzero by construction, and none involve $P$. This proves the asserted equality of functionals on every coefficient, including in exceptional coefficient strata with repeated generators or coincident branch loci.

## Passing from the lemma to ordinary rank

For each nonreduced binary block the apolar ideal is a binary complete intersection $(g_i,h_i)$ of degrees $c_i,r_i=d_i+2-c_i$. Factor $h_i=q_i L_i$ in the algebraically closed field, choosing any $c_i$ linear factors with multiplicities for $q_i$. Coprimality with $g_i$ holds for both factors. Here $\delta_i=r_i-c_i$. The functional $\lambda_i$ vanishes on degree-$d_i$ multiples of $g_i$, and on $h_i B$ because $\deg B\le c_i-2$. To see nonvanishing, take the remainder of $h_i z^{c_i-1}$ modulo $g_i$ and homogenize to degree $d_i$. This gives $1/\operatorname{lc}(g_i)$. The complete intersection has one-dimensional degree-$d_i$ quotient, so scaling recovers the original binary functional. Reduced blocks can be tensored back with their $c_i$ powers. If they are the only blocks, this gives the elementary product decomposition directly.

For the matching ordinary lower bound, start with any $r$-term decomposition in all original modes. Group and linearly map **disjoint** sets of slots. Entrywise distributivity sends the $s$th term to an outer product with the same index $s$. This step allows independent vectors in every slot, including inside one binary form. On each side one may therefore use one bit pattern per weight to obtain the Hankel slices in the [full lower-bound calculation](BINARY_FORMS.md). The basic Hankel pairing is nondegenerate because on $K[z]/(g_i)$, any nonzero representative of degree $j<c_i$ pairs nontrivially under top-coefficient extraction with $z^{c_i-1-j}$. Multiplication by the unit $h_i^{-1}$ preserves nondegeneracy. The recurrence proof in the lower-bound calculation also covers reduced blocks.

For distinct hinges $a,b$ in one companion algebra put $h_j=1+t_j n$, $B=\prod_j h_j$, $M_a=n\prod_{j\ne a}h_j$, $M_{ab}=n^2\prod_{j\notin\{a,b\}}h_j$. The polynomial identity $B M_{ab}=M_a M_b$ cancels the two different corrected tests after inversion of $B$. A basic/extra cross term vanishes by the defining projection. In different blocks the known multilinear moment factors. On a common hinge the unknown second moment cannot factor across blocks. Its row and column contributions still use just one atom index. Multiply that diagonal block by $t_a$, put $v=1/t_a$, and specialize atom by atom. The scalar $t_a z_1^2/(z_0+t_a z_1)$ becomes $z_1$ even for $z_1=0$, when its rational value is identically zero for a nonzero hinge. The resulting entire slice is a **known multilinear coefficient**. By the Jordan row $u n^2=0$, $unv_0=1$, its local entry is 1. Other blocks retain invertible basic pairings. The diagonal determinant is therefore nonzero before specialization. Different hinges may use different specializations to prove their determinants nonzero in the *same* function field. There is a single $r$-column evaluation matrix on the left and a single $r$-row matrix on the right, so the nonsingular Gram matrix forces $r$ to be at least the total node count for the full list, including the reduced factors. This is the step that passes from partly symmetric upper decompositions to unrestricted ordinary rank.

## What is machine checked

The [Lean module](lean/BinaryQuadrature.lean) checks coefficient extraction under base change and on a simple fiber, nondegeneracy of the quotient pairing, simultaneous avoidance for a finite family supplied with Bézout witnesses, partial fractions at zero, preservation of arbitrary ordinary decompositions under group maps, the distinct-hinge identity, and equality of kernels for a full contraction. Two further general implications are L. The simple-fiber quadrature formula on a tensor product algebra follows for arbitrary finite sums of separated polynomials (`simple_product_fiber`). Given the entry numerators, their properness, their values at zero, and each grouped pole coefficient as a sum of local atom residues, `decomposition_of_fiber_residues` constructs a witness of `HasOrdinaryDecomposition`. The map from atoms to base values can be many-to-one. Its conclusion gives the rank bound with one summand per node. The [Hankel module](lean/BinaryHankel.lean) checks the lower proof from a finite minimal recurrence through all its companion-power slices, and implements the Jordan row as the first derivative at a multiple root.

For a pole factor supported at one point per block, Lean computes the dimension $N$ of the fiber coordinate algebra, including repeated pencils. Over an algebraically closed field of characteristic zero, a generic normalized basepoint-free cut has $N$ distinct tuples. For pencils constructed from arbitrary nonzero input binary forms of positive degree, Lean proves that one set of weights recovers the entire box of coefficients. The equality of ordinary and partially symmetric ranks then follows from the general Gram lower bound. [Cover degree](BINARY_COVER.md) · [Source weights](lean/BinaryDegree.lean) · [Gram lower bound](lean/BinaryRank.lean) · [Equality](lean/BinaryAssembly.lean)

The stronger geometric conclusions stated at the beginning of this note, including pairwise disjoint supports in prescribed charts, have the written proof above. Its divisor computation and multivariable unit argument also remain at level P. [Claim register](CLAIMS.md)

The [quadrature checker](check_quadrature.py) derives weights from the Jacobian for supplied univariate charts, checks that a projected linear coordinate separates all tuples, and verifies every moment via exact remainders. An [independent companion-matrix checker](check_repeated_fibers.py) derives the target from confluent derivatives and sums the evaluations using matrix traces. Two identical octics with $g=(z^2-1)^2, q=(z^2+1)^2,L=z^2+1,K=(z-2)^2$ share every branch value and have two double minimal roots per block. For each of $\epsilon=2,3$, the 32 distinct tuples project to only 20 different base values. The two supports are disjoint. The same general checker verifies a three-cubic, 20-node table. A fixed choice of $\epsilon$ for every input is unnecessary and can fail. For instance, $\epsilon=1$ produces a double point at infinity on one octic sheet.

[General rank formula and other coefficient tables](BINARY_EQUALITY.md) · [Application to a primary-source question](BINARY_SUPPORTS.md)

The [closed-fiber verification](BINARY_FIBER_POINTS.md) proves reducedness of the full affine fiber product for arbitrary coprime pencils, counts distinct nodes for all repeated cyclic covers, and derives common weights and rank equalities for two specified infinite classes.

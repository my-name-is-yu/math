# A rank-one high-direction counterexample

All arithmetic in the circuit is Boolean over F₂, including x_i² = x_i.
Let the inputs be x_0, ..., x_5. Define

    g1 = x0*x1
    g2 = x2*x3
    g3 = (x0+x3)*(x1+x2)
    p  = g1+g2+x4
    q  = g2+g3+x5
    g4 = p*q
    g5 = (p+x0)*(q+x3)
    g6 = (p+x1)*(q+x2)

The output is (g1, g2, g3, R, T) with R = g4+g5 and T = g4+g6.
Expansion gives

    R = g1+g2+x0*(x2+x3+x5)+x3*x4
    T = g1+g2+x1*(x2+x3+x5)+x2*x4.

These are five independent homogeneous quadratic coordinates and give a
realization by seven affine-input AND gates. The fourth, fifth and sixth
gates have the same nonzero high part (for example x0*x1*x2*x3 occurs);
the first three have no high part. The unrestricted six-gate circuit
therefore has high rank one.

## From all-quadratic gates to affine products

Let p and q and their product f be all of degree at most two. The four
fiber indicators f, f+p, f+q and 1+f+p+q are quadratic and partition the
Boolean cube. One has weight at most one quarter of the cube.

A nonzero quadratic of this weight is an affine product. To see this,
choose a variable s with nonconstant affine derivative a and write the
quadratic as q0(y)+s*a(y). On the a=1 slice, exactly one s value gives
the value one, already accounting for one quarter of the cube. Equality
thus forces q0 to vanish on a=0. In affine coordinates with a as the
first coordinate, its squarefree polynomial has every monomial divisible
by a, hence q0=a*b with b affine. The quadratic equals a*(b+s).
A nonzero affine function has weight at least one half of the cube, so
the derivative argument covers every nonzero quadratic of weight at most
one quarter.

At an all-quadratic gate, a zero fiber indicator means the product lies
in the span of its factors and the constant. A nonzero light indicator
needs one affine product, after which XOR of the old factors recovers
the original gate value. Induction therefore gives flattening at the
same AND count, even when some original quadratic gates feed other ANDs.

## Seven products are necessary

Identify a quadratic shadow with a bivector in Λ²(U ⊕ J), where
U = span(x0,x1,x2,x3) and J = span(x4,x5). Write e_ij for x_i ∧ x_j.
The pure-core target space is

    D = span(e01, e23, e02+e13).

These are the quadratic parts of the span of g1,g2,g3. The full
target S is D + span(R,T). All target shadows have e45 coefficient
zero. Their cross parts are

    Rcross = e34+e05,
    Tcross = e24+e15.

Their three nonzero linear combinations have cross rank two. The
images of their two-column cross matrices are span(x3,x0),
span(x2,x1), and span(x3+x2,x0+x1); these three planes are pairwise
transverse.

A decomposable shadow with zero e45 coefficient has cross rank at
most one. Indeed, the two factors project to dependent vectors in J
so one may be made purely core. In particular, the decomposables in S
lie in D and span only D.

Suppose six affine products span a space containing S. If the span is
five-dimensional it equals S, which is impossible by the preceding
paragraph. Otherwise it is a one-dimensional extension S + <w>.
Modulo D, three independent directions are needed. The outside coset
w+S has four possible cross labels (adding Rcross and Tcross).
Each cross label gives at most one direction modulo D, because its
intersection with w+S, when nonempty, is a single D coset. Hence
at least three outside labels would need decomposable representatives.

When w has zero e45 coefficient, all these representatives have cross
rank at most one. If one has rank zero, every other one would differ
from it by a target cross of rank two, which is impossible. For three
rank-one matrices at three different labels, the image of each
difference of two matrices is exactly the span of their two individual
image lines, since that difference has rank two. Then the images of
the differences of the first matrix with either of the other two
intersect in its image line, against the pairwise transversality of
the nonzero target cross images.

When w has e45 coefficient one, each decomposable representative has
the unique form (x4+u) ∧ (x5+v), with u,v in U, because its two-plane
projects isomorphically to J. The x4 column is v, and the x5 column is
u. Among any three labels in the two-by-two array with axis steps
Rcross,Tcross, one label has both axis neighbors among the chosen three.
Choose a representative e=(x4+u) ∧ (x5+v) at that label. The neighbor
along R requires (x4+u+x0) ∧ (x5+v+x3); their core difference must equal
Rcore modulo D. Thus

    u ∧ x3 + x0 ∧ v + e03 + Rcore ∈ D.

The neighbor along T similarly implies

    u ∧ x2 + x1 ∧ v + e12 + Tcore ∈ D.

Use the quotient coordinates e03, e12, and the sum of the e02 and
e13 coefficients (all vanish on D).
The R equation requires u0+v3=0 and u1+v2=1. The T equation requires
u1+v2=0 and u0+v3=1. Either pair contradicts itself.

Thus at most two of the four outside labels can be represented in
either case. The quadratic complexity is at least seven and the
seven-product realization attains it.

Finally any general circuit with at most five gates and five
independent quadratic outputs has exactly five gates and every gate
quadratic. The five-dimensional space of outputs modulo affine
functions coincides with the space of gates modulo affine functions.
Therefore the all-quadratic lower bound also excludes a general
five-gate circuit. The general multiplicative complexity is exactly
six.

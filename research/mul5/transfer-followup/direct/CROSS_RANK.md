# Mixed products in a prospective thirteen-gate four-output direct sum

Write A and B for the two six-dimensional dual variable spaces. Let F be
the four-output map from `four-output-gap`. A flat circuit for two copies of
F with at most thirteen ANDs must have mixed coefficient matrices spanning
dimension four or five. This is a restriction on prospective circuits. It
does not decide whether thirteen suffice.

A product with linear operands (a+b) and (c+d), with a,c in A and b,d in B,
has pure projections a∧c and b∧d and mixed matrix C=a⊗d+c⊗b.
Rank two of C is equivalent to both pure projections being nonzero. For
such a C the two projections are the area elements of its column and row
planes. Over the binary field these are unique, so a minimal circuit
cannot include the same rank-two C twice; all three quadratic components
of the product would coincide. Call these products coupled. Every other
product has at most one nonzero pure projection. A zero mixed matrix gives
a product involving at most one block modulo affine functions.

Suppose the circuit uses m ≤ 13 gates and t are coupled. Let a and b
count gates with only their A or B projection nonzero. Each projection bank
has dimension ≥7, since its basis is a flat circuit for one copy. If exactly
seven gates have nonzero projection on A, these are independent. Every
pure B readout must then avoid all seven, and the at most six remaining
gates would compute F on B. Thus a+t and b+t are both ≥8, so t≥3. The
mixed matrices have rank sum-space dimension q≤m−8≤5 because the
eight independent target combinations belong to the kernel of mixed
projection on the complete gate span.

For q≤2 there are at most three nonzero mixed labels. If t≥3, those
are three rank-two matrices. All remaining gates are pure; a mixed
contribution to a block-diagonal readout must be the sum of these three
gates. Its full alternating rank is at most six, so its A and B projections
together use at most three separate products. Splitting in this way would
give at most thirteen wholly separate products for the two copies, which
require seven each.

For q=3, any actual mixed basis consists of three rank-one or rank-two
matrices. Write each basis matrix as a sum of one or two outer products
with independent factors on each side. Each concatenated list has length at
most six. Under a change of basis on that side, the first vector outside
its predecessors' span can be sent to the next unit vector. An already
dependent vector is one of the explicitly enumerated elements of that
span. The independent enumeration on A and B covers all basis matrices.
We can put the rank-two basis matrices first by changing the order of
the three labels. Configurations need not represent distinct orbits.

For every mixed matrix space, take all its rank-two labels and allow every
subset whose matrix sum belongs to the span of the rank-one labels. This
superset includes the coupled part of every actual block-diagonal
readout. Compute both pure projection forms for each allowed subset.

Both sides must achieve rank ≥4 in this test. Indeed, the coefficient
vectors for pure B readouts, restricted to the a+t gates with nonzero A
projection, belong to a kernel of dimension at most a+t−7. The image of
that kernel on the coupled B correction patterns used by these readouts
therefore has dimension at most a+t−7. If every such correction has rank
≤2, choose an independent subset of actual correction forms. Adding these
to the b single-sided B projections realizes F on B with at most
b+a+t−7≤6 products. Interchanging A and B gives the other side.

The checker `check_cross_three.cpp` enumerates 867,419 normalized
configurations with at least three rank-two labels. Those attaining rank
≥4 on both sides have zero rank-one labels. Exactly 1,512 configurations
have four rank-two labels and 5,616 have five. The greatest attainable
pure projection rank is four on both sides in every such configuration.

Thus in these cases all uncoupled gates are pure and the actual t coupled
products have 3≤t≤5. The space of mixed-cancelling subsets of those products
has dimension t−3. Project their resulting pairs of pure forms modulo the
two spans of the already available pure-gate forms. The image has
dimension at most t−3. In this image, the residual pure A readouts and
pure B readouts span disjoint spaces, with total dimension at most t−3.
Choose a basis for each, lifting each vector to one mixed-cancelling subset.
Only the active block of each lift is needed, since the other block is zero
modulo the known pure-gate spans. Each active projection has rank at most
four, hence costs at most two pure products. Altogether at most 2(t−3)≤t
pure products replace the coupled gates for the specified readouts.
This would give a direct implementation with fewer than fourteen
separate products, a contradiction.

The normalized finite census is C. The circuit reduction and resulting
necessary condition q∈{4,5} have level P.

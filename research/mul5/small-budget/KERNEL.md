# Removing a private input direction of the first gate

**P.** Consider a history of `s` AND gates with affine input terms and XORs of earlier gates as operands. Call the linear parts of the `2s` input terms the *port forms*. If their span has dimension at least `2s−1`, all quadratic readouts of the history have a simultaneous flat realization with at most `s` affine products, in every input dimension. In particular, if the number of essential input directions of a quadratic map is at least `2M−1`, then `Q=M`.

## Removing one gate

Suppose there is an input translation vector `v` on which every port form after the first gate vanishes, while at least one of the first two forms is nonzero on `v`. Write `x` for a coordinate along `v` and `y` for all complementary coordinates. Swap the first factors if needed so the first changes with `x`. If both change, use the Boolean identity `a(1+a+b)=ab` to make the second constant along `v`. The gate now has the exact form `g=(x+p(y))q(y)` with `p,q` affine.

For nonconstant `q`, discard the free affine part at each output. The later port forms depend only on `y`, so the resulting vector is `U(y)+gD(y)`, obtained by interpolation in the single bit `g`. Its difference across `x=0,1` equals `qD`. Each component is affine because the output is quadratic. An affine function vanishing on the hyperplane `q=0` is either zero or `q`. Hence `qD=cq` for a constant output vector `c`, and `gD=cg`. Setting the first gate to zero gives the quadratic vector `U` with the original remaining port forms. Appending the one affine product `g` restores all outputs by XOR. The procedure applies to any finite list of readouts, including a basis of the entire quadratic readout space.

## Induction and essential inputs

For `s=0` there are only affine readouts. If the `2s` port forms have rank at least `2s−1`, the first pair has a direction outside the span of the other `2s−2` forms. Duality supplies a translation vector `v` as above. In the nonlinear case the remaining rank after removal is at least `2s−3`, so induction on the remaining history applies.

If the first gate is affine, its two port forms span at most one dimension. The other `2s−2` port forms must then be independent and their span disjoint from the span of the first pair. Replace occurrences of the first gate by its affine value. Each remaining port changes by a term from the span of the first pair. Projection along that span therefore preserves the independence of all `2s−2` remaining forms. Induction again applies.

Every quadratic readout modulo affine functions depends only on the span of the port forms. Its essential input dimension is the codimension of the common radical of the output polar forms, so that dimension is at most the port rank. Applying the rank theorem to a minimum history gives the stated equality. There is no condition on the number of readouts or on the high rank.

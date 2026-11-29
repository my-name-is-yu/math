# Checking the separate-mode lower bound

This AI-assisted derivation checks the written lower bound at revision
`3ce756d3`. Human peer review is still pending. The calculation starts
from an arbitrary exact decomposition and works over a field. For a finite
field, first send every factor to the infinite extension $K(s)$. The image
of a decomposition has the same length.

## Which moments does the tensor specify?

Drop every zero summand. In each remaining binary slot choose a shear
$e_1\mapsto e_1+\gamma e_0$ fixing $e_0$. A factor $(a,b)$ excludes at most
one $\gamma$ through $a+\gamma b=0$. A single choice in each slot therefore
works for the whole finite list. Divide each factor by its new first
coordinate and absorb the product of these coordinates into the summand's
weight. In block $i$ the target acquires a vacuum coefficient
$s_i=\sum\gamma$ and retains its weight-one coefficients. Its coefficient
functional $L_i$ on square-free monomials takes the values $s_i,1,0$ in
degrees zero, one, and at least two. This follows by expanding the tensor
one mode at a time. Consequently the weighted sum on atoms of any product
of such local tests equals $I_k$ times the product of the $L_i$ values.
Each atom's two identity factors enter as an outer product.

## How many independent tests fit?

Reserve distinct slots $x,y$ for the basic row and column tests $(1,x)$
and $(1,y)$. Weight each remaining slot $z_a$ by $h_a=1+t_a z_a$ and
write $H=\prod_a h_a$. The basic pairing in this block is
$B_i=\left(\begin{smallmatrix}s_i+\sum_a t_a&1\\1&0\end{smallmatrix}\right)$.
To add a row which kills both basic columns, replace $x$ by
$x-z_a/h_a$ in that row. Against $1$, the two contributions each have
moment one. Against $y$, both have moment zero. The same construction
works for a new column based on $y$.

Two extra tests using different slots $a,b$ pair to zero. The four
monomials $xy,xz_b,yz_a,z_a z_b$ all start at degree two, and canceling
each used $h$ leaves that variable absent from the remaining weight.
For extras in different blocks each local mixed pairing is already zero.
Thus all uses so far of the coefficient functional are square-free.

When both extras use $z_a$, the sole term outside this rule is
$(H/h_a)z_a^2/h_a$. Evaluate it **on each atom**. After multiplying by
$t_a$ and setting $u=1/t_a$, its varying factor is $z_a^2/(u+z_a)$.
For $z_a=0$ it is identically zero. For $z_a\ne0$ its denominator is a
unit at $u=0$ and its value there is $z_a$. The resulting polynomial
$(H/h_a)z_a$ is square-free with moment one. The specialized diagonal
matrix is therefore $I_k$ tensored with all $B_j$ for $j\ne i$.
Each determinant $\det B_j=-1$ is a unit in every characteristic.
Specialization commutes with the determinant of this matrix of regular
entries. Hence this diagonal block is invertible over the original
rational function field. A different coordinate can be specialized
for each block, since each conclusion is a polynomial nonvanishing
statement in that same field.

The all-basic family contributes $2^m$ rows. Each of the $d_i-2$ extra
slots in block $i$ contributes $2^{m-1}$. A block with $d_i=2$ contributes
no extras. Including $k$ identity indices gives an invertible matrix of
order $k[2^m+2^{m-1}\sum_i(d_i-2)]$. Its entry formula factors through
one column per original atom, since each atom contributes a single
outer product of its row and column evaluations. This proves the lower
bound for every exact decomposition, including ones originally padded
with zero summands. The three cubic cases give $8,16,20$ respectively.

## Comparison with Lean

The cubic formal proof uses the same pairing and rank argument in
homogeneous coordinates. It avoids choosing affine shears. For hinge
coordinates $(z_0,z_1)$ the weight is $u z_0+z_1$. Zero hinges can occur
only in zero summands and are replaced while preserving the coefficient
equations. The formal basic matrix is
$\left(\begin{smallmatrix}1&u\\u&0\end{smallmatrix}\right)$, invertible for
$u\ne0$. [Local pairing](lean/LocalMoments.lean) · [Zero hinges and ordinary decompositions](lean/ConcreteRanks.lean)

`linear_moment` contracts the eight coordinates of each cubic factor.
`gram_distinct` kills the off-diagonal blocks. For each shared extra,
`gram_extra` extracts $u^2$ times a matrix whose only denominator is the
corresponding hinge weight in each summand. [Coefficient identity](lean/MomentContractions.lean) · [Gram matrix](lean/MomentGram.lean) · [Extra blocks](lean/ExtraBlocks.lean)

`clearedBlock_det_ne_zero` evaluates a denominator-cleared matrix at
$u_i=0$, $u_j=1$ for $j\ne i$, using denominator one for a summand with
$z_1=0$. The specialized matrix is a nonzero scalar multiple of the
remaining basic block. `choose_gram_parameters` obtains one common
regular point over an infinite field, and `atom_count_lower` bounds the
number of rows by the number of summands. The arbitrary-field results
follow by extension to the fraction field of a polynomial ring. The
written calculation above also covers varying degrees and arbitrary
identity size. [Polynomial certificate](lean/MomentCertificate.lean) · [Field extension](lean/FieldExtension.lean)

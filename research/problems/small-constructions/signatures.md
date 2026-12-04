# The Lattice of Terminal Signatures

## A Reproducible Certificate

Label the rows E0,E1,S0,S1 and the columns W0,W1,N0,N1. For input (u,v), delete W_u,N_v, and for the output set O, delete the corresponding rows. The permanent of the remaining rectangular matrix is the sum over all bijections from its columns to its rows. The table below gives all nonzero entries of the signatures over the 64 states.

| Matrix | West | North | Rows deleted | Value |
|---|---:|---:|---|---:|
| diag(0,1,0,1) | 0 | 0 | E0,S0 | 1 |
| diag(1,0,1,0) | 1 | 1 | E1,S1 | 1 |

The sum of the two signatures enforces equality of the inputs while propagating them to the outputs. Setting both coefficients to 2 gives a certificate with scale factor 2.

## The General Lattice

Call a state balanced if exactly two output rows are deleted. For every n, the integer lattice of signatures is the free ℤ-module with basis indexed by the balanced states. In an unbalanced state, no bijection exists. Conversely, for each balanced state, choose a bijection between the columns and rows that remain in that state. The partial permutation matrix with 1s precisely on the graph of this bijection gives the standard basis vector for the chosen state. Thus e=0 for every integer-valued function supported on balanced states, and e=∞ otherwise. For every modulus, including 2 and 4, linear obstructions are supported only on unbalanced coordinates.

## The Single-Gate Obstruction

Let P be the set of terminals and H the set of internal indices. Let m(S,T) be the permanent of the submatrix obtained by deleting the terminal rows indexed by S and the terminal columns indexed by T. Over F₂,

    Σ_{S⊆P} m(S,T)m(P∖S,P∖T) = det(A mod 2) det(A[H,H] mod 2).

The right-hand side is independent of T. Duplicating the internal indices and expanding the determinant by distributing the terminal rows between the two copies yields the left-hand side. Reducing the resulting matrix to block triangular form in characteristic 2 yields the right-hand side. Applied to a table R on binary inputs with propagation, the left-hand side is R(u,v)R(1−u,1−v). For the equality table, this product is 1 at (u,v)=(0,0) and 0 at (0,1). This discrepancy rules out realization by a single gate of any size at any odd scale factor.

The bit position for entry (u,v) of a binary table is 2u+v. All 16 tables have e=0. A table can be realized by a single gate at an odd scale factor if and only if its determinant is 0 modulo 2, or equivalently, if its support is a Cartesian product. Every such Cartesian product can be realized at scale factor 1. Splitting any binary table into its two rows shows that two gates suffice.

| Mask (hexadecimal) | e | Number of gates at scale factor 1 |
|---|---:|---|
| 0 | 0 | Empty sum or 1 gate |
| 1,2,3,4,5,8,A,C,F | 0 | 1 gate |
| 6,7,9,B,D,E | 0 | 2 gates are necessary and sufficient. XOR=6, equality=9, OR=E |

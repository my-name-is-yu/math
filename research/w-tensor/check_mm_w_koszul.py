"""Exact matrix check for the secondary bound R(MM2 ⊗ W) >= 18.

It checks determinants of the specified exact matrices. The ranks of arbitrary decompositions are bounded in METHOD.md.
"""
from itertools import product

from sympy import Matrix, eye, kronecker_product, zeros


def mm_slice(functional):
    # Read from ∑e_(i,j)⊗e_(j,k)⊗e_(k,i), with matrix row (k,i)
    # and matrix column (k,j).
    result = zeros(4)
    for i, j, k in product(range(2), repeat=3):
        result[2 * k + i, 2 * k + j] += functional[i, j]
    assert result == kronecker_product(eye(2), functional)
    return result


I = mm_slice(eye(2))
X = mm_slice(Matrix([[1, 0], [0, -1]]))
Y = mm_slice(Matrix([[0, 1], [1, 0]]))
Z = zeros(4)
koszul = Matrix.vstack(
    Matrix.hstack(-X, I, Z),
    Matrix.hstack(-Y, Z, I),
    Matrix.hstack(Z, -Y, X),
)
commutator = X * Y - Y * X
assert koszul.rank() == 12
assert commutator.det() == 16
print("Koszul exact rank", koszul.rank(), "determinant", koszul.det())
print("commutator determinant", commutator.det())
print("moment-Koszul lower bound", 3 * koszul.rank() // 2)

# Project away the invertible atom I on the first matrix-multiplication
# leg. The three surviving slices are traceless.
A0 = X
A1 = Y
A2 = mm_slice(Matrix([[0, -1], [1, 0]]))
projected = Matrix.vstack(
    Matrix.hstack(-A1, A0, Z),
    Matrix.hstack(-A2, Z, A0),
    Matrix.hstack(Z, -A2, A1),
)
P, Q = A0.inv() * A1, A0.inv() * A2
assert (P * Q - Q * P).det() == 16
assert projected.rank() == 12
print("Projected traceless Koszul exact rank", projected.rank(), "determinant", projected.det())
path_flattening = zeros(8)
for i, j, k in product(range(2), repeat=3):
    left = (j, (k, i))
    right = ((j, k), i)
    row = 4 * left[0] + 2 * left[1][0] + left[1][1]
    col = 4 * right[0][0] + 2 * right[0][1] + right[1]
    path_flattening[row, col] += 1
assert path_flattening == eye(8)
print("Split-path flattening rank", path_flattening.rank())

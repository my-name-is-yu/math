"""Verify one algebraic 21-term table by rational multiplication-matrix traces.

Checks reducedness, ordered support, all 4,096 entries and one exact Gram
matrix for the supplied two sextics. The coefficient arrays in the certificate
are inputs. The checker does not derive weights or prove a family theorem.
"""

import json
from itertools import product
from pathlib import Path

from flint import fmpq_mat


def identity(n):
    return fmpq_mat([[int(i == j) for j in range(n)] for i in range(n)])


def trace(matrix):
    return sum(matrix[i, i] for i in range(matrix.nrows()))


def polynomial(coefficients, x):
    result = fmpq_mat(x.nrows(), x.ncols())
    for coefficient in reversed(coefficients):
        result = result * x + coefficient
    return result


def check():
    certificate = json.loads((Path(__file__).parent / "certificates/cyclic_sextics.json").read_text())
    assert certificate["degree"] == 6 and certificate["rotation_equation"] == "s^3 = 1"
    size = 21
    one = identity(size)
    zero = fmpq_mat(size, size)
    rotation = fmpq_mat(size, size)
    x = fmpq_mat(size, size)
    for j in range(7):
        for i in range(3):
            rotation[3*j+(i+1) % 3, 3*j+i] = 1
            if j < 6:
                x[3*(j+1)+i, 3*j+i] = 1
            else:
                for k, row in enumerate(certificate["sheet_polynomial"][:-1]):
                    for power, value in enumerate(row):
                        x[3*k+(i+power) % 3, 3*j+i] -= value

    def coefficients(rows):
        return [a*one+b*rotation+c*rotation**2 for a, b, c in rows]

    f = coefficients(certificate["sheet_polynomial"])
    assert f[-1] == one and rotation**3 == one and x*rotation == rotation*x
    assert polynomial(f, x) == zero and x.det() != 0
    derivative = polynomial([i*f[i] for i in range(1, len(f))], x)
    # The quotient splits over the three rotations. Invertibility of the
    # derivative makes each degree-seven factor simple. Since x is a unit,
    # the pair (x,y) distinguishes the rotations by y/x.
    assert derivative.det() != 0
    y = rotation*x
    assert y**3 == x**3
    weight = polynomial(coefficients(certificate["weight_numerator"]), x) * (3*derivative).inv()
    assert weight.det() != 0
    target = certificate["input_by_weight"]
    table = [[trace(weight*x**j*y**k) for k in range(7)] for j in range(7)]
    for bits in product(range(2), repeat=12):
        j, k = sum(bits[:6]), sum(bits[6:])
        assert table[j][k] == target[j]*target[k]

    # The minimal apolar equation is z^3, with annihilating row z^2
    # and shift z. Correct z/(1+t*z) modulo z^3 to z-t*z^2.
    left = [x**i*y**j for i in range(3) for j in range(3)]
    right = left.copy()
    gram_weight = weight
    for z, other, parameters in ((x, y, (2, 3)), (y, x, (4, 5))):
        for t in parameters:
            hinge = one+t*z
            ratio = z*hinge.inv()
            gram_weight = gram_weight*hinge
            left.extend((z*ratio-z**2)*other**j for j in range(3))
            right.extend((ratio-z+t*z**2)*other**j for j in range(3))
    gram = fmpq_mat([[trace(gram_weight*a*b) for b in right] for a in left])
    sizes = (9, 3, 3, 3, 3)
    block = [i for i, n in enumerate(sizes) for _ in range(n)]
    assert all(gram[i,j] == 0 for i in range(size) for j in range(size) if block[i] != block[j])
    start = 0
    for n in sizes:
        assert fmpq_mat([[gram[i,j] for j in range(start,start+n)] for i in range(start,start+n)]).rank() == n
        start += n
    print("21 distinct ordered nodes, 4096 entries, Gram block ranks (9,3,3,3,3).")


if __name__ == "__main__":
    check()

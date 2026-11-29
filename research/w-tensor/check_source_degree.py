"""Check source-pencil degree boundaries by exact bordered determinants over Q.

The finite checks cover each monomial of the specified pencils, the first
surviving coefficient at the upper corner, and the apolar equations derived
from their input coefficients. BinaryDegree.lean proves the universal bound.
"""
from itertools import product
from math import prod

from sympy import Matrix, Poly, QQ, Rational, eye, kronecker_product, symbols, zeros
from sympy.polys.matrices import DomainMatrix

z, t = symbols("z t")


def source_block(g, q, delta):
    g, q = (Poly(p, z, domain=QQ) for p in (g, q))
    n = g.degree() - 1
    degree = 2 * n + delta
    reciprocal = q.invert(g)
    moments = [(Poly(z**j, z, domain=QQ) * reciprocal).rem(g).nth(n)
               for j in range(degree + 1)]
    hankel = Matrix(n + 1, n + 1, lambda i, j: moments[i + j])
    unit = eye(n + 1)[:, n]
    assert hankel * Matrix([q.nth(i) for i in range(n + 1)]) == unit
    assert hankel.det() != 0 and q.nth(0) != 0
    for j in range(degree - g.degree() + 1):
        assert sum(g.nth(i) * moments[i+j] for i in range(n+2)) == 0
    shift = Matrix(n + 1, n + 1, lambda i, j:
                   (t*q.nth(i)-g.nth(i)) if j == n else int(i == j+1))
    powers = [shift**j for j in range(degree + 1)]
    return n, delta, moments, powers


def poly_det(matrix):
    domain_matrix = DomainMatrix.from_Matrix(matrix)
    return Poly(domain_matrix.domain.to_sympy(domain_matrix.det()), t, domain=QQ)


def check(name, data):
    blocks = [source_block(*block) for block in data]
    dims = [n+1 for n, _, _, _ in blocks]
    corner = tuple(2*n+delta for n, delta, _, _ in blocks)
    size = prod(dims)
    expected = size + sum(delta*(size//(n+1)) for n, delta, _, _ in blocks)
    epsilon = 3
    pole = kronecker_product(*(p[delta] for _, delta, _, p in blocks))
    cut = eye(size) - epsilon*t*pole
    den = poly_det(cut)
    assert den.degree() == expected and den.nth(0) == 1
    row = kronecker_product(*(Matrix([m[:n+1]]) for n, _, m, _ in blocks))
    largest = -1
    for j in product(*(range(d+1) for d in corner)):
        column = kronecker_product(*(p[k][:, 0] for k, (_, _, _, p) in zip(j, blocks)))
        # The last Schur complement is minus the observed scalar response.
        numerator = -poly_det(cut.row_join(column).col_join(row.row_join(zeros(1))))
        assert numerator.degree() < expected
        assert numerator.nth(0) == prod(m[k] for k, (_, _, m, _) in zip(j, blocks))
        largest = max(largest, numerator.degree())
        if j == corner:
            middle_moment = prod(m[2*n] for n, _, m, _ in blocks)
            assert numerator.nth(expected-1) == -den.LC()*middle_moment/epsilon
    print(f"{name}: {prod(d+1 for d in corner)} monomials, "
          f"determinant degree {expected}, largest numerator degree {largest}")


if __name__ == "__main__":
    repeated = ((z-1)**2, z+1, 1)
    check("repeated cubic pencil twice", [repeated, repeated])
    check("zero top-corner coefficient", [(z*z, 1, 1)])
    check("mixed-root quintic and cubic", [((z-1)**2*(z+1), z+3, 1), repeated])
    quartic = (z*z-1, 2*z+3, 2)
    check("squarefree quartic", [quartic])
    _, _, entries, _ = source_block(*quartic)
    two_powers = [(Rational(1, 10), 1), (Rational(-1, 2), -1)]
    for bits in product((0, 1), repeat=4):
        assert sum(w*prod(node**b for b in bits) for w, node in two_powers) == entries[sum(bits)]
    check("single-coordinate degree-one input", [(z-1, Rational(1), 1)])

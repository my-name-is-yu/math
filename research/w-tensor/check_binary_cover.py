"""Check projected fiber degrees for two rational polynomial cover examples.

Computes the multiplication determinant over Q[t] and independently eliminates
both point coordinates by univariate resultants. Multiplicities are retained.
These examples alone do not certify quadrature weights or a tensor rank.
"""

from math import prod

from sympy import Matrix, Poly, QQ, eye, kronecker_product, resultant, symbols


def multiplication(g, q, L, z, t):
    p = Poly(g-t*q, z)
    size = p.degree()
    assert p.LC() == 1
    companion = Matrix(size, size, lambda i, j: (
        -p.nth(i) if j == size-1 else int(i == j+1)))
    value = Matrix.zeros(size)
    for coeff in Poly(L, z).all_coeffs():
        value = value*companion + coeff*eye(size)
    return value, companion


def check_pair(repeated):
    x, y, t = symbols("x y t")
    data = [((x-1)**2, 1+x, x+2, 1)]
    if repeated:
        data.append(tuple(p.subs(x, y) for p in data[0][:3]) + (1,))
    else:
        data.append(((y-2)**2*(y+1), 2-3*y+y**2, y**2+3*y+1, 2))
    matrices = [multiplication(g, q, L, z, t) for (g, q, L, _), z in zip(data, (x, y))]
    T = kronecker_product(*(pair[0] for pair in matrices))
    S = kronecker_product(*(pair[1]**d[3] for pair, d in zip(matrices, data)))
    norm = Poly((T - 3*t*S).det(method="domain-ge"), t, domain=QQ)
    (g, q, L, k), (h, p, A, j) = data
    equations = [g-t*q, h-t*p]
    eliminated = resultant(equations[0], L*A-3*t*x**k*y**j, x)
    eliminated = Poly(resultant(equations[1], eliminated, y), t, domain=QQ)
    assert norm == eliminated
    c = [pair[1].rows for pair in matrices]
    expected = prod(c) + k*c[1] + j*c[0]
    assert norm.degree() == expected
    distinct = norm.sqf_part().degree()
    if repeated:
        assert distinct < expected
    else:
        assert distinct == expected
    print(f"Degrees {c}, excesses {(k, j)}, determinant degree {expected}, {distinct} distinct base values.")


def check_double_point():
    # z=1+t and L=3z-4 have no base point with t*z. At epsilon=1 the
    # fiber has a single geometric point of length two.
    z, t = symbols("z t")
    g, q, L = z-1, 1, 3*z-4
    value, coord = multiplication(g, q, L, z, t)
    critical = Poly((value-t*coord).det(), t, domain=QQ)
    assert critical == Poly(-(t-1)**2, t, domain=QQ)
    assert Poly((value-2*t*coord).det(), t, domain=QQ).sqf_part().degree() == 2
    assert Poly((L-t*z).subs(t, z-1), z, domain=QQ) == Poly(-(z-2)**2, z, domain=QQ)
    print("One pencil, length 2: one double point at epsilon=1 and two simple points at epsilon=2.")


if __name__ == "__main__":
    check_double_point()
    for repeat in (False, True):
        check_pair(repeat)

"""Check the polynomial matrix construction on two rational binary forms.

Checks a constant moment row, proper transfer functions, source moments at
zero, a common 11-node decomposition, and the Gram lower-bound control for
the supplied eight-mode point. It does not certify the general rank formula.
"""
import json
from itertools import product
from pathlib import Path

from sympy import Matrix, Poly, QQ, Rational, cancel, eye, kronecker_product, symbols
from sympy.polys.matrices import DomainMatrix


def block(g, q, ell, z, t):
    g = Poly(g, z, domain=QQ)
    n = g.degree() - 1
    delta = Poly(ell, z).degree()
    gexpr = g.as_expr()
    pencil = Poly(gexpr - t * q, z)
    shift = Matrix(n + 1, n + 1, lambda i, j:
                   -pencil.nth(i) if j == n else int(i == j + 1))
    ell_matrix = sum((coeff * shift**power[0]
                      for power, coeff in Poly(ell, z).terms()), 0 * shift)
    inv = Poly(q * ell, z, domain=QQ).invert(g)
    def moment(p):
        return (Poly(p, z, domain=QQ) * inv).rem(g).nth(n)
    row = Matrix([[moment(ell * z**j) for j in range(n + 1)]])
    powers = [shift**j for j in range(2*n + delta + 1)]
    for j in range(2*n + 1):
        assert cancel((row * powers[j])[0, 0] - moment(ell*z**j)) == 0
    return row, ell_matrix, powers, [moment(z**j) for j in range(len(powers))]


def check():
    x, y, t = symbols("x y t")
    # Mixed double and simple roots in the quintic minimal relation.
    a, l1, xs, m1 = block((x-1)**2*(x+1), x+3, x-2, x, t)
    b, l2, ys, m2 = block(y**2, y+1, y+2, y, t)
    row = kronecker_product(a, b)
    cut = kronecker_product(l1, l2) - 3*t*kronecker_product(xs[1], ys[1])
    dm = DomainMatrix.from_Matrix(cut)
    den = Poly(dm.domain.to_sympy(dm.det()), t, domain=QQ)
    assert den.degree() == 11 and den.gcd(den.diff()).degree() == 0 and den.eval(0) != 0
    numerator, common = dm.inv_den()
    scale = cancel(den.as_expr()/dm.domain.to_sympy(common))
    adjrow = (row * numerator.to_Matrix() * scale).applyfunc(cancel)
    # At a simple determinant root, a nonzero adjugate row evaluates
    # multiplication by each coordinate at its unique joint eigenvalue.
    n0 = Poly(adjrow[0, 0], t, domain=QQ)
    inv0 = n0.invert(den)
    zx = (Poly((adjrow*kronecker_product(xs[1],ys[0]))[0,0],t,domain=QQ)*inv0).rem(den)
    zy = (Poly((adjrow*kronecker_product(xs[0],ys[1]))[0,0],t,domain=QQ)*inv0).rem(den)
    parameter = Poly(t, t, domain=QQ)
    weight = (-n0*(parameter*den.diff()).invert(den)).rem(den)
    source = Path(__file__).parent / "certificates/binary_response.json"
    table = json.loads(source.read_text())
    assert table["field"] == "Q" and table["parameter"] == "t" and table["modes"] == [5, 3]

    def read_polynomial(key):
        return Poly.from_list([Rational(c) for c in reversed(table[key])], t, domain=QQ)

    assert den.monic() == read_polynomial("monic_equation")
    assert zx == read_polynomial("first_coordinate")
    assert zy == read_polynomial("second_coordinate")
    assert weight == read_polynomial("common_weight")
    assert m1 == [Rational(c) for c in table["first_input"]]
    assert m2 == [Rational(c) for c in table["second_input"]]
    # Replay the coefficient table in its own field product, independently
    # of the pencil inversions that derived it above.
    denominator_at_zero = den.eval(0)
    den = read_polynomial("monic_equation")
    zx = read_polynomial("first_coordinate")
    zy = read_polynomial("second_coordinate")
    weight = read_polynomial("common_weight")
    assert weight.gcd(den).degree()==0
    assert ((zx-1)**2*(zx+1)-parameter*(zx+3)).rem(den).is_zero
    assert (zy**2-parameter*(zy+1)).rem(den).is_zero
    assert ((zx-2)*(zy+2)-3*parameter*zx*zy).rem(den).is_zero
    trace_matrix = Matrix(11,11,lambda i,j: -den.nth(i)/den.LC() if j==10 else int(i==j+1))
    traces = [(trace_matrix**j).trace() for j in range(11)]
    def trace(poly):
        r = poly.rem(den)
        return sum(r.nth(j)*v for j,v in enumerate(traces))
    moments = {}
    for i, xi in enumerate(xs):
        for j, yj in enumerate(ys):
            p = Poly((adjrow*kronecker_product(xi,yj))[0,0],t,domain=QQ)
            assert p.degree() < den.degree()
            assert p.eval(0) / denominator_at_zero == m1[i] * m2[j]
            assert (p-n0*zx**i*zy**j).rem(den).is_zero
            moments[i,j] = trace(weight*zx**i*zy**j)
    for bits in product((0,1),repeat=8):
        i,j = sum(bits[:5]),sum(bits[5:])
        assert moments[i,j] == m1[i]*m2[j]

    # Build the two corrected hinge tests in the quotient, with repeated
    # roots 1 and 0 respectively. Remove the degree < c remainder on the right.
    one = Poly(1,t,domain=QQ)
    basic = [(zx**i*zy**j).rem(den) for i in range(3) for j in range(2)]
    left, right = basic.copy(), basic.copy()
    gram_weight = weight
    for node, symbol, local, root, others, slope in (
            (zx,x,(x-1)**2*(x+1),1,[one,zy],4),
            (zy,y,y**2,0,[one,zx,zx**2],5)):
        h = one+slope*(node-root)
        rat = ((node-root)*h.invert(den)).rem(den)
        g = Poly(local,symbol,domain=QQ)
        right_mod = (Poly(symbol-root,symbol,domain=QQ)
                     *Poly(1+slope*(symbol-root),symbol,domain=QQ).invert(g)).rem(g)
        def at_node(poly):
            return sum((c*node**k[0] for k,c in poly.terms()),0*one).rem(den)
        # A polynomial dual to the derivative at the chosen multiple root.
        # In the pairing with the basic right tests, remove the remainder.
        lpoly = g.exquo(Poly(symbol-root,symbol,domain=QQ))
        raw = at_node(lpoly)*rat
        remainder = (lpoly*right_mod).rem(g)
        left.extend(((raw-at_node(remainder))*o).rem(den) for o in others)
        right.extend(((rat-at_node(right_mod))*o).rem(den) for o in others)
        gram_weight = (gram_weight*h).rem(den)
    gram = Matrix([[trace((gram_weight*u*v).rem(den)) for v in right] for u in left])
    groups = [0]*6+[1]*2+[2]*3
    assert all(gram[i,j]==0 for i in range(11) for j in range(11) if groups[i]!=groups[j])
    assert [gram[:6,:6].rank(),gram[6:8,6:8].rank(),gram[8:,8:].rank()]==[6,2,3]
    print("11 distinct nodes; 24 proper fractions; 256 entries; Gram block ranks (6,2,3).")


if __name__ == "__main__":
    check()

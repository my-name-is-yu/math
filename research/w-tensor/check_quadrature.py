"""Verify an affine, root-indexed quadrature table over Q by exact reduction.

For a supplied list of equations, node coordinates, and a separating linear
form, check the equations, simplicity and number of tuples, Jacobian weights,
and all tensor entries by permutation classes. The input supplies charts.
Existence of such charts or of a good parameter for all forms is a written proof.
"""

from itertools import product
from math import prod

from sympy import Poly, QQ, resultant, symbols


def verify_table(blocks, epsilon, charts, separator):
    """Each block contains (c, delta, g, q, L, K) in the variable x.
    Each chart contains (E(u), [(numerator(u), denominator(u)), ...]).
    The weights are derived from the defining equations.
    """
    x, u, y = symbols("x u y")
    def poly(f, var):
        return Poly(f, var, domain=QQ)

    targets = []
    for c, delta, g, q, L, K in blocks:
        assert poly(g,x).degree() == c
        assert poly(q,x).degree() <= c and max(poly(L,x).degree(), poly(K,x).degree()) <= delta
        G = poly(g,x)
        h_inv = poly(q*L,x).invert(G)
        targets.append([((poly(x**j,x)*h_inv) % G).nth(c-1)/G.LC()
                        for j in range(2*c+delta-1)])
    weights = list(product(*(range(len(row)) for row in targets)))
    moments = dict.fromkeys(weights, 0)
    image = poly(1,y)
    count = 0
    for equation, coords in charts:
        E = poly(equation,u).monic()
        assert E.degree() > 0 and E.gcd(E.diff()).degree() == 0
        one = poly(1,u)
        def div(a,b):
            return (a*b.invert(E)) % E
        def mul(seq):
            result = one
            for f in seq:
                result = (result*f) % E
            return result
        def at(f,z):
            value = poly(0,u)
            for coeff in poly(f,x).all_coeffs():
                value = (value*z + coeff) % E
            return value

        z = [div(poly(a,u),poly(b,u)) for a,b in coords]
        assert len(z) == len(blocks) == len(separator)
        g, q, L, K = ([at(block[j],node) for block,node in zip(blocks,z)] for j in range(2,6))
        t = div(g[0],q[0])
        assert all((a-t*b) % E == 0 for a,b in zip(g,q))
        assert (mul(L)-epsilon*t*mul(K)) % E == 0
        deriv = [[at(poly(f,x).diff().as_expr(),node) for f in block[2:]]
                 for block,node in zip(blocks,z)]
        slopes = [(dg-t*dq) % E for dg,dq,_,_ in deriv]
        total = -epsilon*mul(K)
        for i,(_,_,dL,dK) in enumerate(deriv):
            partial = dL*mul(L[:i]+L[i+1:])-epsilon*t*dK*mul(K[:i]+K[i+1:])
            total += partial*div(q[i],slopes[i])
        w = div(-one,mul([t,total,*q,*slopes]))
        projected = sum((a*b for a,b in zip(separator,z)),poly(0,u))
        image *= poly(resultant(E.as_expr(),y-projected.as_expr(),u),y)
        count += E.degree()
        # Trace in a simple monic quotient equals the top coefficient of E' f mod E.
        powers = []
        for node, row in zip(z,targets):
            powers_row = [one]
            for _ in row[1:]:
                powers_row.append(mul([powers_row[-1],node]))
            powers.append(powers_row)
        weighted = mul([w,E.diff()])
        for j in weights:
            moments[j] += mul([weighted,*(p[k] for p,k in zip(powers,j))]).nth(E.degree()-1)
    basic = prod(b[0] for b in blocks)
    assert count == basic + sum(d * (basic//c) for c,d,*_ in blocks)
    assert image.degree() == count and image.gcd(image.diff()).degree() == 0
    for j,value in moments.items():
        assert value == prod(row[k] for row,k in zip(targets,j))
    print(f"{len(blocks)} blocks, epsilon={epsilon}, {count} distinct tuples, "
          f"{len(moments)} moment classes verified.")


if __name__ == "__main__":
    x, u = symbols("x u")
    # The three identical cubic covers have simultaneous ramification.
    blocks = [(2,1,x*x,1,1,x-a) for a in (2,3,5)]
    charts = []
    for a,b in product((1,-1),repeat=2):
        coords = [u,a*u,b*u]
        E = 1-2*u*u*prod(z-v for z,v in zip(coords,(2,3,5)))
        charts.append((E,[(z,1) for z in coords]))
    verify_table(blocks,2,charts,[1,4,16])

    # Two identical octics with two double minimal roots and shared q,L roots.
    block = (4,2,(x*x-1)**2,(x*x+1)**2,x*x+1,(x-2)**2)
    for epsilon in (2,3):
        charts = []
        for sign,reciprocal in product((1,-1),(False,True)):
            a,b = (sign,u) if reciprocal else (sign*u,1)
            E = (u*u+1)**3*(a*a+b*b)-epsilon*(u*u-1)**2*(u-2)**2*(a-2*b)**2
            charts.append((E,[(u,1),(a,b)]))
        verify_table([block,block],epsilon,charts,[1,3])

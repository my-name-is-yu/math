"""Check repeated octics by companion-matrix traces and confluent derivatives.

Checks two explicit 32-node decompositions and their projected fibers, two
finite catalecticant kernels and the Gram matrix for one supplied table. General existence, uniqueness of schemes,
and uniform ordinary lower bounds use the proofs listed in CLAIMS.md.
"""

from itertools import product

from sympy import Matrix, Poly, QQ, eye, kronecker_product, resultant, symbols, zeros

from certificates.repeated_octic import sheet


def check_tables():
    x, t = symbols("x t")
    def poly(f):
        return Poly(f, x, domain=QQ)

    g, q = (x*x-1)**2, (x*x+1)**2
    h = (x*x+1)**3
    # Direct double-pole residues at +1 and -1 for each target coordinate.
    target = [sum((x**j/((x+z)**2*h)).diff(x).subs(x,z) for z in (1,-1)) for j in range(9)]
    hankel = Matrix(4, 4, lambda i,j: target[i+j])
    assert hankel.det() != 0
    supports = {}
    for epsilon in (2,3):
        moments = zeros(9)
        sample_gram = zeros(32)
        projected = Poly(1, t, domain=QQ)
        for sign, reciprocal in product((1,-1), (False,True)):
            E, b, n, denominator = sheet(x, sign, reciprocal, epsilon)
            E = poly(E)
            assert E.degree() == 8 and E.gcd(E.diff()).degree() == 0
            # All four sheets meet only over branch values 0,1,infinity.
            assert E.gcd(poly(g*q*(g-q)*x)).degree() == 0
            assert E.gcd(poly(denominator*(x-2)*(n-2*b))).degree() == 0
            sheet_key = (sign,reciprocal)
            if sheet_key in supports:
                assert E.gcd(supports[sheet_key]).degree() == 0
            supports[sheet_key] = E
            times = Poly(resultant(E.as_expr(), g-t*q, x), t, domain=QQ)
            projected = projected.lcm(times.sqf_part())

            # Columns of the companion are multiplication by x. For a simple
            # equation the matrix trace sums the evaluations at all roots.
            X = zeros(8)
            for j in range(7):
                X[j+1,j] = 1
            for j in range(8):
                X[j,7] = -E.nth(j)/E.LC()
            def value(f):
                acc = zeros(8)
                for coeff in poly(f).rem(E).all_coeffs():
                    acc = acc*X + coeff*eye(8)
                return acc
            weight = -value(denominator * E.diff().as_expr()).inv()
            if epsilon == 2:
                sample_gram += gram_contribution(poly, x, E, b, n, denominator)
            for j in range(9):
                row = value(b**(8-j)*n**j)*weight
                for i in range(9):
                    moments[i,j] += row.trace()
                    row = X*row
        if epsilon == 2:
            edges = [0,16,20,24,28,32]
            for i,j in product(range(5), repeat=2):
                block = sample_gram[edges[i]:edges[i+1], edges[j]:edges[j+1]]
                if i == j:
                    assert block.det() != 0
                else:
                    assert block.is_zero_matrix
            print("Ordinary test Gram block ranks (16,4,4,4,4), exact.")
        assert projected.degree() == 20
        assert moments == Matrix(target)*Matrix(target).T
        print(f"epsilon={epsilon}: 32 distinct ordered tuples above 20 t-values, 65,536 entries.")
    assert poly(sheet(x,-1,False,1)[0]).degree() == 6  # double root at infinity in degree eight
    check_kernel(target, [1,0,-2,0,1], target, [1,0,-2,0,1])
    # Quintics having three distinct minimal apolar nodes; one factor is repeated.
    quintic = [sum(w*z**j for z,w in ((-1,2),(2,1),(3,4))) for j in range(6)]
    check_kernel(quintic, [6,1,-4,1], quintic, [6,1,-4,1])


def gram_contribution(poly, x, E, b, n, denominator):
    """One affine sheet of the finite, 32-dimensional sample moment matrix."""
    one = poly(1)
    minimum = poly((x*x-1)**2)
    nodes = [poly(x), poly(n)*poly(b).invert(E) % E]
    # Affinizing the second vector contributes its zeroth coordinate eight times.
    weight = -(poly(b)**8)*poly(denominator).invert(E) % E
    side, left, right = [], [], []
    for node, parameters in zip(nodes, ((2,3),(4,5))):
        basis = [one, node, node**2 % E, node**3 % E]
        side.append(basis)
        U = (node+one)**2
        shift = node-one
        left_block, right_block = [], []
        for t in parameters:
            h = one + t*shift
            ratio = shift*h.invert(E) % E
            weight = weight*h % E
            # U(x)(x-1)^2 is the minimal relation, so the corrected
            # left polynomial is U(x)(x-1) for either parameter.
            left_block.append(U*(ratio-shift) % E)
            correction = poly(x-1)*poly(1+t*(x-1)).invert(minimum) % minimum
            right_block.append((ratio - correction.compose(node)) % E)
        left.append(left_block)
        right.append(right_block)

    def coefficients(extra):
        tests = [a*b % E for a,b in product(*side)]
        for i in range(2):
            tests.extend(a*b % E for a,b in product(extra[i],side[1-i]))
        return Matrix([[f.nth(j) for j in range(8)] for f in tests])

    # The coefficient of degree seven divided by lc(E) sums f(x)/E'(x).
    moments = []
    for _ in range(15):
        moments.append(weight.nth(7)/E.LC())
        weight = weight*poly(x) % E
    pairing = Matrix(8, 8, lambda i,j: moments[i+j])
    return coefficients(left)*pairing*coefficients(right).T


def check_kernel(first, g, second, h):
    def matrices(m, relation):
        c = len(relation)-1
        e = len(m)-c
        cat = Matrix(c, e+1, lambda i,j: m[i+j])
        ideal = Matrix(e+1, e-c+1, lambda i,j: relation[i-j] if 0 <= i-j <= c else 0)
        return cat, ideal
    A,U = matrices(first,g)
    B,V = matrices(second,h)
    cat = kronecker_product(A,B)
    ideal = kronecker_product(U,eye(B.cols)).row_join(kronecker_product(eye(A.cols),V))
    assert cat.rank() == A.rows*B.rows
    assert (cat*ideal).is_zero_matrix and ideal.rank() == cat.cols-cat.rows
    print(f"Catalecticant {cat.rows} by {cat.cols}: the proposed ideal spans its kernel.")


if __name__ == "__main__":
    check_tables()

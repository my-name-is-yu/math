"""Verify root-indexed upper decompositions and exact sample Gram matrices.

The octic two-double-root identities and the discriminant coefficient are
polynomial checks in all parameters. The triple-root examples use rational
quotient algebras. Uniform lower bounds and the general residue theorem are
proved in writing in BINARY_FORMS.md and BINARY_EQUALITY.md.
"""

from itertools import product
from math import prod

from flint import fmpz_mpoly_ctx
from sympy import Matrix, Poly, QQ, symbols

from certificates.binary_residue import mixed_octic_pair, triple_root, two_double_roots


def check_octic_family():
    ring = fmpz_mpoly_ctx.get(("x", "k", "a", "b"), ordering="lex")
    x, k, a, b = ring.gens()
    table = two_double_roots(x, a, b, middle=k)
    E = table.equation
    assert E.degrees()[0] == 16 and E.leading_coefficient() == -1
    assert table.vectors[0] == (1, x) and table.power == 2
    A, B = table.vectors[1]
    assert B == table.denominator

    # Short Bezout witness for the denominator, checked in the quotient.
    truncated = sum((1 - B)**j for j in range(6)) % x**6
    inv_B = truncated + ((E + x**6) // B) * ((1 - truncated*B) // x**6)
    assert B*inv_B % E == 1
    for cubic_weight in range(4):
        row = (table.numerator*inv_B**2 * A**(3-cubic_weight) * B**cubic_weight) % E
        for j, target in enumerate((a, 1, 0, 0, 0, 0, 0, 1, b)):
            # Lagrange interpolation gives sum p(root)/E'(root).
            top = (row - row % x**15) // x**15
            assert top == (-target if cubic_weight == 1 else 0), (j, cubic_weight)
            row = row*x % E
    disc = E.discriminant("x")
    assert disc.degrees()[1] == 26
    leading = {e: n for e, n in disc.terms() if e[1] == 26}
    assert leading == {(0, 26, 0, 0): -404373897216}
    print("Two-parameter octics: 16 terms, 36 symbolic weight classes (2,048 entries).")
    print("All complex a,b are covered by k=0,...,26; constant discriminant lead verified.")


class SimpleRoots:
    """Polynomial arithmetic shared by all nodes of one square-free rational equation."""

    def __init__(self, variable, table):
        self.variable = variable
        self.equation = self.poly(table.equation)
        assert self.equation.gcd(self.equation.diff()).degree() == 0
        inverse = self.poly(table.denominator).invert(self.equation)
        numerator = self.poly(table.numerator)
        assert numerator.gcd(self.equation).degree() == 0
        self.weight = numerator*inverse**table.power % self.equation
        self.vectors = [tuple(self.poly(v) for v in pair) for pair in table.vectors]
        for left, right in self.vectors:
            assert left.gcd(right).gcd(self.equation).degree() == 0

    def poly(self, expression):
        return Poly(expression, self.variable, domain=QQ)

    def residue(self, reduced):
        return reduced.nth(self.equation.degree()-1) / self.equation.LC()

    def moments(self, degrees):
        powers = [[left**(d-j)*right**j % self.equation for j in range(d+1)]
                  for (left, right), d in zip(self.vectors, degrees, strict=True)]
        return {indices: self.residue(self.weight*prod(powers[i][j] for i,j in enumerate(indices))
                                      % self.equation)
                for indices in product(*(range(d+1) for d in degrees))}


def check_triple_examples(x):
    for cubics, expected_length in ((1, 17), (2, 40)):
        branches = [SimpleRoots(x, tab) for tab in triple_root(x, cubics)]
        assert sum(b.equation.degree() for b in branches) == expected_length
        degrees = (8,) + (3,)*cubics
        moments = [b.moments(degrees) for b in branches]
        octic = (-1, -1, 1, 0, 0, 0, 0, 0, 0)
        for index in moments[0]:
            want = octic[index[0]] if all(k == 1 for k in index[1:]) else 0
            assert sum(m[index] for m in moments) == want
        print(f"Triple-root octic times {cubics} cubic(s): {expected_length} terms, "
              f"{2**sum(degrees):,} entries exact.")


def check_gram(branch, blocks):
    # Each tuple specifies basic dimension, parameters for the individual
    # hinges, and the left pivot. Project the raw right extras after pairing.
    E = branch.equation
    basic = []
    left_extras = []
    right_extras = []
    weight = branch.weight
    for (a,b), (c, parameters, pivot) in zip(branch.vectors, blocks, strict=True):
        basis = [a**(c-1-j)*b**j % E for j in range(c)]
        basic.append(basis)
        hinges = [a+t*b for t in parameters]
        ratios = [b*h.invert(E) % E for h in hinges]
        weight = weight*prod(hinges) % E
        left_extras.append([(basis[pivot+1] - basis[pivot]*z) % E for z in ratios])
        right_extras.append([(basis[1] - basis[0]*z) % E for z in ratios])

    def tests(extras):
        values = [prod(f) % E for f in product(*basic)]
        for i, family in enumerate(extras):
            for extra in family:
                factors = list(basic)
                factors[i] = [extra]
                values.extend(prod(f) % E for f in product(*factors))
        return values

    rows, cols = tests(left_extras), tests(right_extras)
    # Multiplication of quotient representatives pairs monomials by total
    # degree. Build that Hankel matrix once for all pairs of tests.
    degree = E.degree()
    X = branch.poly(branch.variable)
    moments = []
    for _ in range(2*degree-1):
        moments.append(branch.residue(weight))
        weight = weight*X % E
    pairing = Matrix(degree, degree, lambda i,j: moments[i+j])
    def coefficients(values):
        return Matrix([[p.nth(j) for j in range(degree)] for p in values])

    gram = coefficients(rows)*pairing*coefficients(cols).T
    n = prod(len(basis) for basis in basic)
    assert gram[n:, :n].is_zero_matrix
    gram[:, n:] -= gram[:, :n] * gram[:n, :n].inv() * gram[:n, n:]
    sizes = [n] + [n//c for c,parameters,_ in blocks for _ in parameters]
    groups = [i for i,s in enumerate(sizes) for _ in range(s)]
    assert all(gram[i,j] == 0 for i,j in product(range(len(rows)),repeat=2)
               if groups[i] != groups[j])
    first = 0
    for size in sizes:
        assert gram[first:first+size, first:first+size].det() != 0
        first += size
    print(f"Exact sample Gram block ranks {tuple(sizes)}.")


if __name__ == "__main__":
    check_octic_family()
    x = symbols("x")
    check_triple_examples(x)
    cubic = (2, (7,), 0)
    double = (4, (4,5), 0)
    triple = (3, (2,3,4,5), 1)
    check_gram(SimpleRoots(x, two_double_roots(x, 2, 3)), (double, cubic))
    check_gram(SimpleRoots(x, triple_root(x, 1)[0]), (triple, cubic))

    pair = SimpleRoots(x, mixed_octic_pair(x))
    assert pair.equation.degree() == 34
    left = (2,1,0,0,0,0,0,1,3)
    right = (1,-1,1,0,0,0,0,0,0)
    assert all(value == left[i]*right[j] for (i,j),value in pair.moments((8,8)).items())
    print("Two octics of different multiplicity types: 34 terms, 65,536 entries exact.")
    check_gram(pair, (double, triple))

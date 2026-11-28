"""Check the septic and octic products with W in exact number fields.

The supplied coefficients and the Gram blocks at chosen parameters are
checked. The uniform lower bound is in BINARY_FORMS.md.
"""

from fractions import Fraction
from itertools import product
from json import loads
from pathlib import Path

from sympy import I, sqrt
from sympy.polys.domains import QQ
from sympy.polys.matrices import DomainMatrix


def read_terms(path, name, basis_names, basis_expr, field):
    table = loads(path.read_text())
    assert table["target"] == f"{name}_two_double_roots_times_cubic"
    assert table["field_basis"] == basis_names
    assert table["columns"] == ["weight", f"{name}_e0", f"{name}_e1", "cubic_e0", "cubic_e1"]
    basis = tuple(field.convert(x) for x in basis_expr)

    def scalar(raw):
        if isinstance(raw, str):
            return field(Fraction(raw))
        assert len(raw) == len(basis)
        return sum((field(Fraction(c)) * v for c, v in zip(raw, basis)), field.zero)

    return [tuple(map(scalar, row)) for row in table["terms"]]


def check_components(terms, field, degree, length):
    assert len(terms) == length
    assert all(w and (a or b) and (c or d) for w, a, b, c, d in terms)
    moments = {
        (j, k): sum((w * a**(degree-j) * b**j * c**(3-k) * d**k for w, a, b, c, d in terms), field.zero)
        for j, k in product(range(degree+1), range(4))
    }
    for bits in product(range(2), repeat=degree+3):
        j, k = sum(bits[:degree]), sum(bits[degree:])
        assert moments[j, k] == field(int(j in (1, degree-1) and k == 1))
    print(f"Degree {degree} times cubic: {length} terms, all {2**(degree+3)} coefficients exact")


def check_gram(terms, field, parameters):
    # The two-dimensional low-weight block in the grouped basic matrix is
    # [[sum(parameters),1],[1,0]]. Its single-hinge moment at (0,0) is one.
    sizes = (8,) + (2,) * len(parameters) + (4,)
    size = sum(sizes)
    gram = [[field.zero for _ in range(size)] for _ in range(size)]
    for w, a, b, c, d in terms:
        hinge = [a + t*b for t in parameters]
        h_w = c + 5*d
        assert all(hinge) and h_w
        left = tuple(a**(3-j)*b**j for j in range(4))
        right = (c, d)
        extra_f = [left[1] - b/h*left[0] for h in hinge]
        extra_w = d - d/h_w*c
        tests = ([x*y for x,y in product(left,right)] +
                 [x*y for x,y in product(extra_f,right)] + [x*extra_w for x in left])
        weighted = w * h_w
        for h in hinge:
            weighted *= h
        for i, j in product(range(size), repeat=2):
            gram[i][j] += weighted*tests[i]*tests[j]
    groups = [g for g, n in enumerate(sizes) for _ in range(n)]
    assert all(not gram[i][j] for i, j in product(range(size), repeat=2) if groups[i] != groups[j])
    start = 0
    for n in sizes:
        end = start + n
        block = [row[start:end] for row in gram[start:end]]
        assert DomainMatrix(block, (n, n), field).det()
        start = end
    print(f"Exact Gram block ranks {sizes}")


if __name__ == "__main__":
    data = Path(__file__).with_name("certificates")
    septic = QQ.algebraic_field(I, sqrt(2), sqrt(3), sqrt(5))
    terms = read_terms(data / "binary_septic_upper.json", "septic",
        ["1", "i", "sqrt(2)", "sqrt(3)", "i*sqrt(3)", "sqrt(5)"],
        [1, I, sqrt(2), sqrt(3), I * sqrt(3), sqrt(5)], septic)
    check_components(terms, septic, degree=7, length=14)
    check_gram(terms, septic, (3,))

    octic = QQ.algebraic_field(I * sqrt(3))
    terms = read_terms(data / "binary_octic_upper.json", "octic",
        ["1", "i*sqrt(3)"], [1, I * sqrt(3)], octic)
    check_components(terms, octic, degree=8, length=18)
    check_gram(terms, octic, (2, 3))

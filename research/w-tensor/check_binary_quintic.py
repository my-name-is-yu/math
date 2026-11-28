"""Check two 11-term binary-quintic coefficient tables over exact number fields.

The checks reconstruct the tensors and evaluate their Gram matrices at fixed
parameters. The universal lower bounds appear in BINARY_QUINTICS.md.
"""

from fractions import Fraction
from itertools import product
from json import loads
from math import prod
from pathlib import Path

from sympy import I, sqrt
from sympy.polys.domains import QQ
from sympy.polys.matrices import DomainMatrix

def read_certificate(path, target, field, basis_names, basis_expressions):
    table = loads(path.read_text())
    assert table["target"] == target
    assert table["field_basis"] == basis_names
    assert table["columns"] == ["weight", "quintic_e0", "quintic_e1", "cubic_e0", "cubic_e1"]
    basis = tuple(field.convert(v) for v in basis_expressions)

    def field_element(raw):
        if isinstance(raw, str):
            return field(Fraction(raw))
        assert len(raw) == len(basis)
        return sum((field(Fraction(c)) * v for c, v in zip(raw, basis)), field.zero)

    terms = []
    for row in table["terms"]:
        weight, f0, f1, w0, w1 = map(field_element, row)
        terms.append((weight, ((f0, f1),) * 5 + ((w0, w1),) * 3))
    return terms


def check_coefficients(terms, field, weights):
    assert len(terms) == 11 and all(w and len(v) == 8 and all(map(any, v)) for w, v in terms)
    for bits in product(range(2), repeat=8):
        count_f, count_w = sum(bits[:5]), sum(bits[5:])
        actual = sum((w * prod((a[b] for a, b in zip(v, bits)), start=field.one)
                      for w, v in terms), field.zero)
        assert actual == field(int(count_f in weights and count_w == 1))
    print("Quintic-cubic construction: 11 terms, all 256 coefficients exact")


def pair_coords(a, b):
    # Every atom tested is symmetric on these slots. The middle coordinate
    # is the coefficient of e0e1+e1e0 on the symmetric support.
    assert a[0] * b[1] == a[1] * b[0]
    return a[0] * b[0], a[0] * b[1], a[1] * b[1]


def tests(f, w, f_extra, w_extra):
    return [a * b for a, b in product(f, w)] + [f_extra * b for b in w] + [a * w_extra for a in f]


def check_gram(terms, field, triple_root):
    entries = [[field.zero for _ in range(11)] for _ in range(11)]
    tau, sigma = 5, 8
    for scale, (a, b, c, d, zf, xw, yw, zw) in terms:
        h1 = zf[0] + tau * zf[1]
        h2 = zw[0] + sigma * zw[1]
        assert h1 and h2
        f_left, f_right = pair_coords(a, b), pair_coords(c, d)
        rf, rw = zf[1] / h1, zw[1] / h2
        if triple_root:
            f_left_extra = f_left[2] - rf * f_left[1]
            f_right_extra = f_right[1] - rf * f_right[0] - tau * f_right[2]
        else:
            f_left_extra = f_left[1] - rf * f_left[0]
            f_right_extra = f_right[1] - rf * f_right[0]
        left = tests(f_left, xw, f_left_extra, xw[1] - rw * xw[0])
        right = tests(f_right, yw, f_right_extra, yw[1] - rw * yw[0])
        for i, x in enumerate(left):
            for j, y in enumerate(right):
                entries[i][j] += scale * h1 * h2 * x * y
    sizes = (6, 2, 3)
    family = [i for i, size in enumerate(sizes) for _ in range(size)]
    assert all(not entries[i][j] for i in range(11) for j in range(11) if family[i] != family[j])
    n = 0
    for size in sizes:
        block = [r[n:n+size] for r in entries[n:n+size]]
        assert DomainMatrix(block, (size, size), field).det()
        n += size
    print("Grouped moment certificate: exact block ranks (6, 2, 3)")


if __name__ == "__main__":
    certificates = Path(__file__).with_name("certificates")
    double = QQ.algebraic_field(I, sqrt(41), sqrt(15))
    terms = read_certificate(
        certificates / "binary_quintic_upper.json", "quintic_plus_endpoint_times_cubic",
        double, ["1", "i", "sqrt(41)", "i*sqrt(15)"], [1, I, sqrt(41), I * sqrt(15)],
    )
    check_coefficients(terms, double, (1, 5))
    check_gram(terms, double, triple_root=False)

    radical = sqrt(Fraction(594, 29155))
    triple = QQ.algebraic_field(radical)
    terms = read_certificate(
        certificates / "binary_quintic_triple_upper.json",
        "quintic_two_excitations_plus_vacuum_times_cubic",
        triple, ["1", "sqrt(594/29155)"], [1, radical],
    )
    check_coefficients(terms, triple, (0, 2))
    check_gram(terms, triple, triple_root=True)

"""Verify 16 symmetric rank-one terms for the three-mode Kronecker cube.

The coefficient table certifies the stated upper bound. The lower bound is
Zuiddam's Theorem 12, cited in CUBE_GROUPING.md.
"""

from fractions import Fraction
from itertools import product
from json import loads
from pathlib import Path

from sympy import I
from sympy.polys.domains import QQ


def verify_three_mode_cube(path):
    table = loads(path.read_text())
    assert table["target"] == "three_mode_kronecker_cube"
    assert table["vector_index"] == "bit masks of the three copies"
    assert table["field"] == "Q(i)"
    field = QQ.algebraic_field(I)
    imaginary = field.convert(I)

    def scalar(x):
        if isinstance(x, str):
            return field(Fraction(x))
        real, imag = x
        return field(Fraction(real)) + imaginary * field(Fraction(imag))

    terms = [(scalar(w), tuple(map(scalar, v))) for w, v in table["terms"]]
    assert len(terms) == 16 and all(w and len(v) == 8 and any(v) for w, v in terms)
    for a, b, c in product(range(8), repeat=3):
        want = int(all(sum((x >> i) & 1 for x in (a, b, c)) == 1 for i in range(3)))
        actual = sum((w * v[a] * v[b] * v[c] for w, v in terms), field.zero)
        assert actual == field(want), (a, b, c)
    print("Three-mode Kronecker cube: exact 16 terms and all 512 coefficients")


if __name__ == "__main__":
    verify_three_mode_cube(Path(__file__).with_name("certificates") / "kronecker_cube_upper.json")

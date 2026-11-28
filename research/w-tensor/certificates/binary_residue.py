"""Root-indexed coefficient tables. Each record specifies one atom per simple root.

For a root u of equation E, its weight is numerator/(denominator**power * E'(u)).
All pairs in vectors are homogeneous coordinates, one pair per symmetric block.
This data module does no search or verification.
"""

from fractions import Fraction
from typing import NamedTuple


class RootTable(NamedTuple):
    equation: object
    vectors: tuple
    numerator: object
    denominator: object
    power: int


def two_double_roots(x, a, b, middle=2, shift=1):
    g = x**2
    q = 1 - a*x + middle*x**2 + b*x**3 - x**4
    A = q*(1 + x**2)
    B = A - shift*g
    equation = q*B**2 - g*(A**2 + A*B + B**2)
    return RootTable(equation, ((1, x), (A, B)), -1, B, 2)


def triple_root(u, cubics):
    x, y = u**2, u**3
    L = 1 + x + 2*x**2 + x**4
    K = (2 + x**4)*(1 + y)
    if cubics == 1:
        return [RootTable(L - u**6*K, ((1, x), (1, y)), -1, u, 8)]
    if cubics == 2:
        return [
            RootTable(L - u**6*K*(2 + sign*y),
                      ((1, x), (1, y), (1, sign*y)), Fraction(-sign, 2), u, 11)
            for sign in (1, -1)
        ]
    raise ValueError("This table contains one or two cubic factors.")


def mixed_octic_pair(x):
    g = x**2
    q = 1 - 2*x + 2*x**2 + 3*x**3 - x**4
    L = 1 + x**2
    A = L*q**2 - g**2
    B = q*(g - L*q)
    return RootTable(q*B**3 - g*A**3, ((1, x), (A, B)), q**2, g*A**6, 1)

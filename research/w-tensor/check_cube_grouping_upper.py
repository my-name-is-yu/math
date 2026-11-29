"""Reconstruct every compressed nine-slot upper decomposition and check it.

The inputs are the interval table, exact coefficient tables, coordinate
tensors, and Strassen's formulas. Only the upper columns are checked here.
"""

import csv
from fractions import Fraction
from itertools import product
from json import loads
from math import prod
from pathlib import Path

from check_grouped import w_cube_rank7
from check_kronecker_cube import verify_three_mode_cube


CERTIFICATES = Path(__file__).with_name("certificates")


def standalone_cube(width):
    return [(Fraction(1), tuple((0, 1) if i == j else (1, 0) for j in range(width)))
            for i in range(width)]


def separated_terms():
    table = loads((CERTIFICATES / "rational_upper.json").read_text())
    return {int(entry["target"][1]): [
        (Fraction(w), tuple(tuple(map(Fraction, factor)) for factor in factors))
        for w, factors in entry["terms"]
    ] for entry in table if entry["target"] in ("W2", "W3")}


def combine(masks, chunks):
    """Chunks pair a term list with the (copy, mode) axes it contributes."""
    for terms in product(*(terms for terms, _ in chunks)):
        coeff = prod(w for w, _ in terms)
        factors = [[Fraction(1)] * 8 for _ in masks]
        for (_, vectors), (_, axes) in zip(terms, chunks):
            for vector, (mode, bits) in zip(vectors, axes, strict=True):
                for u in range(8):
                    coordinate = 0
                    for bit in bits:
                        coordinate = 2 * coordinate + bool(u & bit)
                    factors[mode][u] *= vector[coordinate]
        yield coeff, factors


def triangle_strassen():
    # A=(a,b;c,d), B=(e,f;g,h), C=(C00,C01;C10,C11).
    # The displayed vectors collect the seven scalar products in the output.
    terms = (
        ((1,0,0,1), (1,0,0,1), (1,0,0,1)),
        ((0,0,1,1), (1,0,0,0), (0,0,1,-1)),
        ((1,0,0,0), (0,1,0,-1), (0,1,0,1)),
        ((0,0,0,1), (-1,0,1,0), (1,0,1,0)),
        ((1,1,0,0), (0,0,0,1), (-1,1,0,0)),
        ((-1,0,1,0), (1,1,0,0), (0,0,0,1)),
        ((0,1,0,-1), (0,0,1,1), (1,0,0,0)),
    )
    for a, b, c in terms:
        # Flip the second occurrence in each W_2 edge, giving equality
        # on shared indices for the matrix multiplication coordinates.
        yield 1, (
            tuple(a[2*(u&1) + bool(u&2)] for u in range(8)),
            tuple(c[2*(1-(u&1)) + (1-bool(u&4))] for u in range(8)),
            tuple(b[2*(1-bool(u&2)) + bool(u&4)] for u in range(8)),
        )


def decomposition(masks, upper, source):
    if masks == (3, 5, 6):
        return list(triangle_strassen())
    modes_of = [[j for j, mask in enumerate(masks) if mask & (1 << i)] for i in range(3)]
    copies = [i for i, modes in enumerate(modes_of) if modes]
    cubics = [i for i in copies if len(modes_of[i]) == 3]
    match = next(((a,b) for a in cubics for b in cubics
                  if a < b and modes_of[a] == modes_of[b]), None)
    chunks = []
    if match and upper < 2**(len(copies)-len(cubics))*(1,3,8,20)[len(cubics)]:
        a, b = match
        chunks.append((w_cube_rank7(), [(m, (1 << a, 1 << b)) for m in modes_of[a]]))
        remaining = [i for i in copies if i not in match]
    elif len(cubics) >= 2:
        axes = [(j, (1 << i,)) for i in cubics for j in modes_of[i]]
        chunks.append((source[len(cubics)], axes))
        remaining = [i for i in copies if i not in cubics]
    else:
        remaining = copies
    for i in remaining:
        chunks.append((standalone_cube(len(modes_of[i])), [(m, (1 << i,)) for m in modes_of[i]]))
    return list(combine(masks, chunks))


def check_upper_table():
    by_type = {}
    with (CERTIFICATES / "cube_groupings.csv").open(newline="") as f:
        for row in csv.DictReader(f):
            masks = tuple(map(int, row["compressed_modes"].split()))
            upper = int(row["upper"])
            assert by_type.setdefault(masks, upper) == upper
    assert len(by_type) == 70 and by_type[(7, 7, 7)] == 16
    verify_three_mode_cube(CERTIFICATES / "kronecker_cube_upper.json")
    source = separated_terms()
    count = 0
    for masks, upper in by_type.items():
        if masks == (7, 7, 7):
            continue
        terms = decomposition(masks, upper, source)
        assert len(terms) == upper, (masks, upper, len(terms))
        for index in product(*([u for u in range(8) if not u & ~m] for m in masks)):
            expected = int(all(sum(bool(u & bit) for u in index) == 1
                               for bit in (1, 2, 4) if any(m & bit for m in masks)))
            value = sum(c * prod(f[u] for f, u in zip(factors, index)) for c, factors in terms)
            assert value == expected, (masks, index, value, expected)
            count += 1
    print(f"Upper decompositions verified for all 70 compressed types, {count + 512} entries")


if __name__ == "__main__":
    check_upper_table()

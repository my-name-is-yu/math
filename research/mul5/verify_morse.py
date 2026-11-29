#!/usr/bin/env python3
"""Replay the pinned upper formula and withdrawn restart counterexample."""

from collections import Counter
from functools import reduce
from itertools import combinations
import operator


# Zero-based indices transcribed from N5/Upper.lean at 68dede67.
LINEAR_SUPPORTS = (
    (0,), (1,), (0, 1), (2,), (0, 2), (3,), (0, 2, 3),
    (4,), (2, 4), (1, 2, 4), (3, 4), (0, 1, 3, 4), (0, 1, 2, 3, 4),
)
OUTPUT_SUPPORTS = (
    (0,), (0, 1, 2), (0, 1, 3, 4), (0, 3, 5, 6, 7, 8, 11, 12),
    (0, 1, 2, 5, 6, 7, 9, 10, 12), (0, 1, 3, 4, 7, 9, 11, 12),
    (3, 5, 7, 8), (5, 7, 10), (7,),
)


def xor(values):
    return reduce(operator.xor, values, 0)


def verify_upper():
    for a in range(32):
        for b in range(32):
            gates = [
                xor((a >> i) & 1 for i in support)
                & xor((b >> i) & 1 for i in support)
                for support in LINEAR_SUPPORTS
            ]
            actual = sum(xor(gates[i] for i in row) << j
                         for j, row in enumerate(OUTPUT_SUPPORTS))
            expected = xor(b << i for i in range(5) if (a >> i) & 1)
            assert actual == expected, (a, b, actual, expected)
    print("Upper: 1,024/1,024 inputs, nine bits each, 13 gates")


def mobius(table):
    coefficients = list(table)
    for i in range(10):
        for mask in range(1024):
            if mask & (1 << i):
                coefficients[mask] ^= coefficients[mask ^ (1 << i)]
    return {mask for mask, coefficient in enumerate(coefficients) if coefficient}


def name(mask):
    return "".join(f"{'ab'[i // 5]}{i % 5}" for i in range(10) if mask >> i & 1) or "1"


def matrix_rank(rows):
    pivots = {}
    for row in rows:
        while row:
            pivot = row.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = row
                break
            row ^= pivots[pivot]
    return len(pivots)


def verify_return():
    g_table, h_table = [], []
    for assignment in range(1024):
        a0, _, a2, _, _, b0, _, b2, _, _ = [assignment >> i & 1 for i in range(10)]
        r0 = a0 & b0
        g_table.append((a2 ^ b2) & (a2 ^ r0))
        h_table.append((a2 ^ b2 ^ b0) & (a2 ^ a0 ^ r0))
    g, h = mobius(g_table), mobius(h_table)
    z = mobius(p ^ q for p, q in zip(g_table, h_table))
    high = {mask for mask in g if mask.bit_count() >= 3}
    assert high and high == {mask for mask in h if mask.bit_count() >= 3}
    assert z == g ^ h and all(mask.bit_count() <= 2 for mask in z)
    quadratic = {mask for mask in z if mask.bit_count() == 2}
    print("Common high ANF:", " + ".join(map(name, sorted(high))))
    print("Return ANF:", " + ".join(map(name, sorted(z))))

    histogram = Counter()
    for target in range(512):
        rows = [0] * 10
        for i, j in combinations(range(10), 2):
            coefficient = ((1 << i) | (1 << j)) in quadratic
            if i < 5 <= j:
                coefficient ^= (target >> (i + j - 5)) & 1
            if coefficient:
                rows[i] ^= 1 << j
                rows[j] ^= 1 << i
        histogram[matrix_rank(rows)] += 1
    assert sum(histogram.values()) == 512 and min(histogram) == 4
    print("Ranks over all 512 target translates:", dict(sorted(histogram.items())))


if __name__ == "__main__":
    verify_upper()
    verify_return()

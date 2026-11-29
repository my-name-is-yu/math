#!/usr/bin/env python3
"""Check Strassen on all inputs and all 255 quadratic hyperplane shadows.

A slice of the matrix product has four target directions. For each slice
we test every span of at most five affine products that could contain
the target. The proof relating this finite census to unrestricted
five-gate slice circuits is given separately in STRUCTURED_CANDIDATES.md.
"""
from collections import Counter, defaultdict
from itertools import combinations
from time import perf_counter

from verify_certificates import anf, basis, pack, parity, reduce_mod


SMALL_PAIRS = tuple(combinations(range(7), 2))


def scalar_product(x):
    v = [(x >> i) & 1 for i in range(8)]
    return sum(((v[2*i] & v[4+j]) ^ (v[2*i+1] & v[6+j])) << (2*i+j)
               for i in range(2) for j in range(2))


def verify_strassen():
    rows = [(9, 144), (12, 16), (1, 160), (8, 80), (3, 128), (5, 48), (10, 192)]
    outputs = (0b1011001, 0b0010100, 0b0001010, 0b0100111)
    for x in range(256):
        intermediate = sum((parity(x & a) & parity(x & b)) << i for i, (a, b) in enumerate(rows))
        result = sum(parity(intermediate & row) << i for i, row in enumerate(outputs))
        assert result == scalar_product(x), x


def projected_products():
    decomposable = set()
    for a, b in combinations(range(1, 128), 2):
        row = sum((((a >> i & b >> j) ^ (a >> j & b >> i)) & 1) << k
                  for k, (i, j) in enumerate(SMALL_PAIRS))
        decomposable.add(row)
    assert len(decomposable) == 2667 and 0 not in decomposable
    return decomposable


def target_on_hyperplane(normal):
    pivot = (normal & -normal).bit_length() - 1
    below = (1 << pivot) - 1
    inserted = [(x & below) | ((x & ~below) << 1) for x in range(128)]
    points = [x | (parity(x & normal) << pivot) for x in inserted]
    assert len(set(points)) == 128 and all(parity(x & normal) == 0 for x in points)
    coefficients = [anf(row, 7) for row in pack((scalar_product(x) for x in points), 4)]
    high = sum(1 << k for k in range(128) if k.bit_count() > 2)
    assert all(not row & high for row in coefficients)
    return [sum((row >> ((1 << i) | (1 << j)) & 1) << k
                for k, (i, j) in enumerate(SMALL_PAIRS)) for row in coefficients]


def verify_lower_slices():
    decomposable = projected_products()
    counts = Counter()
    for normal in range(1, 256):
        target = basis(target_on_hyperplane(normal))
        assert len(target) == 4
        classes = defaultdict(list)
        for d in decomposable:
            classes[reduce_mod(d, target)].append(d)
        inside = classes.pop(0, [])
        rank = len(basis(inside))
        counts[(len(inside), rank)] += 1
        assert rank < 4
        # A rank-five span containing T uses at least one generator outside
        # T. All outside generators lie in one nonzero coset of T.
        assert all(len(basis([*inside, *outside])) < 5 for outside in classes.values())
    assert counts == {(0, 0): 156, (1, 1): 81, (3, 2): 18}
    print("All 255 hyperplanes require at least six affine products")
    print("(number, rank) of internal decomposables by hyperplane count:", dict(sorted(counts.items())))


def main():
    if not __debug__:
        raise SystemExit("Run this verifier without Python optimization")
    start = perf_counter()
    verify_strassen()
    verify_lower_slices()
    print("Strassen: all 256 assignments pass")
    print(f"Elapsed {perf_counter() - start:.2f} s")


if __name__ == "__main__":
    main()

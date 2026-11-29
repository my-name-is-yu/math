#!/usr/bin/env python3
"""Check the two coefficient tables and exhaust the quadratic ≤6-AND bound.

The lower bound uses every possible quadratic final wire space and directly
checks its closed subspace. The checker uses no synthesis or symmetry
reduction and makes no claim about other target maps.
"""
from collections import Counter
import json
from itertools import combinations
from pathlib import Path
from time import perf_counter


N = 6
POINTS = 1 << N
ONE = (1 << POINTS) - 1
QUADRATIC = tuple((1 << i) | (1 << j) for i, j in combinations(range(N), 2))
ANF_HIGH = sum(1 << i for i in range(POINTS) if i.bit_count() >= 3)


def xor(values):
    result = 0
    for value in values:
        result ^= value
    return result


def vector_space(rows):
    values = [0]
    for row in rows:
        values.extend([v ^ row for v in values])
    return values


def echelon(rows):
    pivots = {}
    for row in rows:
        while row:
            pivot = row.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = row
                break
            row ^= pivots[pivot]
    return tuple((1 << p, pivots[p]) for p in sorted(pivots, reverse=True))


def residual(row, basis):
    for pivot, value in basis:
        if row & pivot:
            row ^= value
    return row


def truth(mask):
    return sum((x & mask == mask) << x for x in range(POINTS))


VARIABLES = tuple(truth(1 << i) for i in range(N))
QUADRATIC_TRUTHS = tuple(truth(mask) for mask in QUADRATIC)
AFFINE = (ONE, *VARIABLES)
MOBIUS_MASKS = tuple(ONE ^ v for v in VARIABLES)


def mobius(word):
    for i, mask in enumerate(MOBIUS_MASKS):
        word ^= (word & mask) << (1 << i)
    return word


def quadratic_word(monomials):
    return sum(1 << QUADRATIC.index(m) for m in monomials)


def to_truth(form):
    return xor(t for i, t in enumerate(QUADRATIC_TRUTHS) if form >> i & 1)


def verify_circuit(circuit, target_rows, depth_one=False):
    gates = circuit["gates"]
    outputs = circuit["outputs"]
    assert len(outputs) == len(target_rows)
    const = 1 << (N + len(gates))
    tables = [0] * len(gates)
    for x in range(POINTS):
        word = const | x
        for j, (a, b) in enumerate(gates):
            available = const | ((1 << (N if depth_one else N + j)) - 1)
            assert a >= 0 and b >= 0 and not (a | b) & ~available
            g = ((word & a).bit_count() % 2) & ((word & b).bit_count() % 2)
            tables[j] |= g << x
            word |= g << (N + j)
        assert all(0 <= row < (const << 1) for row in outputs)
        actual = [((word & row).bit_count() % 2) for row in outputs]
        expected = [to_truth(form) >> x & 1 for form in target_rows]
        assert actual == expected, (x, actual, expected)
    return len(echelon(mobius(table) & ANF_HIGH for table in tables))


def affine_products():
    forms = set()
    for u, v in combinations(range(1, 1 << N), 2):
        form = 0
        for i, mask in enumerate(QUADRATIC):
            j = (mask & -mask).bit_length() - 1
            k = mask.bit_length() - 1
            c = ((u >> j) & (v >> k)) ^ ((u >> k) & (v >> j))
            form |= (c & 1) << i
        forms.add(form)
    assert len(forms) == 651 and 0 not in forms
    return forms


def verify_closed(wire_rows, ambient_rows):
    # In the quotient by the current wires, S/W intersects the image of
    # multiplication by p trivially exactly when these two ranks agree.
    # Constants can be omitted from both factors, since 1 times any wire
    # returns a wire.
    wire = echelon(wire_rows)
    ambient = echelon(ambient_rows)
    assert all(residual(row, ambient) == 0 for row in wire_rows)
    factor_rows = wire_rows[1:]
    for p in vector_space(factor_rows):
        image = echelon(residual(p & q, wire) for q in factor_rows)
        projected = echelon(residual(r, ambient) for _, r in image)
        assert len(image) == len(projected)


def verify_lower(target):
    target_basis = echelon(target)
    assert len(target_basis) == 5
    dimension = len(QUADRATIC)
    # There is one zero class and 1,023 classes for a one-dimensional
    # enlargement. The missing pivot coordinates are a complement to T.
    pivots = {pivot for pivot, _ in target_basis}
    labels = vector_space(1 << i for i in range(dimension) if 1 << i not in pivots)
    assert len(labels) == 1024

    by_label = {}
    for product in affine_products():
        by_label.setdefault(residual(product, target_basis), []).append(product)
    histogram = Counter()
    for label in labels:
        decomp = by_label.get(0, [])
        if label:
            decomp = decomp + by_label.get(label, [])
        low = echelon(decomp)
        missing = sum(residual(row, low) != 0 for row in target)
        assert missing > 0
        candidate = [*AFFINE, *(to_truth(row) for _, row in low)]
        ambient = [*AFFINE, *(to_truth(row) for row in target)]
        if label:
            ambient.append(to_truth(label))
        verify_closed(candidate, ambient)
        histogram[len(low)] += 1
    assert sum(histogram.values()) == len(labels)
    print(f"All {len(labels):,} possible quadratic wire ambients covered")
    print("Closed-space quadratic ranks:", dict(sorted(histogram.items())))


def main():
    start = perf_counter()
    data = json.loads(Path(__file__).with_name("certificate.json").read_text())
    assert data["inputs"] == N
    target = [quadratic_word(row) for row in data["target_monomials"]]
    assert len(data["unrestricted"]["gates"]) == 6
    assert len(data["affine_products"]["gates"]) == 7
    assert verify_circuit(data["unrestricted"], target) == 1
    assert verify_circuit(data["affine_products"], target, depth_one=True) == 0
    verify_lower(target)
    print("All 64 inputs agree. Unrestricted MC = 6, quadratic MC = 7, high rank = 1.")
    print(f"Elapsed {perf_counter() - start:.2f} s")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run this verifier without Python optimization")
    main()

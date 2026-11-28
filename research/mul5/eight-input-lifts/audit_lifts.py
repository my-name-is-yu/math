#!/usr/bin/env python3
"""Independently check the truth tables, ANFs and all literal slopes.

This verifier does not import the constructors or establish unrestricted lower bounds."""
import argparse
import json
from collections import Counter
from itertools import combinations
from pathlib import Path

Q = (920609, 18772, 4748)
SLOPE_BITS = 21
INPUT_COLUMNS = (
    (93, 13, 22, 110, 81, 73, 103),
    (121, 34, 108, 8, 16, 32, 64),
)
OUTPUT_ROWS = ((2, 4, 1), (3, 2, 4))


def parity(mask):
    return mask.bit_count() & 1


def linear_image(columns, vector):
    result = 0
    while vector:
        bit = vector & -vector
        result ^= columns[bit.bit_length() - 1]
        vector ^= bit
    return result


def basis(vectors):
    pivots = {}
    for vector in vectors:
        while vector:
            pivot = vector.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = vector
                break
            vector ^= pivots[pivot]
    return [pivots[pivot] for pivot in sorted(pivots, reverse=True)]


def span(rows):
    values = [0]
    for row in rows:
        values += [value ^ row for value in values]
    return values


def quotient(vector, shear_basis):
    for row in shear_basis:
        vector = min(vector, vector ^ row)
    return vector


def pack(values):
    return sum(value << (7 * i) for i, value in enumerate(values))


def slope_from_columns(columns):
    columns = tuple(columns)
    return pack(sum(((column >> output) & 1) << j for j, column in enumerate(columns))
                for output in range(3))


def slope_value(slope, x):
    return sum(parity(x & (slope >> (7 * output))) << output for output in range(3))


def quadratic_data():
    monomials = [(1 << i) | (1 << j) for i, j in combinations(range(7), 2)]
    anf = [0] * (1 << 7)
    for index, monomial in enumerate(monomials):
        anf[monomial] = sum(((row >> index) & 1) << k for k, row in enumerate(Q))
    coefficients = tuple(anf[monomial] for monomial in monomials)
    values = [linear_image(coefficients,
                           sum((x & monomial == monomial) << j
                               for j, monomial in enumerate(monomials)))
              for x in range(1 << 7)]
    return anf, values


def check_circuit(record, quadratic_anf, quadratic_values):
    slope, gates, outputs = (record[field] for field in ("slope", "gates", "outputs"))
    assert type(slope) is int and 0 <= slope < 1 << SLOPE_BITS
    assert len(gates) == 7 and all(len(pair) == 2 for pair in gates)
    assert all(type(mask) is int and 0 <= mask < 256 for pair in gates for mask in pair)
    assert len(outputs) == 3 and all(type(mask) is int and 0 <= mask < 32768 for mask in outputs)
    actual = []
    for assignment in range(256):
        wires = assignment
        for i, (a, b) in enumerate(gates):
            wires |= (parity(a & assignment) & parity(b & assignment)) << (8 + i)
        value = sum(parity(out & wires) << i for i, out in enumerate(outputs))
        want = quadratic_values[assignment & 127]
        if assignment & 128:
            want ^= slope_value(slope, assignment & 127)
        assert value == want, (slope, assignment, value, want)
        actual.append(value)

    # A separate comparison in the coefficient basis catches convention errors.
    for i in range(8):
        for mask in range(256):
            if mask & (1 << i):
                actual[mask] ^= actual[mask ^ (1 << i)]
    expected = quadratic_anf + [0] * 128
    for i in range(7):
        expected[128 | (1 << i)] = slope_value(slope, 1 << i)
    assert actual == expected, slope


def slope_actions(quadratic_values):
    generators = []
    for input_columns, output_rows in zip(INPUT_COLUMNS, OUTPUT_ROWS):
        output_columns = tuple(sum(((row >> j) & 1) << i for i, row in enumerate(output_rows))
                               for j in range(3))
        assert len(basis(input_columns)) == 7 and len(basis(output_columns)) == 3
        difference = [quadratic_values[x] ^
                      linear_image(output_columns, quadratic_values[linear_image(input_columns, x)])
                      for x in range(128)]
        affine_columns = tuple(difference[1 << i] for i in range(7))
        assert all(diff == linear_image(affine_columns, x) for x, diff in enumerate(difference))
        print("Generator free output correction columns:", affine_columns)
        generators.append(tuple(
            slope_from_columns(linear_image(output_columns, slope_value(1 << i, x))
                               for x in input_columns)
            for i in range(SLOPE_BITS)))
    group = {tuple(1 << i for i in range(SLOPE_BITS))}
    frontier = list(group)
    for matrix in frontier:
        for generator in generators:
            product = tuple(linear_image(generator, column) for column in matrix)
            if product not in group:
                frontier.append(product)
                group.add(product)
    return group


def check_coverage(slopes, quadratic_values):
    # Q(x+t)+Q(x)+Q(t) is the slope added by substituting x+t*z for x.
    translations = []
    for t in range(128):
        differences = [quadratic_values[x ^ t] ^ quadratic_values[x] ^ quadratic_values[t]
                       for x in range(128)]
        columns = tuple(differences[1 << i] for i in range(7))
        assert all(value == linear_image(columns, x) for x, value in enumerate(differences))
        translations.append(slope_from_columns(columns))
    shear_basis = basis(translations)
    assert len(shear_basis) == 7 and set(translations) == set(span(shear_basis))
    group = slope_actions(quadratic_values)
    assert len(group) == 168
    assert all({linear_image(matrix, row) for row in translations} == set(translations)
               for matrix in group)

    representatives = [1 << i for i in range(SLOPE_BITS)
                       if quotient(1 << i, shear_basis) == 1 << i]
    quotient_dimension = len(representatives)
    assert quotient_dimension == 14
    fixed_counts = Counter()
    for matrix in group:
        displacement = [quotient(linear_image(matrix, row) ^ row, shear_basis)
                        for row in representatives]
        fixed_counts[1 << (quotient_dimension - len(basis(displacement)))] += 1
    fixed_total = sum(fixed * count for fixed, count in fixed_counts.items())
    assert fixed_total == len(group) * 140

    covered_quotient, orbit_sizes = set(), Counter()
    for slope in slopes:
        orbit = {quotient(linear_image(matrix, slope), shear_basis) for matrix in group}
        assert not covered_quotient & orbit, slope
        covered_quotient.update(orbit)
        orbit_sizes[len(orbit)] += 1
    assert len(covered_quotient) == 1 << quotient_dimension

    visited = bytearray(1 << SLOPE_BITS)
    for representative in covered_quotient:
        for translation in translations:
            slope = representative ^ translation
            assert not visited[slope]
            visited[slope] = 1
    assert all(visited)
    print("Orbit sizes (size→count):", dict(sorted(orbit_sizes.items())))
    print("Burnside fixed counts (fixed points→elements):", dict(sorted(fixed_counts.items())))
    print(f"Burnside: {fixed_total}/{len(group)} = {fixed_total // len(group)} quotient orbits")
    print(f"Covered {len(covered_quotient):,} quotient slopes and all {len(visited):,} literal slopes")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificates", nargs="?", type=Path,
                        default=Path(__file__).with_name("upper.json"))
    args = parser.parse_args()
    records = json.loads(args.certificates.read_text())
    assert len(records) == len({record["slope"] for record in records}) == 140
    quadratic_anf, quadratic_values = quadratic_data()
    for record in records:
        check_circuit(record, quadratic_anf, quadratic_values)
    print("140 circuits: all 35,840 input points and all squarefree ANF coefficients certified")
    check_coverage([record["slope"] for record in records], quadratic_values)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    main()

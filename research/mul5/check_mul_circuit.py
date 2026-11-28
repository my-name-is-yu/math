#!/usr/bin/env python3
"""Independently evaluate candidate XOR–AND circuits for Mul_n."""

import argparse
import json
from pathlib import Path

from verify_morse import LINEAR_SUPPORTS, OUTPUT_SUPPORTS, matrix_rank, xor


def mask(indices):
    return xor(1 << i for i in indices)


def bilinear(n, supports, outputs):
    return ([(mask(row), mask(i + n for i in row)) for row in supports],
            [mask(2 * n + i for i in row) for row in outputs])


def reference(n):
    if n == 2:
        return bilinear(2, ((0,), (1,), (0, 1)), ((0,), (0, 1, 2), (1,)))
    if n == 3:
        supports = ((0,), (1,), (0, 1), (2,), (0, 2), (1, 2))
        return bilinear(3, supports, ((0,), (0, 1, 2), (0, 1, 3, 4), (1, 3, 5), (3,)))
    if n == 4:
        # A low, high, and cross Karatsuba block of two coefficients each.
        gates, outputs = [], [0] * 7
        chunks = ((1, 2, (0, 2)), (4, 8, (2, 4)), (5, 10, (2,)))
        for a0, a1, shifts in chunks:
            first = 8 + len(gates)
            gates.extend((left, left << 4) for left in (a0, a1, a0 ^ a1))
            block = [1 << first, 7 << first, 1 << (first + 1)]
            for shift in shifts:
                for i, word in enumerate(block):
                    outputs[shift + i] ^= word
        return gates, outputs
    if n == 5:
        return bilinear(5, LINEAR_SUPPORTS, OUTPUT_SUPPORTS)
    raise ValueError("Reference circuits are provided for n=2 through n=5")


def anf_word(values):
    coefficients = list(values)
    width = len(coefficients)
    for i in range(width.bit_length() - 1):
        for assignment in range(width):
            if assignment >> i & 1:
                coefficients[assignment] ^= coefficients[assignment ^ (1 << i)]
    return sum(bit << assignment for assignment, bit in enumerate(coefficients))


def check(n, gates, outputs):
    if len(outputs) != 2 * n - 1:
        raise ValueError("Wrong number of output coordinates")
    constant = 1 << (2 * n + len(gates))
    for i, factors in enumerate(gates):
        allowed = constant | ((1 << (2 * n + i)) - 1)
        if len(factors) != 2 or any(type(f) is not int or f < 0 or f & ~allowed for f in factors):
            raise ValueError(f"Invalid fanins at gate {i}")
    if any(type(w) is not int or not 0 <= w < 1 << (2 * n + len(gates) + 1) for w in outputs):
        raise ValueError("An output references an unavailable wire")

    tables = [[] for _ in gates]
    target_tables = [[] for _ in outputs]
    for assignment in range(1 << (2 * n)):
        a, b = assignment & ((1 << n) - 1), assignment >> n
        live = assignment | constant
        for i, (left, right) in enumerate(gates):
            bit = ((live & left).bit_count() & (live & right).bit_count()) & 1
            tables[i].append(bit)
            live |= bit << (2 * n + i)
        actual = 0
        for i, word in enumerate(outputs):
            bit = (live & word).bit_count() & 1
            target_tables[i].append(bit)
            actual |= bit << i
        expected = xor(b << i for i in range(n) if a >> i & 1)
        if actual != expected:
            raise ValueError(f"Input a={a}, b={b}: got {actual:#x}, expected {expected:#x}")

    non_affine = sum(1 << mask for mask in range(1 << (2 * n)) if mask.bit_count() >= 2)
    high = sum(1 << mask for mask in range(1 << (2 * n)) if mask.bit_count() >= 3)
    gate_anf = [anf_word(table) for table in tables]
    target_anf = [anf_word(table) for table in target_tables]
    m = matrix_rank(row & non_affine for row in target_anf)
    rho = matrix_rank(row & high for row in gate_anf)
    gate_rank = matrix_rank(row & non_affine for row in gate_anf)
    excess_quad = gate_rank - m - rho
    assert excess_quad >= 0 and rho + m <= len(gates)
    return m, rho, excess_quad


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", type=Path, nargs="?", help="JSON object with n, gates, outputs")
    args = parser.parse_args()
    if args.candidate:
        data = json.loads(args.candidate.read_text())
        cases = [(data["n"], data["gates"], data["outputs"])]
    else:
        cases = [(n, *reference(n)) for n in range(2, 6)]
        bad_gates, bad_outputs = reference(5)
        bad_outputs[0] ^= 1
        try:
            check(5, bad_gates, bad_outputs)
        except ValueError as error:
            assert str(error).startswith("Input a=")
        else:
            raise AssertionError("The checker accepted a corrupted output row")
    for n, gates, outputs in cases:
        m, rho, excess_quad = check(n, gates, outputs)
        print(f"Mul{n}: {1 << (2*n):,} inputs, k={len(gates)}, m={m}, rho={rho}, quadratic excess={excess_quad}")


if __name__ == "__main__":
    main()

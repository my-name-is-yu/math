#!/usr/bin/env python3
"""Check coefficient certificates using exhaustive truth tables and exact ranks.

Covers the stated circuits, 768 specific affine slices, and fixed-space
closure. There is no circuit synthesis, orbit reduction, or global lower bound.
"""
import argparse
from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path
from time import perf_counter


CERTIFICATES = Path(__file__).resolve().with_name("certificates")


def load(name):
    data = json.loads((CERTIFICATES / (name + ".json")).read_text())
    assert data["n"] == 5
    return data


def carryless(a, b):
    value = 0
    while b:
        if b & 1:
            value ^= a
        a <<= 1
        b >>= 1
    return value


def parity(value):
    return value.bit_count() % 2


def circuit_values(gates, assignment):
    inputs = 10
    constant = 1 << (inputs + len(gates))
    word = constant | assignment
    for index, (p, q) in enumerate(gates, start=inputs):
        allowed = constant | ((1 << index) - 1)
        assert min(p, q) >= 0 and not (p | q) & ~allowed
        word |= (parity(p & word) * parity(q & word)) << index
    return word


def pack(values, width):
    tables = [0] * width
    for assignment, value in enumerate(values):
        for bit in range(width):
            tables[bit] |= ((value >> bit) & 1) << assignment
    return tables


def anf(value, n):
    # Möbius inversion by two halves of each variable block.
    for i in range(n):
        step = 1 << i
        for block in range(0, 1 << n, 2 * step):
            value ^= ((value >> block) & ((1 << step) - 1)) << (block + step)
    return value


def insert(rows, value):
    while value:
        pivot = value.bit_length() - 1
        if pivot not in rows:
            rows[pivot] = value
            return True
        value ^= rows[pivot]
    return False


def basis(values):
    rows = {}
    for value in values:
        insert(rows, value)
    return rows


def reduce_mod(value, rows):
    for pivot in sorted(rows, reverse=True):
        if value >> pivot & 1:
            value ^= rows[pivot]
    return value


def span(values):
    result = [0]
    for value in values:
        result += [r ^ value for r in result]
    return result


def targets(n):
    return pack((carryless(x & ((1 << n) - 1), x >> n) for x in range(1 << (2 * n))), 2 * n - 1)


def affine(n):
    return [((1 << (1 << n)) - 1), *pack(range(1 << n), n)]


def verify_upper(data):
    gates, outputs = data["gates"], data["outputs"]
    assert len(gates) == 13 and len(outputs) == 9
    assert all(0 <= mask < 1 << 24 for mask in outputs)
    for x in range(1024):
        word = circuit_values(gates, x)
        actual = sum(parity(word & row) << i for i, row in enumerate(outputs))
        assert actual == carryless(x & 31, x >> 5), x
    print("13 AND certificate: all 1,024 inputs match carryless multiplication")


def verify_return(data):
    gates = data["gates"]
    assert len(gates) == 5
    g, h = pack((circuit_values(gates, x) >> 13 for x in range(1024)), 2)
    high = sum(1 << mask for mask in range(1024) if mask.bit_count() >= 3)
    assert anf(g, 10) & high == anf(h, 10) & high == (1 << 37) | (1 << 161)
    returned = anf(g ^ h, 10)
    assert returned == (1 << 5) | (1 << 36) | (1 << 129)
    ranks = Counter()
    for q in span([anf(t, 10) for t in targets(5)]):
        rows = [0] * 10
        for i, j in combinations(range(10), 2):
            if ((returned ^ q) >> ((1 << i) | (1 << j))) & 1:
                rows[i] ^= 1 << j
                rows[j] ^= 1 << i
        ranks[len(basis(rows))] += 1
    assert ranks == {4: 8, 6: 32, 8: 248, 10: 224}
    print("Morse repair example: matching cubic parts and 512 translated quadratic ranks", dict(sorted(ranks.items())))


def slices():
    for a, b, c, d in product(range(4), repeat=4):
        if carryless(a, d) == carryless(b, c):
            continue
        points = []
        for x in range(256):
            u, v = x & 15, x >> 4
            lo = carryless(a, u) ^ carryless(b, v)
            hi = carryless(c, u) ^ carryless(d, v)
            points.append(lo | (hi << 5))
        assert len(set(points)) == 256
        image = basis(points)
        # Use the free coordinates of echelon form as coset representatives.
        for shift in span([1 << bit for bit in range(10) if bit not in image]):
            yield [p ^ shift for p in points]


def verify_closed(wire, ambient):
    # In the quotient by the current wires W, multiplication by any p
    # in W has the same rank before and after passing to V/S. This proves
    # that no product from W x W adds a new wire belonging to S.
    wire_rows, ambient_rows = basis(wire), basis(ambient)
    assert len(wire_rows) == 17 and len(ambient_rows) == 22
    assert all(not reduce_mod(w, ambient_rows) for w in wire)
    assert wire[0] == (1 << 1024) - 1
    factors = wire[1:]
    for p in span(factors):
        image = basis(reduce_mod(p & q, wire_rows) for q in factors)
        projected = basis(reduce_mod(row, ambient_rows) for row in image.values())
        assert len(image) == len(projected)


def verify_escape(name, data):
    gates = data["gates"]
    assert len(gates) == 6
    gate_tables = pack((circuit_values(gates, x) >> 10 for x in range(1024)), 6)
    wires = [*affine(10), *gate_tables]
    target = targets(5)
    defects = [gate_tables[i - 10] for i in data["excess"]]
    e2_table, = pack((parity(circuit_values(gates, x) & data["e2"]) for x in range(1024)), 1)
    assert e2_table == target[2]
    first_order = [1, 511, 256, 2, 170, 128, 36, 72]
    assert reduce_mod(4, basis(first_order)) == 4
    high = sum(1 << mask for mask in range(1024) if mask.bit_count() >= 3)
    assert len(basis(anf(g, 10) & high for g in gate_tables)) == data["rho"]
    ambient = [*affine(10), *target, *defects]
    assert len(basis([*wires, *affine(10), *target])) == len(basis(ambient)) == 22
    target_rank = len(basis(wires)) + len(basis([*affine(10), *target])) - 22 - 11
    assert target_rank == 4

    target4 = [*affine(8), *targets(4)]
    count = 0
    for points in slices():
        restricted = pack((circuit_values(gates, x) >> 10 for x in points), 6)
        assert len(basis([*target4, *(restricted[i - 10] for i in data["excess"])])) == 18
        count += 1
    assert count == 768
    verify_closed(wires, ambient)
    print(f"{name}: rank {data['rho']}, both excess directions survive {count} slices, fixed-space closure has target rank 4")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", choices=("all", "upper", "return", "escapes"), nargs="?", default="all")
    args = parser.parse_args()
    start = perf_counter()
    if args.case in ("all", "upper"):
        verify_upper(load("mul5_13"))
    if args.case in ("all", "return"):
        verify_return(load("morse_return"))
    if args.case in ("all", "escapes"):
        for name in ("two_high_escape", "singleton_escape"):
            verify_escape(name, load(name))
    print(f"Elapsed {perf_counter() - start:.2f} s")


if __name__ == "__main__":
    main()

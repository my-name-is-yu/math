#!/usr/bin/env python3
"""Verify a six-AND GF(8) coefficient table and a first-gate obstruction.

The lower-bound census checks every linear hyperplane and every permissible
first nonaffine gate. Affine translates have identical quadratic parts.
The scope is GF(2)[t]/(t^3+t+1) multiplication.
"""
from itertools import combinations
from time import perf_counter

from verify_certificates import CERTIFICATES, affine, anf, basis, carryless, pack, parity, reduce_mod, span
import json


def field_product(x, y):
    u = carryless(x, y)
    for bit in (4, 3):
        if u & (1 << bit):
            u ^= 0b1011 << (bit - 3)
    return u


def verify_upper():
    data = json.loads((CERTIFICATES / "gf8_6.json").read_text())
    assert data["n"] == 3 and data["modulus"] == 0b1011
    assert len(data["gates"]) == 6 and len(data["outputs"]) == 3
    for assignment in range(64):
        wires = assignment | (1 << 12)
        for bit, (p, q) in enumerate(data["gates"], 6):
            assert 0 <= p < 1 << bit and 0 <= q < 1 << bit
            wires |= (parity(p & wires) * parity(q & wires)) << bit
        assert all(0 <= mask < 1 << 13 for mask in data["outputs"])
        actual = sum(parity(row & wires) << i for i, row in enumerate(data["outputs"]))
        assert actual == field_product(assignment & 7, assignment >> 3)


def restricted_target(normal):
    pivot = (normal & -normal).bit_length() - 1
    low = (1 << pivot) - 1
    points = [(x & low) | ((x & ~low) << 1) for x in range(32)]
    points = [x | (parity(normal & x) << pivot) for x in points]
    assert len(set(points)) == 32 and all(parity(normal & x) == 0 for x in points)
    return pack((field_product(x & 7, x >> 3) for x in points), 3)


def is_closed(factors, wire, ambient):
    for p in span(factors):
        quot_wire = basis(reduce_mod(p & q, wire) for q in factors)
        quot_ambient = basis(reduce_mod(row, ambient) for row in quot_wire.values())
        if len(quot_ambient) != len(quot_wire):
            return False
    return True


def verify_lower():
    aff = affine(5)
    aff_basis = basis(aff)
    linears = span(aff[1:])[1:]
    # The affine part of the product is already available for free.
    decomposable = {reduce_mod(p & q, aff_basis) for p, q in combinations(linears, 2)}
    assert len(decomposable) == 155 and 0 not in decomposable
    degrees_over_two = sum(1 << i for i in range(32) if i.bit_count() > 2)
    table = json.loads((CERTIFICATES / "gf8_closed_spaces.json").read_text())
    closures = {(normal, d): extra for normal, d, extra in table}
    assert len(table) == len(closures)
    for normal in range(1, 64):
        restricted = restricted_target(normal)
        assert all(anf(f, 5) & degrees_over_two == 0 for f in restricted)
        target = basis([*aff, *restricted])
        assert len(target) == 9
        # With 3 outputs and 4 gates, a high dimension would leave no room
        # for this compulsory first quadratic direction outside the target.
        assert all(reduce_mod(d, target) for d in decomposable)
        for d in sorted(decomposable):
            ambient = basis([*aff, *restricted, d])
            assert len(ambient) == 10
            extra = closures.pop((normal, d), [])
            assert all(0 <= w < 1 << 32 and not reduce_mod(w, ambient) for w in extra)
            factors = [*aff[1:], d, *extra]
            wire = basis([aff[0], *factors])
            assert len(wire) == 7 + len(extra) and len(wire) < len(ambient)
            assert any(reduce_mod(t, wire) for t in restricted)
            assert is_closed(factors, wire, ambient), (normal, d)
    assert not closures
    print("GF(8): all 63 hyperplanes have output rank 3; no closure of 155 first gates per slice contains the target")


def main():
    start = perf_counter()
    verify_upper()
    verify_lower()
    print(f"GF(8): six-AND upper certificate on all 64 inputs and five-AND lower obstruction, {perf_counter() - start:.2f} s")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Verify all 511 terminal tags, the six nonsingular GF(32) projections and their pairs.

The numerical checks do not establish the Mirwald--Schnorr two-output transfer
theorem or the unrestricted GF(16) cost. These are explicit external premises
of the gate-count statements. The code does not search for unrestricted circuits.
"""
from itertools import combinations
from time import perf_counter


def multiply(x, y):
    z = 0
    while y:
        if y & 1:
            z ^= x
        x <<= 1
        y >>= 1
    return z


def modulo(x, p):
    while x.bit_length() >= p.bit_length():
        x ^= p << (x.bit_length() - p.bit_length())
    return x


def rank(rows):
    pivot = {}
    for v in rows:
        while v:
            j = v.bit_length()
            if j not in pivot:
                pivot[j] = v
                break
            v ^= pivot[j]
    return len(pivot)


def run():
    tic = perf_counter()
    irreducibles = {
        d: [p for p in range(1 << d, 2 << d)
            if all(modulo(p, f) for f in range(2, 1 << (1 + d//2)))]
        for d in (4, 5)}
    assert irreducibles == {4: [19, 25, 31], 5: [37, 41, 47, 55, 59, 61]}
    quartic = {multiply(g, r) for g in range(1, 8) for r in range(1, 128)
               if any(not modulo(r, p) for p in irreducibles[4])}
    quintic = {c for c in range(1, 512) if any(not modulo(c, p) for p in irreducibles[5])}
    assert not (quartic & quintic)
    assert (len(quartic), len(quintic), len(quartic | quintic)) == (66, 90, 156)
    extra = {151, 233, 302, 315, 441, 466}
    assert not (extra & (quartic | quintic)) and len(extra | quartic | quintic) == 162
    planes = 0
    for p in irreducibles[5]:
        # Residue coordinates are linear functionals of the nine Mul5 words.
        outputs = [sum(((modulo(1 << j, p) >> i) & 1) << j for j in range(9)) for i in range(5)]
        masks = [0]
        for row in outputs:
            masks += [w ^ row for w in masks]
        assert len(set(masks)) == 32
        for mask in masks[1:]:
            assert rank((mask >> i) & 31 for i in range(5)) == 5
        for c in range(1, 512):
            assert (not any((c & r).bit_count() % 2 for r in outputs)) == (modulo(c, p) == 0)
        lines = {tuple(sorted((a, b, a ^ b))) for a, b in combinations(masks[1:], 2)}
        assert len(lines) == 155
        planes += len(lines)
    print(f'Six quintics, {planes} nonsingular pencil instances; all 511 columns checked.')
    print('GF(16): 66, GF(32): 90, intersection: 0, union: 156, outside: 355.')
    print('Six further pencil-flag columns are disjoint; union 162, outside 349.')
    print(f'Elapsed {perf_counter()-tic:.3f} s')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    run()

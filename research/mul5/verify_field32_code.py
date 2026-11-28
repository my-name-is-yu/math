#!/usr/bin/env python3
"""Check the binary code obstruction and both field projections on all inputs.

The search covers systematic binary codes of length 12 and dimension 5.
The information-set reduction and the polar-rank implication are documented
in FIELD32.md. This does not enumerate unrestricted 12-AND circuits.
"""
from collections import Counter

import json
from pathlib import Path


def product(a, b):
    return sum_xor(a << j for j in range(5) if b >> j & 1)


def sum_xor(words):
    result = 0
    for word in words:
        result ^= word
    return result


def remainder(word, modulus):
    while word.bit_length() >= modulus.bit_length():
        word ^= modulus << (word.bit_length() - modulus.bit_length())
    return word


def independent_words():
    # A systematic generator has five identity coordinates and seven others.
    # Two equal seven-bit tails give a codeword of weight two, so row
    # permutations with the same permutations of identity columns sort them.
    candidates = [w for w in range(128) if w.bit_count() >= 4]
    levels = Counter()

    def visit(rows, tails, start):
        levels[len(rows)] += 1
        for index in range(start, len(candidates)):
            w = candidates[index]
            if all(1 + mask.bit_count() + (v ^ w).bit_count() >= 5
                   for mask, v in enumerate(tails)):
                visit((*rows, w), tails + [v ^ w for v in tails], index + 1)

    visit((), [0], 0)
    assert levels == {0: 1, 1: 64, 2: 1400, 3: 10920, 4: 21840}
    return list(levels.values())


def rank(rows):
    basis = {}
    for row in rows:
        while row:
            i = row.bit_length()
            if i not in basis:
                basis[i] = row
                break
            row ^= basis[i]
    return len(basis)


def main():
    # t^5+t^2+1 gives a polynomial basis of GF(32). Absence of all divisors of
    # degree at most two proves irreducibility of a degree-five
    # polynomial with no linear factor (the only other split is 2+3).
    p = 0b100101
    assert all(remainder(p, d) for d in range(2, 8))
    source = Path(__file__).with_name('certificates') / 'mul5_13.json'
    circuit = json.loads(source.read_text())
    outputs = []
    assert len(circuit['gates']) == 13
    for x in range(1024):
        wires = x
        for j, (a, b) in enumerate(circuit['gates']):
            assert 0 <= a < 1024 and 0 <= b < 1024
            wires |= (((wires & a).bit_count() & 1) * ((wires & b).bit_count() & 1)) << (10 + j)
        raw = sum(((mask & wires).bit_count() & 1) << i for i, mask in enumerate(circuit['outputs']))
        assert raw == product(x & 31, x >> 5)
        outputs.append(remainder(raw, p))
    for functional in range(1, 32):
        scalar = [(functional & y).bit_count() & 1 for y in outputs]
        polar = []
        for i in range(10):
            polar.append(sum((scalar[1 << i] ^ scalar[1 << j] ^ scalar[(1 << i) ^ (1 << j)] ^ scalar[0])
                             << j for j in range(10)))
        assert rank(polar) == 10
    print('All 1024 inputs pass the 13-product polynomial and field maps; all 31 polar ranks are 10.')
    print('Sorted systematic partial generators of distance at least 5:', independent_words(), 'and 0 at dimension 5.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable Python assertions')
    main()

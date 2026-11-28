#!/usr/bin/env python3
"""Find a quadratic replacement for a high wire while retaining later wiring."""

from itertools import combinations_with_replacement

from check_mul_circuit import anf_word
from verify_morse import matrix_rank
from verify_pstar_histories import variable_tables
from verify_restrictions import combine_images, span


def trace(gates, base):
    wire = list(base)
    for left, right in gates:
        assert left.bit_length() <= len(wire) and right.bit_length() <= len(wire)
        wire.append(combine_images(left, wire) & combine_images(right, wire))
    return wire


def replace(n, gates, outputs):
    width = 1 << n
    one = (1 << width) - 1
    variables = variable_tables(n)
    base = [one, *variables]
    old = trace(gates, base)
    high_mask = sum(1 << i for i in range(width) if i.bit_count() >= 3)

    def high(word):
        return anf_word(word >> assignment & 1 for assignment in range(width)) & high_mask

    high_rows = [high(word) for word in old]
    assert matrix_rank(high_rows) == 1
    g_index = next(i for i, row in enumerate(high_rows) if row)
    g = old[g_index]
    care = 0
    for i, (left, right) in enumerate(gates, len(base)):
        if i <= g_index:
            continue
        p, q = combine_images(left, old), combine_images(right, old)
        a, b, c = bool(high(p)), bool(high(q)), bool(high_rows[i])
        p ^= g if a else 0
        q ^= g if b else 0
        sensitivity = (q if a else 0) ^ (p if b else 0) ^ (one if (a and b) ^ c else 0)
        care |= sensitivity

    affines = span(base)
    expected = [combine_images(row, old) for row in outputs]
    assert all(not high(row) for row in expected)
    for p, q in combinations_with_replacement(range(len(affines)), 2):
        value = affines[p] & affines[q]
        if (value ^ g) & care:
            continue
        replacement = list(gates)
        replacement[g_index - len(base)] = (p, q)
        new = trace(replacement, base)
        assert all(not high(wire) for wire in new)
        assert [combine_images(row, new) for row in outputs] == expected
        return p, q, care.bit_count()
    return None, None, care.bit_count()


def examples():
    for n in (4, 6):
        d, g, first, second = [1 << (i + n + 1) for i in range(4)]
        other = 8 if n == 4 else 32
        gates = [(2, 4), (8, d), (g ^ 16, 2), (g ^ other, 4)]
        new = replace(n, gates, [d, g ^ first, g ^ second])
        assert new[0] is not None
        print(f"{n} inputs: same wiring after birth, replaced high wire with factor masks {new[:2]}")

    # PROOF_REPAIR on the four variables a0,b0,a2,b2.
    d, g, h = (32, 64, 128)
    gates = [(2, 4), (8 ^ 16, 8 ^ d), (8 ^ 16 ^ 4, 8 ^ 2 ^ d)]
    result = replace(4, gates, [d, g ^ h])
    assert result == (None, None, 16)
    print("Morse return: fixed-wiring replacement fails on the full care set")


if __name__ == "__main__":
    examples()

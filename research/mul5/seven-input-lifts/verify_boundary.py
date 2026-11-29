#!/usr/bin/env python3
"""Check exactly two examples at the rank-four boundary. Lower bounds for
arbitrary mixed-rank triples are outside the scope of these examples."""
from itertools import combinations_with_replacement
import json
from verify_lifts import HERE, X, PAIRS, check_circuit, parity, polar, seven_forms, sums


def rank(q):
    return 7 - (sum(not polar(q, x) for x in range(128)).bit_length()-1)


def main():
    # The fifth gate gives a second independent return if its rank can be four.
    a, b, c, d, e, f, g = X
    first = a & b
    h, j = first & c, (first ^ e) & d
    fourth, fifth = (first ^ f) & (c ^ d), (first ^ g) & (a ^ c)
    p, q = first ^ h ^ j ^ fourth, h ^ fifth
    assert p == first ^ (d&e) ^ (c&f) ^ (d&f) and q == first ^ (a&g) ^ (c&g)
    shadows = []
    for t in (p, q):
        shadow = 0
        for i, (v, w) in enumerate(PAIRS):
            both = (1 << v) | (1 << w)
            bit = (t ^ (t >> (1 << v)) ^ (t >> (1 << w)) ^ (t >> both)) & 1
            shadow |= bit << i
        shadows.append(shadow)
    assert [rank(v) for v in sums(shadows)[1:]] == [6, 4, 6]
    assert h == (a&b&c) and (j ^ (e&d)) == (a&b&d)
    # A different, essentially seven-input triple with just one rank-four word.
    r = json.loads((HERE/'mixed-rank.json').read_text())
    forms = seven_forms(r['slope'], r['base'])
    assert [rank(w) for w in sums(forms)[1:]] == [4,6,6,6,6,6,6]
    assert all(any(polar(f, v) for f in forms) for v in range(1,128))
    check_circuit(r, False, 6, r['base'])
    check_circuit(r['quadratic'], True, 6, r['base'])
    for cols in combinations_with_replacement(range(8), 5):
        assert any(sum(parity(v & col) for col in cols) < rank_needed
                   for v, rank_needed in enumerate([0,2,3,3,3,3,3,3]) if v)
    print('Mixed-rank boundary: rank (6,4,6) after two high directions; a separate essential triple has exact cost six.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable Python assertions')
    main()

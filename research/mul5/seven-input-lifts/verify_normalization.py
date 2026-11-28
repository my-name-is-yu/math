#!/usr/bin/env python3
"""Check the fresh-coordinate normal forms for every pair of seven-bit linear parts.

This tests the input change and the absorbed old Boolean term. The truth-table
search over actual earlier nonlinear wires is performed by two_directions.cpp.
"""
from itertools import product


def independent(rows):
    span = {0}
    for row in rows:
        if row in span:
            return False
        span |= {x ^ row for x in span}
    return True


def main():
    for p, q, i, j in product(range(2), repeat=4):
        assert ((p^i) & (q^j)) ^ (p&q) == ((j&p) ^ (i&q) ^ (i&j))
        assert (p&q) ^ (p&(p^q)) == p
    for used in range(2, 8):
        fixed = [1 << i for i in range(used)]
        for a, b in product(range(128), repeat=2):
            p, q = a, b
            if not (p >> used):
                p, q = q, p
            if p >> used == q >> used:
                q ^= p
            fresh = [s for s in (p, q) if s >> used]
            assert independent(fixed + fresh)
            assert len(fresh) == (len({0, a >> used, b >> used, (a^b) >> used}).bit_length()-1)
    print('Fresh-coordinate reductions checked for 98304 ordered pairs at six prefix sizes.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable Python assertions')
    main()

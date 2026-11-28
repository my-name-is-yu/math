#!/usr/bin/env python3
"""Decide the seven-product orbit from three 21-bit quadratic coefficient words.

The positive lower test uses three radical sums and one polar evaluation.
Its converse uses the certified seven-input classification. The program does
not distinguish costs below seven or construct a circuit.
"""
from itertools import combinations
import sys


def polar_rows(form):
    rows = [0]*7
    for bit,(a,b) in enumerate(combinations(range(7),2)):
        if form >> bit & 1:
            rows[a] |= 1 << b
            rows[b] |= 1 << a
    return rows


def radical_line(rows):
    direction = 0
    for x in range(1,128):
        if all((row & x).bit_count()%2 == 0 for row in rows):
            if direction:
                return None
            direction = x
    return direction or None


def needs_seven(forms):
    if len(forms) != 3 or any(not isinstance(f,int) or not 0 <= f < 1<<21 for f in forms):
        raise ValueError('Supply three 21-bit quadratic coefficient words')
    a,b,c = forms
    first = polar_rows(a)
    directions = [radical_line(first)]
    for q in (b,a^b,c,a^c,b^c,a^b^c):
        directions.append(radical_line(polar_rows(q)))
    if None in directions:
        return False
    r1,r2,r3,r4,r5,r6,r7 = directions
    if (r5,r6,r7) != (r2^r3^r4,r1^r3^r4,r1^r2^r4):
        return False
    return bool(sum((row & r4).bit_count() for i,row in enumerate(first) if r2 >> i & 1)%2)


if __name__ == '__main__':
    if len(sys.argv) != 4:
        raise SystemExit('Usage: python3 seven_product_test.py FORM0 FORM1 FORM2')
    print('7' if needs_seven([int(v,0) for v in sys.argv[1:]]) else 'at most 6')

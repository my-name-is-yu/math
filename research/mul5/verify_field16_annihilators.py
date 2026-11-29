#!/usr/bin/env python3
"""Classify constant-rank-eight four-spaces of the seven Mul4 coordinates.

This checks all 11,811 possible scalar output four-spaces in RREF and
identifies their three-dimensional annihilators as multiples of irreducible
quartics. It does not prove the general circuit complexity of GF(16).
"""
from itertools import combinations

def span(rows):
    words=[0]
    for x in rows:
        words.extend([v^x for v in words])
    return words

def rk4(w):
    rows=[w >> i & 15 for i in range(4)]
    return 0 not in span(rows)[1:]

def remainder(x,p):
    while x.bit_length()>=p.bit_length():
        x ^= p << (x.bit_length()-p.bit_length())
    return x

def spaces():
    for ps in combinations(range(7),4):
        free=[(i,j) for i,p in enumerate(ps) for j in range(p+1,7) if j not in ps]
        for k in range(1<<len(free)):
            rows=[1<<p for p in ps]
            for t,(i,j) in enumerate(free):
                rows[i] |= ((k>>t)&1)<<j
            yield rows

def main():
    nonsingular={v for v in range(1,128) if rk4(v)}
    cases=0
    kernels=[]
    for rows in spaces():
        cases+=1
        if any(w not in nonsingular for w in span(rows)[1:]):
            continue
        kernels.append(frozenset(v for v in range(128)
                                 if not any((v & w).bit_count()%2 for w in rows)))
    assert cases==11811 and len(nonsingular)==64 and len(kernels)==3
    assert set(kernels)=={frozenset(x for x in range(128) if not remainder(x,p)) for p in (19,25,31)}
    print('11,811 four-dimensional output spaces of Mul4: exactly the three irreducible-quartic quotients have constant polar rank eight.')

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    main()

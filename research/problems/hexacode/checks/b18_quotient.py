#!/usr/bin/env python3
"""Verify the greedy-pair quotient Laplace identity over F4 = F2[t]/(t²+t+1).

Verifies the quotient expansion and its explicit 3**s trace decomposition.
Seeded exhaustive n=2 and random n=3,4,5.
"""
from itertools import combinations, product
from math import comb
import random


def mul(a, b):
    x = 0
    while b:
        if b & 1: x ^= a
        a <<= 1
        if a & 4: a ^= 7
        b >>= 1
    return x


def det(cols):
    n = len(cols)
    if n == 0: return 1
    a = [[cols[j][i] for j in range(n)] for i in range(n)]
    z = 1
    for k in range(n):
        pivot = next((i for i in range(k, n) if a[i][k]), None)
        if pivot is None: return 0
        a[k], a[pivot] = a[pivot], a[k]  # sign is 1 in characteristic two
        p = a[k][k]
        z = mul(z, p)
        inv = (0, 1, 3, 2)[p]
        for j in range(k, n): a[k][j] = mul(a[k][j], inv)
        for i in range(k+1, n):
            c = a[i][k]
            for j in range(k, n): a[i][j] ^= mul(c, a[k][j])
    return z


def rank(cols, n):
    a = [list(v) for v in cols]
    piv = {}
    for v in a:
        for k in range(n):
            if not v[k]: continue
            if k in piv:
                c = v[k]
                v = [x ^ mul(c, y) for x,y in zip(v, piv[k])]
            else:
                inv = (0, 1, 3, 2)[v[k]]
                piv[k] = [mul(inv, x) for x in v]
                break
    return len(piv)


def coords(basis, v):
    n = len(basis)
    # Cramer's rule, valid because det(basis) != 0.
    d = det(basis)
    inv = (0, 1, 3, 2)[d]
    return tuple(mul(inv, det(basis[:i] + [v] + basis[i+1:])) for i in range(n))


def check(pairs):
    n = len(pairs)
    basis = []
    chosen = []
    for i, pair in enumerate(pairs):
        if rank(basis + list(pair), n) == len(basis) + 2:
            chosen.append(i)
            basis += list(pair)
    s = len(chosen)
    rest = [i for i in range(n) if i not in chosen]
    r = n - 2*s
    for i in rest:
        for v in pairs[i]:
            if rank(basis + [v], n) > len(basis):
                basis.append(v)
                break
        if len(basis) == n: break
    # If all columns span a proper subspace, the whole tensor is zero.
    if len(basis) < n:
        assert all(det([pairs[i][bits[i]] for i in range(n)]) == 0 for bits in product(range(2), repeat=n))
        return s, r, 0, True
    transformed = [[coords(basis, v) for v in pair] for pair in pairs]
    # Every unselected pair has quotient rank <= 1, or greedy maximality fails.
    for i in rest:
        assert rank([v[2*s:] for v in transformed[i]], r) <= 1
    terms = list(combinations(rest, r))
    directions, scalars = {}, {}
    for i in rest:
        projections = [v[2*s:] for v in transformed[i]]
        direction = next((v for v in projections if any(v)), (0,) * r)
        directions[i] = direction
        if any(direction):
            pivot = next(j for j, v in enumerate(direction) if v)
            inv = (0, 1, 3, 2)[direction[pivot]]
            scalars[i] = [mul(v[pivot], inv) for v in projections]
            assert all(tuple(mul(c, z) for z in direction) == v for c,v in zip(scalars[i], projections))
        else:
            scalars[i] = [0, 0]
    xs = [sum(([a,b] for a,b in blocks), [])
          for blocks in product(((1,0), (0,1), (1,1)), repeat=s)]
    for bits in product(range(2), repeat=n):
        cols = [transformed[i][bits[i]] for i in range(n)]
        direct = det(cols)
        expanded = 0
        trace_expanded = 0
        for qslots in terms:
            hslots = [i for i in range(n) if i not in qslots]
            dh = det([cols[i][:2*s] for i in hslots])
            dq = det([cols[i][2*s:] for i in qslots])
            expanded ^= mul(dh, dq)
            quotient = det([directions[i] for i in qslots])
            for i in qslots: quotient = mul(quotient, scalars[i][bits[i]])
            trace = 0
            for x in xs:
                term = 1
                for i in hslots:
                    dot = 0
                    for a,b in zip(cols[i][:2*s], x): dot ^= mul(a,b)
                    term = mul(term, dot)
                trace ^= term
            assert trace == dh
            trace_expanded ^= mul(quotient, trace)
        assert direct == trace_expanded
        assert direct == expanded, (pairs, chosen, bits, direct, expanded)
        assert det([pairs[i][bits[i]] for i in range(n)]) == mul(det(basis), direct)
    return s, r, len(terms), False


def main():
    from collections import Counter
    rng = random.Random(1804)
    for n, count in ((2, 65536), (3, 5000), (4, 2000), (5, 500)):
        counts = Counter()
        for k in range(count):
            if n == 2:
                x = k
                digits = []
                for _ in range(8):
                    digits.append(x & 3); x >>= 2
            else:
                digits = [rng.randrange(4) for _ in range(2*n*n)]
            pairs = [tuple(tuple(digits[(2*i+j)*n:(2*i+j+1)*n]) for j in range(2)) for i in range(n)]
            counts[check(pairs)] += 1
        print(f'n={n} checked={count} exhaustive={n == 2}')
        print('(s, r, quotient summands, zero tensor due to deficient span):', dict(sorted(counts.items())))
        print('upper product term counts binom(n-s,r)*3**s:', {s: comb(n-s,n-2*s)*3**s for s in range(n//2+1)})


if __name__ == '__main__': main()

#!/usr/bin/env python3
"""Check an auxiliary six-input bound for triples of two shifted returns.

The four core coordinates carry an arbitrary ordered pair A,B of independent
homogeneous quadratic forms; the two fresh coordinates e,f are appended to
the operands. Any other affine tails result by affine substitution. We test
every valid pair of distinct nonzero shifts and every output hyperplane in
<A,B,R,T>. The existing six-input flag cover checks its affine-product
coefficient tables and the invertible transports used to reach each table.
"""
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
import sys

# Place this file below research/mul5, or pass the path to triple-transfer.
source = (Path(sys.argv[1]) if len(sys.argv) == 2 else
          next(p / 'triple-transfer' for p in Path(__file__).resolve().parents
               if (p / 'triple-transfer/verify_cover.py').is_file()))
sys.path.insert(0, str(source))
from verify_cover import AFFINE, INPUT, PAIRS, TRUTH, Cover, basis_shadows, select, sums

CORE_PAIRS = tuple(combinations(range(4), 2))
CORE_TRUTHS = [TRUTH[PAIRS.index(pair)] for pair in CORE_PAIRS]


def transvection_table(src, dst):
    """Action on homogeneous quadratic parts when x_src is replaced by x_src+x_dst."""
    linear = [1 << i for i in range(4)]
    linear[src] ^= 1 << dst
    images = []
    for i, j in CORE_PAIRS:
        left, right = linear[i], linear[j]
        images.append(sum(((((left >> u) & (right >> v)) ^
                             ((left >> v) & (right >> u))) & 1) << k
                          for k, (u, v) in enumerate(CORE_PAIRS)))
    return sums(images)


def polar_pair_orbits():
    """Every omitted ordered pair has a checked path to its representative."""
    maps = [transvection_table(i, j) for i, j in permutations(range(4), 2)]
    for table in maps:
        assert len(set(table)) == 64 and all(table[table[x]] == x for x in range(64))
    remaining = set(permutations(range(1, 64), 2))
    while remaining:
        first = min(remaining)
        orbit, pending = {first}, [first]
        while pending:
            a, b = pending.pop()
            for table in maps:
                child = table[a], table[b]
                if child not in orbit:
                    orbit.add(child)
                    pending.append(child)
        assert orbit <= remaining
        remaining.difference_update(orbit)
        yield first, len(orbit)


def hyperplanes():
    rows = []
    for normal in range(1, 16):
        space = {v for v in range(16) if (v & normal).bit_count() % 2 == 0}
        basis = []
        for v in sorted(space):
            if v not in sums(basis):
                basis.append(v)
        assert len(basis) == 3 and set(sums(basis)) == space
        rows.append(basis)
    assert len({frozenset(sums(bs)) for bs in rows}) == 15
    return rows


def check():
    cover = Cover()
    planes = hyperplanes()
    linear = sums(INPUT[:4])
    costs, orbits = Counter(), Counter()
    labeled = 0
    for (a, b), orbit_size in polar_pair_orbits():
        A, B = select(a, CORE_TRUTHS), select(b, CORE_TRUTHS)
        p, q = A ^ INPUT[4], B ^ INPUT[5]
        shifts = []
        for left, right in product(linear, repeat=2):
            if not (left or right):
                continue
            ret = (p & q) ^ ((p ^ left) & (q ^ right))
            shadow = basis_shadows(ret)
            if ret ^ select(shadow, TRUTH) in AFFINE:
                shifts.append(shadow)
        assert len(shifts) == len(set(shifts))
        for r, t in combinations(shifts, 2):
            basis = [basis_shadows(A), basis_shadows(B), r, t]
            assert len(set(sums(basis))) == 16
            for forms in planes:
                triple = [select(c, basis) for c in forms]
                count = cover.lookup(triple)
                assert count <= 5, ((a, b), r, t, triple, count)
                costs[count] += 1
            labeled += orbit_size * len(planes)
        orbits[orbit_size, len(shifts)] += 1
    assert orbits == {(630,31):1, (420,15):3, (560,15):3, (336,15):1}
    assert sum(n*k for (n,_),k in orbits.items()) == 63*62
    assert costs == {3:1989, 4:9144, 5:6867}
    assert labeled == 9553950
    print('Eight verified orbits cover all 3,906 ordered independent polar pairs.')
    print('Valid shift pairs and output hyperplanes on the eight representatives:', dict(sorted(costs.items())))
    print('Labeled pair / shift-pair / hyperplane choices:', labeled)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable Python assertions')
    check()

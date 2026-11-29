#!/usr/bin/env python3
"""Replay the fixed five-AND certificates on codimension-two GF(16) slices.

Checks each supplied coefficient table on all 64 assignments, and covers all
10,795 normal planes using elementary 2-by-2 field matrices. No synthesis or
lower-bound proof is performed by this checker.
"""
from itertools import combinations, product
import json
from pathlib import Path
from time import perf_counter


def fmul(a, b):
    answer = 0
    for _ in range(4):
        if b & 1:
            answer ^= a
        b >>= 1
        a <<= 1
        if a & 16:
            a ^= 0b10011
    return answer


MULTIPLY = [[fmul(a,b) for b in range(16)] for a in range(16)]


def ftrace(a):
    value = a
    for _ in range(3):
        a = MULTIPLY[a][a]
        value ^= a
    assert value in (0,1)
    return value


TRACE = [ftrace(a) for a in range(16)]


def parity(mask, x):
    return (mask & x).bit_count() % 2


def eval_target(x):
    return MULTIPLY[x & 15][x >> 4] & 7


def paired(x, y):
    return TRACE[MULTIPLY[x & 15][y >> 4] ^ MULTIPLY[x >> 4][y & 15]]


def normal_plane(a,b):
    return tuple(sorted((a,b,a ^ b)))


def matrix_images(a,b,c,d):
    left = [MULTIPLY[a][x] | MULTIPLY[c][x] << 4 for x in range(16)]
    right = [MULTIPLY[b][x] | MULTIPLY[d][x] << 4 for x in range(16)]
    return [u ^ v for v in right for u in left]


def eval_case(record):
    a,b = record['normals']
    assert record['section'] and len(record['section']) == 6
    points = [0]
    for vector in record['section']:
        points += [p ^ vector for p in points]
    assert set(points) == {x for x in range(256) if not (paired(a,x) or paired(b,x))}
    assert len(points) == len(set(points)) == 64
    assert len(record['gates']) == 5
    assert all(0 <= l < 64 and 0 <= r < 64 for l,r in record['gates'])
    assert len(record['readout']) == len(record['affine']) == 3
    assert all(0 <= r < 32 for r in record['readout'])
    assert all(0 <= a < 64 for a in record['affine'])
    for x,value in enumerate(points):
        out = sum((parity(l,x) & parity(r,x)) << i
                  for i,(l,r) in enumerate(record['gates']))
        actual = sum((parity(row,out) ^ parity(correction,x)) << k
                     for k,(row,correction) in enumerate(zip(record['readout'], record['affine'])))
        assert actual == eval_target(value)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    started = perf_counter()
    certs = json.loads(Path(__file__).with_name('field-slices.json').read_text())
    assert len(certs) == 18
    for r in certs:
        eval_case(r)

    inputs = [1<<i for i in range(8)]
    group = []
    product_values = list(map(eval_target, range(256)))
    for a,b,c,d in product(range(16), repeat=4):
        if MULTIPLY[a][d] ^ MULTIPLY[b][c] != 1:
            continue
        images = matrix_images(a,b,c,d)
        assert len(set(images)) == 256
        assert all(paired(images[x],images[y]) == paired(x,y) for x,y in product(inputs,repeat=2))
        affine = [product_values[images[i]] ^ product_values[i] for i in inputs]
        ex = [0]
        for col in affine:
            ex += [v ^ col for v in ex]
        assert all(product_values[images[x]] ^ product_values[x] == ex[x] for x in range(256))
        group.append(images)
    assert len(group) == 4080
    all_planes = {normal_plane(a,b) for a,b in combinations(range(1,256),2)}
    assert len(all_planes) == 10795
    orbits = set()
    sizes = []
    for cert in certs:
        a,b = cert['normals']
        orbit = {normal_plane(m[a],m[b]) for m in group}
        assert not orbit & orbits
        orbits.update(orbit)
        sizes.append(len(orbit))
    assert orbits == all_planes
    assert sorted(sizes) == [85,255,255]+[680]*15
    print(f"18 five-AND tables, checked 1,152 inputs. All {len(orbits):,} codimension-two linear slices covered by {len(group):,} checked symmetries.")
    print(f"Elapsed {perf_counter() - started:.2f}s")


if __name__ == '__main__':
    main()

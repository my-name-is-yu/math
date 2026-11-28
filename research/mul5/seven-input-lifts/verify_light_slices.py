#!/usr/bin/env python3
"""Verify one full seven-input map of common cost six with cheap circuits on all hyperplanes.

The tables give upper bounds for each restriction. They do not assert that
every supplied restricted circuit is optimal.
"""
from collections import Counter, defaultdict
import json
from verify_lifts import HERE, MONOMIALS, PLANES, X, polar, select, sums


def evaluate(inputs, record, flat):
    wires = list(inputs)
    for a, b in record['gates']:
        source = inputs if flat else wires
        wires.append(select(a, source) & select(b, source))
    return wires, [select(o, wires) for o in record['outputs']]


def contains_target(blades, targets):
    if len(blades) < 3:
        return False
    spanned = set(sums(blades))
    return all(t in spanned for t in targets)


def exclude_five(target):
    space = sums(target)
    assert len(set(space)) == 8 and not (set(space) & PLANES.keys())
    buckets = defaultdict(list)
    for d in PLANES:
        buckets[min(d^v for v in space)].append(d)
    assert 0 not in buckets
    # Up to two quotient directions may be occupied. A two-dimensional
    # quotient needs five independent blades in its three nonzero buckets,
    # so at least one bucket has repeated occupancy.
    heavy = [a for a, blades in buckets.items() if len(blades) > 1]
    for a in buckets:
        assert not contains_target(buckets[a], target)
    for a in heavy:
        for b in buckets:
            if a != b:
                blades = buckets[a] + buckets[b] + buckets.get(a^b, [])
                if len(blades) >= 5:
                    assert not contains_target(blades, target)


def main():
    data = json.loads((HERE/'all-slices-light.json').read_text())
    forms = data['forms']
    target = [select(q, MONOMIALS) for q in forms]
    assert all(any(polar(q,v) for q in forms) for v in range(1,128))
    for key in ('general','quadratic'):
        assert len(data[key]['gates']) == 6
        wires, outputs = evaluate(X, data[key], key == 'quadratic')
        assert outputs == target
        if key == 'general':
            def high(t):
                for i, variable in enumerate(X):
                    t ^= (t & ~variable) << (1 << i)
                return t & sum(1<<m for m in range(128) if m.bit_count()>2)
            parts = [high(w) for w in wires[7:]]
            assert parts[:4] == [0]*4 and parts[4] == parts[5] != 0
    exclude_five(forms)
    normals = set(range(1,128))
    cost = Counter()
    inputs = [x & ((1<<64)-1) for x in X[:6]]
    affine = set(sums([*inputs, (1<<64)-1]))
    for cert in data['hyperplanes']:
        n = cert['normal']
        normals.remove(n)
        pivot = (n&-n).bit_length()-1
        columns = [(1<<i) | (((n>>i)&1)<<pivot) for i in range(7) if i != pivot]
        points = sums(columns)
        assert len(set(points)) == 64 and all((n&p).bit_count()%2 == 0 for p in points)
        _, actual = evaluate(inputs, cert, True)
        for t,y in zip(target,actual,strict=True):
            assert y == sum(((t>>p)&1)<<x for x,p in enumerate(points))
            translate = sum(((t>>(p^(1<<pivot)))&1)<<x for x,p in enumerate(points))
            assert (translate^y) in affine
        size = len(cert['gates'])
        assert size <= 5
        cost[size] += 1
    assert not normals
    print('Full map of common cost six; certificates on all 127 hyperplanes:', dict(sorted(cost.items())))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable Python assertions')
    main()

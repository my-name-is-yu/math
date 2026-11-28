#!/usr/bin/env python3
"""Check the intrinsic radical test and stabilizer size of the cost-seven orbit.

The local and constant-rank covers prove that this is the only exceptional
orbit. Here we count its stabilizer directly, without invoking a group database.
"""
from math import prod
import json
from seven_product_test import needs_seven
from verify_cover import records, shifts
from verify_slices import check_cover
from verify_lifts import BASE, HERE
from collections import Counter
from verify_geometry import GROUP, INDICES, radical
from verify_lifts import polar, radical_obstruction, seven_forms, sums


def main():
    forms = seven_forms(283)
    words = sums(forms)
    r = [0]
    for q in words[1:]:
        radical_bits = radical(q)
        assert radical_bits.bit_count() == 2
        r.append(radical_bits.bit_length()-1)
    rbase, indices = [], []
    for i in INDICES:
        if r[i] not in sums(rbase):
            rbase.append(r[i])
            indices.append(i)
    assert len(rbase) == 4
    basis = list(rbase)
    for i in range(7):
        if (1<<i) not in sums(basis):
            basis.append(1<<i)
    points = sums(basis)
    gram = [[sum((((polar(q,x)&y).bit_count()%2)<<j) for j,q in enumerate(forms))
             for y in range(128)] for x in range(128)]

    def stabilizer_count(g):
        # If g specifies the action on output rows, the image of every
        # radical is already forced. Extend the four independent images.
        images = [r[g[i]] for i in indices]
        sub = sums(images)
        if len(set(sub)) != 16 or any(sub[points.index(r[i])] != r[g[i]] for i in INDICES):
            return 0
        tags = [sum(((v&g[i]).bit_count()%2)<<j for j,i in enumerate((1,2,4))) for v in range(8)]
        def agrees(v,i,w,j):
            return tags[gram[v][w]] == gram[basis[i]][basis[j]]
        if not all(agrees(v,i,w,j) for i,v in enumerate(images) for j,w in enumerate(images)):
            return 0
        def extend(cols):
            i = len(cols)
            if i == 7:
                return 1
            old = set(sums(cols))
            return sum(extend([*cols,v]) for v in range(1,128)
                       if v not in old and all(agrees(v,i,w,j) for j,w in enumerate(cols)))
        return extend(images)

    assert len(GROUP) == 168
    for filename,expected in [('upper.jsonl',False),('exceptions.jsonl',True)]:
        for line in (HERE/filename).read_text().splitlines():
            assert needs_seven(seven_forms(json.loads(line)['slope'])) == expected
    assert not needs_seven([0,0,0])
    assert not needs_seven([330793,313700,301640])
    for g in GROUP:
        assert needs_seven([words[g[i]] for i in (1,2,4)])
        radical_obstruction([words[g[i]] for i in (1,2,4)])
        assert stabilizer_count(g) == 1
    order = prod(128-(1<<i) for i in range(7))
    grassmann = prod((1<<21)-(1<<i) for i in range(3)) // 168
    assert divmod(order,168) == (975297576960,0) and grassmann == 54900840777134275
    # Count again from flags of the restriction to a single fixed hyperplane.
    # A three-space upstairs restricting injectively is the graph of a slope
    # matrix. Each three-space of the slice occurs in exactly 21 full flags.
    _, flag_counts = check_cover()
    exceptional_lifts = Counter({BASE: 8 * len(set(shifts(BASE)))})
    for row in records('chart-changes.jsonl.gz'):
        if tuple(row[4:7]) == BASE:
            base = tuple(row[:3])
            exceptional_lifts[base] += len(set(shifts(base)))
    total_flags = sum(ways*exceptional_lifts[base] for base,ways in flag_counts.items())
    assert divmod(total_flags,21) == (order // 168,0)
    print('One cost-seven orbit: stabilizer 168, hence 975,297,576,960 of '
          '54,900,840,777,134,275 labeled three-spaces modulo affine functions.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable Python assertions')
    main()

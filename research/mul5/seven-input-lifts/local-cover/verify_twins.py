#!/usr/bin/env python3
"""Check two pairs of triples with identical labeled radicals on the same cube.

Check literal affine-product circuits on both slices of all 127 directions,
and exclude five products for the reported expensive sections. The lower bound
of seven on the full exceptional triple is checked separately in Lean.
"""
from itertools import combinations
import gzip
import json

from verify_geometry import ROOT, flat_five_on_six
from verify_lifts import seven_forms, sums
from verify_slices import wedge


def circuit_value(point, n, gates, outputs):
    wires = point
    for j,(a,b) in enumerate(gates):
        left = (a & point).bit_count() % 2
        right = (b & point).bit_count() % 2
        product = left & right
        wires |= product << (n+j)
    return tuple((m & wires).bit_count() % 2 for m in outputs)


def check_table(n, circuit, target):
    gates, outputs = circuit
    assert len(outputs) == 3 and all(0 <= m < 1 << (n+len(gates)) for m in outputs)
    assert all(0 <= operand < 1 << n for gate in gates for operand in gate)
    assert [circuit_value(x,n,gates,outputs) for x in range(1<<n)] == target


def truth_table(forms):
    pairs = list(combinations(range(7),2))
    def evaluate(q,x):
        return sum((q>>j & 1) * (x>>a & 1) * (x>>b & 1)
                   for j,(a,b) in enumerate(pairs)) % 2
    return [tuple(evaluate(q,x) for q in forms) for x in range(128)]


def radical_sets(values):
    # A direction is in the polar radical if its Boolean derivative is constant.
    radicals = []
    for mask in range(1,8):
        word = [sum(row[j] for j in range(3) if mask>>j & 1) % 2 for row in values]
        radicals.append({v for v in range(128)
                         if all(word[x] ^ word[x^v] == word[0] ^ word[v] for x in range(128))})
    return radicals


def section_shadows(table):
    pairs = list(combinations(range(6),2))
    return [sum((table[0][j] ^ table[1<<a][j] ^ table[1<<b][j] ^
                 table[(1<<a)|(1<<b)][j]) << k for k,(a,b) in enumerate(pairs))
            for j in range(3)]


def check_sections(values, sections, blades, transports):
    assert len(sections) == 127
    expensive = []
    for n,circuit in enumerate(sections,1):
        pivot = n & -n
        cols = [e | (pivot if n & e else 0) for i in range(7) if (e:=1<<i) != pivot]
        points = [0]
        for c in cols:
            points += [p ^ c for p in points]
        assert len(set(points)) == 64 and all((p & n).bit_count()%2 == 0 for p in points)
        lower = [values[p] for p in points]
        check_table(6,circuit,lower)
        # On the parallel translate the same gates suffice up to free affine terms.
        for j in range(3):
            delta = [values[p][j] ^ values[p^pivot][j] for p in points]
            lin = sum((delta[1<<i] ^ delta[0]) << i for i in range(6))
            assert all(d == delta[0] ^ ((lin & x).bit_count()%2) for x,d in enumerate(delta))
        cost = len(circuit[0])
        assert cost <= 6
        if cost == 6:
            shadow = section_shadows(lower)
            assert len(set(sums(shadow))) == 8
            assert not flat_five_on_six(shadow,blades)
            # Independent lower route to the pinned six-input general-circuit
            # certificates. A change of basis preserves the physical cost.
            base,columns = transports.pop(n)
            assert tuple(base) in {(513,1040,4354),(16897,692,6289),(16897,692,1356)}
            assert len(columns) == 6 and set(points6 := sums(columns)) == set(range(64))
            new_shadows = section_shadows([lower[p] for p in points6])
            assert set(sums(new_shadows)) == set(sums(base))
            expensive.append(n)
    assert not transports
    return expensive


def main():
    records = json.loads(gzip.decompress((ROOT/'radical-twins.json.gz').read_bytes()))
    expected = ((3073,4112,33474),(3073,4112,33282),
                (330793,313700,301640),(920609,18772,4748))
    assert tuple(tuple(row['forms']) for row in records) == expected
    assert expected[-1] == tuple(seven_forms(283))
    radicals, heavy, star_values = [], [], []
    blades = {wedge(a,b) for a,b in combinations(range(1,64),2)}
    transports = [{} for _ in records]
    for index,normal,base,columns in json.loads((ROOT/'twins-section-transports.json').read_text()):
        assert 0 <= index < len(records) and normal not in transports[index]
        transports[index][normal] = base,columns
    assert sum(map(len,transports)) == 18
    for row,charts in zip(records,transports,strict=True):
        table = truth_table(row['forms'])
        check_table(7,(row['gates'],row['outputs']),table)
        radicals.append(radical_sets(table))
        heavy.append(check_sections(table,row['sections'],blades,charts))
        if all(len(kernel) == 2 for kernel in radicals[-1]):
            directions = [0] + [max(kernel) for kernel in radicals[-1]]
            values = []
            for column in range(1,8):
                a,b,c,d = [i for i in range(1,8) if (i & column).bit_count()%2]
                assert directions[a] ^ directions[b] ^ directions[c] == directions[d]
                x,y = directions[b],directions[c]
                polar = [table[0][j] ^ table[x][j] ^ table[y][j] ^ table[x^y][j] for j in range(3)]
                values.append(sum(polar[j] for j in range(3) if a >> j & 1)%2)
            star_values.append(values)

    assert radicals[0] == radicals[1] and radicals[2] == radicals[3]
    assert all(set.intersection(*r) == {0} for r in radicals)
    assert [len(r) for r in radicals[0]] == [8,8,2,2,2,2,2]
    assert [len(r) for r in radicals[2]] == [2]*7
    assert star_values == [[0]*7,[1]*7]
    assert heavy[:2] == [[],[64,66]]
    assert heavy[2] == heavy[3] == [64,67,69,70,121,122,124,127]
    assert [len(row['gates']) for row in records] == [6,6,6,7]
    print('Two essential pairs have identical radicals for each nonzero output mask. '
          'One pair has 0 versus 2 expensive sections; the other has the same 8 '
          'expensive directions and full flat costs 6 versus 7.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable Python assertions')
    main()

#!/usr/bin/env python3
"""Verify the field circuit, a six-gate circuit on every hyperplane and the
four-flat-product obstruction on every codimension-two section. The comparison
to unrestricted circuits uses the dimension and first-gate argument in PROOF.md.
"""
from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def multiply(a, b):
    p = 0
    for j in range(4):
        if b >> j & 1:
            p ^= a << j
    while p.bit_length() > 4:
        p ^= 19 << (p.bit_length() - 5)
    return p


FIELD = [multiply(x & 15,x >> 4) & 7 for x in range(256)]


def sums(rows):
    s = [0]
    for r in rows:
        s += [v^r for v in s]
    return s


def circuit_values(n, gates, outputs):
    assert all(len(g)==2 and all(0<a<1<<n for a in g) for g in gates)
    assert len(outputs)==3 and all(0<=m<1<<(n+len(gates)) for m in outputs)
    values = []
    for x in range(1<<n):
        w=x
        for j,(a,b) in enumerate(gates):
            w |= (((x&a).bit_count() & (x&b).bit_count() & 1) << (n+j))
        values.append(sum(((w&m).bit_count()&1)<<i for i,m in enumerate(outputs)))
    return values


def check_hyperplanes():
    g = ((80,33),(96,56),(48,67),(16,101),(32,26),(64,29))
    vals = circuit_values(7,g,(4512,6784,3488))
    # A restriction may contain free linear terms. The same check certifies
    # both the physical witness and the action on the target, point by point.
    seen = set()
    for a,b,c,d in product(range(16),repeat=4):
        if multiply(a,d)^multiply(b,c) != 1:
            continue
        cols = [multiply(a,u)|(multiply(c,u)<<4) for u in (1,2,4,8)]
        cols += [multiply(b,u)|(multiply(d,u)<<4) for u in (1,2,4)]
        points = sums(cols)
        key = frozenset(points)
        if key in seen:
            continue
        assert len(key)==128
        delta = [v ^ FIELD[p] for v,p in zip(vals,points)]
        assert sums([delta[1<<i] for i in range(7)]) == delta
        seen.add(key)
    assert len(seen)==255


PAIRS = tuple(combinations(range(6),2))


def blade(a,b):
    return sum((((a>>i & b>>j)^(a>>j & b>>i)) & 1)<<k for k,(i,j) in enumerate(PAIRS))


def check_codimension_two():
    blades = {blade(a,b) for a,b in combinations(range(1,64),2) if b<a^b}
    assert len(blades)==651
    maximum = Counter()
    for i,j in combinations(range(8),2):
        free = [k for k in range(8) if k not in (i,j)]
        tails = [sums([1<<s for s in free if s>p]) for p in (i,j)]
        for r,s in product(*tails):
            cols = [(1<<k) | ((r>>k&1)<<i) | ((s>>k&1)<<j) for k in free]
            entries = [FIELD[a^b]^FIELD[a]^FIELD[b] for a,b in combinations(cols,2)]
            forms = [sum((tag>>k&1)<<m for m,tag in enumerate(entries)) for k in range(3)]
            space = sums(forms)
            assert len(set(space))==8 and not blades.intersection(space)
            # Every blade of a putative four-dimensional flat ambient is in
            # its unique nonzero coset modulo the target. A generating set
            # needs at least four distinct blades in that coset.
            counts = Counter(min(d^q for q in space) for d in blades)
            width = max(counts.values())
            if width>=4:
                for tag,n in counts.items():
                    if n>=4:
                        generators = [tag^q for q in space if tag^q in blades]
                        assert not set(forms) <= set(sums(generators))
            maximum[width]+=1
    assert sum(maximum.values())==10795
    print('10,795 codimension-two kernels, maximum single-coset blade counts:',dict(maximum))


def main():
    cert=json.loads((HERE/'field-upper.json').read_text())
    assert len(cert['gates'])==8
    assert circuit_values(8,cert['gates'],cert['outputs'])==FIELD
    check_hyperplanes()
    check_codimension_two()
    print('GF(16) lower three bits: 256 output checks, 255 six-product slices.')


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Enable Python assertions')
    main()

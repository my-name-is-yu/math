#!/usr/bin/env python3
"""Check the fixed seven-input slice and the seven flat gates for every slope.

The checker evaluates the 140 supplied circuits directly. It verifies each
coordinate action and covers all slope classes without searching for circuits.
The unrestricted lower bound on the slice is an external C+P result.
"""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
FORMS = (920609,18772,4748)
PAIRS = tuple(combinations(range(7),2))
GENERATORS = (
    ((93,13,22,110,81,73,103),(2,4,1)),
    ((121,34,108,8,16,32,64),(3,2,4)),
)


def sums(rows):
    values = [0]
    for row in rows:
        values += [v^row for v in values]
    return values


def parity(mask):
    return mask.bit_count()%2


def packed(rows):
    return sum(row << (7*i) for i,row in enumerate(rows))


def shadow_value(q,x):
    return sum((q>>k & 1)*(x>>a & 1)*(x>>b & 1) for k,(a,b) in enumerate(PAIRS))%2


def output_mask(rows,x):
    return sum(parity(row&x)<<i for i,row in enumerate(rows))


def target(slope,x):
    a = x&127
    return sum((shadow_value(q,a) ^ (x>>7 & parity(a & (slope>>(7*i)))))<<i
               for i,q in enumerate(FORMS))


def verify_table(row):
    slope,gates,outputs = row['slope'],row['gates'],row['outputs']
    assert 0 <= slope < 1<<21 and len(gates) == 7 and len(outputs) == 3
    assert all(len(gate) == 2 and all(0 < a < 256 for a in gate) for gate in gates)
    assert all(0 <= m < 1<<15 for m in outputs)
    for x in range(256):
        wires=x
        for j,(a,b) in enumerate(gates):
            wires |= (parity(a&x) & parity(b&x)) << (8+j)
        assert output_mask(outputs,wires) == target(slope,x)


def shear_basis():
    vals = [target(0,x) for x in range(128)]
    shears=[]
    for u in range(128):
        delta = [vals[x^u]^vals[x]^vals[u] for x in range(128)]
        rows = [sum((delta[1<<j]>>i & 1)<<j for j in range(7)) for i in range(3)]
        assert all(output_mask(rows,x) == delta[x] for x in range(128))
        shears.append(packed(rows))
    basis=[]
    for v in shears:
        for a in basis:
            v=min(v,v^a)
        if v:
            basis=sorted([*basis,v],reverse=True)
    assert len(basis)==7 and set(shears)==set(sums(basis))
    return basis


def reduce_slope(v,basis):
    for a in basis:
        v = min(v,v^a)
    return v


def action(cols,out,v):
    rows = [(v>>(7*i))&127 for i in range(3)]
    # The new x coefficient on coordinate j is the old slope at cols[j],
    # acted on by the three output rows.
    tags = [output_mask(out,output_mask(rows,c)) for c in cols]
    return packed([sum((t>>i & 1)<<j for j,t in enumerate(tags)) for i in range(3)])


def check_action(cols,out,basis):
    points = sums(cols)
    assert set(points)==set(range(128)) and set(sums(out))==set(range(8))
    diff=[output_mask(out,target(0,p))^target(0,x) for x,p in enumerate(points)]
    assert sums([diff[1<<i] for i in range(7)])==diff
    assert all(reduce_slope(action(cols,out,h),basis)==0 for h in basis)


def verify():
    certs=json.loads((HERE/'upper.json').read_text())
    anchors={row['slope'] for row in certs}
    assert len(anchors)==len(certs)==140
    basis=shear_basis()
    free=[1<<i for i in range(21) if reduce_slope(1<<i,basis)==1<<i]
    quotient=set(sums(free))
    assert len(free)==14 and anchors<=quotient
    for cols,out in GENERATORS:
        check_action(cols,out,basis)
    sizes=Counter()
    seen=set()
    for row in certs:
        verify_table(row)
        start=row['slope']
        assert start not in seen
        todo=[start]
        seen.add(start)
        for v in todo:
            for cols,out in GENERATORS:
                w=reduce_slope(action(cols,out,v),basis)
                assert w in quotient
                if w not in seen:
                    seen.add(w)
                    todo.append(w)
        sizes[len(todo)]+=1
    assert seen==quotient and len(seen)*(1<<len(basis))==1<<21
    print('140 seven-product circuits verified on all 256 inputs; '
          '16,384 shear classes cover all 2,097,152 labeled slopes.')
    print('Orbit size multiplicities:',dict(sorted(sizes.items())))


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Enable Python assertions')
    verify()

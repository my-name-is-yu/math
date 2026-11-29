"""Check all exceptional birth-four repairs directly on all 256 assignments.
Pass the collision manifest written by birth_four.cpp.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

def span(gens):
    words=[0]
    for g in gens:
        words += [w ^ g for w in words]
    return words

if not __debug__:
    raise SystemExit("Enable Python assertions")

inputs=[sum(((x>>i)&1)<<x for x in range(256)) for i in range(8)]
linear=span(inputs)
monomials=[inputs[i]&inputs[j] for i,j in combinations(range(8),2)]
types=Counter()
for line in Path(sys.argv[1]).read_text().splitlines():
    a,b,c,d,e,g,p,q,v,w,diff=map(int,line.split())
    prefix=[linear[a]&linear[b],linear[c]&linear[d],linear[e]&linear[g]]
    old=span(inputs+prefix)
    birth,second=old[p]&old[q],old[v]&old[w]
    # The recorded difference represents the return modulo the three prefix
    # wires and affine inputs. This is independently checked as a truth table.
    decoded=0
    for i,m in enumerate(monomials):
        if diff>>i&1: decoded ^= m
    assert birth^second^decoded in old
    # Change the factor basis to get a linear factor L. The other nonlinear
    # part is uv+(u+v)g, which equals (u+g)(v+g)+g.
    l=next(f for f in (p,q,p^q) if f<256)
    f=next(t for t in (p,q) if t>=256)
    form=f>>8
    if form==5: u,v=a,b
    elif form==6: u,v=c,d
    else: raise AssertionError(form)
    assert e==u^v
    paid=linear[l] & linear[(f&255)^g]
    light=linear[l] & linear[u^g] & linear[v^g]
    assert light.bit_count()==32
    assert birth^paid^light in old
    types[(a,b,c,d,e,g,p,q)]+=1
assert sorted(types.values())==[128]*6
print('768 pairs; 6 distinct birth prefixes, each with 128 tested partners;'
      ' every paid product and weight-32 representative verified on all 256 inputs.')

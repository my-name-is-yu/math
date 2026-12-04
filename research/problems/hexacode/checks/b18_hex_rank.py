"""Verify the ordinary GF(2) CP rank of the six-site hexacode determinant tensor.

Run b18_hex.py --deletions FILE first. Each line of FILE is a two-term deletion
representing an orbit under symmetries preserving the 3|3 partition.
"""
import argparse
from itertools import product
from pathlib import Path
from b18_hex import pure_word
from b18_finite import rank

ROWS=((1,2),(4,8),(16,32),(21,42),(57,30),(45,54))
PURE=[pure_word(w) for w in product((1,2,3),repeat=3)]


def inverse_rows(t):
    rows=[((t>>(8*i))&255)|(256<<i) for i in range(8)]
    for k in range(8):
        pivot=next((j for j in range(k,8) if rows[j] & (1<<k)),None)
        if pivot is None:
            return None
        rows[k],rows[pivot]=rows[pivot],rows[k]
        for j in range(8):
            if j!=k and rows[j] & (1<<k):
                rows[j]^=rows[k]
    return [r>>8 for r in rows]


def found_eight(t):
    rows=inverse_rows(t)
    if rows is None:
        return None
    def dot(a,b):
        return (a&b).bit_count() & 1
    def apply(a):
        return sum(dot(r,a)<<i for i,r in enumerate(rows))
    # t's bytes enumerate the upper three sites, as opposed to the lower three.
    uv=[(a,b,apply(a)) for a in PURE for b in PURE if dot(apply(a),b)]
    edges=[0]*len(uv)
    for j,(_,v,w) in enumerate(uv):
        for i in range(j):
            if not (dot(v,uv[i][2]) or dot(w,uv[i][1])):
                edges[j] |= 1<<i
                edges[i] |= 1<<j
    def extend(candidates,need):
        if not need:
            return []
        if candidates.bit_count()<need:
            return False
        while candidates:
            # Branch in ascending label order, discarding earlier candidates.
            bit=candidates & -candidates
            i=bit.bit_length()-1
            candidates ^= bit
            tail=extend(candidates & edges[i],need-1)
            if tail is not False:
                return [i]+tail
            if candidates.bit_count()<need:
                return False
        return False
    clique=extend((1<<len(uv))-1,8)
    if clique is False:
        return False
    terms=[sum(uv[i][1]<<(8*j) for j in range(8) if uv[i][0]&(1<<j)) for i in clique]
    check=0
    for term in terms:
        check ^= term
    assert check==t
    return terms


def main(deletions):
    t=sum((rank([row[(s>>i)&1] for i,row in enumerate(ROWS)])==6)<<s for s in range(64))
    assert t==0x153e6ff67bde7ca8
    # The upper eight bytes in a 3-site product must be absent.
    assert len(set(PURE))==27 and max(PURE)==255
    assert found_eight(t) is False
    singles=0
    for word in product((1,2,3),repeat=6):
        result=found_eight(t^pure_word(word))
        if result is not None:
            assert result is False
            singles+=1
    print('rank >9; invertible one-term deletions checked',singles,flush=True)
    checked=0
    for line in Path(deletions).read_text().splitlines():
        delta=int(line,16)
        result=found_eight(t^delta)
        if result is None:
            continue
        checked+=1
        if result is not False:
            raise AssertionError(('rank <=10', hex(delta), result))
    assert checked == 575, checked
    print('rank >10; invertible orbit representatives checked',checked)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('deletions')
    main(parser.parse_args().deletions)

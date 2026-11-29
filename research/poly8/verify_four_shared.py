"""Audit the exclusion of four general slots and seventeen single-place output slots for P7.

The helper counts all left multisets. This verifier checks that the supplied
over-approximations cover them and tests every relative right slot ordering.
It does not search general 21-product decompositions with five or more shared slots.
"""

import argparse
from collections import defaultdict
from functools import cache
from itertools import permutations, product
from math import comb
from pathlib import Path
import subprocess

from crt_sat import local_spaces
from verify_rank7 import require

RANKS = (3,3,3,6,6,1)
ALL = (1 << 16) - 1
PERMS = tuple(permutations(range(4)))


@cache
def move(mask, p):
    result = 0
    for slots in range(16):
        if mask >> slots & 1:
            image = sum(1 << p[i] for i in range(4) if slots >> i & 1)
            result |= 1 << image
    return result


@cache
def survivors(left, right):
    return min(4-(a|b).bit_count() for a in range(16) if left >> a & 1
               for b in range(16) if right >> b & 1)


def catalogue(binary, places, expected):
    masks = [sum(1 << i for i,P in enumerate(places) if u in P) for u in range(128)]
    raw = subprocess.check_output([binary],input=' '.join(map(str,masks)),text=True).splitlines()
    count,retained,classes = map(int,raw[0].split())
    require(count == comb(130,4) and (retained,classes) == expected, "wrong multiset coverage")
    groups = defaultdict(list)
    frequencies = {}
    seen = set()
    tally = 0
    single = {mask:4-max(s.bit_count() for s in range(16) if mask >> s & 1)
              for mask in {int(k) for line in raw[1:] for k in line.split()[:6]}}
    for line in raw[1:]:
        *row,n = map(int,line.split())
        key = tuple(row)
        require(len(row)==6 and key not in seen and n>0, "bad signature")
        seen.add(key)
        frequencies[key] = n
        groups[tuple(single[k] for k in key)].append(key)
        tally += n
    require(tally==retained and classes==len(seen), "incomplete catalogue")
    return groups,frequencies


def cover_table(filename,ranks):
    rows = defaultdict(set)
    for line in Path(filename).read_text().splitlines():
        digits,*fields = line.split()
        h = tuple(map(int,digits))
        row = tuple(map(int,fields))
        require(len(h)==len(row)==6 and sum(h)==5 and all(0<=n<=r for n,r in zip(h,ranks)),
                "bad deficit")
        require(all((0<k<=ALL and k&1) if x else k==0 for x,k in zip(h,row)), "bad local mask")
        rows[h].add(row)
    return rows


def allowed_ids(rows, pos, keys, accept):
    # Pack row indices into bitsets once. Queries then intersect at most six bitsets.
    index = defaultdict(int)
    for j,row in enumerate(rows):
        index[row[pos]] |= 1 << j
    return {key:sum(bits for k,bits in index.items() if accept(key,k)) for key in keys}


def check(groups, proof, ranks):
    exceptions = set()
    cases = covered = representative_pairs = 0
    for h in product(*(range(min(4,r)+1) for r in ranks)):
        if sum(h)!=5:
            continue
        cases += 1
        places = [i for i in range(6) if h[i]]
        queries = {tuple(row[i] for i in places) for limits,rows in groups.items()
                   if all(limits[i]>=h[i] for i in places) for row in rows}
        if not queries:
            require(not proof.get(h), "unneeded deficit table")
            continue
        base = [tuple(row[i] for i in places) for row in proof[h]]
        require(bool(base), "uncovered deficit")
        images = sorted({tuple(move(k,p) for k in row) for row in base for p in PERMS})
        # A row with fewer killable subsets is harder to exclude. Its negative
        # result covers every query whose killable families contain that row.
        coverage = [allowed_ids(images,j,{row[j] for row in queries},lambda q,k:q&k==k)
                    for j in range(len(places))]
        for row in queries:
            matches = coverage[0][row[0]]
            for j in range(1,len(row)):
                matches &= coverage[j][row[j]]
            require(matches!=0, "uncovered real tuple")
        # Both sides use the same cover. One side can be fixed in its stored
        # orientation. All permutations of the opposite side remain in images.
        compatible = [allowed_ids(images,j,{row[j] for row in base},
                      lambda a,b:survivors(a,b)>=h[i]) for j,i in enumerate(places)]
        for row in base:
            rights = compatible[0][row[0]]
            for j in range(1,len(row)):
                rights &= compatible[j][row[j]]
            while rights:
                bit=rights & -rights
                other=images[bit.bit_length()-1]
                rights-=bit
                oriented=min(tuple((move(a,p),move(b,p)) for a,b in zip(left,right))
                             for left,right in ((row,other),(other,row)) for p in PERMS)
                exceptions.add((h,oriented))
        covered += len(queries)
        representative_pairs += len(base)*len(images)

    print(f"{cases} deficit vectors, {covered} projected signatures, {representative_pairs} oriented cover pairs")
    return cases,exceptions


def controls():
    # Directly enumerate all linear sections of a two-dimensional test dual
    # onto the line through 1, fixing 1. Either image of 2 is possible.
    controls=[]
    for forms in product((1,2,3),repeat=4):
        images = [tuple(((u&1) ^ (bit*(u>>1))) for u in forms) for bit in (0,1)]
        direct = 0
        for slots in range(16):
            kill = any(all(not (slots>>j&1) or not row[j] for j in range(4)) for row in images)
            sums = {0}
            for j,u in enumerate(forms):
                if slots>>j&1:
                    sums |= {v^u for v in sums}
            require(kill == (1 not in sums), "section criterion failed on two-bit control")
            direct |= int(kill)<<slots
        controls.append((images,direct))
    for (left,lmask),(right,rmask) in product(controls,repeat=2):
        want = min(sum(x*y for x,y in zip(a,b)) for a,b in product(left,right))
        require(survivors(lmask,rmask)==want, "bilateral section control failed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("catalogue_binary")
    parser.add_argument("span_binary")
    args = parser.parse_args()
    controls()
    groups,_=catalogue(args.catalogue_binary,local_spaces(7),(486287,297703))
    table=cover_table("proofs/rank7-four-shared.txt",RANKS)
    cases,possible=check(groups,table,RANKS)
    require(cases==176 and sum(map(len,table.values()))==9711 and not possible,"six-place exclusion failed")
    del groups
    from verify_jet_shared import check_jets
    check_jets(args.catalogue_binary,args.span_binary)
    print("both CRT layouts require at least five outputs supported at multiple places")

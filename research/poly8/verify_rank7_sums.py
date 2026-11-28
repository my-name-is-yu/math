"""Check the additive restrictions on a putative size-20 P7 algorithm.

This stage certifies the one-sided zero sums from restricted tensor ranks,
including the supplementary quotient and multiset certificates. The
rectangular rank check supplies distinctness and the C++ set verifier handles
the final finite geometry. The two input lists are never identified.
"""

import argparse
from itertools import combinations
from math import comb
from pathlib import Path
import subprocess

from verify_rank7 import (basic_bound, flip, forced_forms, images, linear_span,
                          mask_of, members, profiles_exist, replay, require,
                          restrictions, translate)

ANCHORS = (1,64,127)


def matrices(basis):
    return [sum(1 << (7*i+j) for i,a in enumerate(basis) for j in range(7)
                if ((a << j) >> t) & 1) for t in range(13)]


def additional_bounds(binary, levels):
    original = {}
    for line in Path("proofs/rank7-restrictions.txt").read_text().splitlines():
        if line.startswith("#"):
            continue
        _, rows, points = line.split("|")
        original[tuple(int(x,16) for x in rows.split())] = [int(x,16) for x in points.split()]
    quotient, profiles = [], []
    for line in Path("proofs/rank7-sum-restrictions.txt").read_text().splitlines():
        if line.startswith("#"):
            continue
        fields, rows = line.split("|")
        method, bound = fields.split()
        basis = tuple(int(x,16) for x in rows.split())
        require(basis in original and 0<int(bound)<=7*len(basis), "invalid supplement")
        entry = (basis,int(bound))
        if method=="quotient":
            quotient.append(entry)
        else:
            require(method=="profiles", "unknown proof rule")
            profiles.append(entry)
    stream = []
    for idx,(basis,bound) in enumerate(quotient):
        stream.append(" ".join(map(str,(idx,len(basis),13,bound-1,*matrices(basis)))))
    result = subprocess.run([binary,"0"], input="\n".join(stream)+"\n", text=True,
                            capture_output=True, check=True)
    decisions = result.stdout.splitlines()
    require(len(decisions)==len(quotient),"incomplete quotient replay")
    for idx,((basis,bound),line) in enumerate(zip(quotient,decisions)):
        i,b,status,_,_ = line.split()
        require((int(i),int(b),status)==(idx,bound-1,"NO"), "unproved supplementary bound")
        for image in images(mask_of(linear_span(basis))):
            levels[image] = max(bound,levels.get(image,0))
    for basis,bound in profiles:
        k=len(basis)
        coords=linear_span(basis)
        fixed=forced_forms(basis,original[basis])
        caps=[]
        for sub,dual in restrictions(k):
            key=mask_of(coords[i] for i in sub)
            lower=levels[key] if key in levels else basic_bound(key)
            caps.append((dual,bound-1-lower))
        found,_=profiles_exist(k,bound-1,fixed,caps)
        require(not found, "supplementary profile is feasible")
        for image in images(mask_of(coords)):
            levels[image]=max(bound,levels.get(image,0))
    print(f"supplement: {len(quotient)} complete quotient tests, {len(profiles)} profile exclusions",
          flush=True)


def circuits(levels, budget=20):
    # Fixed anchors occupy three slots. Duplicate-free profiles follow from
    # the independently verified rectangular and non-evaluation bounds.
    forms = set(range(1,128))-set(ANCHORS)
    forbidden = set()
    for small,dual in restrictions(7):
        domain=mask_of(small)
        bound=levels[domain] if domain in levels else basic_bound(domain)
        cap=budget-bound-sum((dual>>p)&1 for p in ANCHORS)
        require(cap>=0,"inconsistent fixed anchors")
        if cap<=3:
            pts=sorted(forms.intersection(members(dual)))
            forbidden.update(combinations(pts,cap+1))
    def allowed(subset):
        return all(t not in forbidden for j in range(1,len(subset)+1)
                   for t in combinations(subset,j))
    triples,quads=[],[]
    for a,b in combinations(sorted(forms),2):
        c=a^b
        if c>b and c in forms and allowed((a,b,c)):
            triples.append((a,b,c))
    for a,b,c in combinations(sorted(forms),3):
        d=a^b^c
        if d>c and d in forms and allowed((a,b,c,d)):
            quads.append((a,b,c,d))
    return triples,quads


def symmetries(quads):
    free=set(range(1,128))-set(ANCHORS)
    actions=[]
    for act in (flip,translate):
        perm={u:sum(((act(1<<i,6)&u).bit_count()%2)<<i for i in range(7)) for u in range(128)}
        require({perm[u] for u in free}==free and {perm[u] for u in ANCHORS}==set(ANCHORS),
                "symmetry moved free forms into anchors")
        require({perm[u] for u in (54,91,109)}=={54,91,109}, "symmetry moved the allowed triple")
        actions.append(perm)
    indices={s:i for i,s in enumerate(quads)}
    remaining=set(quads)
    roots=[]
    while remaining:
        q=min(remaining)
        roots.append(indices[q])
        seen,ready={q},[q]
        while ready:
            value=ready.pop()
            for perm in actions:
                image=tuple(sorted(perm[x] for x in value))
                if image not in seen:
                    seen.add(image)
                    ready.append(image)
        require(seen<=remaining,"incomplete orbit of allowed parallelograms")
        remaining-=seen
    return roots


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("quotient_checker",type=Path)
    parser.add_argument("--set-checker",type=Path)
    parser.add_argument("--emit",type=Path)
    parser.add_argument("--check-escape-capacities",action="store_true")
    args=parser.parse_args()
    levels=replay(Path("proofs/rank7-restrictions.txt"))
    additional_bounds(str(args.quotient_checker.resolve()),levels)
    if args.check_escape_capacities:
        from verify_local_escapes import check_capacities
        check_capacities(levels)
    triples,quads=circuits(levels)
    require(triples==[(54,91,109)] and len(quads)==1004,"sum catalogue mismatch")
    # A pair sum in the set requires a zero-sum triple. Every collision
    # of two different pairs belongs to one of the three pairings of a quad.
    pair_count=comb(17,2)
    possible_sums=127-17+3*len(triples)
    min_quads=(pair_count-possible_sums+2)//3
    require(min_quads==8 and 4*min_quads>17,"intersecting seed not forced")
    roots=symmetries(quads)
    stream=[f"{len(triples)} {len(quads)} {len(roots)}"]
    stream.extend(" ".join(map(str,row)) for row in [*triples,*quads])
    stream.append(" ".join(map(str,roots)))
    inputs="\n".join(stream)+"\n"
    if args.emit:
        args.emit.write_text(inputs)
    print(f"allowed sum-zero triples={len(triples)}, quadruples={len(quads)}, orbits={len(roots)}",flush=True)
    if args.set_checker:
        subprocess.run([str(args.set_checker.resolve())],input=inputs,text=True,check=True)
        print("With the verified rectangular bound, P7 general bilinear rank >= 21.")

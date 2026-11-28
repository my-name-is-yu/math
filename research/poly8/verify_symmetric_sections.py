"""Audit all five shared symmetric slots for the specified eight-term CRT frames.

This reconstructs each subspace and its local intersections. A two-/three-bit
control counts successes by actual retractions. Six or more mixed slots in
any of the seven layouts are outside this finite certificate.
"""

import argparse
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import comb, prod
from pathlib import Path
import subprocess

from crt_seed import polynomial_remainder
from symmetries import reverse, shift_polynomial
from verify_rank7 import linear_span, multiply, require
from verify_rank7_flats import echelon
from verify_residuals import residue, scalar_rank
from verify_jet_shared import residual_job


def gaussian(n,k):
    return (prod(2**n-2**j for j in range(k)) //
            prod(2**k-2**j for j in range(k)))


def subspaces(n,s):
    for pivots in combinations(range(n),s):
        rows=[[(1<<p)|u for u in linear_span(1<<i for i in range(p) if i not in pivots)]
              for p in pivots]
        yield from product(*rows)


def geometry(parts,s):
    # Choose common coordinates making each intersection easy to compare.
    # The explicit inverse table also verifies that each relabelling is linear.
    basis=[]
    address={0:0}
    for v in [p for _,_,L in parts for p in L]+[1<<i for i in range(s)]:
        if v not in address:
            bit=1<<len(basis)
            basis.append(v)
            address.update({x^v:j|bit for x,j in address.items()})
    require(linear_span(basis)==list(sorted(address,key=address.get)) and len(address)==1<<s,
            "invalid common coordinate system")
    return tuple(sorted((r,sum(1<<address[x] for x in L)) for _,r,L in parts))


def count(binary,n,places,ranks,threshold):
    types=Counter()
    totals=Counter()
    for s in range(1,min(n,5)+1):
        for basis in subspaces(n,s):
            pts=linear_span(basis)
            parts=[]
            for P,r in zip(places,ranks):
                L=tuple(j for j,v in enumerate(pts) if v in P)
                if L:
                    parts.append((len(L),r,L))
            totals[s]+=1
            # Select s-t independent original forms modulo the intersection.
            # Their span can be killed by a section; an empty intersection
            # permits killing all five slots.
            if sum(min(r,5-s+k.bit_length()) for k,r,_ in parts)>=threshold:
                types[s,geometry(sorted(parts),s)]+=1
        require(totals[s]==gaussian(n,s),"incomplete subspace enumeration")
    data=[str(threshold)]
    for (s,local),multiplicity in types.items():
        data.append(' '.join(map(str,(s,multiplicity,len(local),*(x for pair in local for x in pair)))))
    lines=subprocess.check_output([binary],input='\n'.join(data)+'\n',text=True).splitlines()
    require(len(lines)==5,"missing span dimensions")
    spanning={}
    successes=kept=0
    for i,line in enumerate(lines,1):
        s,k,positive=map(int,line.split())
        expect=comb(2**s+3,5)-sum(gaussian(s,d)*v for d,v in spanning.items())
        require(s==i and k==expect,"wrong number of spanning multisets")
        spanning[s]=k
        kept+=k*sum(v for (dim,_),v in types.items() if dim==s)
        successes+=positive
    total=sum(totals[s]*spanning[s] for s in totals)
    require(total==comb(2**n+3,5),"incomplete raw coverage")
    return total,kept,len(types),successes


def controls(binary):
    for n,places,ranks in [(2,[{1},{2},{3}],[1,1,1]),
                           (3,[{1},{1},{2,4,6}],[4,3,3])]:
        # Enumerate all retractions on the ambient dual that fix each local
        # point. Evaluate the same five forms using independent sections.
        projections=[]
        for P in places:
            maps=[linear_span(cols) for cols in product(sorted({0}|P),repeat=n)]
            projections.append([row for row in maps if all(row[u]==u for u in P)])
        direct=0
        for forms in combinations_with_replacement(range(1,2**n),5):
            savings=0
            for r,local in zip(ranks,projections):
                alive={sum(bool(p[u])<<j for j,u in enumerate(forms)) for p in local}
                savings+=min(r,min((a&b).bit_count() for a,b in product(alive,repeat=2)))
            direct+=savings>=6
        result=count(binary,n,places,ranks,6)
        require(result[-1]==direct and (n!=3 or direct>0),"small direct control failed")
        print(f"dimension {n} control: {direct}/{result[0]} pass by both methods")


def evaluations(width,orders,quadratic):
    at0,at1,inf=orders
    masks=[[(1<<j)&((1<<at0)-1) for j in range(width)],
           [shift_polynomial(1<<j,width)&((1<<at1)-1) for j in range(width)]]
    fields=([7] if quadratic else [])+[11,13]
    masks.extend([[polynomial_remainder(1<<j,m) for j in range(width)] for m in fields])
    masks.append([1<<(width-1-j) if width-1-j<inf else 0 for j in range(width)])
    return masks,[1<<at0,1<<at1,*fields,1<<inf]


def check_twelve(binary,places,inputs,mods,ranks):
    cases=set()
    jobs=[]
    for row in Path("proofs/rank8-symmetric-five-components.txt").read_text().splitlines():
        *columns,i=map(int,row.split())
        F=tuple(columns)
        require(len(F)==5 and F==tuple(sorted(F)) and all(1<=u<256 for u in F)
                and F not in cases and 0<=i<len(mods),"invalid shared multiset")
        cases.add(F)
        S=linear_span(F)
        saved=[]
        for E,r in zip(places,ranks):
            K=[s for s in range(32) if all(v not in E or j&~s for j,v in enumerate(S))]
            saved.append(min(r,min(5-(a|b).bit_count() for a,b in product(K,repeat=2))))
        require(sum(saved)==6,"multiset has no forced local budget")
        jobs.append(residual_job(len(jobs),F,F,i,ranks[i]-saved[i],inputs,mods,symmetric=True))
    require(len(cases)==12,"incomplete multiset witnesses")
    results=subprocess.check_output([binary],input='\n'.join(jobs)+'\n',text=True).splitlines()
    require(len(results)==12 and all(row.split()[:2]==[str(i),"EXCLUDED"]
            for i,row in enumerate(results)),"unproved symmetric component")
    print("all twelve real five-slot survivors excluded by their designated local budget")


def pure_orbit(out):
    pure=frozenset(w for w in range(1,1<<15) if sum(bool(residue(w,row)) for row in out)==1)
    pending=[pure]
    seen={pure}
    for A in pending:
        for f in (reverse,shift_polynomial):
            B=frozenset(f(w,15) for w in A)
            if B not in seen:
                pending.append(B)
                seen.add(B)
    return seen


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("geometry_binary")
    parser.add_argument("span_binary")
    args=parser.parse_args()
    controls(args.geometry_binary)
    local_ranks={2:1,4:3,7:3,8:5,11:6,13:6}
    for m,r in local_ranks.items():
        scalar_rank(args.span_binary,m.bit_length()-1,m,r)
    frames=set()
    for orders,quad,orbit_size,expected in [((2,2,3),True,3,(591207738,408,0)),
                                           ((3,3,1),True,3,(702312047,798,12)),
                                           ((3,3,3),False,1,(211481197,511,0))]:
        inputs,mods=evaluations(8,orders,quad)
        outputs,_=evaluations(15,orders,quad)
        coords=[sum(((v>>j)&1)<<k for k,v in enumerate(row))
                for row,m in zip(outputs,mods) for j in range(m.bit_length()-1)]
        require(len(coords)==len(echelon(coords))==15,"output CRT is not invertible")
        for X,Y,m in zip(inputs,outputs,mods):
            require(all(polynomial_remainder(multiply(X[i],X[j]),m)==Y[i+j]
                        for i,j in product(range(8),repeat=2)),"wrong local multiplication")
        ranks=[local_ranks[m] for m in mods]
        places=[set(linear_span([sum(((v>>j)&1)<<i for i,v in enumerate(X))
                                 for j in range(m.bit_length()-1)]))-{0} for X,m in zip(inputs,mods)]
        threshold=sum(ranks)-(25-5)
        total,remaining,types,hits=count(args.geometry_binary,8,places,ranks,threshold)
        print(f"{orders}, quadratic={quad}, savings={threshold}: {total} raw, {remaining} after dimension bound,"
              f" {types} coordinate types, {hits} pass",flush=True)
        require((remaining,types,hits)==expected,"unexpected finite section count")
        if hits:
            check_twelve(args.span_binary,places,inputs,mods,ranks)
        images=pure_orbit(outputs)
        require(len(images)==orbit_size and frames.isdisjoint(images),"unexpected orbit of pure outputs")
        frames.update(images)
    require(len(frames)==7,"incomplete frame union")

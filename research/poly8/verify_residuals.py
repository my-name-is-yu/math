"""Verify fixed residuals, the two-cubic obstruction, and the five-shared-product search.

A returned construction is tested against the coefficient tensor. A residual
exclusion keeps all unlisted triples fixed. The section argument separately
allows arbitrary supplementary products at a single CRT place.
"""

import argparse
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb
import subprocess

from crt_sat import local_spaces
from crt_seed import crt_images, polynomial_remainder
from jet_seed7 import images as jet_images
from residual_search import factors, instance, line, matrix, packed_tensor, pool, refactor
from symmetries import orbit, reverse, shift_polynomial
from verify_rank7 import linear_span, members, multiply, require, restrictions
from verify_rank7_flats import echelon, reduce_vector


def check_small(binary, witness_binary, seeds):
    # Independence of the other two factors means that the flattening rank
    # of every subset in this mode equals the rank of its selected columns.
    for label,terms in seeds.items():
        for m in range(3):
            a,b=(m+1)%3,(m+2)%3
            width=13 if b==2 else 7
            require(len(echelon(matrix(t[a],t[b],width) for t in terms))==22,
                    "opposite-pair flattening shortcut inapplicable")
        results=[]
        for k in range(1,6):
            jobs=[]
            for I in combinations(range(22),k):
                block=[terms[i] for i in I]
                if any(len(echelon(t[m] for t in block))==k for m in (0,1,2)):
                    continue
                _,targets,bases=instance(block)
                jobs.append(line(len(jobs),targets,bases,k-1))
            if jobs:
                log=subprocess.check_output([binary],input='\n'.join(jobs)+'\n',text=True).splitlines()
                require(len(log)==len(jobs) and all(row.split()[:2]==[str(i),"EXCLUDED"]
                        for i,row in enumerate(log)), "residual exclusion failed")
            results.append(len(jobs))
        print(f"{label}: complete through five slots; exact span tests after flattening {results}")
    # Positive recovery, including a rectangular mode and a genuine 2 -> 1 reduction.
    t=seeds['nist'][:4]
    for raw,budget in [(t,4),([(1,4,7),(1,4,3)],1)]:
        status,new=refactor(witness_binary,raw,budget)
        require(status=="FOUND" and packed_tensor(new)==packed_tensor(raw), "positive recovery failed")


def first_nist_support(binary, terms):
    # The previous outside-dimension certificate requires nullity at least four.
    # Every smaller qualifying subset would have more than one eight-element superset.
    possible=[I for I in combinations(range(22),8) if len(echelon(terms[i][2] for i in I))<=4]
    require(possible==[(5,6,7,8,10,11,15,18)],"wrong minimum relation support")
    block=[terms[i] for i in possible[0]]
    dims=tuple(len(echelon(t[m] for t in block)) for m in range(3))
    _,targets,bases=instance(block)
    point_span=echelon(targets)
    inside=[p for p in pool(len(bases[1]),len(bases[2])) if not reduce_vector(p,point_span)]
    require(dims==(7,7,4) and len(inside)==len(echelon(inside))==4, "rank-one count changed")
    require(refactor(binary,block,7)[0]=="EXCLUDED","critical residual is reducible")
    print("NIST: one critical eight-subset; flattenings 7,7,4; only four rank-one points in a seven-space")


def residue(mask, images):
    value=0
    for i in members(mask):
        value ^= images[i]
    return value


def local_goals(d,modulus):
    return [sum(((polynomial_remainder(1<<(i+j),modulus)>>k)&1)<<(d*i+j)
                for i in range(d) for j in range(d)) for k in range(d)]


def scalar_rank(binary,d,modulus,r):
    H=local_goals(d,modulus)
    P=pool(d,d)
    jobs=[' '.join(map(str,(b,len(H),len(P),b,0,*H,*P))) for b in (r-1,r)]
    result=subprocess.check_output([binary],input='\n'.join(jobs)+'\n',text=True).splitlines()
    require([line.split()[1] for line in result]==["EXCLUDED","FOUND"],"unverified local rank")


def coefficients_at_places(terms,images,out_images,moduli,ranks):
    places=[]
    for t,(u,v,w) in enumerate(terms):
        destinations=[i for i,row in enumerate(out_images) if residue(w,row)]
        require(len(destinations)==1,"constructed seed has a nonlocal output")
        places.append(destinations[0])
    require([places.count(i) for i in range(len(images))]==list(ranks),"wrong local product counts")
    # On each input basis pair the two evaluated coordinates multiply in
    # the advertised ring. The CRT output coordinates recover all 13 bits.
    coord=[sum(((row[j]>>k)&1)<<j for j in range(13))
           for row in out_images for k in range(max(row).bit_length())]
    require(len(echelon(coord))==13,"noninvertible CRT on outputs")
    for row,out,mod in zip(images,out_images,moduli):
        for i,j in product(range(7),repeat=2):
            require(polynomial_remainder(multiply(row[i],row[j]),mod)==out[i+j],
                    "wrong block multiplication")
    return places


def field_pair(places):
    # Restricting to units in F8 x F8 requires six active terms. Check how
    # many of the 49 units each of the 63 possible left forms can reach.
    units=[a | b<<3 for a in range(1,8) for b in range(1,8)]
    for u in range(1,64):
        w=sum((u&x).bit_count()%2 for x in units)
        require(w==(24 if (u&7 and u>>3) else 28),"wrong unit incidence")
    # Each pure count is <=5 by restriction to the opposite field (rank 6).
    # Padding to eleven nonzero left forms only relaxes the necessary constraints.
    for p,b in product(range(6),repeat=2):
        m=11-p-b
        if 28*(p+b)+24*m<49*6:
            continue
        require(3<=p<=5 and m>=1,"incorrect marginal case")
        for pure in combinations_with_replacement(range(1,8),p):
            for marked in range(1,8):
                require(any(7*sum((u&x).bit_count()%2 for u in pure)
                            <4*p-2+((marked&x).bit_count()%2) for x in range(1,8)),
                        "eleven-slot marginal survived")
    I=[i for i,j in enumerate(places) if j in (3,4)]
    E=crt_images(7)
    coords=[sum(((row[j]>>k)&1)<<j for j in range(7)) for row in E[3:5] for k in range(3)]
    require(len(echelon(coords))==6 and len(I)==12,"input projection not onto both fields")
    print("two cubic places: twelve original products; eleven excluded with independent factors")


def check_sections(places):
    # For every test subspace of up to five generator slots, construct a
    # complementary kernel whenever its intersection with the place is zero.
    total=0
    for points,_ in restrictions(7):
        if len(points)>31:
            continue
        W=set(points)
        basis=[v for _,v in echelon(points)]
        for U in places:
            if W & U:
                continue
            K=basis.copy()
            span=echelon([*K,*U])
            for j in range(7):
                v=1<<j
                if reduce_vector(v,span):
                    K.append(v)
                    span=echelon([*K,*U])
            require(len(K)+len(echelon(U))==len(span)==7,"no complementary kernel")
            total+=1
    print(f"{total} complementary kernels checked over the actual evaluation spaces")


def projected_supplement(left,right,images,mod,budget,sections):
    """Brute force every remaining local rank-one set after giving the shared pool for free."""
    X,Y=sections
    d=len(X)
    for B in sections:
        require([residue(x,images) for x in B]==[1<<i for i in range(d)],
                "map is not a section in polynomial coordinates")
    def project(u,B):
        return sum(((u&x).bit_count()%2)<<i for i,x in enumerate(B))
    free=echelon(matrix(project(u,X),project(v,Y),d) for u,v in zip(left,right))
    goals=[reduce_vector(h,free) for h in local_goals(d,mod)]
    points=[reduce_vector(p,free) for p in pool(d,d)]
    # It suffices to test exactly budget distinct matrices by padding from the pool.
    for extra in combinations(points,budget):
        space=echelon(extra)
        require(any(reduce_vector(h,space) for h in goals),"local supplementation succeeded")
    return comb(len(points),budget)


def five_shared(binary,span_binary,seeds):
    from verify_jet_shared import local_spaces as jet_spaces, residual_job

    pool_pairs=sorted({(u,v) for t in seeds.values() for u,v,_ in t})
    require(len(pool_pairs)==40,"wrong shared product pool")
    orders=list(permutations(range(5)))
    layouts=[('five',crt_images(7),local_spaces(7),(4,5,7,11,13,2),(3,3,3,6,6,1),6),
             ('jet-five',jet_images(),jet_spaces(),(8,8,7,11,4),(5,5,3,6,3),14)]
    for mode,images,places,moduli,ranks,expected in layouts:
        masks=[sum((u in P)<<i for i,P in enumerate(places)) for u in range(128)]
        data=[' '.join(map(str,masks)),*(f"{u} {v}" for u,v in pool_pairs)]
        rows=subprocess.check_output([binary,mode],input='\n'.join(data)+'\n',text=True).splitlines()
        require(rows.pop()==f"checked {comb(40,5)*120}" and len(rows)==len(set(rows))==expected,
                "unexpected pairing coverage")
        jobs=[]
        for row in rows:
            *ids,perm,score=map(int,row.split())
            left=tuple(pool_pairs[i][0] for i in ids)
            right=tuple(pool_pairs[ids[orders[perm].index(j)]][1] for j in range(5))
            # Recompute every surviving allocation directly by taking linear spans.
            def killable(forms,P):
                sums=linear_span(forms)
                return [s for s in range(32) if all(v not in P for j,v in enumerate(sums)
                                                    if (j&~s)==0)]
            saved=[min(r,min(5-(a|b).bit_count() for a in killable(left,P)
                                for b in killable(right,P))) for r,P in zip(ranks,places)]
            require(sum(saved)==score==6,"ambiguous local budget")
            i=3 if mode=='five' else (1 if perm in (0,6) else 0)
            jobs.append(residual_job(len(jobs),left,right,i,ranks[i]-saved[i],images,moduli))
            if mode=='five' and perm==0:
                require(left==right==(101,95,58,54,3) and saved==[1,0,1,2,2,0],
                        "wrong original pairing")
                require(projected_supplement(left,right,images[3],11,4,((1,9,15),(23,2,15)))
                        ==211876,"incomplete projected cubic supplement")
        verdicts=subprocess.check_output([span_binary],input='\n'.join(jobs)+'\n',text=True).splitlines()
        require(len(verdicts)==expected and all(v.split()[:2]==[str(j),"EXCLUDED"]
                for j,v in enumerate(verdicts)),"pending five-slot supplementation")
        print(f"{mode}: all {comb(40,5)*120} labelled pairings; {expected} reach component tests; all excluded")


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('span_checker')
    p.add_argument('section_checker')
    p.add_argument('independent_span',help='raw-residue verifier built from verify_rank_span.cpp')
    p.add_argument('crt7',help='output of crt_seed.py 7')
    args=p.parse_args()
    seeds={k:factors(path) for k,path in [('nist','nist7.txt'),('crt',args.crt7),
                                          ('jets','fixtures/p7-jets-r22.txt')]}
    require(all(len(t)==22 for t in seeds.values()),"expected three rank-22 seeds")
    check_small(args.independent_span,args.span_checker,seeds)
    first_nist_support(args.span_checker,seeds['nist'])
    for i,j,expected in [('crt','nist',{6}),('jets','nist',{6}),('jets','crt',{3,4})]:
        base=[matrix(u,v,7) for u,v,_ in seeds[j]]
        require({len(echelon(base+[matrix(u,v,7) for u,v,_ in t]))-22 for t in orbit(7,seeds[i])}
                ==expected,"changed seed-orbit distances")
    for mod,d,r in [(4,2,3),(5,2,3),(7,2,3),(11,3,6),(13,3,6),(2,1,1),(8,3,5)]:
        scalar_rank(args.independent_span,d,mod,r)
    mods=(4,5,7,11,13,2)
    out=[[polynomial_remainder(1<<i,m) for i in range(13)] for m in mods[:-1]]+[[0]*12+[1]]
    places=coefficients_at_places(seeds['crt'],crt_images(7),out,mods,(3,3,3,6,6,1))
    field_pair(places)
    for ij in ((1,2),(3,4)):
        for start in (9,15):
            ids=(*ij,*range(start,start+6))
            require(refactor(args.span_checker,[seeds['crt'][i] for i in ids],7)[0]=="EXCLUDED",
                    "eight-term CRT residual shrank")
    spaces=local_spaces(7)
    check_sections(spaces)
    from verify_jet_shared import local_spaces as jet_spaces
    check_sections(jet_spaces()[:-1])
    five_shared(args.section_checker,args.independent_span,seeds)
    # At the alternative jets layout, these independent asymmetric four-tuples
    # pass the elementary section count, but still need two infinity products.
    outjets=[[(1<<i)&7 for i in range(13)],[shift_polynomial(1<<i,13)&7 for i in range(13)],
             *[[polynomial_remainder(1<<i,m) for i in range(13)] for m in (7,11)],
             [0]*11+[2,1]]
    coefficients_at_places(seeds['jets'],jet_images(),outjets,(8,8,7,11,4),(5,5,3,6,3))
    patterns=set()
    for frame,amount in ((out,3),(outjets,6)):
        pure=frozenset(w for w in range(1,8192) if sum(bool(residue(w,row)) for row in frame)==1)
        orbit_sets={pure}
        queue=[pure]
        for S in queue:
            for action in (reverse,shift_polynomial):
                T=frozenset(action(w,13) for w in S)
                if T not in orbit_sets:
                    orbit_sets.add(T)
                    queue.append(T)
        require(len(orbit_sets)==amount and not patterns.intersection(orbit_sets), "wrong output orbit")
        patterns.update(orbit_sets)
    print("nine distinct rational coordinate frames: three six-place and six jet frames")
    for first in (32,64):
        L,R=[first,96,83,6],[96,96,83,6]
        require(len(echelon(matrix(a,b,7) for a,b in zip(L,R)))==4,"dependent probe")
        projected_supplement(L,R,jet_images()[-1],4,1,((64,32),(64,33)))
    print("two asymmetric jet probes excluded at infinity for pure budgets 4,4,3,5,1")


if __name__=='__main__':
    main()

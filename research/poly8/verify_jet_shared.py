"""Replay the four-shared-slot obstruction on the alternate jet CRT layout.

The abstract section tests keep real tuples in this layout. This checker
exhausts their right-slot orderings and certifies one insufficient local
product span per surviving independent tuple. Wider budgets are outside the check.
"""

from collections import Counter, defaultdict
from functools import cache, reduce
from itertools import permutations, product
from operator import xor
from pathlib import Path
import subprocess

from jet_seed7 import images
from residual_search import coordinates, matrix, pool
from verify_four_shared import catalogue, check, cover_table, move, PERMS, survivors
from verify_rank7 import linear_span, require
from verify_rank7_flats import echelon, reduce_vector
from verify_residuals import local_goals

MODULI=(8,8,7,11,4)
RANKS=(5,5,3,6,3,0)


def local_spaces():
    return [{sum(((u&v).bit_count()%2)<<j for j,v in enumerate(row))
             for u in range(1,1<<max(row).bit_length())} for row in images()] + [set()]


def signature(forms,places):
    values=linear_span(forms)
    return tuple(sum(1<<s for s in range(16) if not any((j&~s)==0 and v in place
                     for j,v in enumerate(values))) for place in places)


def relevant_types(exceptions,frequencies):
    # A feasible tuple must be covered by some exceptional pair. Check this
    # implication in both directions of input exchange and in every slot order.
    keys=list(frequencies)
    at=[defaultdict(set) for _ in range(6)]
    for idx,row in enumerate(keys):
        for i,k in enumerate(row):
            at[i][k].add(idx)

    @cache
    def compatible(i,n,cover,other):
        return set().union(*(ids for k,ids in at[i].items()
                             if k&cover==cover and survivors(k,other)>=n))

    included=set()
    for h,pattern in exceptions:
        places=[i for i,n in enumerate(h) if n]
        for side,p in product((0,1),PERMS):
            sets=[compatible(i,h[i],move(ab[side],p),move(ab[1-side],p))
                  for i,ab in zip(places,pattern)]
            included.update(set.intersection(*sets))
    return {keys[idx]:frequencies[keys[idx]] for idx in included}


@cache
def factor_coordinates(forms,row,d):
    local=[sum(((v>>k)&1)<<j for j,v in enumerate(row)) for k in range(d)]
    basis,data=coordinates((*local,*forms))
    return len(basis),data[:d],data[d:]


def residual_job(label,F,G,i,budget,evaluations=None,moduli=MODULI,symmetric=False):
    # All targets and all free matrices have factors in these two concise
    # spaces. Retraction to them preserves every target and each free term.
    row=tuple((images() if evaluations is None else evaluations)[i])
    d=moduli[i].bit_length()-1
    x,left,u=factor_coordinates(F,row,d)
    y,right,v=factor_coordinates(G,row,d)
    free=echelon(matrix(a,b,y) for a,b in zip(u,v))
    targets=[]
    for h in local_goals(d,moduli[i]):
        full=reduce(xor,(matrix(left[a],right[b],y) for a,b in product(range(d),repeat=2)
                         if h>>(a*d+b)&1),0)
        targets.append(reduce_vector(full,free))
    if symmetric:
        require(F==G and x==y and left==right,"different symmetric coordinate systems")
        candidates=(matrix(u,u,x) for u in range(1,1<<x))
    else:
        candidates=pool(x,y)
    points=sorted({reduce_vector(p,free) for p in candidates}-{0})
    return ' '.join(map(str,(label,len(targets),len(points),budget,0,*targets,*points)))


def check_jets(catalogue_binary,span_binary):
    places=local_spaces()
    groups,freq=catalogue(catalogue_binary,places,(835271,333387))
    table=cover_table("proofs/rank7-jet-four-shared.txt",RANKS)
    cases,exceptions=check(groups,table,RANKS)
    require(cases==113 and len(exceptions)==54 and sum(map(len,table.values()))==7646,
            "incorrect abstract jet survivor count")
    del groups
    expected=relevant_types(exceptions,freq)
    raw=[tuple(map(int,line.split())) for line in
         Path("proofs/rank7-jet-four-multisets.txt").read_text().splitlines()]
    require(len(set(raw))==len(raw)==78 and all(tuple(sorted(f))==f and len(f)==4
            and all(0<u<128 for u in f) for f in raw),"invalid multiset witnesses")
    require(Counter(signature(f,places) for f in raw)==expected,"raw tuples do not exhaust the types")
    cert={}
    for line in Path("proofs/rank7-jet-four-components.txt").read_text().splitlines():
        a,b,c,d,e,f,g,h,i=map(int,line.split())
        key=(a,b,c,d),(e,f,g,h)
        require(key not in cert and 0<=i<5,"invalid local certificate")
        cert[key]=i
    jobs=[]
    rights={p:signature(p,places) for row in raw for p in permutations(row)}
    for F in raw:
        left=signature(F,places)
        for G,right in rights.items():
            saved=tuple(min(r,survivors(a,b)) for r,a,b in zip(RANKS,left,right))
            if sum(saved)<5 or len(echelon(matrix(u,v,7) for u,v in zip(F,G)))<4:
                continue
            require(sum(saved)==5,"multiple pure budgets remain")
            i=cert.pop((F,G))
            jobs.append(residual_job(len(jobs),F,G,i,RANKS[i]-saved[i]))
    require(not cert and len(jobs)==614,"missing local cases")
    lines=subprocess.check_output([span_binary],input='\n'.join(jobs)+'\n',text=True).splitlines()
    require(len(lines)==len(jobs) and all(row.split()[:2]==[str(i),"EXCLUDED"]
            for i,row in enumerate(lines)),"unproved jet residual")
    print("jet layout: 78 multisets cover all exceptional types; all 614 independent slot pairs excluded")

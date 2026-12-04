"""Direct support, fixed-point and unit checks, separate from the size proof."""
from itertools import combinations,product
from random import Random
from collections import Counter
from functools import lru_cache
rng=Random(482)

def xorconv(S,T,m):
    return {x for x,n in Counter((i+j)%m for i in S for j in T).items() if n%2}
def rooted(m,S,k):
    rows=[sum(1<<((i+j)%m) for j in S) for i in range(m)]
    @lru_cache(None)
    def count(mask,k):
        if k==1:return mask.bit_count()%2
        out=0
        cand=mask
        while cand:
            v=cand&-cand
            cand-=v
            out ^= count(mask&rows[v.bit_length()-1],k-1)
        return out
    return count(rows[0],k-1) # odd domain: any first vertex contributes equally
def fit(m,S):
    e=xorconv({2*x%m for x in S},S,m)
    repair=e^{0}
    return {(0,x) for x in S}|{(1,x) for x in repair}
for m in (5,7,11,13,17):
    for rep in range(6):
        S=set()
        for start in range(m):
            if rng.randrange(4):continue
            x=start
            while x not in S:
                S.add(x); x=4*x%m
        tagged=fit(m,S)
        W={v for v in range(3*m) if (v%3,v%m) in tagged}
        assert xorconv({2*x%(3*m) for x in W},W,3*m)=={0}
        for k in (3,5,7):
            assert rooted(m,S,k)==rooted(3*m,W,k)
print('30 actual cyclic cubed identities; 90 direct odd ordered clique parities',flush=True)
# Larger domains: explicit orbit symbols and check every entry of the folded table.
a=19
m=(4**a-1)//3
for rep in range(8):
    labels=rng.sample(range(1,m),6)
    arcs={(i,j) for i,j in combinations(range(6),2) if i//2!=j//2 and (rep==0 or rng.randrange(2))}
    powers=[pow(2,j,m) for j in range(2*a)]
    base=set(labels)|{2*x%m for x in labels}|{(labels[i]-labels[j])%m for i,j in arcs}|{(labels[i]+labels[j])%m for i,j in arcs}
    S={k*x%m for x in base for k in powers[::2]}
    R={x for x in S if 2*x%m in S}
    mapping={p*x%m:(i,j) for i,x in enumerate(labels) for j,p in enumerate(powers)}
    assert set(mapping)==R
    for u,(i,k) in mapping.items():
        for v,(j,l) in mapping.items():
            assert ((u+v)%m in S and (u-v)%m in S)==(k==l and not k%2 and (i,j) in arcs)
print('8 orbit codes; all 415872 entries of their induced tables')
# One end-to-end modest group. Test the actual codebook on this instance.
a=5
m=(4**a-1)//3
powers=[pow(2,j,m) for j in range(2*a)]
for active in (False,True):
    for second in range(2,m):
        labels=(1,second)
        base={1,2,second,2*second}
        if active:base|={1-second,1+second}
        S={k*x%m for k in powers[::2] for x in base}
        mapping={p*x%m:(i,j) for i,x in enumerate(labels) for j,p in enumerate(powers)}
        if len(mapping)!=4*a or {x for x in S if 2*x%m in S}!=set(mapping):continue
        if all(((u+v)%m in S and (u-v)%m in S)==(active and (i,j)==(0,1) and k==l and not k%2)
               for u,(i,k) in mapping.items() for v,(j,l) in mapping.items()):
            break
    else:raise AssertionError('no instance-specific code')
    tagged=fit(m,S)
    U={v for v in range(3*m) if (v%3,v%m) in tagged}
    assert xorconv({2*x%(3*m) for x in U},U,3*m)=={0}
    assert rooted(3*m,U,5)==active
    print('1023-address completed window, source edges:',int(active),'code:',labels,'shifts:',len(U))

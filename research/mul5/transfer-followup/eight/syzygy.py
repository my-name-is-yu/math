"""Classify cubic-cancelling pairs with at least one independent shift at n=8."""
from itertools import combinations, product
from collections import Counter
N=8
pairs=list(combinations(range(N),2)); triples=list(combinations(range(N),3))
def wedge(u,v):
    return sum(((((u>>i)&(v>>j))^((u>>j)&(v>>i)))&1)<<k for k,(i,j) in enumerate(pairs))
def cubic(A,s):
    out=0
    for k,(i,j) in enumerate(pairs):
        if A>>k&1:
            for t in range(N):
                if s>>t&1 and t not in (i,j):
                    out^=1<<triples.index(tuple(sorted((i,j,t))))
    return out
def basis(values):
    b={}
    for x in values:
        while x and x.bit_length() in b: x^=b[x.bit_length()]
        if x: b[x.bit_length()]=x
    return b.values()
def support(A,B):
    def col(C,i):
        return sum(1<<(j if i==k else k) for t,(k,j) in enumerate(pairs) if i in (k,j) and C>>t&1)
    return len(basis(col(C,i) for C in (A,B) for i in range(N)))
def reps():
    out={}
    for a,b,c in product(range(8),repeat=3):
        key=tuple(i for i in range(8) if ((a if i&1 else 0)^(b if i&2 else 0)^(c if i&4 else 0))==0)
        out.setdefault(key,(a<<2,b<<2,c<<2))
    return out.values()
def run():
    stats=Counter()
    dependent=0
    for l,m,t in reps():
        ways=1
        for i in range(len(basis((l,m,t)))): ways *= (1 << (N-2)) - (1 << i)
        for a,b in product(range(2),repeat=2):
            A=wedge(1,l)^wedge(2,t)^a
            B=wedge(2,m)^wedge(1,t)^b
            if not A or not B or A==B:
                dependent += ways
                continue
            dimension=2*N-len(basis(cubic(C,1<<i) for C in (A,B) for i in range(N)))
            stats[support(A,B),dimension]+=ways
    assert dependent == 382
    assert stats == {(3,5):1386,(4,4):109368,(5,1):937440}
    assert dependent + sum(stats.values()) == 1 << 20
    print(dependent, sorted(stats.items()))
if __name__=='__main__': run()

"""Shortest perfect (A+B)-path packing via the K2 integer permanent truncation.

JSON input has n, A, B, edges (two vertices and optionally a positive cost),
and optionally trials and seed. Vertices are numbered starting at zero.
"""
from collections import Counter
from itertools import combinations, permutations
from math import comb, factorial
from random import Random
import json
import sys

from k2_full import Meter, odd_branch


def coefficient_bound(m,K):
    """L1 bound on all coefficients of one monomial-entry truncated permanent."""
    total=0
    for t in range(min(K-1,m//2)+1):
        pairings=factorial(m)//(factorial(m-2*t)*(2**t)*factorial(t))
        pairs=t*(t-1)//2
        corrections=sum(comb(pairs,s)*2**s for s in range(min(K-1-t,pairs)+1))
        total+=pairings*(2**t)*corrections
    return factorial(m)*total


def truncated_at_matrix(M,K,L,meter):
    """Return T_K(M) mod 2^L for an arbitrary integer matrix."""
    m=len(M)
    fac=factorial(m)
    divisor=(2**m)*fac
    two=divisor & -divisor
    prec=L+two.bit_length()-1
    modulus=1<<prec
    # A unit determinant lets us read T_K directly. Otherwise translate and
    # extract the leading coefficient of the homogeneous integer truncation.
    from k2_full import repair_plan
    if not repair_plan(M):
        return odd_branch(M,K,meter,precision=L)
    diff=0
    for j in range(m+1):
        if j==0:
            v=1  # T_K(I)=1
        else:
            matrix=[[(int(a==b)+2*j*val) % modulus for b,val in enumerate(row)]
                    for a,row in enumerate(M)]
            v=odd_branch(matrix,K,meter,precision=prec)
        diff=(diff+(-1)**(m-j)*comb(m,j)*v) % modulus
    assert diff%two==0
    return (diff//two)*pow(divisor//two,-1,1<<L) % (1<<L)


def unsigned_polynomial(n,A,B,tagged,meter):
    """Decode all residues of the rooted oriented sum; costs here are positive."""
    T=sorted(A|B)
    tau=len(T)//2
    U=sorted(set(range(n))-set(T))
    m=n-tau
    D=m*max((w for u,v,w in tagged),default=0)
    choices=comb(2*tau-1,tau-1)
    s=max(tau+1,(choices*coefficient_bound(m,tau)).bit_length()+1)
    L=s*(D+1)
    digit_mask=(1<<s)-1
    mask=(1<<L)-1
    residue_mask=(1<<tau)-1
    edges={(min(u,v),max(u,v)):1<<(s*w) for u,v,w in tagged}
    packed=0
    for subset in combinations(T[1:],tau-1):
        S=set(subset)|{T[0]}
        rows=U+sorted(S)
        cols=U+sorted(set(T)-S)
        matrix=[[int(i==j) if i==j else edges.get((min(i,j),max(i,j)),0)
                 for j in cols] for i in rows]
        # Zero rows/columns annihilate every term of the homogeneous truncation.
        if not all(any(row) for row in matrix) or not all(any(col) for col in zip(*matrix)):
            continue
        packed=(packed+(-1)**len(B&S)*truncated_at_matrix(matrix,tau,L,meter)) & mask
    out=[]
    for j in range(D+1):
        digit=packed & digit_mask
        if digit >= 1<<(s-1):
            digit-=1<<s
        out.append(digit & residue_mask)
        packed=(packed-digit)>>s
    return out


def minimum(n,A,B,tagged,meter):
    coefficients=unsigned_polynomial(n,A,B,tagged,meter)
    return next((i for i,v in enumerate(coefficients) if v),None)


def valid(n,A,B,edges):
    adj=[[] for _ in range(n)]
    for u,v,_ in edges:
        adj[u].append(v)
        adj[v].append(u)
    T=A|B
    if any(len(adj[v])!=1 for v in T) or any(len(adj[v]) not in (0,2)
                                                for v in set(range(n))-T):
        return False
    left={v for v in range(n) if adj[v]}
    while left:
        stack=[left.pop()]
        ends=[]
        while stack:
            v=stack.pop()
            if v in T:
                ends.append(v)
            for w in adj[v]:
                if w in left:
                    left.remove(w)
                    stack.append(w)
        if len(ends)!=2 or ((ends[0] in A)!=(ends[1] in A)):
            return False
    return True


def isolated_trial(n,A,B,edges,tagged,meter):
    best=minimum(n,A,B,tagged,meter)
    if best is None:
        return None
    used=[]
    for j in range(len(edges)):
        alt=minimum(n,A,B,tagged[:j]+tagged[j+1:],meter)
        if alt is None or alt>best:
            used.append(j)
    if sum(tagged[i][2] for i in used)!=best or not valid(n,A,B,[edges[i] for i in used]):
        return None
    return sum(edges[i][2] for i in used), used


def solve(n,A,B,edges,rng,trials=1):
    A,B=set(A),set(B)
    if n<0 or trials<1 or A&B or (A|B)-set(range(n)) or len(A)%2 or len(B)%2:
        raise ValueError('invalid vertex set, terminal sets or trial count')
    if any(not (0<=u<n and 0<=v<n and u!=v and isinstance(w,int) and w>=1)
           for u,v,w in edges):
        raise ValueError('expected simple graph with positive integer costs')
    if len({tuple(sorted((u,v))) for u,v,_ in edges})!=len(edges):
        raise ValueError('duplicate edge')
    if not A and not B:
        return (0,[]),{}
    best=None
    meter=Meter()
    m=len(edges)
    for _ in range(trials):
        tagged=[(u,v, (2*m*n+1)*w+rng.randrange(1,2*m+1)) for u,v,w in edges]
        result=isolated_trial(n,A,B,edges,tagged,meter)
        if result is not None and (best is None or result[0]<best[0]):
            best=result
    return best,dict(meter.count)


def brute(n,A,B,edges):
    vals=[]
    for k in range(min(n,len(edges))+1):
        for es in combinations(edges,k):
            if valid(n,A,B,es):
                vals.append(sum(w for u,v,w in es))
    return min(vals,default=None)


def path_reference(n,A,B,edges):
    """Independent optimum by enumerating simple terminal paths recursively."""
    adj=[[] for _ in range(n)]
    for u,v,w in edges:
        adj[u].append((v,w))
        adj[v].append((u,w))
    terminals=A|B
    def pack(remaining,used):
        if not remaining:
            return 0
        start=min(remaining)
        options=[]
        def visit(v,seen,cost):
            for u,w in adj[v]:
                if u in used or u in seen:
                    continue
                if u in terminals:
                    if u in remaining and ((u in A)==(start in A)):
                        tail=pack(remaining-{start,u},used|seen|{u})
                        if tail is not None:
                            options.append(cost+w+tail)
                else:
                    visit(u,seen|{u},cost+w)
        visit(start,{start},0)
        return min(options,default=None)
    return pack(terminals,set())


def test():
    rng=Random(42019)
    cases=0
    counts=Counter()
    for n,A,B in [(3,{0,1},set()),(4,{0,1},{2,3}),(5,{0,1},{2,3})]:
        pairs=list(combinations(range(n),2))
        bits_list=range(1<<len(pairs)) if n<=4 else [0,1,0b1110010111,0b1011010101,0b1111111111]
        for bits in bits_list:
            edges=[(u,v,1+(i%2)) for i,(u,v) in enumerate(pairs) if bits>>i&1]
            want=brute(n,A,B,edges)
            assert want==path_reference(n,A,B,edges)
            ans,stats=solve(n,A,B,edges,rng)
            counts.update(stats)
            # Seeded Monte Carlo trials are allowed to miss; use an independent
            # guaranteed isolating assignment to test the reconstruction in that case.
            if (None if ans is None else ans[0])!=want:
                counts['seeded_misses']+=1
                tagged=[(u,v,(1<<len(edges))*w+(1<<i)) for i,(u,v,w) in enumerate(edges)]
                ans=isolated_trial(n,A,B,edges,tagged,Meter())
            assert (None if ans is None else ans[0])==want,(n,bits,want,ans)
            cases+=1
    # Check each degree independently using actual undirected edge sets
    # and permutations of the unused interior vertices.
    poly_cases=0
    for n,A,B,edges in [
        (7,{0,1,2,3},{4,5},[(0,1,1),(2,3,1),(4,5,2),(0,4,1),(1,5,1),(2,6,1),(3,6,1)]),
        (7,{0,2},{1,3},[(0,2,1),(1,3,1),(0,1,1),(2,3,1),(4,5,1),(5,6,2),(4,6,1)]),
        (6,{0,1,2,3,4,5},set(),[(u,v,1) for u,v in combinations(range(6),2)]),
    ]:
        tau=len(A|B)//2
        graph={(min(u,v),max(u,v)):w for u,v,w in edges}
        want=Counter()
        for k in range(min(n,len(edges))+1):
            for es in combinations(edges,k):
                if not valid(n,A,B,es):
                    continue
                unused=sorted(set(range(n))-A-B-{v for e in es for v in e[:2]})
                for order in permutations(unused):
                    degree=sum(w for _,_,w in es)
                    for u,v in zip(unused,order):
                        if u==v:
                            continue
                        w=graph.get((min(u,v),max(u,v)))
                        if w is None:
                            break
                        degree+=w
                    else:
                        want[degree]+=(-1)**(len(B)//2)*(1<<(tau-1))
        meter=Meter()
        got=unsigned_polynomial(n,A,B,edges,meter)
        assert all(got[i]==v%(1<<tau) for i,v in want.items())
        assert all(v==want[i]%(1<<tau) for i,v in enumerate(got))
        counts.update(meter.count)
        poly_cases+=1
    print(dict(polynomial_cases=poly_cases),flush=True)
    print(dict(cases=cases,**counts),flush=True)


if __name__=='__main__':
    if '--test' in sys.argv:
        test()
    else:
        data=json.load(sys.stdin)
        edges=[(e[0],e[1],e[2] if len(e)==3 else 1) for e in data['edges']]
        answer,stats=solve(data['n'],data['A'],data['B'],edges,
                           Random(data.get('seed')),data.get('trials',1))
        print(json.dumps(dict(packing=answer,counters=stats)))

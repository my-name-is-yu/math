#!/usr/bin/env python3
"""Search prime circulants; certify failure only after complete optimal-color enumeration."""
import argparse,time
from functools import lru_cache
from itertools import permutations


def adjgraph(p,pattern):
    ds=[j+1 for j in range((p-1)//2) if pattern>>j&1]
    return [sum(1<<((i+d)%p) | 1<<((i-d)%p) for d in ds) for i in range(p)]


def chromosome(adj,deadline):
    n=len(adj); full=(1<<n)-1
    colors=[-1]*n
    degree=[x.bit_count() for x in adj]
    greedy=[]
    for v in range(n):
        used={greedy[u] for u in range(v) if adj[v]>>u&1}
        greedy.append(next(c for c in range(n) if c not in used))
    best=max(greedy,default=-1)+1
    visited=0
    def rec(left,used):
        nonlocal best,visited
        visited+=1
        if visited%4096==0 and time.monotonic()>deadline: raise TimeoutError
        if not left:
            best=min(best,used);return
        if used>=best:return
        def key(v):
            return (len({colors[w] for w in range(n) if adj[v]>>w&1 and colors[w]>=0}),degree[v])
        v=max((i for i in range(n) if left>>i&1),key=key)
        forbidden={colors[w] for w in range(n) if adj[v]>>w&1 and colors[w]>=0}
        for c in range(min(used+1,best-1)):
            if c not in forbidden:
                colors[v]=c;rec(left^(1<<v),max(used,c+1));colors[v]=-1
    rec(full,0)
    return best,visited


def seams(p,colors,k):
    # overlap[old color][shifted color]; maximize matched overlap.
    best=p
    for shift in range(1,p):
        matrix=[[0]*k for _ in range(k)]
        for x in range(p): matrix[colors[x]][colors[(x+shift)%p]]+=1
        # Hungarian shortest augmenting paths, minimizing negative overlap.
        u=[0]*(k+1); v=[0]*(k+1); assignment=[0]*(k+1); way=[0]*(k+1)
        for i in range(1,k+1):
            assignment[0]=i; j0=0; dist=[10**9]*(k+1); seen=[False]*(k+1)
            while True:
                seen[j0]=True; i0=assignment[j0]; delta=10**9; j1=0
                for j in range(1,k+1):
                    if not seen[j]:
                        cur=-matrix[i0-1][j-1]-u[i0]-v[j]
                        if cur<dist[j]: dist[j]=cur;way[j]=j0
                        if dist[j]<delta: delta=dist[j];j1=j
                for j in range(k+1):
                    if seen[j]: u[assignment[j]]+=delta;v[j]-=delta
                    else: dist[j]-=delta
                j0=j1
                if not assignment[j0]: break
            while j0:
                j1=way[j0];assignment[j0]=assignment[j1];j0=j1
        matched=sum(matrix[assignment[j]-1][j-1] for j in range(1,k+1))
        best=min(best,p-matched)
        if best<=2:return best,shift
    return best,None


def probe(adj,k,deadline):
    n=len(adj);colors=[-1]*n;degree=[x.bit_count() for x in adj]
    count=nodes=0;smallest=n;best_witness=None
    def rec(left,used):
        nonlocal count,nodes,smallest,best_witness
        nodes+=1
        if nodes%1024==0 and time.monotonic()>deadline: raise TimeoutError
        if not left:
            if used!=k:return False
            count+=1
            val,shift=seams(n,colors,k)
            if val<smallest:smallest=val;best_witness=tuple(colors)
            return val<=2
        if used+left.bit_count()<k:return False
        def key(v):
            return (len({colors[w] for w in range(n) if adj[v]>>w&1 and colors[w]>=0}),degree[v])
        v=max((i for i in range(n) if left>>i&1),key=key)
        forbidden={colors[w] for w in range(n) if adj[v]>>w&1 and colors[w]>=0}
        for c in range(min(used+1,k)):
            if c not in forbidden:
                colors[v]=c
                if rec(left^(1<<v),max(used,c+1)):return True
                colors[v]=-1
        return False
    hit=rec((1<<n)-1,0)
    return hit,smallest,count,nodes,best_witness


def independent_audit():
    """Specific p=13 witness: independent-set DP and direct color permutations."""
    n=13; adj=adjgraph(n,13); full=(1<<n)-1
    ind=[False]*(1<<n); ind[0]=True
    for s in range(1,1<<n):
        b=s&-s
        ind[s]=ind[s^b] and not (adj[b.bit_length()-1]&(s^b))
    @lru_cache(None)
    def chi(s):
        if not s:return 0
        b=s&-s; t=s; best=s.bit_count()
        while t:
            if t&b and ind[t]:best=min(best,1+chi(s^t))
            t=(t-1)&s
        return best
    k=chi(full); allparts=[]
    def rec(s,parts):
        if not s: allparts.append(parts);return
        b=s&-s;t=s
        while t:
            if t&b and ind[t] and chi(s^t)==chi(s)-1: rec(s^t,parts+[t])
            t=(t-1)&s
    rec(full,[])
    distribution={}
    for part in allparts:
        colors=[next(i for i,s in enumerate(part) if s>>v&1) for v in range(n)]
        best=n
        for shift in range(1,n):
            overlaps=[[sum(colors[x]==i and colors[(x+shift)%n]==j for x in range(n))
                       for j in range(k)] for i in range(k)]
            maxmatch=max(sum(overlaps[i][q[i]] for i in range(k)) for q in permutations(range(k)))
            best=min(best,n-maxmatch)
        assert seams(n,colors,k)[0]==best
        distribution[best]=distribution.get(best,0)+1
    print('independent audit chi=',k,'partitions=',len(allparts),'seam distribution=',distribution)
    assert k==5 and len(allparts)==377 and distribution=={3:195,5:182}

def main():
    parser=argparse.ArgumentParser();parser.add_argument('--prime',type=int);parser.add_argument('--limit',type=int,default=999999);parser.add_argument('--seconds-per-graph',type=float,default=5);parser.add_argument('--audit',action='store_true');args=parser.parse_args()
    if args.audit: independent_audit();return
    if args.prime is None: parser.error('--prime is required unless --audit')
    p=args.prime; total=1<<((p-1)//2); counts={'pass':0,'counter':0,'timeout':0};start=time.monotonic()
    for pattern in range(min(total,args.limit)):
        adj=adjgraph(p,pattern);deadline=time.monotonic()+args.seconds_per_graph
        try:
            chi,_=chromosome(adj,deadline)
            hit,smallest,count,nodes,witness=probe(adj,chi,deadline)
            counts['pass' if hit else 'counter']+=1
            if not hit:
                print('COUNTEREXAMPLE p=',p,'pattern=',pattern,'distances=',[j+1 for j in range((p-1)//2) if pattern>>j&1], 'chi=',chi,'minseams=',smallest,'partitions=',count,'nodes=',nodes,'witness=',witness,flush=True)
                break
        except TimeoutError:
            counts['timeout']+=1
            print('timeout p=',p,'pattern=',pattern,flush=True)
        if pattern%100==0: print('progress',p,pattern,counts,round(time.monotonic()-start,1),flush=True)
    print('result p=',p,'scanned=',sum(counts.values()),'of',total,'counts=',counts,'seconds=',round(time.monotonic()-start,2),flush=True)

if __name__=='__main__': main()

"""Exact K3 hafnian of a symmetric integer matrix. Input JSON {"A": ..., "K": ...}."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import factorial, prod
from random import Random
import sys
import json


def matchings(labels):
    if not labels:
        yield 1, ()
        return
    u = labels[0]
    for j in range(1,len(labels)):
        for sign,edges in matchings(labels[1:j]+labels[j+1:]):
            yield (-1)**(j-1)*sign, ((u,labels[j]),)+edges


def pf_adj(B):
    """Return P and P*inverse (or None if singular)."""
    n = len(B)
    a = [list(map(Fraction,row)) for row in B]
    pf = Fraction(1)
    for i in range(0,n,2):
        j = next((j for j in range(i+1,n) if a[i][j]),None)
        if j is None:
            return 0,None
        if j != i+1:
            a[j],a[i+1] = a[i+1],a[j]
            for row in a:
                row[j],row[i+1] = row[i+1],row[j]
            pf = -pf
        b = a[i][i+1]
        pf *= b
        for k in range(i+2,n):
            for l in range(k+1,n):
                a[k][l] -= (a[i][k]*a[i+1][l]-a[i][l]*a[i+1][k])/b
                a[l][k] = -a[k][l]
    assert pf.denominator == 1
    a = [[Fraction(x) for x in row]+[Fraction(i==j) for j in range(n)]
         for i,row in enumerate(B)]
    for i in range(n):
        j = next(j for j in range(i,n) if a[j][i])
        a[j],a[i] = a[i],a[j]
        b = a[i][i]
        a[i] = [v/b for v in a[i]]
        for j in range(n):
            if j != i and a[j][i]:
                b = a[j][i]
                a[j] = [v-b*w for v,w in zip(a[j],a[i])]
    V = [[pf*v for v in row[n:]] for row in a]
    assert all(v.denominator==1 for row in V for v in row)
    return int(pf), [[int(v) for v in row] for row in V]


def components(nodes,edges):
    adj = {v:set() for v in nodes}
    for a,b in edges:
        adj[a].add(b)
        adj[b].add(a)
    parts = []
    remaining = set(nodes)
    while remaining:
        root = min(remaining)
        part, stack = {root},[root]
        while stack:
            v = stack.pop()
            for w in adj[v]-part:
                part.add(w)
                stack.append(w)
        remaining -= part
        parts.append(part)
    return parts,adj


def make_packets(nodes,marks,wires):
    """Nodes are the nonisolated residual chords. Return components of packets."""
    parts,adj = components(nodes,marks)
    groups = []
    for part in parts:
        v = min(part,key=lambda i:(len(adj[i]),i))
        path = [v]
        used = {v}
        while adj[v]-used:
            v = min(adj[v]-used)
            path.append(v)
            used.add(v)
        assert used==part
        while len(path)>=12:
            groups.append(set(path[:6]))
            path=path[6:]
        groups.append(set(path))
    if not groups:
        return []
    degree=Counter(v for edge in wires for v in edge)
    assert max(degree.values(),default=0)<=2
    stubs=[v for v in sorted(nodes) for _ in range(2-degree[v])]
    wires=wires+list(zip(stubs[::2],stubs[1::2]))
    def info(group):
        D=sum((v in group)!=(w in group) for v,w in wires)
        d=sum((v in group)!=(w in group) for v,w in marks)
        j=sum(v in group and w in group for v,w in marks)
        return D, Fraction(D,2)+d-Fraction(4,3)*(j+Fraction(d,2))
    while True:
        owner={v:i for i,group in enumerate(groups) for v in group}
        red={i for i,group in enumerate(groups) if info(group)[1]>0}
        merge=next(((owner[v],owner[w]) for v,w in wires if owner[v]!=owner[w]
                    and owner[v] in red and owner[w] in red),None)
        if merge is None:
            break
        i,j=sorted(merge)
        groups[i].update(groups.pop(j))
    hosts=defaultdict(list)
    for i in red:
        D,excess=info(groups[i])
        incident=Counter()
        for v,w in wires:
            if owner[v]==i and owner[w]!=i:
                incident[owner[w]]+=1
            if owner[w]==i and owner[v]!=i:
                incident[owner[v]]+=1
        assert sum(incident.values())==D
        for host,k in incident.items():
            hosts[host].append((len(groups[i]),i,excess*k/D))
    links=defaultdict(list)
    for host,items in hosts.items():
        offset=Fraction(0)
        for _,i,amount in sorted(items,reverse=True):
            end=offset+amount
            while offset<end:
                j=int(offset)
                links[i].append((host,j))
                offset=min(end,Fraction(j+1))
    chosen={}
    def augment(i,seen):
        for slot in links[i]:
            if slot in seen:
                continue
            seen.add(slot)
            if slot not in chosen or augment(chosen[slot],seen):
                chosen[slot]=i
                return True
        return False
    for i in sorted(red):
        augment(i,set())
    assert len(chosen)>=sum(info(groups[i])[1] for i in red)
    for (host,_),i in chosen.items():
        groups[host].update(groups[i])
        groups[i]=set()
    groups=[sorted(g) for g in groups if g]
    owner={v:i for i,group in enumerate(groups) for v in group}
    count=Counter(tuple(sorted((owner[a],owner[b]))) for a,b in wires+2*marks
                  if owner[a]!=owner[b])
    degrees=[sum(m for e,m in count.items() if i in e) for i in range(len(groups))]
    assert 3*sum(count.values())<=4*len(marks)
    assert max(map(len,groups))<=22 and max(degrees)<=48
    left=set(range(len(groups)))
    exposure=Counter()
    visit=[]
    while left:
        i=max(left,key=lambda j:(Fraction(exposure[j],max(degrees[j],1)),-j))
        left.remove(i)
        visit.append(groups[i])
        for j in left:
            exposure[j]+=count[tuple(sorted((i,j)))]
    return [visit]


def eliminate(var,factors,n):
    """Eliminate a degree <=2 coordinate by an exact unary/binary table."""
    used=[f for f in factors if var in f[0]]
    others=[f for f in factors if var not in f[0]]
    dest=sorted({u for scope,_ in used for u in scope if u!=var})
    assert len(dest)<=2
    scope=dest+[var]
    lookup=[([scope.index(u) for u in idx],tab) for idx,tab in used]
    vals={}
    for args in product(range(n),repeat=len(dest)):
        total=0
        for x in range(n):
            row=args+(x,)
            total+=prod(tab.get(tuple(row[j] for j in idx),0) for idx,tab in lookup)
        if total:
            vals[args]=total
    return others+[(tuple(dest),vals)]


def cross(a,b,c,d):
    return a<c<b<d or c<a<d<b


def sum_component(bags,factors,upper,stats):
    """Introduce the two coordinates of one chord, then forget exhausted coordinates."""
    order=[v for bag in bags for v in bag]
    pos={v:i for i,v in enumerate(order)}
    last={x:pos[x//2] for v in order for x in (2*v,2*v+1)}
    ready=defaultdict(list)
    for scope,tab in factors:
        time=max(pos[x//2] for x in scope)
        ready[time].append((scope,tab))
        for x in scope:
            last[x]=max(last[x],time)
    state={():1}
    axes=[]
    for i,v in enumerate(order):
        axes=axes+[2*v,2*v+1]
        stats['scan_arity']=max(stats['scan_arity'],len(axes))
        keep=[j for j,x in enumerate(axes) if last[x]>i]
        ops=[([axes.index(x) for x in scope],tab) for scope,tab in ready[i]]
        out=defaultdict(int)
        for prefix,w in state.items():
            for pair in upper:
                row=prefix+pair
                weight=w
                for ids,tab in ops:
                    weight*=tab.get(tuple(row[j] for j in ids),0)
                    if not weight:
                        break
                if weight:
                    out[tuple(row[j] for j in keep)]+=weight
        state={key:w for key,w in out.items() if w}
        if not state:
            return 0
        axes=[axes[j] for j in keep]
    return state[()]


def term(n,a,pins,md,matching,labels,upper,V,xtab,all_marks,stats,planner=make_packets):
    fix={2*v+j:x for v,pair in zip(pins,labels) for j,x in enumerate(pair)}
    factors=[]
    scalar=1
    def add(scope,tab):
        nonlocal scalar
        kept=[j for j,x in enumerate(scope) if x not in fix]
        if not kept:
            scalar*=tab.get(tuple(fix[x] for x in scope),0)
        elif len(kept)==len(scope):
            factors.append((scope,tab))
        else:
            given=[(j,fix[x]) for j,x in enumerate(scope) if x in fix]
            trimmed={tuple(key[j] for j in kept):w for key,w in tab.items()
                     if all(key[j]==x for j,x in given)}
            factors.append((tuple(scope[j] for j in kept),trimmed))
    for i,j in all_marks:
        add((2*i,2*i+1,2*j,2*j+1),xtab)
    for v in range(a):
        add((2*v,2*v+1),upper)
    for e in matching:
        add(e,V)
    if not scalar:
        return 0
    nodes={v for e in md for v in e}
    for v in sorted(set(range(a))-set(pins)-nodes):
        stats['unmarked_removed']+=1
        for x in (2*v,2*v+1):
            factors=eliminate(x,factors,n)
    wires=[]
    for scope,tab in factors:
        if len(scope)==2 and scope[0]//2!=scope[1]//2:
            wires.append(tuple(x//2 for x in scope))
        if not scope:
            scalar*=tab.get((),0)
    if not scalar:
        return 0
    for bags in planner(nodes,md,wires):
        vertices={v for bag in bags for v in bag}
        local=[f for f in factors if f[0] and f[0][0]//2 in vertices]
        scalar*=sum_component(bags,local,upper,stats)
        if not scalar:
            break
    return scalar


def sample(B,K,stats,*,pin_degree=3,planner=make_packets,shape_filter=None):
    n=len(B)
    P,V=pf_adj(B)
    if not P:
        stats['singular_skipped']+=1
        return None
    value=P
    upper={(i,j):B[i][j] for i,j in combinations(range(n),2) if B[i][j]}
    xtab={p+q:1 for p in upper for q in upper if cross(*p,*q)}
    # Each labelled chord meets a mark, so its endpoints occur in an actual crossing.
    viable={k[:2] for k in xtab}
    upper={key:v for key,v in upper.items() if key in viable}
    if not upper:
        return value
    V={(i,j):w for i,row in enumerate(V) for j,w in enumerate(row) if w}
    for t in range(1,min(K,n//2*(n//2-1)//2+1)):
        for a in range(2,min(2*t,n//2)+1):
            if a*(a-1)//2<t:
                continue
            total=0
            for marks in combinations(combinations(range(a),2),t):
                if len({v for e in marks for v in e})!=a:
                    continue
                if shape_filter is not None and not shape_filter(a,marks,upper,xtab,K):
                    continue
                md=list(marks)
                pins=[]
                while md:
                    deg=Counter(v for e in md for v in e)
                    v=max(deg,key=lambda u:(deg[u],-u))
                    if deg[v]<pin_degree:
                        break
                    pins.append(v)
                    md=[e for e in md if v not in e]
                if pin_degree == 4 and md and max(Counter(v for edge in md for v in edge).values()) == 3:
                    stats['cubic_layers'] += 1
                stats['max_pins']=max(stats['max_pins'],len(pins))
                assert pin_degree*len(pins)+len(md)<=t
                for labels in product(upper,repeat=len(pins)):
                    for sg,matching in matchings(tuple(range(2*a))):
                        total+=sg*term(n,a,pins,md,matching,labels,upper,V,xtab,marks,stats,planner)
                        stats['terms']+=1
            den=P**(a-1)*factorial(a)
            assert total%den==0
            value+=(-2)**t*(-1)**a*(total//den)
    return value


def solve(A,K,stats,*,pin_degree=3,planner=make_packets,shape_filter=None):
    n=len(A)
    if K<1 or any(len(row)!=n for row in A):
        raise ValueError('expected a square matrix and positive precision')
    if any(A[i][j]!=A[j][i] for i,j in combinations(range(n),2)):
        raise ValueError('hafnian expects symmetric edge weights')
    if n%2:
        return 0
    h=n//2
    points=[]
    # Only K bits of each integer are needed before exact interpolation.
    mask=(1<<K)-1
    # The Pfaffian polynomial has constant term 1; only +1 can be a nonnegative integer root.
    for z in range(h+2):
        B=[[0]*n for _ in range(n)]
        for i,j in combinations(range(n),2):
            w=A[i][j]&mask
            if w>(mask+1)//2:
                w-=mask+1
            B[i][j]=z*w+int(i%2==0 and j==i+1)
            B[j][i]=-B[i][j]
        v=sample(B,K,stats,pin_degree=pin_degree,planner=planner,shape_filter=shape_filter)
        if v is not None:
            points.append((z,v))
            if len(points)==h+1:
                break
    assert len(points)==h+1
    coeff=sum((Fraction(v,prod(z-y for y,_ in points if y!=z)) for z,v in points),Fraction())
    assert coeff.denominator==1
    return int(coeff)&mask


def check_transfer():
    rng=Random(8458)
    # Cross factors have four slots and two possible chord states. Every edge
    # requires opposite states. B and inverse wires get independent small weights.
    upper={(0,2):2,(1,3):-1}
    xtab={x+y:1 for x in upper for y in upper if cross(*x,*y)}
    stats=Counter()
    multiple=0
    for a in (8,12,14):
        for kind in ('cycle','pairs','path'):
            if kind=='pairs':
                marks=[(v,v+1) for v in range(0,a,2)]
            else:
                marks=[(v,v+1) for v in range(a-1)]
                if kind=='cycle':
                    marks.append((a-1,0))
            dest=list(range(a))
            rng.shuffle(dest)
            wires=list(enumerate(dest))
            bags=make_packets(set(range(a)),marks,wires)[0]
            multiple+=len(bags)>1
            factors=[((2*v,2*v+1),upper) for v in range(a)]
            factors.extend(((2*v,2*v+1,2*w,2*w+1),xtab) for v,w in marks)
            for v,w in wires:
                factors.append(((2*v+1,2*w),{(i,j):rng.randrange(1,5)
                                              for i in range(4) for j in range(4)}))
            ref=0
            for vals in product(upper,repeat=a):
                if not all(cross(*vals[v],*vals[w]) for v,w in marks):
                    continue
                x=sum(vals,())
                ref+=prod(tab[tuple(x[i] for i in idx)] for idx,tab in factors)
            assert ref!=0 and sum_component(bags,factors,upper,stats)==ref
    return multiple


def suite():
    rng=Random(3471)
    cases=[]
    for n in (0,1,2,3,4,5,6,8,10):
        for kind in ('empty','complete','signed'):
            A=[[0]*n for _ in range(n)]
            for i,j in combinations(range(n),2):
                A[i][j]=A[j][i]=0 if kind=='empty' else 1 if kind=='complete' else rng.randint(-3,3)
            ks=(1,2,3,4) if n<=6 else (1,2)
            cases.extend((A,k,kind) for k in ks)
    for bits in range(64):
        A=[[0]*4 for _ in range(4)]
        for b,(i,j) in enumerate(combinations(range(4),2)):
            A[i][j]=A[j][i]=(bits>>b)&1
        cases.append((A,5,'binary4'))
    A=[[0]*8 for _ in range(8)]
    for i,j in [(0,4),(1,7),(2,6),(3,5)]:
        A[i][j]=A[j][i]=1
    cases.append((A,4,'three_crossings_star'))
    A=[[0]*6 for _ in range(6)]
    for i,j in [(0,1),(2,3),(4,5)]:
        A[i][j]=A[j][i]=-1
    cases.append((A,16,'singular_sample'))
    stats=Counter()
    for A,k,kind in cases:
        want=sum(prod(A[i][j] for i,j in es) for _,es in matchings(tuple(range(len(A))))) if len(A)%2==0 else 0
        got=solve(A,k,stats)
        assert got==want%(1<<k),(A,k,kind,want,got)
    print(dict(cases=len(cases),multigroup_controls=check_transfer(),**stats))


if __name__=='__main__':
    if '--test' in sys.argv:
        suite()
    else:
        data=json.load(sys.stdin)
        stats=Counter()
        print(json.dumps(dict(residue=solve(data['A'],data['K'],stats),counters=stats)))

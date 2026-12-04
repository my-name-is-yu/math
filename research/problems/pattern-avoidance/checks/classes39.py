"""Single-pattern avoidance reductions. All indices in the checker start at zero."""
from bisect import bisect_left
from collections import Counter
from dataclasses import dataclass
from itertools import permutations, product


def shape(xs):
    ranks = {v:i for i,v in enumerate(sorted(xs))}
    return tuple(ranks[v] for v in xs)


def levels(p):
    tails = []
    seq = []
    for value in p:
        i = bisect_left(tails,-value)
        if i==len(tails):
            tails.append(-value)
        else:
            tails[i]=-value
        seq.append(i)
    return seq


def lds(p):
    return max(levels(p),default=-1)+1


def transform(p, op):
    n=len(p)
    if op & 4:
        inv=[0]*n
        for i,j in enumerate(p):
            inv[j]=i
        p=inv
    if op & 2:
        p=p[::-1]
    if op & 1:
        p=[n-1-x for x in p]
    return tuple(p)


@dataclass(frozen=True)
class Plan:
    mode: str
    pat: tuple
    op: int
    a: int
    b: int
    h: int


def plan(tau):
    n=len(tau)
    for op in range(8):
        p=transform(tau,op)
        d=lds(p)
        if d>=4:
            return Plan('height',p,op,0,0,(d+1)//2)
    for op in range(8):
        p=transform(tau,op)
        if lds(p)<3:
            continue
        for a in range(n):
            for b in range(n-a-1):
                hi=n-b
                if any(x>=hi for x in p[:a]):
                    continue
                if lds(p[:a])>1 or lds([x for x in p if x>=hi])>1:
                    continue
                if lds([x for x in p[a:] if x<hi])<=2:
                    return Plan('stair',p,op,a,b,1)
    for op in range(8):
        p=transform(tau,op)
        if p in ((1,0,3,2),(2,3,0,1),(2,0,3,1)):
            return Plan('spiral',p,op,0,0,1)
    return None


def fixture(edges, cfg, isolated=()):
    # Axis t is a row block for even t, column block for odd t.
    # Local keys are (v, b, i); b=0,1 is a rail, b=2 a cap.
    word=cfg.pat[::-1] if cfg.mode=='spiral' else cfg.pat
    n=len(word)
    a,b=cfg.a,cfg.b
    center=[z for z in word[a:] if z<n-b]
    lev=levels(center)
    color={z:int(k>=cfg.h) for z,k in zip(center,lev)}
    lanes=max(Counter(color.values()).values())
    width=8*lanes+24
    mid=4*lanes+9
    vs=sorted(set(v for edge in edges for v in edge))
    assert not set(isolated).intersection(vs)
    vs=sorted(vs+list(isolated))
    last_axis=width*(len(edges)+len(isolated))
    slots=[{} for _ in range(last_axis+1)]
    links=[]
    def put(t,v,b,i):
        slots[t].setdefault(v,[]).append((v,b,i))
    for v in vs:
        events=[j for j,e in enumerate(edges) if v in e]
        if not events:
            events=[len(edges)+isolated.index(v)]
        start=width*events[0]
        end=width*(events[-1]+1)
        births=[start+2+2*i+(i==0) for i in range(lanes)]
        deaths=[end-4-2*i for i in range(lanes)]
        for i in range(lanes):
            put(births[i]-1,v,2,i)
            put(deaths[i]+1,v,3,i)
            for bit in (0,1):
                right=(i-bit)%lanes
                l,r=births[i],deaths[right]
                key=(v,bit,i)
                for t in range(l,r+1):
                    put(t,*key)
                links.append(((l-1,(v,2,i)),(l,key)))
                links.extend(((t,key),(t+1,key)) for t in range(l,r))
                links.append(((r,key),(r+1,(v,3,right))))
    axes=[]
    for slot in slots:
        row=[]
        for v,ks in sorted(slot.items()):
            caps=[k for k in ks if k[1]>=2]
            assert len(caps)<=1
            rails=sorted(k for k in ks if k[1]<2)
            if caps:
                cap=caps[0]
                def first(k):
                    limit=(cap[2]+(k[1] if cap[1]==3 else 0))%lanes
                    return k[2]<limit
                rails=[k for k in rails if first(k)]+[cap]+[k for k in rails if not first(k)]
            row.extend(rails)
        axes.append(row)
    witness=[]
    for j,edge in enumerate(edges):
        u,v=sorted(edge)
        t=width*j+mid
        labels={}
        for who,bar in enumerate((u,v)):
            for i,z in enumerate(sorted(z for z in center if color[z]==who)):
                labels[z]=(bar,0,i)
        # Remaining edges of the witness are compulsory in the adjacent cells.
        for z in word:
            labels.setdefault(z,(-1,j,z))
        privA=set(word[:a])
        privB=set(z for z in word if z>=n-b)
        for axis in (t-1,t,t+1,t+2):
            block=axes[axis]
            affected=[i for i,k in enumerate(block) if k[0] in (u,v)]
            lo,hi=min(affected),max(affected)+1
            assert hi-lo==4*lanes, (edge,axis,'not visible')
            onleft=axis<=t
            order=sorted(set(center)|privA) if onleft else [z for z in word if z in center or z in privB]
            marked=[labels[z] for z in order]
            extra=[(w,0,i) for w in (u,v) for i in range(lanes) if (w,0,i) not in marked]
            new=[(u,1,i) for i in range(lanes)]+marked+extra+[(v,1,i) for i in range(lanes)]
            axes[axis]=block[:lo]+new+block[hi:]
        event=[]
        for z in word:
            cell=t-1 if z in privA else t+1 if z in privB else t
            pair=((cell,labels[z]),(cell+1,labels[z]))
            event.append(pair)
            if z not in center:
                links.append(pair)
        witness.append(event)
    def side(bit):
        ts=list(range(bit,last_axis+1,2))
        if cfg.mode=='spiral':
            # The low sides move inwards from the left/bottom, high sides from right/top.
            ts=ts[::2]+ts[1::2][::-1]
        return [(t,k) for t in ts for k in
                (axes[t][::-1] if cfg.mode=='spiral' and t%4>=2 else axes[t])]
    left,right=side(0),side(1)
    assert len(left)==len(right)
    lmap={k:i for i,k in enumerate(left)}
    rmap={k:i for i,k in enumerate(right)}
    def pair(link):
        l,r=link
        if l[0]%2:
            l,r=r,l
        return lmap[l],rmap[r]
    rows=[set() for _ in left]
    for ln in links:
        i,j=pair(ln)
        rows[i].add(j)
    cells={(i,j):min(left[i][0],right[j][0]) for i,row in enumerate(rows) for j in row}
    return rows,cells,[[pair(e) for e in event] for event in witness]


def all_covers(rows):
    # Enumerate each connected even cycle of a bipartite support by following its two matchings.
    cols=[[] for _ in rows]
    for i,row in enumerate(rows):
        for j in row:
            cols[j].append(i)
    assert all(len(a) in (1,2) for a in rows+cols)
    fixed={}
    remaining=set(range(len(rows)))
    choices=[]
    while remaining:
        start=min(remaining)
        if len(rows[start])==1:
            col=next(iter(rows[start]))
            assert len(cols[col])==1
            fixed[start]=col
            remaining.remove(start)
            continue
        opts=[]
        for col in sorted(rows[start]):
            path={}
            i=start
            while i not in path:
                path[i]=col
                nxt,=set(cols[col])-{i}
                col,=rows[nxt]-{col}
                i=nxt
            assert i==start
            opts.append(path)
        assert opts[0].keys()==opts[1].keys()
        remaining.difference_update(opts[0])
        choices.append(opts)
    for choice in product(*choices):
        p=fixed.copy()
        for d in choice:
            p.update(d)
        yield tuple(p[i] for i in range(len(rows)))


def spiral_ok(p,cells):
    # Definition 4.1, B_(t+2)=cell t. Test the hypotheses on actual coordinates.
    g={}
    for i,j in enumerate(p):
        g.setdefault(cells[i,j],[]).append((i,j))
    for t,pts in g.items():
        if any((y[1]-x[1])*(1 if t%2==0 else -1)<=0 for x,y in zip(pts,pts[1:])):
            return False
    for t,pts in g.items():
        for u,other in g.items():
            if u<=t:
                continue
            tests=([(0,1),(1,1)],[(1,1),(0,-1)],[(0,-1),(1,-1)],[(1,-1),(0,1)])[t%4]
            for axis,sg in tests[:1 if u==t+1 else 2]:
                if max(sg*x[axis] for x in pts)>=min(sg*x[axis] for x in other):
                    return False
    return True


def has2143(p):
    # Split the two inversions at a row cut. Compare the minimum possible
    # top of a left inversion with the maximum possible bottom on the right.
    n=len(p)
    left=[]
    mask=0
    best=n
    for x in p:
        larger=mask >> (x+1)
        if larger:
            best=min(best,x+(larger & -larger).bit_length())
        left.append(best)
        mask|=1<<x
    best=-1
    mask=0
    for j in reversed(range(1,n)):
        x=p[j]
        best=max(best,(mask & ((1<<x)-1)).bit_length()-1)
        if left[j-1]<best:
            return True
        mask|=1<<x
    return False


def has3142(p):
    # For middle rows j,k seek x in the prefix and y in the suffix
    # satisfying p[j] < y < x < p[k].
    n=len(p)
    prev=0
    for j in range(1,n-2):
        prev|=1<<p[j-1]
        low=p[j]
        smallest=n
        for k in reversed(range(j+1,n-1)):
            y=p[k+1]
            if low<y<smallest:
                smallest=y
            if smallest+1<p[k] and (prev & ((1<<p[k])-1)).bit_length()-1>smallest:
                return True
    return False


def four_hit(p,t):
    if t==(1,0,3,2):
        return has2143(p)
    if t==(2,3,0,1):
        return has2143(p[::-1])
    if t==(1,3,0,2):
        return has3142(p[::-1])
    assert t==(2,0,3,1)
    return has3142(p)


def sign(p):
    seen=set()
    cycles=0
    for i in range(len(p)):
        if i not in seen:
            cycles+=1
            while i not in seen:
                seen.add(i)
                i=p[i]
    return (-1)**((len(p)-cycles)%2)


def final_matrix(rows,cfg,tau):
    m=len(rows)
    def undo(i,j):
        if cfg.op & 1:
            j=m-1-j
        if cfg.op & 2:
            i=m-1-i
        return (j,i) if cfg.op & 4 else (i,j)
    base=[set() for _ in rows]
    for i,row in enumerate(rows):
        for j in row:
            x,y=undo(i,j)
            base[x].add(y)
    s=sign(next(all_covers(base)))
    # Append a compulsory 2-point block. Choose a direction with no cut of tau.
    direct=not any(max(tau[:a])<min(tau[a:]) for a in range(1,len(tau)))
    if not direct:
        assert not any(min(tau[:a])>max(tau[a:]) for a in range(1,len(tau)))
    offset=0 if direct else 2
    tail=m if direct else 0
    first=int(s<0)
    out=[{j+offset for j in row} for row in base]+[{tail+first},{tail+1-first}]
    return out,offset,undo


def check(tau,edges,isolated=()):
    cfg=plan(tau)
    assert cfg
    rows,cells,events=fixture(edges,cfg,isolated)
    final,offset,undo=final_matrix(rows,cfg,tau)
    target=cfg.pat
    yes=no=0
    for padded in all_covers(final):
        assert sign(padded)==1
        out=tuple(j-offset for j in padded[:-2])
        p=transform(out,cfg.op)
        hit=False
        for event in events:
            if all(p[i]==j for i,j in event):
                assert shape([j for i,j in sorted(event)])==target
                assert shape([j for i,j in sorted(undo(i,j) for i,j in event)])==tau
                hit=True
        if cfg.mode=='spiral':
            assert four_hit(padded,tau)==hit
        if hit:
            no+=1
        else:
            assert (spiral_ok(p,cells) if cfg.mode=='spiral' else lds(p)<lds(target)), (tau,edges,cfg)
            yes+=1
    vertices=sorted(set(v for e in edges for v in e)|set(isolated))
    goal=sum(all(not (x[vertices.index(u)] and x[vertices.index(v)]) for u,v in edges)
             for x in product((0,1),repeat=len(vertices)))
    assert yes==goal and yes+no==2**len(vertices)
    return yes,no,len(final)


def coverage():
    # Verifies all exceptional candidates. Append to a permutation by inserting the
    # new maximum; either monotone run of length four persists in all descendants.
    layer=[()]
    for n in range(1,10):
        layer=[q for p in layer for i in range(n)
               if lds(q:=p[:i]+(n-1,)+p[i:])<=3 and lds(q[::-1])<=3]
        modes=Counter()
        for q in layer:
            cfg=plan(q)
            if cfg:
                modes[cfg.mode]+=1
            else:
                assert n<=2 or (n==3 and q not in ((0,1,2),(2,1,0)))
                modes['easy']+=1
        print('bounded box',n,len(layer),dict(modes))


def matrices():
    fixtures={
        'path':[(0,1),(1,2),(2,3)],
        'triangle':[(0,2),(0,1),(1,2)],
        'cycle4':[(0,3),(0,1),(1,2),(2,3)],
        'K4':[(0,3),(0,1),(1,3),(1,2),(0,2),(2,3)]}
    for n in (4,5):
        counts=Counter()
        for tau in permutations(range(n)):
            counts[plan(tau).mode]+=1
        print('all patterns',n,dict(counts))
        for name,edges in fixtures.items():
            yes=no=size=0
            for tau in permutations(range(n)):
                a,b,m=check(tau,edges)
                yes+=a
                no+=b
                size=max(size,m)
            print('matrix',name,n,'avoiding',yes,'containing',no,'max order',size,flush=True)


if __name__=='__main__':
    from itertools import combinations
    for p in permutations(range(6)):
        actual={shape(x) for x in combinations(p,4)}
        for t in [(1,0,3,2),(2,3,0,1),(1,3,0,2),(2,0,3,1)]:
            assert four_hit(p,t)==(t in actual)
    print('literal four-point detector checks',720*4)
    coverage()
    matrices()
    for tau in [(2,1,0),(3,2,1,0),(1,0,3,2)]:
        for edges,isol in [([],()),([],(7,)),([(2,4)],(9,)),([(2,4)],(9,10))]:
            yes,no,_=check(tau,edges,isol)
            print('isolates',tau,edges,isol,yes,no)

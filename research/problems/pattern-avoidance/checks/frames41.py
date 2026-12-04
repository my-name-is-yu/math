"""Test the actual enclosed boards. Pattern search uses quadrant bit sets, independently of the frame proof."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations
from height41 import height_board, descending, tile_board
from bars40 import Bars, build, baseline_matrix
from classes39 import all_covers, sign

SEEDS = {(2, 1, 0): ('321', False), (0, 1, 2): ('321', True),
         (1, 0, 3, 2): ('2143', False), (2, 3, 0, 1): ('2143', True)}


def interval(tau):
    for k in (3, 4):
        for a in range(len(tau)-k+1):
            block = tau[a:a+k]
            b = min(block)
            seed = tuple(x-b for x in block)
            if seed in SEEDS:
                return a, b, k, SEEDS[seed]


def std(xs):
    ranks = {x:i for i,x in enumerate(sorted(xs))}
    return tuple(ranks[x] for x in xs)


def transformed(p, op):
    if op == 'c':
        return tuple(len(p)-1-x for x in p)
    inv = [0]*len(p)
    for i,x in enumerate(p):
        inv[x] = i
    return tuple(inv)


@lru_cache(None)
def window_cores(n,spiral=False):
    # Row/column key of Window.Pt, independently sorted to recover W.
    def key(t,g,row):
        a=t+(t%2 if row else 1-t%2)
        if g==2: token=6 if t%2 else 5
        elif g==0: token=2 if t%2 else 0
        else: token=3 if not t%2 else (1 if a in (4,5) else 4)
        z=8*a+token
        return 256-z if spiral and a%4>=2 else z
    pts=sorted(((t,g) for t in range(1,7) for g in range(3)),key=lambda p:key(*p,True))
    w=std([key(*p,False) for p in pts])

    pool={std(tuple(w[i] for i in ix)) for ix in combinations(range(len(w)),n)}
    out={}
    for q in pool:
        seeds={(1,0,3,2),(2,3,0,1),(2,0,3,1)}
        if spiral:
            ok=any(std(tuple(q[i] for i in ix)) in seeds for ix in combinations(range(n),4))
        else:
            ok=any(q[i]>q[j]>q[l] for i,j,l in combinations(range(n),3))
        if not ok:
            continue
        for ops in ('','c','i','ci','ic','cic','ici','cici'):
            t=q
            for op in ops: t=transformed(t,op)
            out.setdefault(t,ops)
    return out


OPS=('', 'c', 'i', 'ci', 'ic', 'cic', 'ici', 'cici')


def transform(p,ops):
    for op in ops: p=transformed(p,op)
    return p


def stable(p):
    return any(p[a]>p[b]>p[c] and (b-a,p[a]-p[b])!=(1,1) and (c-b,p[b]-p[c])!=(1,1)
               for a,b,c in combinations(range(len(p)),3))


@lru_cache(None)
def raw_windows(k):
    def key(t,g,row):
        a=t+(t%2 if row else 1-t%2)
        v=(6 if t%2 else 5) if g==2 else (2 if t%2 else 0) if g==0 else 3 if not t%2 else 1 if a in (4,5) else 4
        return 8*a+v
    pts=sorted(((t,g) for t in range(1,7) for g in range(3)),key=lambda p:key(*p,True))
    return {std(tuple(key(*pts[i],False) for i in ix)) for ix in combinations(range(len(pts)),k)}


def contracts(p,j=0):
    if j==len(p):
        yield ()
        return
    for t in contracts(p,j+1): yield (p[j],)+t
    if j+1<len(p) and abs(p[j]-p[j+1])==1:
        for t in contracts(p,j+2): yield (p[j],)+t


@lru_cache(None)
def tile_core(q):
    for ops in OPS:
        pat=transform(q,ops[::-1])
        if stable(pat) and any(std(r) in raw_windows(len(r)) for r in contracts(pat)):
            return ops


@lru_cache(None)
def plan(tau):
    old=interval(tau)
    if old:
        a,b,k,(name,flip)=old
        return a,b,k,name,('c' if flip else '')
    for k in range(3,len(tau)+1):
        cores=window_cores(k)
        spiral=window_cores(k,True)
        for a in range(len(tau)-k+1):
            block=tau[a:a+k]
            b=min(block)
            if max(block)-b!=k-1: continue
            q=tuple(x-b for x in block)
            if q in cores: return a,b,k,'window',cores[q]
            if q in spiral: return a,b,k,'spiral',spiral[q]

    for k in range(3,len(tau)+1):
        for a in range(len(tau)-k+1):
            block=tau[a:a+k]
            b=min(block)
            if max(block)-b!=k-1: continue
            pu=tuple(x-b for x in block)
            ops=tile_core(pu)
            if ops is not None: return a,b,k,'tile',ops


def peels(p):
    return {std(p[:i]+p[i+1:]) for i in {0,len(p)-1} if p[i] in (0,len(p)-1)}


@lru_cache(None)
def corner_reaches(p, bases):
    return p in bases or (len(p)>3 and any(corner_reaches(q,bases) for q in peels(p)))



def construct(tau, drawing):
    a,b,k,name,ops = plan(tau)
    if name=='tile':
        core=tile_board(drawing)
    elif name in ('window','spiral'):
        m,first,last,events=drawing.schedule()
        class Buffered:
            def schedule(self):
                return 3*m,[3*x for x in first],[3*x+2 for x in last],{3*j+1:uv for j,uv in events.items()}
        core=baseline_matrix(Buffered(),True)[0] if name=='spiral' else build(Buffered(),'321')
    else:
        core = build(drawing,name)
    n = len(core)
    for op in ops:
        if op=='c':
            core=[{n-1-j for j in row} for row in core]
        else:
            trans=[set() for _ in core]
            for i,row in enumerate(core):
                for j in row: trans[j].add(i)
            core=trans
    def outside(x):
        assert x<b or x>=b+k
        return x if x<b else n+x-k
    rows = ([{outside(x)} for x in tau[:a]] + [{j+b for j in row} for row in core] +
            [{outside(x)} for x in tau[a+k:]])
    m = len(rows)
    # Final two positions, above the old values iff a mixed copy would contradict the endpoints.
    asc = tau[-1]<tau[0]
    swap = int(sign(next(all_covers(rows)))<0)
    if asc:
        return rows+[{m+swap},{m+1-swap}]
    return [{j+2 for j in row} for row in rows]+[{swap},{1-swap}]


def oracle(p):
    """Backtracking with one domain per pattern point, binary row/value comparison constraints."""
    n=len(p)
    all_bits=(1<<n)-1
    by_value=sorted(range(n),key=p.__getitem__)
    prefix=[0]
    for i in by_value:
        prefix.append(prefix[-1] | (1<<i))
    masks=[]
    for i,x in enumerate(p):
        left=(1<<i)-1
        right=all_bits ^ ((1<<(i+1))-1)
        below=prefix[x]
        above=all_bits ^ prefix[x+1]
        masks.append((left & below,left & above,right & below,right & above))

    def occurs(tau):
        k=len(tau)
        directions=[[2*(j>i)+(tau[j]>tau[i]) for j in range(k)] for i in range(k)]
        # Each point needs enough positions and values on each side.
        domains=[(((1<<(n-k+1))-1)<<i) & (prefix[n-k+x+1] ^ prefix[x])
                 for i,x in enumerate(tau)] if k<=n else []
        def search(rem,ds):
            if not rem:
                return True
            i=min(rem,key=lambda u:ds[u].bit_count())
            rest=tuple(j for j in rem if j!=i)
            opts=ds[i]
            while opts:
                bit=opts & -opts
                opts-=bit
                quad=masks[bit.bit_length()-1]
                ns=ds.copy()
                for j in rest:
                    ns[j] &= quad[directions[i][j]]
                    if not ns[j]:
                        break
                else:
                    if search(rest,ns):
                        return True
            return False
        return k<=n and search(tuple(range(k)),domains)
    return occurs


def run():
    tests=0
    for n in range(1,6):
        for p in permutations(range(n)):
            o=oracle(p)
            for k in range(3, min(4,n)+1):
                actual={std(tuple(p[i] for i in ix)) for ix in combinations(range(n),k)}
                for q in permutations(range(k)):
                    assert o(q)==(q in actual)
                    tests+=1
    print('independent oracle comparisons',tests,flush=True)
    drawings={'isolated':Bars([(0,0)],[]),
              'edge':Bars([(0,0)]*2,[(0,0,1)]),
              'edge+isolated':Bars([(0,0)]*3,[(0,0,1)])}
    for k in range(3,7):
        count=Counter()
        missing=[]
        prec=[]
        for tau in permutations(range(k)):
            count['total']+=1
            count['no_corner']+=not peels(tau)
            count['corner-mono']+=corner_reaches(tau, frozenset(((2,1,0),(0,1,2))))
            count['corner-four-seeds']+=corner_reaches(tau,frozenset(SEEDS))
            if k==4 and peels(tau) and not corner_reaches(tau,frozenset(SEEDS)):
                prec.append(''.join(str(1+i) for i in tau))
            count['old-frame']+=bool(interval(tau))
            tall=max(descending(tau),descending(tau[::-1]))>=4
            count["window-frame"]+=bool(plan(tau))
            if not plan(tau) and not tall:
                if k==4: missing.append(''.join(str(1+i) for i in tau))
                continue
            count['frame']+=1
            if k<5: continue
            for graph,d in drawings.items():
                witnesses=None
                if plan(tau): rows=construct(tau,d)
                else: rows,witnesses=height_board(tau,d)
                count['max_order']=max(count['max_order'],len(rows))
                per=det=0
                for p in all_covers(rows):
                    if witnesses is None:
                        good=not oracle(p)(tau)
                    else:
                        # Check a concrete occurrence, or certify avoidance by a shorter longest chain.
                        hits=any(tuple(sorted(idx))==idx and std([p[i] for i in idx])==tau for idx in witnesses)
                        short=(descending(p)<descending(tau) or descending(p[::-1])<descending(tau[::-1]))
                        if short or hits:
                            assert short != hits
                            good=short
                        else:
                            good=not oracle(p)(tau)
                    per+=good
                    det+=sign(p)*good
                    count['covers']+=1
                assert (per,det)==(d.independent_count(),)*2,(graph,tau,per,det)
                count['boards']+=1
        print(k,dict(count),flush=True)
        if missing: print('unreached',missing,'easy predecessors only',prec,flush=True)


if __name__=='__main__':
    run()

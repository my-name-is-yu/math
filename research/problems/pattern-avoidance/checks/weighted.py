"""Evaluate a coordinate-preserving tiling grammar; compare to direct avoidance."""
from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path
from math import prod
import gzip
import json
import sys

def sign(values):
    return (-1)**sum(x>y for i,x in enumerate(values) for y in values[i+1:])

def bounds_ok(coords,limits):
    return all(lo<=len(c) and (hi<0 or len(c)<=hi) for c,(lo,hi) in zip(coords,limits))

@cache
def divide(segment, bounds):
    if not bounds:
        return [()] if not segment else []
    (lo,hi), *rest=bounds
    return [(segment[:k],)+tail for k in range(lo,min(len(segment),hi if hi>=0 else len(segment))+1)
            for tail in divide(segment[k:],tuple(rest))]

def subdivisions(coords, owners, limits):
    # Each child band has exactly one parent band, except a dummy empty band.
    opts=[divide(seg,tuple(limits[j] for j,v in enumerate(owners) if v==b)) for b,seg in enumerate(coords)]
    for pieces in product(*opts):
        values=iter(piece for block in pieces for piece in block)
        yield tuple(next(values) if b>=0 else () for b in owners)

def evaluate(nodes, matrix):
    n=len(matrix)
    @cache
    def calc(i,x,y):
        node=nodes[i]
        if sum(map(len,x))!=sum(map(len,y)) or not all(bounds_ok(c,l) for c,l in zip((x,y),node['limits'])):
            return (0,0)
        typ=node['type']
        if typ=='empty':
            return (0,0)
        if typ=='atom':
            points=node['points']
            if any(tuple(map(len,c))!=tuple(sum(pos[a]==j for _,pos in points) for j in range(len(c))) for a,c in enumerate((x,y))):
                return (0,0)
            xs=sum(x,());ys=sum(y,())
            p=tuple(q for q,_ in points)
            weight=prod(matrix[xs[r]][ys[q]] for r,q in enumerate(p))
            return weight,sign(p)*weight
        if typ=='choice':
            per=det=0
            for j,mx,my in node['children']:
                axes=[[tuple(b) for b in a] for a in nodes[j]['limits']]
                for xx in subdivisions(x,mx,axes[0]):
                    for yy in subdivisions(y,my,axes[1]):
                        s,d=calc(j,xx,yy);per+=s;det+=d
            return per,det
        parts=[]
        for j,mx,my in node['children']:
            xx=tuple(x[b] if b>=0 else () for b in mx)
            yy=tuple(y[b] if b>=0 else () for b in my)
            if sum(map(len,xx))!=sum(map(len,yy)) or sum(map(len,xx))<nodes[j]['min']:
                return (0,0)
            parts.append((j,xx,yy))
        # Relabelings of the two disjoint partitions contribute one shuffle sign each.
        if sum(sum(map(len,xx)) for _,xx,_ in parts)!=sum(map(len,x)) or sum(sum(map(len,yy)) for _,_,yy in parts)!=sum(map(len,y)):
            return (0,0)
        p=d=1
        for j,xx,yy in parts:
            v,s=calc(j,xx,yy);p*=v;d*=s
        for axis in (1,2):
            d*=sign(tuple(v for part in parts for band in part[axis] for v in band))
        return p,d
    whole=(tuple(range(n)),)
    result=calc(0,whole,whole)
    calc.cache_clear()
    return result

def direct(matrices,keys):
    n=len(matrices[0])
    vals={k:[[0,0] for _ in matrices] for k in keys}
    for p in permutations(range(n)):
        seen={''.join(str(1+sum(x<y for x in pat)) for y in pat) for pat in combinations(p,4)}
        s=sign(p)
        weights=[prod(a[i][v] for i,v in enumerate(p)) for a in matrices]
        for key,z in vals.items():
            if seen.isdisjoint(key.split('-')):
                for (i,weight) in enumerate(weights):
                    z[i][0]+=weight;z[i][1]+=s*weight
    return vals
if __name__=='__main__':
    data=Path(__file__).with_name('tables')
    states={f.name.split('.')[0]:json.loads(gzip.decompress(f.read_bytes())) for f in sorted(data.glob('*.gz'))}
    if len(sys.argv)>1:states={key:states[key] for key in sys.argv[1:]}
    for n in range(8):
        matrices=[[[1]*n for _ in range(n)], [[(i*i+2*i*j+5*j*j+3*i+j+n)%11-5 for j in range(n)] for i in range(n)]]
        vals=direct(matrices,states)
        for key,source in states.items():
            for a,exp in zip(matrices,vals[key]):
                actual=evaluate(source,a)
                assert tuple(exp)==actual,(n,key,exp,actual)
            print(n,key,*vals[key][0],*vals[key][1],flush=True)

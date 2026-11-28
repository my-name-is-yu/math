"""Check the 43 effective classes and their 192 linear restrictions.

Exhausts rank-two representatives. Classes without such a representative
and the existence of higher-degree circuit completions are outside scope.
"""
from itertools import combinations, product
from collections import defaultdict
from time import perf_counter

from audit_feedback import basis, residual, carryless


def rows_for_target(n):
    return [sum(1 << i for i, (j,k) in enumerate(combinations(range(2*n), 2))
                if j < n <= k and j+k-n == d)
            for d in range(2*n-1)]


def wedge(p,q,pairs):
    out = 0
    for i,(a,b) in enumerate(pairs):
        if (((p>>a)&(q>>b))^((q>>a)&(p>>b)))&1:
            out ^= 1<<i
    return out


def main():
    start=perf_counter()
    A = tuple(combinations(range(10),2))
    B = tuple(combinations(range(8),2))
    T = rows_for_target(5)
    H = rows_for_target(4)
    R = [T[0],T[-1],sum(T)]
    Tb, Rb, Hb = map(basis, (T,R,H))
    fibers = defaultdict(set)
    visited = set()
    for p, q in combinations(range(1, 1024), 2):
        # This representation selects the two *greatest* nonzero vectors
        # of a rank-two plane, distinct from the in-tree enumeration.
        if p^q >= p:
            continue
        f = wedge(p,q,A)
        assert f not in visited
        visited.add(f)
        fibers[residual(f,Tb)].add(f)
    E = {f for f,rows in fibers.items()
         if f and len({residual(r,Rb) for r in rows}) > 1}
    assert (len(visited),len(fibers)-1,len(E)) == (174251,171900,43)
    killed = {}
    slices = 0
    for a,b,c,d in product(range(4),repeat=4):
        if carryless(a,d)==carryless(b,c):
            continue
        slices+=1
        coordinate_rows=[]
        points=[]
        for x in range(256):
            u,v=x&15,x>>4
            left=carryless(a,u)^carryless(b,v)
            right=carryless(c,u)^carryless(d,v)
            points.append(left|(right<<5))
        assert len(set(points))==256
        for i in range(10):
            row=sum(((points[1<<j]>>i)&1)<<j for j in range(8))
            coordinate_rows.append(row)
        pullback = [wedge(coordinate_rows[i],coordinate_rows[j],B) for i,j in A]
        def map_form(f):
            h=0
            for j,w in enumerate(pullback):
                if f>>j&1:
                    h^=w
            return h
        assert all(not residual(map_form(t),Hb) for t in T)
        for f in E:
            if not residual(map_form(f),Hb):
                killed.setdefault(f,(a,b,c,d))
    assert slices==192
    P = residual(wedge(13,13<<5,A),Tb)
    assert E-set(killed)=={P}
    print("43 effective populated classes out of 171,900; 192 matrices kill 42, only P* survives")
    print(f"Elapsed {perf_counter()-start:.3f}s")


if __name__=='__main__':
    main()

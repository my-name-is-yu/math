"""Independent exact tests of Dicke moment extension and cyclotomic witnesses.

The checks cover the stated parameter choices and exact cyclotomic arithmetic. The general Dicke identity is written in DICKE.md.
"""
from itertools import combinations, product
from math import prod

import sympy as s
from sympy.polys.domains import QQ


def local_audit(d, b):
    variables = s.symbols(f'v0:{d}')
    ts = s.symbols(f't0:{d-2*b}')
    left = [prod(variables[:j]) for j in range(b+1)]
    right = [prod(variables[b:b+j]) for j in range(b+1)]
    z = variables[2*b:]
    hs = [1+t*x for t,x in zip(ts,z)]
    H = prod(hs)
    H_omit = [prod(h for j,h in enumerate(hs) if j!=a) for a in range(len(z))]
    shears = list(range(1,d+1))
    moments = {}
    for degree in range(b+1):
        for S in combinations(range(d), degree):
            exponents = tuple(int(i in S) for i in range(d))
            moments[exponents] = sum(prod(shears[j] for j in J)
                for J in combinations([i for i in range(d) if i not in S], b-degree))

    def mom(expr):
        out = 0
        for exps, c in s.Poly(s.cancel(expr), *variables).terms():
            assert max(exps) <= 1, (expr, exps)
            out += moments.get(exps, 0)*c
        return s.cancel(out)

    B = s.Matrix([[mom(H*x*y) for y in right] for x in left])
    assert B.det() == (-1)**(b*(b+1)//2)
    fl = [left[-1]-left[-2]*a/h for a,h in zip(z,hs)]
    gr = [right[1]-a/h for a,h in zip(z,hs)]
    for f in fl:
        assert all(mom(H*f*y)==0 for y in right)
    for j,g in enumerate(gr):
        coeff = B.inv()*s.Matrix([mom(H*x*g) for x in left])
        ga = g-sum(c*y for c,y in zip(coeff,right))
        assert all(mom(H*x*ga)==0 for x in left)
        for i,f in enumerate(fl):
            if i != j:
                assert mom(H*f*ga)==0
            else:
                remainder = left[-2]*H_omit[i]*z[i]**2/hs[i]
                assert mom(H*f*ga-remainder)==0
                assert mom(left[-2]*H_omit[i]*z[i])==1
    print(f'D({d},{b}): symbolic local cancellations, det(basic)={B.det()}, {len(z)} specialization constants equal 1')


def witness(ds, bs):
    k = len(ds)
    exc = tuple(d-2*b for d,b in zip(ds,bs))
    Delta = s.diag(*(b+1 for b in bs))+s.Matrix(exc)*s.ones(1,k)
    N = int(Delta.det())
    phases = [p for p in product(range(N), repeat=k) if all(
        sum(Delta[i,j]*p[i] for i in range(k))%N==0
        for j in range(k))]
    assert len(phases)==N
    Z = s.Symbol('Z')
    cyclo = s.Poly(s.cyclotomic_poly(N,Z), Z)
    for zeros in product(*(range(d+1) for d in ds)):
        offs=tuple(z-(d-b) for z,d,b in zip(zeros,ds,bs))
        coeff = sum(Z**(sum(a*c for a,c in zip(p,offs))%N) for p in phases)
        assert s.Poly(coeff-N*int(not any(offs)),Z).rem(cyclo)==0
    print(f'd={ds} b={bs}: all {prod(d+1 for d in ds)} classes give exact coefficients in Q[Z]/Phi_{N}; {N} terms')
    return N, phases


def exact_gram_at_point(ds, bs, N, phases):
    # Inputs e1+ζ^a e0, changed by distinct positive integral shears.
    # Every denominator is nonzero because |ζ^a|=1, shears >= 2 and both hinge t and z denominators have sum >= 3.
    K = QQ.algebraic_field(s.exp(2*s.pi*s.I/N).expand(complex=True)) if N < 12 else QQ.algebraic_field(s.exp(2*s.pi*s.I/N))
    zz = K.unit
    counts = [d-2*b for d,b in zip(ds,bs)]
    tests = [((-1,-1), U) for U in product(*(range(b+1) for b in bs))]
    for i,c in enumerate(counts):
        for a in range(c):
            tests.extend(((i,a), U) for U in product(*(
                (0,) if j==i else range(b+1) for j,b in enumerate(bs))))
    assert len(tests)==N
    shifts = [list(range(2+sum(ds[:i]),2+sum(ds[:i+1]))) for i in range(len(ds))]
    def local_known(i, involved):
        p = len(involved)
        d,b = ds[i],bs[i]
        if p>b:
            return K.zero
        tail = range(2*b,d)
        return K.convert(sum(prod(shifts[i][q] for q in J)
            for e in range(len([q for q in tail if q not in involved])+1)
            for Z in combinations([q for q in tail if q not in involved], e)
            if p+e<=b
            for J in combinations([q for q in range(d) if q not in set(involved).union(Z)], b-p-e)))
    adjusted = {}
    for i,(d,b) in enumerate(zip(ds,bs)):
        B=s.Matrix([[K.to_sympy(local_known(i,tuple(range(p))+tuple(range(b,b+q)))) for q in range(b+1)] for p in range(b+1)])
        for a in range(d-2*b):
            h=2*b+a
            # ℓ(H X_p(y1-z_a/h_a)) with t=1; no repeated variables.
            C=s.Matrix([K.to_sympy(local_known(i,tuple(range(p))+(b,))-local_known(i,tuple(range(p))+(h,))) for p in range(b+1)])
            adjusted[i,a]=[K.from_sympy(c) for c in B.inv()*C]
    G=[[K.zero]*N for _ in range(N)]
    for p in phases:
        weight=K.one/K.convert(N)
        vals=[]
        for i,(d,b,coordinate) in enumerate(zip(ds,bs,p)):
            phase=zz**coordinate
            w=[K.one/(phase+K.convert(shift)) for shift in shifts[i]]
            H=prod(K.one+u for u in w[2*b:])
            weight*=H*prod(phase+K.convert(shift) for shift in shifts[i])/phase**(d-b)
            L=[prod(w[:j],start=K.one) for j in range(b+1)]
            R=[prod(w[b:b+j],start=K.one) for j in range(b+1)]
            Fs=[L[-1]-L[-2]*u/(K.one+u) for u in w[2*b:]]
            Gs=[R[1]-u/(K.one+u)-sum((x*y for x,y in zip(R,adjusted[i,a])),K.zero) for a,u in enumerate(w[2*b:])]
            vals.append((L,R,Fs,Gs))
        def eval_side(idx, side):
            (i,a),exponents=idx
            return prod((lists[2+side][a] if j==i else lists[side][e])
                        for j,(lists,e) in enumerate(zip(vals,exponents)))
        le=[eval_side(idx,0) for idx in tests]
        re=[eval_side(idx,1) for idx in tests]
        for u,row in enumerate(G):
            for v in range(N):
                row[v]+=weight*le[u]*re[v]
    assert all(G[i][j]==K.zero for i,j in product(range(N),repeat=2) if tests[i][0]!=tests[j][0])
    rank=0
    for j in range(N):
        q=next((i for i in range(rank,N) if G[i][j]!=K.zero),None)
        if q is None:
            continue
        G[rank],G[q]=G[q],G[rank]
        for i in range(rank+1,N):
            if G[i][j]:
                c=G[i][j]/G[rank][j]
                G[i]=[x-c*y for x,y in zip(G[i],G[rank])]
        rank+=1
    assert rank==N
    print(f'd={ds} b={bs}: exact Gram block zeros and rank {rank} over Q(ζ_{N}), each hinge t=1')


if __name__=='__main__':
    for d,b in [(3,1),(4,2),(5,2),(6,2),(7,3)]:
        local_audit(d,b)
    for ds,bs in [((4,),(2,)),((4,3),(2,1)),((5,3),(2,1))]:
        exact_gram_at_point(ds,bs,*witness(ds,bs))

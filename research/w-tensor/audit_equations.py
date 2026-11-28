"""Independent exact checks of moment identities and finite Gram examples.

The checks use selected decompositions and a fixed seed. The uniform bound
for all decompositions is established in the Lean modules.
"""

from itertools import product
from random import Random
from math import prod
from sympy import Matrix, Poly, Rational as Q, Symbol, cancel, expand, symbols, zeros, eye, kronecker_product
import sympy as sp

rng = Random(260112)

def local_probe(d):
    x,y = symbols("x y")
    gamma = symbols("s:"+str(d))
    z = symbols("z:"+str(d-2))
    t = symbols("t:"+str(d-2))
    v = (x,y,*z)
    h = [1+t_i*z_i for t_i,z_i in zip(t,z)]
    H = prod(h)
    shear = sum(gamma)
    def ell(pol):
        p = Poly(cancel(pol), *v)
        assert all(all(e <= 1 for e in exponents) for exponents, _ in p.terms())
        return expand(shear*p.coeff_monomial(1) + sum(p.coeff_monomial(e) for e in v))
    f = [x-z_i/h_i for z_i,h_i in zip(z,h)]
    g = [y-z_i/h_i for z_i,h_i in zip(z,h)]
    assert Matrix([[ell(H*p*q) for q in (1,y)] for p in (1,x)]) == Matrix([[shear+sum(t),1],[1,0]])
    assert all(ell(H*p*q)==0 for p in f for q in (1,y))
    assert all(ell(H*p*q)==0 for p in (1,x) for q in g)
    assert all(ell(H*p*q)==0 for a,p in enumerate(f) for b,q in enumerate(g) if a!=b)
    for a,z_a in enumerate(z):
        rational = prod(h_b for b,h_b in enumerate(h) if a!=b) * z_a**2/h[a]
        assert ell(H*f[a]*g[a]-rational)==0
        u = Symbol("u")
        for node in (0,Q(-7,3),Q(1,13)):
            specialized = cancel((t[a]*rational).subs({z_a:node}).subs(t[a],1/u)).subs(u,0)
            assert cancel(specialized - node*prod(h_b for b,h_b in enumerate(h) if a!=b)) == 0
    print(f"symbolic local d={d}: all used moments multilinear and correct, specialization covers z=0 and z!=0")

e0=(1,0)
e1=(0,1)

# A term consists of a coefficient followed by a tuple of its mode factors.
def product_sum(*decomps):
    return [(prod(c for c,_ in terms),sum((f for _,f in terms),())) for terms in product(*decomps)]

def scale(c,terms):
    return [(c*d,f) for d,f in terms]

def base_w3():
    return [(1,tuple(e1 if i==j else e0 for i in range(3))) for j in range(3)]

P = [(1,(e1,e1,e0))]
def A(t):
    # W3+t*e1e1e0 by expanding a square and subtracting e0e0e0/t.
    v=(1,t)
    return [(1/t,(v,v,e0)),(1,(e0,e0,(-1/t,1)))]

def w_products(m):
    if m==1:
        return base_w3()
    if m==2:
        return (product_sum(A(Q(1)),A(Q(1)))
              + scale(-1,product_sum(P,A(Q(1,3))))
              + scale(-1,product_sum(A(Q(2,3)),P)))
    if m==3:
        return (product_sum(A(Q(1)),A(Q(1)),A(Q(1)))
              + scale(-1,product_sum(P,A(Q(1,3)),A(Q(-1,3))))
              + scale(-1,product_sum(A(Q(2,3)),P,A(Q(1,3))))
              + scale(-1,product_sum(A(Q(4,3)),A(Q(2,3)),P)))

def dual_identity(k):
    while True:
        a = Matrix(k,k,lambda *_: rng.randint(-5,5))
        if a.det():
            b = a.inv()
            return [(1,(tuple(a[:,j]),tuple(b[j,:]))) for j in range(k)]

def coefficient_check(k,m,terms):
    for row,col in product(range(k),repeat=2):
        for binary in product((0,1),repeat=3*m):
            value = sum(c*prod(x[j] for x,j in zip(f,(row,col,*binary))) for c,f in terms)
            target = int(row==col and all(sum(binary[i:i+3])==1 for i in range(0,3*m,3)))
            assert value == target, (row,col,binary,value,target)

def shear(terms,n):
    g = []
    for i in range(2,n+2):
        forbidden = {-Q(f[i][0])/f[i][1] for _,f in terms if f[i][1]}
        while True:
            s=Q(rng.randint(-30,30),rng.randint(1,10))
            if s not in forbidden: break
        g.append(s)
    sheared = []
    for c,f in terms:
        p = [Q(a)+b*s for (a,b),s in zip(f[2:],g)]
        assert all(p), (g,f)
        sheared.append((c*prod(p),f[:2],tuple(Q(b)/a for (_,b),a in zip(f[2:],p))))
    return g,sheared

def families(m):
    local = [(None,(0,1))]
    out = [(None,list(product(range(2),repeat=m)))]
    for i in range(m):
        out.append((i,[bits[:i]+(2,)+bits[i:] for bits in product(range(2),repeat=m-1)]))
    return out

def independent_gram(k,m,terms):
    shifts,terms = shear(terms,3*m)
    families_ = families(m)
    lookup = sum((f for _,f in families_),[])
    dims = [k*len(f) for _,f in families_]
    # Deliberately construct the product X diag(w) Y^T, then compare each
    # reported block to independent symbolic moment/specialization evaluation.
    t = []
    for i in range(m):
        forbidden={-1/z[3*i+2] for _,_,z in terms if z[3*i+2]}
        t.append(next(Q(a) for a in range(i+3,100+i) if a not in forbidden))
    L=[]; R=[]; weights=[]
    desired = [kronecker_product(*[Matrix([[sum(shifts[3*i:3*i+3])+t[i],1],[1,0]]) for i in range(m)],eye(k))]
    for _,_,z in terms:
        assert len(z)==3*m
    for c,(a,b),z in terms:
        left=[]; right=[]; wt=c
        local_=[]
        for i in range(m):
            x,y,v = z[3*i:3*i+3]
            h = 1+t[i]*v
            wt *= h
            local_.append(((1,x,x-v/h),(1,y,y-v/h)))
        for multi in lookup:
            left.extend(prod(local_[i][0][p] for i,p in enumerate(multi))*q for q in a)
            right.extend(prod(local_[i][1][p] for i,p in enumerate(multi))*q for q in b)
        L.append(left); R.append(right); weights.append(wt)
    lhs=Matrix(L)
    rhs=Matrix(R)
    G = lhs.T * sp.diag(*weights) * rhs
    assert G.rank() <= len(terms)
    for i in range(m):
        # Compare finite t block against rational part alone, and independently
        # compute the reciprocal-parameter constant term of that expression.
        zt=Symbol("reciprocal")
        bits=families_[i+1][1]
        D=zeros(k*len(bits)); C=zeros(k*len(bits))
        for c,(a,b),z in terms:
            val=z[3*i+2]
            coef=prod(1+t[j]*z[3*j+2] for j in range(m) if j!=i)
            p=[prod(z[3*j] if p0==1 else 1 for j,p0 in enumerate(multi) if j!=i)*q for multi in bits for q in a]
            q=[prod(z[3*j+1] if p0==1 else 1 for j,p0 in enumerate(multi) if j!=i)*s for multi in bits for s in b]
            outer=Matrix(p)*Matrix([q])
            D += c*coef*val**2/(1+t[i]*val)*outer
            special=cancel(val**2/(zt+val)).subs(zt,0)
            assert special==val
            C += c*coef*special*outer
        desired.append(D)
        expected=kronecker_product(*[Matrix([[sum(shifts[3*j:3*j+3])+t[j],1],[1,0]]) for j in range(m) if j!=i],eye(k))
        assert C==expected and C.det()!=0
    assert G == sp.diag(*desired)
    assert G.rank()==sum(dims), (t,[x.rank() for x in desired])
    return [x.rank() for x in desired]

def random_split(terms):
    out=[]
    for c,f in terms:
        i = rng.randrange(2,len(f))
        v=f[i]
        while True:
            a = tuple(Q(rng.randint(-15,15),rng.randint(1,8)) for _ in v)
            b = tuple(x-y for x,y in zip(v,a))
            if any(a) and any(b): break
        out.extend((c,f[:i]+(z,)+f[i+1:]) for z in (a,b))
    return out

def arbitrary_negative_control(k,m,r):
    def vec(n):
        while True:
            a=tuple(Q(rng.randint(-8,8),rng.randint(1,7)) for _ in range(n))
            if any(a):return a
    raw=[((-1)**j, tuple(vec(size) for size in (k,k)+(2,)*(3*m))) for j in range(r)]
    shifts,norm=shear(raw,3*m)
    sheared_direct=[(coeff, fs[:2]+tuple((a+g*b,b) for (a,b),g in zip(fs[2:],shifts)))
                    for coeff,fs in raw]
    for i,j in product(range(k),repeat=2):
        for bits in product((0,1),repeat=3*m):
            raw_coeff = sum(w*prod(v[b] for v,b in zip(fs,(i,j,*bits))) for w,fs in sheared_direct)
            moment = sum(w*a[i]*b[j]*prod(z[h] for h,b in enumerate(bits) if b) for w,(a,b),z in norm)
            assert raw_coeff == moment
    groups=families(m)
    tests=sum((f for _,f in groups),[])
    dims=[k*len(f) for _,f in groups]
    ts=[]
    for i in range(m):
        ts.append(next(Q(v) for v in range(1,100) if all(1+v*z[3*i+2] for _,_,z in norm)))
    G=zeros(sum(dims))
    for w,(a,b),z in norm:
        rows=[]; cols=[]; total=1
        for i in range(m):
            x,y,v=z[3*i:3*i+3]
            h=1+ts[i]*v
            rows.append((1,x,x-v/h));cols.append((1,y,y-v/h))
            total*=h
        left=[prod(row[idx] for idx,row in zip(bits,rows))*q for bits in tests for q in a]
        right=[prod(col[idx] for idx,col in zip(bits,cols))*q for bits in tests for q in b]
        G += w*total*Matrix(left)*Matrix([right])
    rank=G.rank()
    assert rank<=r
    off_diagonal=G[0:dims[0],dims[0]:sum(dims)]
    assert any(off_diagonal)
    print(f"arbitrary rational sum (k={k},m={m}): {r} terms; all shear-normalized coefficients agree; G rank {rank} ≤ {r}; an off-diagonal block is nonzero")

if __name__ == "__main__":
    for d in range(2,7):
        local_probe(d)
    for k,m in [(1,1),(2,1),(1,2),(2,2),(1,3)]:
        terms = product_sum(dual_identity(k),w_products(m))
        coefficient_check(k,m,terms)
        ranks=independent_gram(k,m,terms)
        print(f"minimal rational sample (k={k},m={m}): {len(terms)} terms, block ranks {ranks}")
        for repeat in range(3):
            perturbed = random_split(terms)
            coefficient_check(k,m,perturbed)
            assert independent_gram(k,m,perturbed)==ranks
        print(f"random exact splits (k={k},m={m}): three {2*len(terms)}-term samples, same block ranks")
    arbitrary_negative_control(2,2,7)
    arbitrary_negative_control(1,3,9)

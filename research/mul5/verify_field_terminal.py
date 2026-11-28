#!/usr/bin/env python3
"""Check a family of forbidden last readout columns for an 11-AND Mul5 circuit.

All ranks and all 256 points of each induced Mul4/field restriction are
evaluated here. The lower-bound implication additionally uses the GF(16)
unrestricted cost nine and the affine restriction lemma, as stated in
FIELD_TERMINALS.md. This checker does not synthesize Mul5 circuits.
"""
from itertools import combinations, product


def poly(a,b):
    v=0
    while b:
        if b&1:
            v ^= a
        b >>= 1
        a <<= 1
    return v


def remainder(a,p):
    while a.bit_length() >= p.bit_length():
        a ^= p << (a.bit_length()-p.bit_length())
    return a


def quotient(w,column):
    return min(w,w^column)


def rank(rows):
    pivots={}
    for v in rows:
        while v:
            k=v.bit_length()
            if k not in pivots:
                pivots[k]=v
                break
            v ^= pivots[k]
    return len(pivots)


def quadratic_rank(n, values):
    # Columns of the vector-valued degree-two coefficient matrix span the
    # polar output image. Row rank equals dimension of the quadratic outputs.
    units=[1<<i for i in range(n)]
    return rank(values[x^y]^values[x]^values[y]^values[0] for x,y in combinations(units,2))


def main():
    irreducible=[p for p in range(16,32) if all(remainder(p,q)!=0 for q in range(2,8))]
    assert irreducible==[19,25,31]
    charts={}
    for a,b,c,d in product(range(4),repeat=4):
        g=poly(a,d)^poly(b,c)
        if g:
            charts.setdefault(g,(a,b,c,d))
    assert set(charts)==set(range(1,8))
    certs={}
    for g,p in product(charts,irreducible):
        for r in range(1,128):
            if remainder(r,p)==0:
                certs.setdefault(poly(g,r),(g,p,r))
    values=[poly(x&31,x>>5) for x in range(1024)]
    strongest={}
    for column,(g,p,r) in sorted(certs.items()):
        assert quadratic_rank(10,[quotient(w,column) for w in values])==8
        a,b,c,d=charts[g]
        # Every coset of <column> inside g times the seven-coefficient
        # product image has a well-defined linear image modulo p.
        recover={}
        for w in range(128):
            k=quotient(poly(g,w),column)
            f=remainder(w,p)
            assert k not in recover or recover[k]==f
            recover[k]=f
        assert len(recover)==64
        assert all(recover[y^z]==(recover[y]^recover[z]) for y in recover for z in recover)
        restricted=[]
        for x in range(256):
            u,v=x&15,x>>4
            A,B=poly(a,u)^poly(b,v),poly(c,u)^poly(d,v)
            aff=poly(poly(a,c),poly(u,u))^poly(poly(b,d),poly(v,v))
            raw=quotient(values[A+(B<<5)],column)
            restricted.append(raw)
            assert recover[raw^quotient(aff,column)]==remainder(poly(u,v),p)
        assert quadratic_rank(8,restricted)==6
        # Explicit field isomorphism from this polynomial basis to modulus 19.
        def eval_at(w,t):
            v=0
            for i in range(4,-1,-1):
                v=remainder(poly(v,t),19) ^ (w>>i&1)
            return v
        root=next(t for t in range(16) if eval_at(p,t)==0)
        image=[eval_at(w,root) for w in range(16)]
        assert len(set(image))==16
        assert all(image[u^v]==(image[u]^image[v]) and
                   image[remainder(poly(u,v),p)]==remainder(poly(image[u],image[v]),19)
                   for u,v in product(range(16),repeat=2))
        strongest[column]=rank(recover.values())
    assert len(strongest)==66 and set(strongest.values())=={4}
    print('66 of 511 nonzero last columns have a restriction of quadratic dimension 8→6 '
          'recovering full GF(16) multiplication. All 16,896 restricted input points passed.')


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Enable Python assertions')
    main()

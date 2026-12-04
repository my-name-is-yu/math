"""Exact finite checks for separation and duplicate-column permanent reduction."""
from itertools import product, permutations, combinations
from math import prod
from flint import fmpz_mat


def sign(p):
    return (-1)**sum(p[i]>p[j] for i,j in combinations(range(len(p)),2))


def normalized(p, pairs):
    special={(i,j):x for i,j,x in pairs}
    coefficient=prod(special.get((i,j),-1) for i,j in combinations(range(len(p)),2) if p[i]>p[j])
    return coefficient*sign(p)


def restricted_permutation(k,m,aa,bb):
    p=[]
    for h,(a,b) in enumerate(zip(aa,bb)):
        offset=2*m*h
        evens=list(range(offset,offset+2*m,2))
        odds=list(range(offset+1,offset+2*m,2))
        p.extend([evens[a],odds[b]])
        p.extend(v for v in evens if v!=evens[a])
        p.extend(v for v in odds if v!=odds[b])
    assert sorted(p)==list(range(2*k*m))
    return p


def separation(k,m,x):
    n=2*k*m
    pairs=[(2*m*h,2*m*h+1,x) for h in range(k)]
    choices=list(product(range(m),repeat=k))
    permutations_matrix=[[restricted_permutation(k,m,a,b) for b in choices] for a in choices]
    values=[[normalized(p,pairs) for p in row] for row in permutations_matrix]
    rank=fmpz_mat(values).rank()
    assert rank==m**k,(k,m,x,rank)
    # Several arbitrary masks, including zeros. For any mask the same product
    # factors into the even-column row/filler choices and odd-column choices.
    for seed in range(4):
        mask=[[((i*13+j*7+seed*11+i*j)%7)-3 for j in range(n)] for i in range(n)]
        matrix=[[prod(mask[i][j] for i,j in enumerate(p)) for p in row] for row in permutations_matrix]
        assert fmpz_mat(matrix).rank()<=1
        for ai,a in enumerate(choices):
            for bi,b in enumerate(choices):
                left=prod(mask[2*m*h][2*m*h+2*a[h]] * prod(mask[2*m*h+2+t][col] for t,col in enumerate(c for c in range(2*m*h,2*m*(h+1),2) if c!=2*m*h+2*a[h])) for h in range(k))
                right=prod(mask[2*m*h+1][2*m*h+2*b[h]+1] * prod(mask[2*m*h+1+m+t][col] for t,col in enumerate(c for c in range(2*m*h+1,2*m*(h+1),2) if c!=2*m*h+2*b[h]+1)) for h in range(k))
                assert matrix[ai][bi]==left*right



def reduction(k):
    A=[[((i*7+j*5+i*j)%9)-4 for j in range(k)] for i in range(k)]
    xs=[(0,1,2,-2)[i] for i in range(k)]
    n=2*k
    mat=[[A[i//2][j//2] if i%2==0 else 1 for j in range(n)] for i in range(n)]
    edges=list(combinations(range(n),2)); special={(2*i,2*i+1):xs[i] for i in range(k)}
    actual=0
    for p in permutations(range(n)):
        coeff=prod(special.get((i,j),-1) for i,j in edges if p[i]>p[j])
        actual+=coeff*prod(mat[i][p[i]] for i in range(n))
    per=sum(prod(A[i][p[i]] for i in range(k)) for p in permutations(range(k)))
    expected=prod(1+x for x in xs)*per
    assert actual==expected,(k,actual,expected)



if __name__=='__main__':
    for k,ms in ((1,range(2,7)),(2,range(2,5)),(3,range(2,4))):
        for m in ms:
            for x in (0,1,2): separation(k,m,x)
    print('separation: 30 exact ranks m^k and mask factorization checks passed')
    for k in range(1,5):reduction(k)
    print('duplicate columns: k=1..4 full permutation sums passed')

"""Check the full rank and rank-one points of the CRT-local input matrix spaces.

Each product in the local class can have unrelated left and right forms
from the same evaluation space, and arbitrary output. General algorithms
can also use products outside the local matrix space.
"""

import argparse
from itertools import product

from crt_seed import jet_evaluations, polynomial_remainder
from residual_search import matrix
from verify_rank7 import linear_span, multiply, require
from verify_rank7_flats import echelon, reduce_vector
from verify_residuals import scalar_rank

RANKS = {2:1, 4:3, 7:3, 8:5, 11:6, 13:6}


def check(binary, n, inputs, outputs, moduli, expected):
    # CRT output coordinates must be independent. Each projected tensor
    # must be the multiplication table of its reduction algebra.
    blocks = []
    out_dual = []
    dimensions = []
    for X,Y,m in zip(inputs,outputs,moduli,strict=True):
        d = m.bit_length()-1
        dimensions.append(d)
        blocks.append([sum(((v>>j)&1)<<k for k,v in enumerate(X)) for j in range(d)])
        out_dual.extend(sum(((v>>j)&1)<<k for k,v in enumerate(Y)) for j in range(d))
        require(all(polynomial_remainder(multiply(X[a],X[b]),m)==Y[a+b]
                    for a,b in product(range(n),repeat=2)),"incorrect CRT multiplication")
        scalar_rank(binary,d,m,RANKS[m])
    require(len(out_dual)==len(echelon(out_dual))==2*n-1,"incomplete output coordinates")
    whole = echelon(matrix(a,b,n) for E in blocks for a,b in product(E,repeat=2))
    require(len(whole)==sum(d*d for d in dimensions),"local matrix blocks overlap")
    native = {matrix(a,b,n) for E in blocks for a,b in product(linear_span(E)[1:],repeat=2)}
    extra = {(a,b) for a,b in product(range(1,1<<n),repeat=2)
             if (p:=matrix(a,b,n)) not in native and not reduce_vector(p,whole)}
    result = (sum(RANKS[m] for m in moduli),len(whole),len(native),len(extra))
    require(result==expected,"local classification changed")
    print(f"{n} inputs, local dimensions {dimensions}: local rank {result[0]}, "
          f"matrix span {result[1]}, native points {result[2]}, exceptional points {sorted(extra)}")


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("span_binary")
    args=p.parse_args()
    # Small exact control: three distinct evaluations on two input bits.
    X=[[1,0],[1,1],[0,1]]
    Y=[[1,0,0],[1,1,1],[0,0,1]]
    check(args.span_binary,2,X,Y,(2,2,2),(3,3,3,0))
    for n,orders,quadratic,cubics,expected in (
        (6,(2,2,2),True,1,(18,25,85,1)),
        (7,(2,2,1),True,2,(22,31,126,0)),
        (7,(3,3,2),True,1,(22,35,165,3)),
        (8,(2,2,3),True,2,(26,39,174,0)),
        (8,(3,3,1),True,2,(26,41,206,0)),
        (8,(3,3,3),False,2,(27,45,245,6)),
    ):
        X,mods=jet_evaluations(n,orders,quadratic)
        Y,_=jet_evaluations(2*n-1,orders,quadratic)
        if cubics==1:
            i=mods.index(13)
            for table in (X,Y,mods):
                del table[i]
        check(args.span_binary,n,X,Y,mods,expected)

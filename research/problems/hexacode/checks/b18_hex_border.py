"""Check the GF(4)-split hexacode tensor and its eight-point degeneration."""
from itertools import combinations, product
from functools import reduce
from operator import xor
from b18_quotient import det, mul
from b18_hex import FOURIER, pure_word
from b18_finite import rank

rows=((1,2),(4,8),(16,32),(21,42),(57,30),(45,54))
columns=[tuple(int(i==j) for i in range(3)) for j in range(3)] + list(FOURIER)
square=lambda a: mul(a,a)
add=lambda it: reduce(xor,it,0)
def times(vals):
    value=1
    for v in vals: value=mul(value,v)
    return value


def main():
    binary=[int(rank([row[(s>>i)&1] for i,row in enumerate(rows)])==6) for s in range(64)]
    transform=((1,2),(1,3))
    # After applying the six local changes, bit 1 selects the conjugate Y slot.
    for i,j in product(range(3),repeat=2):
        assert add(mul(v[i],square(v[j])) for v in columns)==0
    result={}
    ratios=set()
    for s in range(64):
        transformed=add(times(transform[(s>>i)&1][(a>>i)&1] for i in range(6))
                        for a,c in enumerate(binary) if c)
        chosen=[i for i in range(6) if not (s>>i)&1]
        coeff=square(det([columns[i] for i in chosen])) if len(chosen)==3 else 0
        t=sum(1<<i for i in chosen)
        # Below degree 3 these are zero; at degree 3 they are the desired minors.
        expansion=add(times(add(square(columns[i][j]) for j in range(3) if (y>>j)&1)
                            for i in chosen) for y in range(8))
        if len(chosen)<=3:
            assert expansion==coeff
        if coeff:
            ratios.add(mul(transformed,(0,1,3,2)[coeff]))
        else:
            assert transformed==0
        result[t]=coeff
    assert len(ratios)==1 and 0 not in ratios
    print('64 split coordinates, 20 nonzero cubic coefficients, common scale',ratios.pop())
    assert sum(bool(x) for x in result.values())==20
    print('All lower coefficients vanish, all degree-3 coefficients match the 8 product terms.')


if __name__=='__main__':
    main()

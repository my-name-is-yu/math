"""Build an alternative 22-term CRT witness, with three equal-output pair exchanges.

This constructs one seed and does not optimize its rank. The independent
coefficient checker validates the table written to standard output.
"""

from itertools import combinations
from crt_seed import certificate, local_masks, polynomial_remainder
from residual_search import encoded
from symmetries import shift_polynomial
from verify_extensions import bit_vector


def images():
    return [[(1<<i)&7 for i in range(7)],
            [shift_polynomial(1<<i,7)&7 for i in range(7)],
            [polynomial_remainder(1<<i,7) for i in range(7)],
            [polynomial_remainder(1<<i,11) for i in range(7)],
            [0,0,0,0,0,2,1]]


def construct():
    blocks = [local_masks(row,i in (0,1,4)) for i,row in enumerate(images())]
    lines = list(certificate(7,[(u,u) for block in blocks for u in block]))
    terms = [tuple(map(bit_vector,line.split())) for line in lines[1:]]
    changed = set()
    for i,j in combinations(range(len(terms)),2):
        u,v,w = terms[i]
        a,b,z = terms[j]
        if w==z and i not in changed and j not in changed:
            terms[i] = u,v^b,w
            terms[j] = u^a,b,w
            changed.update((i,j))
    if len(changed)!=6:
        raise ValueError("expected three disjoint pair exchanges")
    return terms


if __name__=="__main__":
    terms = construct()
    print(7,len(terms))
    for t in encoded(terms):
        print(*t)

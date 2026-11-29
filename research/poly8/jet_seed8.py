"""Generate a 26-product CRT certificate for a selected eight-term layout.

Enumerates local symmetric input bases at the specified rational orders.
The independent coefficient and XOR proofs check the selected artifact.
"""

import argparse
from functools import cache
from itertools import combinations, islice, permutations, product

from crt_seed import certificate, jet_evaluations, polynomial_remainder, span_coefficients
from verify_extensions import rank_one


@cache
def local_choices(modulus):
    d = modulus.bit_length()-1
    rank = {2:1, 4:3, 7:3, 8:5, 11:6, 13:6}[modulus]
    slices = [sum(((polynomial_remainder(1 << (a+b),modulus)>>j)&1) << (d*a+b)
                  for a,b in product(range(d),repeat=2)) for j in range(d)]
    choices = []
    for forms in combinations(range(1,1<<d),rank):
        try:
            span_coefficients([rank_one(f,f,d) for f in forms],slices)
        except ValueError:
            continue
        choices.append(forms)
    return tuple(choices)


def basis_tables(orders):
    evaluations, moduli = jet_evaluations(8,orders,True)
    blocks = [
        [tuple(sum(((f & v).bit_count()%2) << j for j,v in enumerate(row)) for f in forms)
         for forms in local_choices(modulus)]
        for row,modulus in zip(evaluations,moduli)
    ]
    for selected in product(*blocks):
        yield tuple(sorted(f for block in selected for f in block))


def inventory():
    seen = set()
    for pattern in ((1,3,3),(2,2,3)):
        for orders in sorted(set(permutations(pattern))):
            tables = list(basis_tables(orders))
            if len(tables) != (196 if pattern==(1,3,3) else 98):
                raise ValueError("unexpected local basis count")
            seen.update(tables)
    if len(seen) != 882:
        raise ValueError("unexpected number of distinct global input sets")
    print("882 distinct input sets in six rational layouts")


def construct(orders, index):
    forms = next(islice(basis_tables(orders),index,None),None)
    if forms is None:
        raise ValueError("local basis index exceeds the number of choices")
    return certificate(8,[(f,f) for f in forms])


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--orders",nargs=3,type=int,default=(3,1,3),metavar=("ZERO","ONE","INFINITY"))
    p.add_argument("--choice",type=int,default=14)
    p.add_argument("--inventory",action="store_true",help="count distinct input sets in all six layouts")
    args=p.parse_args()
    if sorted(args.orders) not in ([1,3,3],[2,2,3]) or args.choice<0:
        p.error("expected a rank-26 rational layout and a nonnegative choice")
    if args.inventory:
        inventory()
    else:
        print(*construct(tuple(args.orders),args.choice),sep="\n")

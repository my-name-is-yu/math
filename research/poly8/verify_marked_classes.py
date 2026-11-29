"""Classify rank-one generators after adjoining one asymmetric product to Hankel space.

Enumerates every ordered unequal pair of nonzero forms at widths 3 through 8.
It checks the augmented space and its available rank-one generators. This is
a normalization rule for conditioned searches, not a global rank exclusion.
"""

from collections import Counter, defaultdict
from itertools import permutations

from symmetries import reverse, shift_form
from verify_rank7_flats import echelon, reduce_vector, require


def tangent_planes(n):
    initial = (1, 2, 3)
    seen, todo = {initial}, [initial]
    while todo:
        plane = todo.pop()
        for action in (reverse, shift_form):
            image = tuple(sorted(action(x, n) for x in plane))
            if image not in seen:
                seen.add(image)
                todo.append(image)
    require(len(seen) == 3, "expected the three double rational places")
    return seen


def quadratic_forms(n):
    # Both coordinates of x^i modulo x^2+x+1 are linear in the input.
    low = high = 0
    power = 1
    for i in range(n):
        low |= (power & 1) << i
        high |= (power >> 1) << i
        power <<= 1
        if power & 4:
            power ^= 7
    return (low, high, low ^ high)


def check(n):
    all_forms = range(1, 1 << n)
    # Compare a matrix entry with its neighbor on the same anti-diagonal.
    interior = sum(((1 << (n-1))-1) << (n*i) for i in range(1,n))
    hankel = echelon(sum(1 << (n*i+j) for i in range(n) for j in range(n) if i+j == d)
                     for d in range(2*n-1))
    classes = defaultdict(list)
    quotient = {}
    for u in all_forms:
        for v in all_forms:
            matrix = sum(v << (n*i) for i in range(n) if u >> i & 1)
            signature = (matrix ^ (matrix << (n-1))) & interior
            residue = reduce_vector(matrix, hankel)
            require(quotient.setdefault(signature, residue) == residue, "split signature class")
            classes[signature].append((u, v, matrix))
    require(len(set(quotient.values())) == len(quotient) and quotient[0] == 0,
            "signature classes disagree with Gaussian elimination")
    anchors = (1, 1 << (n-1), (1 << n)-1)
    require({(u,v) for u,v,_ in classes[0]} == {(a,a) for a in anchors},
            "wrong rank-one generators inside the target")
    double = {p for plane in tangent_planes(n) for p in permutations(plane, 2)}
    quadratic = set(permutations(quadratic_forms(n), 2))
    require(len(double) == 18 and len(quadratic) == 6 and double.isdisjoint(quadratic),
            "exceptional plane classes overlap")
    fixed = [x for _,_,x in classes[0]]
    counts = Counter()
    for signature, group in classes.items():
        if not signature:
            continue
        # Over F2 the augmented space consists of exactly two cosets.
        rank = len(echelon(fixed + [x for _,_,x in group]))
        for u,v,_ in group:
            if u != v:
                expected = 6 if (u,v) in quadratic else 5 if (u,v) in double else 4
                require(rank == expected, f"unclassified marked product {(n,u,v)}")
                counts[rank] += 1
    require(sum(counts.values()) == len(all_forms)*(len(all_forms)-1), "missing pair")
    print(f"n={n}: dimensions 4, 5, 6: {counts[4]}, {counts[5]}, {counts[6]}")


if __name__ == "__main__":
    for width in range(3, 9):
        check(width)

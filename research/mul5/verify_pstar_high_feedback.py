#!/usr/bin/env python3
"""Check which products reusing a rational-base high wire can return P*."""

from collections import Counter
from itertools import product

from verify_pstar_histories import pivots, reduce_by, target_data
from verify_restrictions import combine_images, local_linears, span


def high_projection(variables, min_degree):
    all_ones = (1 << 1024) - 1
    masks = [all_ones ^ var for var in variables]
    high_mask = sum(1 << assignment for assignment in range(1024) if assignment.bit_count() >= min_degree)

    def project(truth):
        for i, source in enumerate(masks):
            truth ^= (truth & source) << (1 << i)
        return truth & high_mask

    return project


def verify():
    x, affine, rational, capacity, targets = target_data()
    d = capacity[0]
    one = affine[0]
    old = [*affine, *rational]
    ambient = [*affine, *targets]
    u, v, U, V = local_linears(5)[-1]
    factors = {u, U, u ^ U, v, V, v ^ V, u ^ v, U ^ V, u ^ v ^ U ^ V}
    allowed = []
    for mask, y in enumerate(span(old)):
        if y in (0, one):
            continue
        complement = one ^ y
        if reduce_by(complement & d, pivots(complement & row for row in ambient)) == 0:
            allowed.append((mask, y))
    assert {mask for mask, _ in allowed} == {2 * l + b for l in factors for b in range(2)}
    print("P* absorption: only 18 nonconstant factors, all affine residue factors")

    high3, high4 = high_projection(x, 3), high_projection(x, 4)
    linear = span(x)
    cases, eligible = 0, Counter()
    for (y_mask, y), (colour, r), (ell_mask, ell) in product(allowed, enumerate(span(rational)[1:], 1),
                                                          enumerate(linear)):
        first = ell & r
        if not high3(first) or high4(first & y):
            continue
        cases += 1
        pure = linear[y_mask >> 1]
        # The lower factor's Boolean absorption is already checked. Solve the
        # remaining exact equation against Aff+T for all corrections m and x.
        lower = pivots([*ambient, *(y & wire for wire in old)])
        goal = reduce_by((y & first) ^ d, lower)
        columns = [reduce_by(y & ell & term, lower) for term in x]
        # A witness can be replayed from the normalized pure residue factor
        # when its difference lies in Aff+capacity + span{pure*x_i}.
        normal = pivots([*affine, *capacity, *(pure & term for term in x)])
        difference = reduce_by(first ^ (pure & r), normal)
        shadow = [reduce_by(ell & term, normal) for term in x]
        for m, (projected, normalized) in enumerate(zip(subset_sums(columns), subset_sums(shadow))):
            if projected == goal:
                assert normalized == difference, (y_mask, colour, ell_mask, m)
                eligible[ell_mask == (y_mask >> 1), colour.bit_count()] += 1
    assert cases == 288 and sum(eligible.values()) == 130320
    print(f"P* reusing the high wire: {cases} cubic charts, {sum(eligible.values()):,} corrections")
    print("Every feasible correction has the pure-residue representative in the cubic family")


def subset_sums(rows):
    values = [0]
    for row in rows:
        values += [value ^ row for value in values]
    return values


if __name__ == "__main__":
    verify()

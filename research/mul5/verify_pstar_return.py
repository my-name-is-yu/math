#!/usr/bin/env python3
"""Classify immediate equal-high low–low returns over the rational wires."""

from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product

from verify_morse import matrix_rank, xor
from verify_pstar_histories import pivots, reduce_by
from verify_restrictions import QuadraticSpace, combine_images, local_linears, span


def cubic_key(colour, linear):
    # The three monomial supports x_i*y_i*z are disjoint for degree three.
    return tuple(linear & (1023 ^ (3 << (2 * i))) if colour >> i & 1 else 0
                 for i in range(3))


def rational_coordinates():
    space = QuadraticSpace(5)
    u, v, U, V = local_linears(5)[-1]
    coords = [value << shift for value in (1, 31, 16) for shift in (0, 5)] + [u, U, v, V]
    assert matrix_rank(coords) == 10
    masks = span(coords)
    exact = [[space.quadratic_product(linear, variable) for variable in coords] for linear in masks]
    return space, masks, exact


def quartic_increments():
    for q, c in combinations(range(1, 8), 2):
        # Use one basis for each common quartic colour plane. Components
        # outside the six rational coordinates of dx,dy vanish by independence.
        if q ^ c < c:
            continue
        for dx, dy in product(range(64), repeat=2):
            if cubic_key(c, dx) == cubic_key(q, dy):
                yield q, c, dx, dy


def cubic_patterns():
    groups = defaultdict(list)
    for colour, lin in product(range(1, 8), range(1024)):
        key = cubic_key(colour, lin)
        if any(key):
            groups[key].append((colour, lin))
    for group in groups.values():
        yield from combinations_with_replacement(group, 2)


def verify():
    space, _, exact = rational_coordinates()
    u, v, U, V = local_linears(5)[-1]
    translations = span(space.targets)
    rational_targets = [space.targets[0], xor(space.targets), space.targets[-1]]
    local_products = [space.quadratic_product(a, b) for a, b in ((u, U), (v, V), (u ^ v, U ^ V))]
    capacity = pivots([*rational_targets, *local_products])
    defect_class = space.quotient(local_products[0])
    quotient = [[space.quotient(row) for row in rows] for rows in exact]

    quartic_counts = Counter()
    for q, c, dx, dy in quartic_increments():
        quartic_counts[q, c] += 1
        constant = combine_images(dy, quotient[dx])
        image = pivots([*quotient[dx], *quotient[dy]])
        assert reduce_by(defect_class ^ constant, image) != 0
    assert len(quartic_counts) == 7 and sum(quartic_counts.values()) == 61
    print(f"Degree four: {len(quartic_counts)} colour planes, {sum(quartic_counts.values())} increments, no P* return")

    checked, hits = Counter(), Counter()
    residue_factors = {64, 128, 64 ^ 128, 256, 512, 256 ^ 512,
                       64 ^ 256, 128 ^ 512, 64 ^ 128 ^ 256 ^ 512}
    for (c, left), (other_c, right) in cubic_patterns():
        kind = "same linear" if (c, left) == (other_c, right) else (
            "same colour" if c == other_c else "different colours")
        checked[kind] += 1
        image = pivots([*quotient[left], *quotient[right]])
        if reduce_by(defect_class, image):
            continue
        hits[kind] += 1
        assert c == other_c and (left in residue_factors or right in residue_factors)
        # If the return is d+t, its t is already in the P* capacity.
        # d belongs to the product span once one factor is a residue factor.
        lifts = pivots([*rational_targets, *exact[left], *exact[right]])
        assert any(reduce_by(d, lifts) == 0 for d in local_products)
        assert all(reduce_by(row, capacity) == 0 for row in translations if reduce_by(row, lifts) == 0)
    assert checked == {"same linear": 7152, "same colour": 4590, "different colours": 81}
    assert hits == {"same linear": 63, "same colour": 81}
    print("Degree three: checked", dict(checked), "P* return patterns", dict(hits))
    print("All cubic returns have a literal pure-residue-factor representative and no target outside capacity")


if __name__ == "__main__":
    verify()

#!/usr/bin/env python3
"""Count two-gate P* prefixes, and replay two distinct birth orders."""

import argparse
from collections import deque
from concurrent.futures import ProcessPoolExecutor
from itertools import product
from math import comb

from verify_morse import matrix_rank, mobius, xor
from verify_restrictions import QuadraticSpace, combine_images, local_linears, span


def variable_tables(n):
    return [sum((assignment >> i & 1) << assignment for assignment in range(1 << n))
            for i in range(n)]


def reduce_by(vector, basis):
    for pivot, row in basis.items():
        if vector >> pivot & 1:
            vector ^= row
    return vector


def pivots(vectors):
    basis = {}
    for vector in vectors:
        vector = reduce_by(vector, basis)
        if vector:
            basis[vector.bit_length() - 1] = vector
    return basis


def exhaustive_small_prefixes(n):
    """Compare all raw second products with the shear normal form in truth tables."""
    inputs = variable_tables(n)
    one = (1 << (1 << n)) - 1
    d = inputs[0] & inputs[1]
    old = pivots([one, *inputs, d])
    degree_two = pivots([one, *inputs, *(x & y for i, x in enumerate(inputs) for y in inputs[:i])])
    affine = span([one, *inputs])
    linear = span(inputs)
    factors = [*affine, *(d ^ p for p in affine)]
    raw = set()
    for p, q in product(factors, repeat=2):
        gate = p & q
        if reduce_by(gate, degree_two):
            raw.add(reduce_by(gate, old))
    normal = {reduce_by(ell & (d ^ m), old) for ell in linear[4:] for m in linear}
    assert raw == normal
    per_high_class = 4 + 16 * ((1 << (n - 3)) - 1)
    assert len(raw) == ((1 << (n - 2)) - 1) * per_high_class
    print(f"{n} variables: raw products and normal form give {len(raw):,} second-wire states")


def count_prefixes():
    for n in range(3, 7):
        exhaustive_small_prefixes(n)
    space = QuadraticSpace(5)
    u, v, U, V = local_linears(5)[-1]
    reps = (space.quadratic_product(u, U), space.quadratic_product(v, V),
            space.quadratic_product(u ^ v, U ^ V))
    defect_class = space.quotient(reps[0])
    assert defect_class and all(space.quotient(row) == defect_class for row in reps)
    # Check that each rank-two representative is one of the three displayed.
    translates = [reps[0] ^ target for target in span(space.targets)]
    decomposables = set()
    for form in translates:
        rows = [0] * 10
        for k, (i, j) in enumerate(space.pairs):
            if form >> k & 1:
                rows[i] ^= 1 << j
                rows[j] ^= 1 << i
        if matrix_rank(rows) == 2:
            decomposables.add(form)
    assert decomposables == set(reps)
    per_high_class = 4 + 16 * (128 - 1)
    print(f"Mul5: 3 initial P* planes; 255 high directions, {per_high_class:,} states per direction")
    print(f"Mul5: {3 * 255 * per_high_class:,} distinct two-gate states in the quadratic-first slice")


def reverse(form):
    return sum((form >> i & 1) << (4 - i) for i in range(5))


def translate(form):
    return sum(((sum(comb(j, i) for i in range(j + 1) if form >> i & 1)) & 1) << j
               for j in range(5))


def rational_masks():
    return (1, 31, 16)


def transform_rational(colour, transform):
    masks = rational_masks()
    return sum(1 << masks.index(transform(mask)) for i, mask in enumerate(masks) if colour >> i & 1)


def high_first_families():
    """Use only exact substitutions on both operands and an operand swap."""
    residues = (13, 22, 13 ^ 22)
    actions = (reverse, translate)
    cases = {(w, side, colour) for w in residues for side in range(3) for colour in range(1, 8)}
    remaining = set(cases)
    orbits = []
    while remaining:
        representative = min(remaining)
        orbit, queue = {representative}, deque([representative])
        while queue:
            w, side, colour = queue.popleft()
            images = [(action(w), side, transform_rational(colour, action)) for action in actions]
            images.append((w, (1, 0, 2)[side], colour))
            for image in images:
                assert image in cases
                if image not in orbit:
                    orbit.add(image)
                    queue.append(image)
        remaining.difference_update(orbit)
        orbits.append((representative, len(orbit)))
    assert sum(size for _, size in orbits) == 63
    print(f"Mul5 high first over three rational wires: 63 canonical returns, {len(orbits)} exact orbits")
    print(orbits)
    return sorted(orbits)


def target_data():
    space = QuadraticSpace(5)
    x = variable_tables(10)
    monomials = [x[i] & x[j] for i, j in space.pairs]
    targets = [combine_images(row, monomials) for row in space.targets]
    rational = [targets[0], xor(targets), targets[-1]]
    u, v, U, V = [combine_images(row, x) for row in local_linears(5)[-1]]
    capacity_products = [u & U, v & V, (u ^ v) & (U ^ V), *rational]
    affine = [(1 << 1024) - 1, *x]
    return x, affine, rational, capacity_products, targets


def high_first_case(x, rational, case):
    residue, side, colour = case
    left, right = combine_images(residue, x[:5]), combine_images(residue, x[5:])
    ell = (left, right, left ^ right)[side]
    other = (right, left, left)[side]
    r = combine_images(colour, rational)
    g, h = ell & r, ell & (r ^ other)
    d = left & right
    assert g ^ h == d ^ (left if side == 2 else 0)
    return d, g, h


def first_target_gain(wire, ambient):
    """Return literal factors of the first legal target gain, or exhaust all."""
    base = pivots(wire)
    bound = pivots(ambient)
    # Ones can be dropped from either factor without affecting the coset.
    for p in span(wire[1:]):
        image = {}
        for q in wire[1:]:
            out = reduce_by(p & q, bound)
            for pivot, (row, representative) in image.items():
                if out >> pivot & 1:
                    out ^= row
                    q ^= representative
            if out:
                image[out.bit_length() - 1] = (out, q)
            elif reduce_by(p & q, base):
                assert reduce_by(p & q, bound) == 0
                return p, q
    return None


def fixed_closure(d, g, affine, capacity, targets):
    ambient = [*affine, *targets, d, g]
    wire = [*affine, *capacity, g]
    assert matrix_rank(ambient) == 22 and matrix_rank(wire) == 18
    assert matrix_rank([*ambient, *wire]) == len(ambient)
    while len(wire) < len(ambient):
        step = first_target_gain(wire, ambient)
        if step is None:
            break
        p, q = step
        wire.append(p & q)
    return len(wire) - len(affine) - 2


def substitute_table(table, coordinate_map):
    return sum((table >> source & 1) << assignment for assignment, source in enumerate(coordinate_map))


def verify_symmetries(x, rational, capacity, targets):
    cases = list(product((13, 22, 13 ^ 22), range(3), range(1, 8)))
    n = 5
    for action in (reverse, translate, None):
        if action is None:
            rows = [1 << ((i + n) % (2 * n)) for i in range(2 * n)]
        else:
            rows = [action(1 << i) << shift for shift in (0, n) for i in range(n)]
        mapping = [sum(((index & mask).bit_count() & 1) << i for i, mask in enumerate(rows))
                   for index in range(1024)]
        assert len(set(mapping)) == 1024
        assert {substitute_table(r, mapping) for r in rational} == set(rational)
        assert {substitute_table(r, mapping) for r in capacity} == set(capacity)
        target_span = pivots(targets)
        assert all(reduce_by(substitute_table(row, mapping), target_span) == 0 for row in targets)
        for w, side, colour in cases:
            if action is None:
                if side == 2:
                    continue  # swapping the mixed chart is unnecessary
                image = (w, 1 - side, colour)
            else:
                image = (action(w), side, transform_rational(colour, action))
            assert tuple(substitute_table(g, mapping) for g in high_first_case(x, rational, (w, side, colour))) == (
                high_first_case(x, rational, image))


def verify_high_first_reachability():
    x, affine, rational, capacity, targets = target_data()
    seen = set()
    for w, side, colour in product((13, 22, 13 ^ 22), range(3), range(1, 8)):
        d, g, h = high_first_case(x, rational, (w, side, colour))
        anf = mobius((g >> assignment) & 1 for assignment in range(1024))
        assert max(mask.bit_count() for mask in anf) == 3
        seen.add(tuple(sorted(mask for mask in anf if mask.bit_count() == 3)))
        assert matrix_rank([*affine, *targets, g, h]) == 22
        assert matrix_rank([*affine, *targets, d, g]) == 22
    assert len(seen) == 63
    return x, affine, rational, capacity, targets


def check_return_case(case):
    x, affine, rational, capacity, targets = target_data()
    d, g, _ = high_first_case(x, rational, case)
    return fixed_closure(d, g, affine, capacity, targets)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-orbits", action="store_true", help="replay every canonical high-first orbit")
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    count_prefixes()
    orbits = high_first_families()
    x, affine, rational, capacity, targets = verify_high_first_reachability()
    verify_symmetries(x, rational, capacity, targets)
    d = capacity[0]
    new = (x[1] ^ x[6]) & (d ^ x[7])
    assert fixed_closure(d, new, affine, capacity, targets) == 5
    print("Quadratic first, twisted cubic: closure target rank 5")
    # Check an ungrouped image as well as its recorded representative.
    assert check_return_case((13, 0, 1)) == check_return_case((13, 1, 1)) == 5
    print("High first, u*r0 and U*r0 histories: literal closure target rank 5 in both")
    if args.all_orbits:
        with ProcessPoolExecutor(max_workers=args.jobs) as pool:
            ranks = list(pool.map(check_return_case, [case for case, _ in orbits]))
        assert ranks == [5] * len(orbits)
        print("All 10 representatives (63 actual histories) stop at target rank 5")


if __name__ == "__main__":
    main()

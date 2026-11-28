#!/usr/bin/env python3
"""Replay immediate cubic P* returns with arbitrary affine correction."""

import argparse
from collections import Counter, deque
from concurrent.futures import ProcessPoolExecutor
from itertools import product

from verify_morse import matrix_rank
from verify_pstar_histories import (fixed_closure, high_first_case, pivots, rational_masks, reduce_by,
                                    reverse, substitute_table, target_data, transform_rational, translate)
from verify_restrictions import combine_images, span

RESIDUES = (13, 22, 13 ^ 22)


def canonical(residue, side, colour, linear):
    # Multiplication by L sends the residue plane into Aff+<d>. Translating
    # the original inputs absorbs every linear form in the active rational
    # value pairs of r. The ten coordinate rows are independent.
    absorb = [residue, residue << 5]
    absorb += [r << shift for i, r in enumerate(rational_masks()) if colour >> i & 1 for shift in (0, 5)]
    assert matrix_rank(absorb) == len(absorb)
    return (residue, side, colour, reduce_by(linear, pivots(absorb)))


def apply_linear(form, action):
    left, right = form & 31, form >> 5
    if action == "swap":
        return right | left << 5
    if action == "shear":
        return left | (right ^ left) << 5
    return action(left) | action(right) << 5


def act(case, action):
    r, side, colour, m = case
    if action == "swap":
        side = (1, 0, 2)[side]
    elif action == "shear":
        side = (2, 1, 0)[side]
    else:
        r, colour = action(r), transform_rational(colour, action)
    return canonical(r, side, colour, apply_linear(m, action))


def histories():
    cases = {canonical(r, side, c, m) for r, side, c, m in product(RESIDUES, range(3), range(1, 8), range(1024))}
    assert len(cases) == 2196
    remaining, result = set(cases), []
    actions = (reverse, translate, "swap", "shear")
    while remaining:
        seed = min(remaining)
        orbit, queue = {seed}, deque([seed])
        while queue:
            for action in actions:
                neighbor = act(queue[0], action)
                assert neighbor in cases
                if neighbor not in orbit:
                    orbit.add(neighbor)
                    queue.append(neighbor)
            queue.popleft()
        remaining.difference_update(orbit)
        result.append((seed, len(orbit)))
    assert sum(size for _, size in result) == len(cases)
    return result


def corrected_gate(x, rational, case):
    r, side, colour, correction = case
    d, first, _ = high_first_case(x, rational, (r, side, colour))
    left = combine_images(r, x[:5])
    right = combine_images(r, x[5:])
    ell = (left, right, left ^ right)[side]
    m = combine_images(correction, x)
    return d, first ^ (ell & m)


def check_covariance(orbits):
    x, affine, rational, capacity, targets = target_data()
    quad_base = pivots([*affine, *capacity])
    target_base = pivots([*affine, *targets])
    for action in (reverse, translate, "swap", "shear"):
        coordinates = [apply_linear(1 << i, action) for i in range(10)]
        coordinate_map = [sum(((assignment & row).bit_count() & 1) << i for i, row in enumerate(coordinates))
                          for assignment in range(1024)]
        assert len(set(coordinate_map)) == 1024
        assert all(reduce_by(substitute_table(row, coordinate_map), quad_base) == 0 for row in capacity)
        assert all(reduce_by(substitute_table(row, coordinate_map), target_base) == 0 for row in targets)
        # Use the unreduced linear correction for direct comparison. The
        # only discarded correction bits lie in the absorption/shift space.
        for (r, side, c, m), _ in orbits:
            d, gate = corrected_gate(x, rational, (r, side, c, m))
            new_r, new_side, new_c, gauge = act((r, side, c, m), action)
            m_image = apply_linear(m, action)
            if action == "shear":
                for i, row in enumerate(rational_masks()):
                    if c >> i & 1:
                        m_image ^= row << 5
            new_d, new_gate = corrected_gate(x, rational, (new_r, new_side, new_c, m_image))
            assert reduce_by(new_d ^ substitute_table(d, coordinate_map), quad_base) == 0
            assert new_gate == substitute_table(gate, coordinate_map)
            assert canonical(new_r, new_side, new_c, m_image)[-1] == gauge


def check_case(entry):
    case, size = entry
    x, affine, rational, capacity, targets = target_data()
    d, g = corrected_gate(x, rational, case)
    return case, size, fixed_closure(d, g, affine, capacity, targets)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--stop", type=int)
    args = parser.parse_args()
    cases = histories()
    assert len(cases) == 83
    print(f"{sum(size for _, size in cases):,} correction classes, {len(cases)} orbits", flush=True)
    check_covariance(cases)
    active = cases[args.start:args.stop]
    counts = Counter()
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        for i, (case, size, rank) in enumerate(pool.map(check_case, active), args.start):
            counts[rank] += size
            print(f"{i:03d} {case} size={size} closure_rank={rank}", flush=True)
    print("Target ranks weighted by orbit size:", dict(sorted(counts.items())))
    assert counts == {5: sum(size for _, size in active)}


if __name__ == "__main__":
    main()

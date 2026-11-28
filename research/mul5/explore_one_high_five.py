#!/usr/bin/env python3
"""Sample reachable five-AND, rank-one-high circuits on six or seven inputs."""

import argparse
from itertools import combinations
from random import Random

from verify_pstar_first_jet import tagged_image
from verify_pstar_histories import pivots, reduce_by, variable_tables
from verify_restrictions import combine_images, span


def search(n, trials):
    variables = variable_tables(n)
    width = 1 << n
    one = (1 << width) - 1
    masks = [one ^ var for var in variables]
    high_mask = sum(1 << mask for mask in range(width) if mask.bit_count() >= 3)
    quadratic_mask = sum(1 << mask for mask in range(width) if mask.bit_count() == 2)

    def mobius(table):
        for i, mask in enumerate(masks):
            table ^= (table & mask) << (1 << i)
        return table

    affine = [one, *variables]
    linears = span(variables)
    decomposable = sorted({mobius(a & b) & quadratic_mask for a, b in combinations(linears[1:], 2)})
    assert len(decomposable) == (width - 1) * (width - 2) // 6
    rng = Random(20261129)
    checked = set()

    def attainable_last_gates(low, high_gate):
        high_word = mobius(high_gate) & high_mask
        high_pivot = high_word.bit_length() - 1
        low_basis = pivots(low)
        basis = [*variables, *(mobius(row) for row in low), high_gate]
        for _ in range(24):
            p = combine_images(rng.randrange(1, 1 << len(basis)), basis)
            # Solve for right factors whose product has old high component.
            columns = []
            for i, q in enumerate(basis):
                top = mobius(p & q) & high_mask
                if top >> high_pivot & 1:
                    top ^= high_word
                columns.append((top, 1 << i))
            _, kernel = tagged_image(columns)
            for tag in kernel:
                q = combine_images(tag, basis)
                added = mobius(p & q)
                if added & high_mask:
                    assert added & high_mask == high_word
                    added ^= mobius(high_gate)
                if row := reduce_by(added & quadratic_mask, low_basis):
                    yield row, p, q

    def at_most_five(low):
        target = pivots(low)
        groups = {}
        for d in decomposable:
            quotient = reduce_by(d, target)
            groups.setdefault(quotient, []).append(d)
        inside = groups.pop(0, [])
        if len(pivots(inside)) == 4:
            return True
        return any(len(pivots([*inside, *rows])) == 5 for rows in groups.values())

    terminals = 0
    for _ in range(trials):
        initial = rng.randrange(1, 4)
        low, history = [], []
        while len(low) < initial:
            p, q = rng.sample(linears[1:], 2)
            row = mobius(p & q) & quadratic_mask
            if reduce_by(row, pivots(low)):
                low.append(row)
                history.append((p, q))
        base = [*variables, *(mobius(value) for value in low)]
        while True:
            p, q = (combine_images(rng.randrange(1, 1 << len(base)), base) for _ in range(2))
            high_gate = p & q
            if mobius(high_gate) & high_mask:
                history.append((p, q))
                break
        while len(low) < 3:
            hit = next(attainable_last_gates(low, high_gate), None)
            if hit is None:
                break
            row, p, q = hit
            low.append(row)
            history.append((p, q))
        if len(low) != 3:
            continue
        used = set()
        for row, p, q in attainable_last_gates(low, high_gate):
            if row in used:
                continue
            used.add(row)
            terminals += 1
            quadratic_target = tuple(sorted(span([*low, row])))
            if quadratic_target in checked:
                continue
            checked.add(quadratic_target)
            if at_most_five([*low, row]):
                continue
            # Directly check the entire original filter graph as a separate
            # condition before printing any gap candidate.
            calculated = list(affine)
            for left, right in [*history, (p, q)]:
                original = pivots(calculated)
                assert reduce_by(left, original) == reduce_by(right, original) == 0
                calculated.append(left & right)
            final = pivots(calculated)
            assert all(reduce_by(mobius(t), final) == 0 for t in quadratic_target)
            print("Gap candidate, verify independently:", quadratic_target, [*history, (p, q)])
            return
    print(f"n={n}, trials={trials}: {terminals:,} sampled terminal states, {len(checked):,} distinct targets, no gap")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, choices=(6, 7))
    parser.add_argument("--trials", type=int, default=1024)
    args = parser.parse_args()
    search(args.n, args.trials)


if __name__ == "__main__":
    main()

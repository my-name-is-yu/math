#!/usr/bin/env python3
"""Count surviving populated defects and replay singleton-defect escapes."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from itertools import product

from verify_morse import matrix_rank
from verify_pstar_first_two_restrictions import subset_sums
from verify_pstar_histories import first_target_gain, pivots, reduce_by, target_data
from verify_restrictions import (QuadraticSpace, all_decomposables, combine_images, convolution,
                                 fiber_data, matrix_linears, span)
from verify_two_high import FIRST_ORDER, RATIONAL, RATIONAL_GATES, construct, mul4_slices


def surviving_populated(space, fibers, effective):
    small = QuadraticSpace(4)
    original = set(fibers) - {0}
    remaining = set(original)
    for matrix in product(range(4), repeat=4):
        a, b, c, d = matrix
        if convolution(a, d) == convolution(b, c):
            continue
        forms = matrix_linears(5, matrix)
        rows = [small.quotient(small.quadratic_product(forms[i], forms[j])) for i, j in space.pairs]
        columns = [subset_sums(rows[j:j + 8]) for j in range(0, 45, 8)]
        x0, x1, x2, x3, x4, x5 = columns
        remaining = {q for q in remaining if x0[q & 255] ^ x1[(q >> 8) & 255] ^ x2[(q >> 16) & 255]
                     ^ x3[(q >> 24) & 255] ^ x4[(q >> 32) & 255] ^ x5[q >> 40]}
    assert len(remaining & effective) == 1
    assert Counter(fibers[q] for q in remaining - effective) == {1: 149151}
    print(f"All Mul4 slices exclude {len(original - remaining):,} populated classes, {len(remaining):,} survive")
    print("All surviving noneffective classes have exactly one decomposable representative", flush=True)


def escape_histories(space, fibers):
    _, _, _, _, targets = target_data()
    first_order = pivots(combine_images(mask, targets) for mask in FIRST_ORDER)
    for word, target in enumerate(span(targets)):
        if not reduce_by(target, first_order):
            continue
        rows = [sum((word >> (i + j) & 1) << j for j in range(5)) for i in range(5)]
        cols = [sum((word >> (i + j) & 1) << i for i in range(5)) for j in range(5)]
        image = pivots(cols)
        if len(image) != 3:
            continue
        for l, m in product(span(image.values())[1:], span(pivots(rows).values())[1:]):
            defect = space.quotient(space.quadratic_product(l, m << 5))
            if not defect or fibers[defect] != 1:
                continue
            corrected = [col ^ (l if m >> j & 1 else 0) for j, col in enumerate(cols)]
            image_after = pivots(corrected)
            if len(image_after) != 2:
                continue
            for place, local in enumerate(RATIONAL):
                if reduce_by(local, image_after):
                    continue
                ell = next(row for row in image_after.values() if row != local)
                entries = {value: key for key, value in enumerate(span([ell, local]))}
                a, b = [sum((entries[col] >> i & 1) << (j + 5) for j, col in enumerate(corrected))
                        for i in range(2)]
                r = 1 << (10 + place)
                yield word, place, [(l, m << 5), (ell, r | (a ^ b)), (ell ^ local, r | b)]


def find_closure(entry):
    word, place, gates = entry
    x, affine, rational, _, targets = target_data()
    wire = [affine[0], *construct([*RATIONAL_GATES, *gates], x)]
    d, g, h = wire[-3:]
    assert d ^ g ^ h == rational[place] ^ combine_images(word, targets)
    ambient = [*affine, *targets, d, g]
    assert matrix_rank(ambient) == len(ambient) == 22
    while len(wire) < len(ambient):
        candidate = first_target_gain(wire, ambient)
        if candidate is None:
            break
        wire.append(candidate[0] & candidate[1])
    return len(wire) - len(affine) - 2


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--all-populated", action="store_true")
    args = parser.parse_args()
    space = QuadraticSpace(5)
    fiber_sizes, effective = fiber_data(space, all_decomposables(space))
    if args.all_populated:
        surviving_populated(space, fiber_sizes, effective)
    target_basis, slices = mul4_slices()
    histories = list(escape_histories(space, fiber_sizes))
    assert len(histories) == 48
    for _, _, gates in histories:
        for _, _, inputs, _ in slices:
            d, g, _ = construct([*RATIONAL_GATES, *gates], inputs)[-3:]
            first, second = reduce_by(d, target_basis), reduce_by(g, target_basis)
            assert first and second and first != second
    print("48 singleton-defect escape histories survive all 768 affine slices", flush=True)
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        ranks = Counter(pool.map(find_closure, histories))
    print("Singleton-defect closure ranks:", dict(sorted(ranks.items())))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Verify a two-high escape and search the corresponding bilinear family."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations, product
import json
from pathlib import Path

from check_mul_circuit import check
from verify_morse import matrix_rank, xor
from verify_pstar_first_jet import jet_seeds, possible_first_gains, preimage, tagged_image
from verify_pstar_high_feedback import high_projection
from verify_pstar_histories import first_target_gain, pivots, reduce_by, substitute_table, target_data, variable_tables
from verify_restrictions import QuadraticSpace, affine_shifts, combine_images, convolution, matrix_linears, span


RATIONAL = (1, 31, 16)
FIRST_ORDER = (1, 511, 256, 2, 170, 128, 36, 72)
# Three rational gates followed by g1, g2, and the equal-combination return.
RATIONAL_GATES = [(row, row << 5) for row in RATIONAL]
E2_GATES = [(2, (1 << 10) | (2 << 5) | (4 << 5)),
            (4, (1 << 10) | (1 << 5) | (4 << 5)),
            (7, (1 << 10) | (4 << 5))]


def construct(gates, inputs):
    wires = list(inputs)
    for left, right in gates:
        assert left.bit_length() <= len(wires) and right.bit_length() <= len(wires)
        wires.append(combine_images(left, wires) & combine_images(right, wires))
    return wires


def mul4_slices():
    space = QuadraticSpace(4)
    variables = variable_tables(8)
    one = (1 << 256) - 1
    monomials = [variables[i] & variables[j] for i, j in space.pairs]
    target = [combine_images(row, monomials) for row in space.targets]
    target_basis = pivots([one, *variables, *target])
    slices = []
    for matrix in product(range(4), repeat=4):
        a, b, c, d = matrix
        if convolution(a, d) == convolution(b, c):
            continue
        rows = matrix_linears(5, matrix)
        mapped = [combine_images(row, variables) for row in rows]
        for shift in affine_shifts(rows, 8):
            inputs = [value ^ (one if shift >> i & 1 else 0) for i, value in enumerate(mapped)]
            mapping = [sum(((a & row).bit_count() & 1) << i for i, row in enumerate(rows)) ^ shift
                       for a in range(256)]
            slices.append((matrix, shift, inputs, mapping))
    assert len(slices) == 768
    return target_basis, slices


def rule_out_first_jet_before_second_defect(basis, slices):
    original, exact, collisions, rational, words, _ = possible_first_gains()
    seeds = jet_seeds(original, exact, collisions, rational, words)
    for jet, factor in ((2, 2), (84, 3), (126, 1)):
        mapping, = [mapping for matrix, shift, _, mapping in slices
                    if matrix == (factor, 0, 0, factor) and shift == 0]
        assert all(reduce_by(substitute_table(g, mapping), basis) == 0 for g in seeds[jet].values())
    print("All 72 first-jet states lose the high direction on the diagonal slice at the jet's place", flush=True)


def escape_family():
    _, _, _, _, targets = target_data()
    first_order = pivots(combine_images(word, targets) for word in FIRST_ORDER)
    histories = []
    families = 0
    for word, t in enumerate(span(targets)):
        if not reduce_by(t, first_order):
            continue
        columns = [sum((word >> (i + j) & 1) << i for i in range(5)) for j in range(5)]
        image = pivots(columns)
        if len(image) != 3:
            continue
        for place, local in enumerate(RATIONAL):
            if reduce_by(local, image):
                continue
            families += 1
            for ell1, ell2 in combinations(sorted(set(span(image.values())) - {0, local}), 2):
                if ell1 ^ ell2 == local:
                    continue
                coefficients = {v: i for i, v in enumerate(span([ell1, ell2, local]))}
                m1, m2, m3 = [sum((coefficients[v] >> i & 1) << (5 + j) for j, v in enumerate(columns))
                              for i in range(3)]
                r = 1 << (10 + place)
                gates = [(ell1, r | (m1 ^ m3)), (ell2, r | (m2 ^ m3)), (ell1 ^ ell2 ^ local, r | m3)]
                histories.append((word, place, gates))
    assert families == 12 and len(histories) == 144
    return histories


def verify_history(entry, basis, slices):
    word, place, gates = entry
    variables, affine, rational, _, targets = target_data()
    g1, g2, g3 = construct([*RATIONAL_GATES, *gates], variables)[-3:]
    assert g1 ^ g2 ^ g3 == rational[place] ^ combine_images(word, targets)
    high = high_projection(variables, 3)
    assert high(g1) and high(g2) and high(g1) != high(g2)
    assert matrix_rank([*affine, *targets, g1, g2]) == 22
    collapsed = 0
    for _, _, inputs, _ in slices:
        s1, s2, _ = construct([*RATIONAL_GATES, *gates], inputs)[-3:]
        left, right = reduce_by(s1, basis), reduce_by(s2, basis)
        collapsed += not left or not right or left == right
    return collapsed


def as_coefficients(wire, vector):
    image, _ = tagged_image((w, 1 << i) for i, w in enumerate(wire))
    value = preimage(vector, image)
    assert value is not None
    return value


def find_closure(entry):
    _, _, gates = entry
    variables, affine, rational, _, targets = target_data()
    history = [*RATIONAL_GATES, *gates]
    wires = construct(history, variables)
    g1, g2 = wires[-3:-1]
    ambient = [*affine, *targets, g1, g2]
    while len(wires) + 1 < len(ambient):
        step = first_target_gain([affine[0], *wires], ambient)
        if not step:
            break
        # Use a temporary last bit for the constant. It is fixed at the
        # final last bit only when exporting a completed circuit.
        left, right = (as_coefficients([*wires, affine[0]], factor) for factor in step)
        if (left | right) >> len(wires):
            raise AssertionError("Constant unexpectedly appeared in a normalized factor")
        history.append((left, right))
        wires.append(step[0] & step[1])
    rank = len(wires) + 1 - len(affine) - 2
    if rank != 9:
        return rank, None
    outputs = [as_coefficients([*wires, affine[0]], t) for t in targets]
    check(5, history, outputs)
    return rank, dict(n=5, gates=history, outputs=outputs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-escapes", action="store_true")
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    basis, slices = mul4_slices()
    rule_out_first_jet_before_second_defect(basis, slices)
    example = (4, 0, E2_GATES)
    assert verify_history(example, basis, slices) == 0
    assert find_closure(example) == (4, None)
    print("E2 escape: both defects survive all 768 affine slices, target rank stops at 4", flush=True)
    if args.all_escapes:
        histories = escape_family()
        survivors = [state for state in histories if not verify_history(state, basis, slices)]
        print(f"Rank-three escape family: {len(survivors)}/{len(histories)} survive the affine slices", flush=True)
        with ProcessPoolExecutor(max_workers=args.jobs) as pool:
            results = list(pool.map(find_closure, survivors))
        for rank, circuit in results:
            if rank == 9:
                Path("mul5-candidate.json").write_text(json.dumps(circuit, indent=2) + "\n")
                print("Mul5 with 11 ANDs verified on all 1,024 inputs; wrote mul5-candidate.json")
                return
        print("Reachable closure ranks:", dict(sorted(Counter(rank for rank, _ in results).items())))


if __name__ == "__main__":
    main()

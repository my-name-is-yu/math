#!/usr/bin/env python3
"""Check exact unrestricted and quadratic AND counts for 372 output projections.

The input is an upper circuit and a list of closed-subspace certificates per
projection. All functions are evaluated on 64 points. The lower checker
permits arbitrary intermediate degrees, free XOR and constants. It covers
every nonzero proper subspace of the specified five outputs.
"""
import json
from collections import Counter
from functools import reduce
from itertools import combinations
from operator import xor
from pathlib import Path
from time import perf_counter


HERE = Path(__file__).resolve().parent
ONE = (1 << 64) - 1
INPUTS = tuple(sum(((x >> bit) & 1) << x for x in range(64)) for bit in range(6))


def subset_sums(rows):
    values = [0]
    for row in rows:
        values += [value ^ row for value in values]
    return values


def xor_selected(mask, rows):
    assert 0 <= mask < (1 << len(rows))
    return reduce(xor, (row for i, row in enumerate(rows) if mask >> i & 1), 0)


def original_tables():
    cert = json.loads((HERE.parent / "transfer-gap/certificate.json").read_text())
    circuit = cert["unrestricted"]
    assert cert["inputs"] == 6 and len(circuit["gates"]) == 6
    targets = []
    for monomials in cert["target_monomials"]:
        assert all(0 < m < 64 and m.bit_count() == 2 for m in monomials)
        targets.append(sum((sum(x & m == m for m in monomials) % 2) << x for x in range(64)))
    assert len(targets) == 5 and len(set(subset_sums(targets))) == 32
    wires = list(INPUTS)
    for left, right in circuit["gates"]:
        wires.append(xor_selected(left, wires) & xor_selected(right, wires))
    assert [xor_selected(mask, wires) for mask in circuit["outputs"]] == targets
    return subset_sums(targets)


def all_output_spaces():
    # A codimension-one subspace is the kernel of a nonzero normal. In
    # codimension two take every intersection of two distinct such kernels.
    hyperplanes = {
        frozenset(x for x in range(32) if (x & a).bit_count() % 2 == 0)
        for a in range(1, 32)
    }
    dimension_three = {left & right for left, right in combinations(hyperplanes, 2)}
    assert len(hyperplanes) == 31 and len(dimension_three) == 155
    lines = {frozenset((0, a)) for a in range(1, 32)}
    dimension_two = {frozenset((0, a, b, a ^ b)) for a, b in combinations(range(1, 32), 2)}
    assert len(lines) == 31 and len(dimension_two) == 155
    return hyperplanes | dimension_three | dimension_two | lines


def check_upper(entry, targets):
    wires = list(INPUTS)
    for left, right in entry["gates"]:
        wires.append(xor_selected(left, INPUTS) & xor_selected(right, INPUTS))
    actual = [xor_selected(mask, wires) for mask in entry["outputs"]]
    assert actual == [targets[i] for i in entry["basis"]]


def decode_members(mask, target):
    assert isinstance(mask, int) and 0 < mask < 1 << 32
    members = {i for i in range(32) if mask >> i & 1}
    assert 0 in members and members < target
    assert all(a ^ b in members for a in members for b in members)
    return members


def wire_space(members, targets, affine):
    return {targets[i] ^ a for i in members for a in affine}


def quotient_function(space):
    # Map every truth word to a representative modulo S. Precompute the
    # effect on each byte so classifying a product needs eight small lookups.
    pivots = {}
    for value in space:
        while value:
            bit = value.bit_length() - 1
            if bit not in pivots:
                pivots[bit] = value
                break
            value ^= pivots[bit]
    rows = [pivots[i] for i in sorted(pivots, reverse=True)]

    def remainder(value):
        for row in rows:
            value = min(value, value ^ row)
        return value

    tables = [tuple(remainder(x << shift) for x in range(256)) for shift in range(0, 64, 8)]

    def label(value):
        return reduce(xor, (table[byte] for table, byte in zip(tables, value.to_bytes(8, "little"))))

    assert all(label(x) == 0 for x in space)
    return label


def wire_products(wires):
    # Constants are free. Complementing a factor changes its product by a
    # wire, and an equal pair multiplies to the factor itself.
    zero_at_origin = [w for w in wires if w & 1 == 0]
    return {x & y for x, y in combinations(zero_at_origin, 2)}


def excluded_by_barrier(wires, ambient, label, births):
    """Which first-exit labels give a closed W + <h> inside S + <h>?"""
    representatives = {}
    ambiguous = set()
    for product in wire_products(wires):
        key = label(product)
        if key == 0:
            if product not in wires:
                return set()
        elif key in births:
            if key in representatives:
                if product ^ representatives[key] not in wires:
                    ambiguous.add(key)
            else:
                representatives[key] = product
    candidates = representatives.keys() - ambiguous
    # For a mixed product, choose the polarity of the low factor q so
    # the output z is in S. Then z is supported on q and
    # h&q = z ^ (v&q) for some v in W. Enumerate the forbidden values.
    outside = ambient - wires
    for q in wires - {0, ONE}:
        outputs = {z for z in outside if z & q == z}
        if outputs:
            restrictions = {v & q for v in wires}
            forbidden = {z ^ restriction for z in outputs for restriction in restrictions}
            candidates = {key for key in candidates if representatives[key] & q not in forbidden}
    return candidates


def check_lower(entry, members, targets, affine):
    dimension = len(entry["basis"])
    budget = len(entry["gates"]) - 1
    if budget < dimension:
        assert entry["initial"] is None and not entry["barriers"]
        return 0
    assert budget <= dimension + 1
    ambient = wire_space(members, targets, affine)
    assert len(ambient) == 1 << (7 + dimension)
    initial_members = decode_members(entry["initial"], members)
    initial = wire_space(initial_members, targets, affine)
    products = wire_products(initial)
    assert products & ambient <= initial
    if budget == dimension:
        assert not entry["barriers"]
        return 0
    label = quotient_function(ambient)
    births = {label(product) for product in products - ambient}
    remaining = set(births)
    for encoded in entry["barriers"]:
        closed_members = decode_members(encoded, members)
        assert initial_members <= closed_members
        wires = wire_space(closed_members, targets, affine)
        remaining -= excluded_by_barrier(wires, ambient, label, remaining)
        if not remaining:
            break
    assert not remaining, (entry["basis"], len(remaining))
    return len(births)


def main():
    start = perf_counter()
    targets = original_tables()
    affine = subset_sums((*INPUTS, ONE))
    assert len(set(affine)) == 128 and set(targets) & set(affine) == {0}
    unseen = all_output_spaces()
    counts = Counter()
    structure = Counter()
    labels = Counter()
    for line in (HERE / "certificates.jsonl").read_text().splitlines():
        entry = json.loads(line)
        basis = entry["basis"]
        assert 1 <= len(basis) <= 4 and all(0 < i < 32 for i in basis)
        members = frozenset(subset_sums(basis))
        assert len(members) == 1 << len(basis) and members in unseen
        unseen.remove(members)
        check_upper(entry, targets)
        labels[len(basis)] += check_lower(entry, members, targets, affine)
        cost = len(entry["gates"])
        counts[len(basis), cost] += 1
        if len(basis) >= 3:
            returns = len({i >> 3 for i in members}).bit_length() - 1
            core_gates = len(members & {1, 2, 4})
            structure[len(basis), returns, core_gates, cost] += 1
    assert not unseen
    assert counts == {(1, 1): 3, (1, 2): 28, (2, 2): 3, (2, 3): 40, (2, 4): 112,
                      (3, 3): 1, (3, 4): 18, (3, 5): 136, (4, 5): 3, (4, 6): 28}
    assert structure == {
        (3, 0, 3, 3): 1, (3, 1, 2, 4): 18, (3, 1, 1, 5): 18, (3, 1, 0, 5): 6,
        (3, 2, 1, 5): 48, (3, 2, 0, 5): 64, (4, 1, 3, 5): 3, (4, 2, 2, 6): 12,
        (4, 2, 1, 6): 12, (4, 2, 0, 6): 4,
    }
    for (dimension, cost), count in sorted(counts.items()):
        print(f"{dimension} outputs, unrestricted MC = quadratic MC = {cost}: {count} spaces")
    print("First-exit ambients checked by dimension:", dict(sorted(labels.items())))
    print(f"Elapsed {perf_counter() - start:.2f} s")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run the certificate checker without Python optimization")
    main()

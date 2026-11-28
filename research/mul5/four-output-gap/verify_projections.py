#!/usr/bin/env python3
"""Check exact unrestricted and quadratic costs of this example's 15 triples.

The coefficient tables give upper bounds. For the hard lower bound, input
substitutions and closed truth-table spaces certify every first-product case.
This check applies only to the stated three-output projections.
"""
import json
from itertools import combinations
from pathlib import Path
from time import perf_counter

from verify import ALL, MONOMIALS, PAIR, X, circuit, select, sums


HERE = Path(__file__).resolve().parent
FORMS = [578, 513, 4693, 1830]
TARGET = sums(FORMS)
AFFINE = sums([*X, ALL])
TRUTHS = sums(MONOMIALS)


def shadow_after_substitution(form, columns):
    table = TRUTHS[form]
    return sum((((table >> (columns[i] ^ columns[j])) ^ (table >> columns[i]) ^
                 (table >> columns[j])) & 1) << k for k, (i, j) in enumerate(PAIR))


def product_shadows():
    # The quadratic coefficient equals the polar form on two unit vectors.
    return {sum(((((a >> i) & (b >> j)) ^ ((a >> j) & (b >> i))) & 1) << k
                for k, (i, j) in enumerate(PAIR)) for a, b in combinations(range(1, 64), 2)}


def space(mask, targets):
    assert isinstance(mask, int) and 0 < mask < (1 << 16) - 1
    indices = {i for i in range(16) if mask >> i & 1}
    assert 0 in indices and all(i ^ j in indices for i in indices for j in indices)
    return {targets[i] ^ a for i in indices for a in AFFINE}


def quotient(rows):
    pivots = {}
    for row in rows:
        while row:
            i = row.bit_length() - 1
            if i not in pivots:
                pivots[i] = row
                break
            row ^= pivots[i]
    assert len(pivots) == 11
    tables = []
    for j in range(8):
        table = []
        for byte in range(256):
            v = byte << (j * 8)
            for i in sorted(pivots, reverse=True):
                if v >> i & 1:
                    v ^= pivots[i]
            table.append(v)
        tables.append(table)
    a, b, c, d, e, f, g, h = tables

    def reduce_word(word):
        i, j, k, l, m, n, o, p = word.to_bytes(8, "little")
        return a[i] ^ b[j] ^ c[k] ^ d[l] ^ e[m] ^ f[n] ^ g[o] ^ h[p]

    return reduce_word


def products(wires):
    # Complementing a factor adds only a previous wire. Equal factors also
    # yield previous wires.
    return {a & b for a, b in combinations((p for p in wires if p & 1 == 0), 2)}


def check_ambient(rows, record):
    base = [TRUTHS[q] for q in rows]
    targets = sums(base)
    ambient = {q ^ a for q in targets for a in AFFINE}
    label = quotient([*base, *X, ALL])
    assert len(ambient) == 2048 and all(label(z) == 0 for z in ambient)
    initial = space(record["initial"], targets)
    first = products(initial)
    assert first & ambient <= initial
    remaining = {label(z) for z in first - ambient}
    for mask in record["barriers"]:
        wires = space(mask, targets)
        assert initial <= wires
        low = products(wires)
        if low & (ambient - wires):
            continue
        chosen = {}
        conflicts = set()
        for z in low:
            key = label(z)
            if key in remaining:
                if key not in chosen:
                    chosen[key] = z
                elif z ^ chosen[key] not in wires:
                    conflicts.add(key)
        candidates = chosen.keys() - conflicts
        outside = ambient - wires
        minimum = min(z.bit_count() for z in outside)
        for q in wires - {0, ALL}:
            # z and z+q are disjoint members of the outside set whenever
            # z is an outside quadratic supported on q.
            if q.bit_count() < 2 * minimum:
                continue
            supported = {z for z in outside if z & q == z}
            if supported:
                forbidden = {z ^ part for part in {v & q for v in wires} for z in supported}
                candidates = {k for k in candidates if chosen[k] & q not in forbidden}
        remaining -= candidates
        if not remaining:
            break
    assert not remaining, record["extra"]


def check_five_exclusion(hard_target, decomposable):
    data = json.loads((HERE / "first-product-barriers.json").read_text())
    target = set(sums(data["target"]))
    assert len(data["target"]) == 3 and target == hard_target and target.isdisjoint(decomposable)
    classes = {min(q ^ t for t in target) for q in decomposable}
    assert len(classes) == 621
    substitutions = data["substitutions"]
    for cols in substitutions:
        assert len(cols) == 6 and set(sums(cols)) == set(range(64))
        assert {shadow_after_substitution(q, cols) for q in target} == target
    unseen = set(classes)
    for record in data["records"]:
        extra = record["extra"]
        assert extra in unseen
        orbit = {extra}
        pending = [extra]
        while pending:
            q = pending.pop()
            for cols in substitutions:
                image = shadow_after_substitution(q, cols)
                key = min(image ^ t for t in target)
                if key not in orbit:
                    orbit.add(key)
                    pending.append(key)
        assert orbit <= unseen
        unseen -= orbit
        check_ambient([*data["target"], extra], record)
    assert not unseen and len(data["records"]) == 34
    print("Five general gates excluded on the representative: 621 first-product classes, 34 checked orbits.")


def main():
    start = perf_counter()
    hard = {q for i, q in enumerate(TARGET) if i & 1 == 0}
    decomposable = product_shadows()
    assert len(decomposable) == 651
    check_five_exclusion(hard, decomposable)
    unseen = set(range(1, 16))
    for line in (HERE / "three-output-projections.jsonl").read_text().splitlines():
        entry = json.loads(line)
        normal = entry["normal"]
        unseen.remove(normal)
        masks = {i for i in range(16) if (normal & i).bit_count() % 2 == 0}
        assert len(entry["basis"]) == 3 and set(sums(entry["basis"])) == masks
        subspace = {TARGET[i] for i in masks}
        gates = entry["gates"]
        _, outputs = circuit(gates, entry["outputs"], flat=True)
        assert outputs == [TRUTHS[TARGET[i]] for i in entry["basis"]]
        if normal in (4, 8, 12):
            assert len(gates) == 5 and subspace.isdisjoint(decomposable)
            classes = {}
            for q in decomposable:
                classes.setdefault(min(q ^ s for s in subspace), []).append(q)
            assert all(not subspace <= set(sums(group)) for group in classes.values())
        else:
            cols = entry["input_map_from_normal_one"]
            assert len(gates) == 6 and len(cols) == 6 and set(sums(cols)) == set(range(64))
            assert {shadow_after_substitution(q, cols) for q in subspace} == hard
    assert not unseen
    print("All 15 triples: exact unrestricted and quadratic costs 5 (3 spaces), 6 (12 spaces).")
    print(f"Elapsed {perf_counter() - start:.2f} s")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run this verifier without Python optimization")
    main()

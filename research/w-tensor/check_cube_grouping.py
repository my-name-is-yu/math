"""Check all nine-slot grouping orbits and the intervals recorded for them.

Two finite enumerations check the orbit coverage. Rank intervals use the
contraction, flattening and grouping arguments in CUBE_GROUPING.md.
"""

import argparse
from collections import Counter
import csv
from functools import cache
from itertools import combinations, permutations, product
from math import factorial, prod
from pathlib import Path


COPY_PERMUTATIONS = tuple(permutations(range(3)))
TABLE = Path(__file__).with_name("certificates") / "cube_groupings.csv"


def labelled_partitions(n):
    if n == 0:
        yield ()
        return
    for blocks in labelled_partitions(n - 1):
        for i, block in enumerate(blocks):
            yield blocks[:i] + (block + (n - 1,),) + blocks[i + 1:]
        yield blocks + ((n - 1,),)


def permute_columns(columns, perm):
    return tuple(sorted(tuple(column[i] for i in perm) for column in columns))


@cache
def canonical(columns):
    return min(permute_columns(columns, p) for p in COPY_PERMUTATIONS)


def column_multisets(remaining, minimum=(0, 0, 1)):
    if not any(remaining):
        yield ()
        return
    for column in product(*(range(n + 1) for n in remaining)):
        if column >= minimum:
            tail = tuple(a - b for a, b in zip(remaining, column))
            for cols in column_multisets(tail, column):
                yield (column,) + cols


def orbit_size(columns):
    """Number of labelled set partitions with any permuted row signature."""
    per_signature = factorial(3) ** 3 // (
        prod(factorial(v) for column in columns for v in column)
        * prod(factorial(n) for n in Counter(columns).values())
    )
    row_signatures = {permute_columns(columns, p) for p in COPY_PERMUTATIONS}
    return per_signature * len(row_signatures)


def mask_column(column):
    return sum(1 << i for i, v in enumerate(column) if v)


@cache
def normalize(masks):
    counts = [sum(bool(m & (1 << i)) for m in masks) for i in range(3)]
    # Degree-one copies are fixed nonzero factors of a single mode.
    columns = tuple(tuple(int(d >= 2 and bool(m & (1 << i))) for i, d in enumerate(counts))
                    for m in masks)
    columns = tuple(col for col in columns if any(col))
    return tuple(sorted(mask_column(col) for col in canonical(columns)))


def identify(columns):
    return normalize(tuple(sorted(mask_column(col) for col in columns)))


def directions(masks):
    return [[j for j, m in enumerate(masks) if m & (1 << i)] for i in range(3)]


def moment_coloring(masks, copies):
    """Find a left and right side for each copy and keep each hinge singleton."""
    n = len(masks)
    for hinges in combinations((j for j, m in enumerate(masks) if m.bit_count() == 1),
                               sum(len(edges) - 2 for edges in copies)):
        hinge_set = set(hinges)
        if any(len(hinge_set.intersection(edges)) != len(edges) - 2 for edges in copies):
            continue
        pairs = [tuple(j for j in edges if j not in hinge_set) for edges in copies]
        for coloring in product(range(2), repeat=n):
            if all(coloring[a] != coloring[b] for a, b in pairs):
                return True
    return False


def coarsen(masks):
    for a, b in combinations(range(len(masks)), 2):
        yield normalize(tuple(sorted([m for j, m in enumerate(masks) if j not in (a, b)] +
                                     [masks[a] | masks[b]])))


def restrictions(masks):
    """Contract one binary coordinate with e0* on a grouped mode."""
    for j, m in enumerate(masks):
        for bit in (1, 2, 4):
            if m & bit:
                yield normalize(tuple(sorted(masks[:j] + (m ^ bit,) + masks[j + 1:])))


def start_bounds(masks):
    copies = [edges for edges in directions(masks) if edges]
    degrees = [len(edges) for edges in copies]
    n = len(masks)
    pairs, triples = degrees.count(2), degrees.count(3)
    upper = 2**pairs * (1, 3, 8, 20)[triples]
    lower = max(2**sum(
        any(c[j] == 0 for j in edges) and any(c[j] == 1 for j in edges) for edges in copies)
        for c in product(range(2), repeat=n))
    coloring = moment_coloring(masks, copies)
    if coloring:
        return upper, upper, upper
    if len(copies) <= 2:
        overlap = len(set(copies[0]).intersection(copies[1])) if len(copies) == 2 else 0
        if sorted(degrees) == [3, 3] and overlap == 3:
            return 7, 7, 0
        # The two-copy classification includes pencils with a merged hinge.
        return upper, upper, 0
    if degrees == [2, 2, 2] and masks == (3, 5, 6):
        return 7, 7, 0
    if masks == (7, 7, 7):
        return 16, 16, 0
    if degrees == [3, 3, 3] and len(set(masks)) == 2:
        a, b = sorted(set(masks))
        if a & b == 0 and sorted([a.bit_count(), b.bit_count()]) == [1, 2]:
            # A separate cubic and a three-mode Kronecker square.
            lower = max(lower, 17)
    # The outer product of the two-copy grouping with an unmerged third copy
    # can be further grouped to give the target.
    all_directions = directions(masks)
    for i, j in combinations(range(3), 2):
        if all_directions[i] == all_directions[j] and len(all_directions[i]) == 3:
            remaining = 3 - i - j
            upper = min(upper, 7 * len(all_directions[remaining]))
    return lower, upper, 0


def intervals(types):
    bounds = {m: list(start_bounds(m)) for m in types}
    edges = {m: set(coarsen(m)) | set(restrictions(m)) for m in types}
    assert all(to in types for out in edges.values() for to in out)
    while True:
        changed = False
        for m, targets in edges.items():
            for t in targets:
                if bounds[m][0] < bounds[t][0]:
                    bounds[m][0] = bounds[t][0]
                    changed = True
                if bounds[t][1] > bounds[m][1]:
                    bounds[t][1] = bounds[m][1]
                    changed = True
        if not changed:
            break
    assert all(lower <= upper for lower, upper, _ in bounds.values())
    return bounds


def certified_rows():
    counts = Counter()
    for partition in labelled_partitions(9):
        columns = tuple(sorted(tuple(sum(slot // 3 == i for slot in block) for i in range(3))
                               for block in partition))
        counts[canonical(columns)] += 1
    assert sum(counts.values()) == 21147
    alternative = {canonical(cols) for cols in column_multisets((3, 3, 3))}
    assert counts.keys() == alternative
    assert all(n == orbit_size(orbit) for orbit, n in counts.items())
    types = {identify(cols) for cols in counts}
    bounds = intervals(types)
    summary = Counter((lo, hi) for lo, hi, _ in bounds.values())
    print(f"All 21147 labelled partitions: {len(counts)} symmetry orbits, {len(types)} compressed types.")
    exact = sum(n for (lo, hi), n in summary.items() if lo == hi)
    direct = sum(bool(m) for _, _, m in bounds.values())
    print(f"By compressed type: {exact} exact intervals, {direct} direct moment colorings.")
    print("Interval frequencies:", sorted(summary.items()))
    for typ, (lo, hi, moment) in sorted(bounds.items()):
        if lo != hi:
            print(f"Open type {typ}: {lo}–{hi}, full moment coloring {bool(moment)}")
    yield ("orbit_columns", "labelled_partitions", "compressed_modes", "moment_bound", "lower", "upper")
    for orbit, count in sorted(counts.items()):
        typ = identify(orbit)
        lo, hi, moment = bounds[typ]
        yield (" ".join("".join(map(str, col)) for col in orbit), str(count),
               " ".join(map(str, typ)), str(moment) if moment else "", str(lo), str(hi))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate the CSV table")
    args = parser.parse_args()
    rows = list(certified_rows())
    if args.write:
        with TABLE.open("w", newline="") as f:
            csv.writer(f, lineterminator="\n").writerows(rows)
    else:
        with TABLE.open(newline="") as f:
            assert rows == [tuple(row) for row in csv.reader(f)]

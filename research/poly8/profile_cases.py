"""Emit rank-16 P6 one-sided capacities from the pinned Wang orbit table.

The stream also checks the point capacities and the anchor permutation used
to group duplicate-anchor cases. It uses the rank bounds as input.
"""

import argparse
from pathlib import Path

from minimum_word_cases import check_symmetries
from symmetries import reverse, shift_form
from wang_support import bounds


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("wang_certificate", type=Path)
    parser.add_argument("duplicate_count", type=int, choices=range(4))
    parser.add_argument("--nodes", type=int, required=True)
    parser.add_argument("--prefix", nargs="*", type=int, default=[])
    args = parser.parse_args()
    check_symmetries(6)
    table, anchors = bounds(args.wang_certificate, 6, True)
    expected = {frozenset((a,)) for a in anchors}
    if {space for space, r in table.items() if len(space) == 1 and r == 14} != expected:
        raise ValueError("unexpected double point capacities")
    if any(r != 15 for space, r in table.items() if len(space) == 1 and space not in expected):
        raise ValueError("unexpected ordinary point capacities")
    orbit = {tuple(sorted(anchors)[:args.duplicate_count])}
    while True:
        extended = orbit | {tuple(sorted(transform(a, 6) for a in seed))
                            for seed in orbit for transform in (reverse, shift_form)}
        if orbit == extended:
            break
        orbit = extended
    from math import comb
    if len(orbit) != comb(3, args.duplicate_count):
        raise ValueError("duplicate anchor orbits are incomplete")
    if args.nodes < 1 or args.prefix != sorted(set(args.prefix)) or any(
        not 1 <= a < 64 or a in anchors for a in args.prefix
    ):
        parser.error("positive node budget and sorted distinct non-anchor prefix required")

    forced = sorted(anchors) + sorted(anchors)[:args.duplicate_count]
    rows = []
    for terms, lower in table.items():
        cap = 16-lower-sum(a in terms for a in forced)
        mask = sum(1 << a for a in terms - anchors)
        if cap < 0 or cap < mask.bit_count():
            rows.append((mask, cap))
    take = 16-len(forced)
    print(take, len(rows), args.nodes, len(args.prefix), *args.prefix)
    for mask, cap in sorted(rows):
        print(mask, cap)


if __name__ == "__main__":
    main()

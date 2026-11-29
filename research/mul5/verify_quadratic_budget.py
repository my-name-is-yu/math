#!/usr/bin/env python3
"""Bound every two-dimensional quadratic defect using the decomposable fibers."""

from collections import Counter, defaultdict

from verify_pstar_histories import pivots
from verify_restrictions import QuadraticSpace, all_decomposables


def main():
    space = QuadraticSpace(5)
    first = {}
    differences = defaultdict(set)
    zero = set()
    for form in all_decomposables(space):
        q = space.quotient(form)
        if not q:
            zero.add(form)
            continue
        direction = space.rational_quotient(form ^ first.setdefault(q, form))
        if direction:
            differences[q].add(direction)
    rational = [space.targets[0], sum(space.targets), space.targets[-1]]
    assert zero == set(rational)
    counts = Counter()
    planes = set()
    for rows in differences.values():
        basis = pivots(sorted(rows))
        counts[len(basis)] += 1
        if len(basis) == 2:
            a, b = basis.values()
            planes.add(frozenset((a, b, a ^ b)))
    assert counts == {1: 33, 2: 10}
    assert len(planes) == 1
    print("Zero fiber: exactly the three rational rank-two directions")
    print("Fiber differences modulo rational directions: 33 lines, 10 copies of one plane")
    print("For at most three nonzero fiber labels in a defect plane, the shared difference span has rank <=4")
    print("Adding three rational directions and at most one relation gives target rank <=8")


if __name__ == "__main__":
    main()

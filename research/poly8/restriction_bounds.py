"""Test necessary support inequalities for binary polynomial multiplication."""

import argparse
from itertools import combinations, combinations_with_replacement

from verify import coefficient_errors, read_terms
from verify_extensions import bit_vector


# Lower bounds for the full balanced product, with unrestricted left/right forms.
# See LITERATURE.md for their sources.
LOWER = (0, 1, 3, 6, 9, 13, 16, 19, 21)


def parity(value):
    return value.bit_count() & 1


def survives(form, factor, dimension):
    return any(parity(form & (factor << i)) for i in range(dimension))


def griesmer(dimension, distance):
    return sum((distance + (1 << i) - 1) >> i for i in range(dimension))


def rectangular_lower(a, b):
    if a == b:
        return LOWER[a]
    return max(a+b-1, griesmer(a, b), griesmer(b, a))


def input_spaces(n):
    # Homogeneous factors of degree n-k. Lower univariate degree permits infinity.
    return [(k, g) for k in range(1, n+1) for g in range(1, 1 << (n-k+1))]


def active_masks(forms, spaces):
    return [sum(survives(form, g, k) << i for i, form in enumerate(forms)) for k, g in spaces]


def check_scheme(path):
    n, terms = read_terms(path)
    if coefficient_errors(n, terms):
        raise ValueError("invalid scheme")
    forms = [(bit_vector(left), bit_vector(right)) for left, right, _ in terms]
    values = range(1, 1 << n)
    left_distance = min(sum(parity(a & left) for left, _ in forms) for a in values)
    right_distance = min(sum(parity(b & right) for _, right in forms) for b in values)
    intersections = min(sum(parity(a & left) and parity(b & right) for left, right in forms)
                        for a in values for b in values)
    spaces = input_spaces(n)
    left_active = active_masks([left for left, _ in forms], spaces)
    right_active = active_masks([right for _, right in forms], spaces)
    slack = min((left_active[i] & right_active[j]).bit_count() - rectangular_lower(k, l)
                for i, (k, _) in enumerate(spaces) for j, (l, _) in enumerate(spaces)
                if k != n or l != n)
    if min(left_distance, right_distance) < n or intersections < 1 or slack < 0:
        raise RuntimeError("necessary condition failed on a verified decomposition")
    print(f"{path}: left_distance={left_distance} right_distance={right_distance} "
          f"minimum_intersection={intersections} minimum_factor_slack={slack}", flush=True)


def symmetric_constraints(n, intersects, rectangular):
    forms = range(1, 1 << n)
    rows = {}

    def add(mask, lower):
        rows[mask] = max(rows.get(mask, 0), lower)

    words = {a: sum(parity(a & u) << (u-1) for u in forms) for a in forms}
    for word in words.values():
        add(word, n)
    spaces = input_spaces(n)
    active = active_masks(list(forms), spaces)
    for i, (k, _) in enumerate(spaces):
        if k != n:
            add(active[i], LOWER[k])
        if rectangular:
            for j in range(i):
                l, _ = spaces[j]
                add(active[i] & active[j], rectangular_lower(k, l))
    if intersects:
        for a, b in combinations_with_replacement(forms, 2):
            add(words[a] & words[b], 1)
    return rows


def show_support(n, mask):
    masks = [str(u) for u in range(1, 1 << n) if (mask >> (u-1)) & 1]
    print("feasible support only:", " ".join(masks), flush=True)


def exhaust(n, budget, rows):
    for chosen in combinations(range((1 << n) - 1), budget):
        mask = sum(1 << i for i in chosen)
        if all((row & mask).bit_count() >= rhs for row, rhs in rows.items()):
            show_support(n, mask)
            return
    print("infeasible by exhaustive subset enumeration", flush=True)


def normalized_intersecting(n, budget):
    """Fix a generator basis using GL(n,2), for intersection constraints alone."""
    if budget < n:
        print("infeasible by dimension")
        return
    forms = range(1, 1 << n)
    words = {a: sum(parity(a & u) << (u-1) for u in forms) for a in forms}
    basis = sum(1 << ((1 << i)-1) for i in range(n))
    required = {words[a] & words[b] for a, b in combinations(forms, 2) if a & b == 0}
    other = [u-1 for u in forms if u.bit_count() != 1]
    visited = 0
    for chosen in combinations(other, budget-n):
        visited += 1
        mask = sum(1 << i for i in chosen)
        if all(mask & row for row in required):
            show_support(n, mask | basis)
            return
    print(f"infeasible by normalized exhaustive enumeration, supports={visited}")


def fit(n, budget, rows, time_limit):
    import numpy as np
    from scipy.optimize import Bounds, LinearConstraint, milp

    width = (1 << n) - 1
    coefficients = [[(row >> i) & 1 for i in range(width)] for row in rows]
    found = milp(np.zeros(width), integrality=1, bounds=Bounds(0, 1),
                 constraints=LinearConstraint([*coefficients, [1] * width],
                                              [*rows.values(), 0], [np.inf] * len(rows) + [budget]),
                 options={"time_limit": time_limit})
    print(f"status={found.status} {found.message}", flush=True)
    if found.x is not None:
        chosen = [int(round(x)) for x in found.x]
        mask = sum(x << i for i, x in enumerate(chosen))
        if (sum(chosen) > budget or set(chosen) - {0, 1} or
            any((row & mask).bit_count() < rhs for row, rhs in rows.items())):
            raise RuntimeError("invalid support witness from MILP")
        show_support(n, mask)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seeds", nargs="+", default=[])
    parser.add_argument("--fit", nargs=2, type=int, metavar=("N", "R"))
    parser.add_argument("--intersects", action="store_true")
    parser.add_argument("--rectangular", action="store_true")
    parser.add_argument("--normalized-intersecting", action="store_true")
    parser.add_argument("--exhaustive", action="store_true", help="enumerate supports for n <= 4")
    parser.add_argument("--time-limit", type=float, default=10)
    args = parser.parse_args()
    for path in args.seeds:
        check_scheme(path)
    if args.fit:
        n, budget = args.fit
        if n < 2 or n > 8 or not 0 <= budget < (1 << n):
            parser.error("invalid size or budget")
        if args.normalized_intersecting:
            if n > 5 or args.rectangular:
                parser.error("--normalized-intersecting is for intersection alone and n <= 5")
            normalized_intersecting(n, budget)
            return
        rows = symmetric_constraints(n, args.intersects, args.rectangular)
        print(f"n={n} budget={budget} intersects={args.intersects} rectangular={args.rectangular} "
              f"rows={len(rows)}", flush=True)
        if args.exhaustive:
            if n > 4:
                parser.error("--exhaustive supports n <= 4")
            exhaust(n, budget, rows)
        else:
            fit(n, budget, rows, args.time_limit)


if __name__ == "__main__":
    main()

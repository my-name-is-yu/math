"""Study whether Wang's one-sided bounds suffice on a polynomial hyperplane."""

import argparse
from collections import Counter

from crt_seed import hankel_rows
from wang_support import bounds, orbit, span


def forced_masks(width, constraint):
    """An independent family of rank-one slices after restricting the left argument."""
    pivot = constraint.bit_length()-1
    prefix = (1 << width)-1
    pool = {}
    for h in sorted(span(hankel_rows(width))):
        row = (h >> (width*pivot)) & prefix
        for i in range(width):
            if (constraint >> i) & 1:
                h ^= row << (width*i)
        rows = [(h >> (width*i)) & prefix for i in range(width)]
        if len(set(rows) - {0}) != 1:
            continue
        form = sum((row != 0) << i for i, row in enumerate(rows))
        matrix = h
        while matrix:
            lead = matrix.bit_length()-1
            if lead in pool:
                matrix ^= pool[lead][0]
            else:
                pool[lead] = matrix, form
                break
    return Counter(form for _, form in pool.values())


def reduce_constraints(table, constraint):
    pivot = 1 << (constraint.bit_length()-1)
    cases = {frozenset(x for x in space if not x & pivot): rank
             for space, rank in table.items() if constraint in space}
    forms = tuple(sorted(set().union(*cases)))
    return cases, forms


def fit(table, constraint, budget, seconds):
    import numpy as np
    from scipy.optimize import Bounds, LinearConstraint, milp

    cases, order = reduce_constraints(table, constraint)
    lower = forced_masks(6, constraint)
    matrix = [[v in space for v in order] for space in cases]
    result = milp(np.zeros(len(order)), integrality=1,
                  bounds=Bounds([lower[v] for v in order], budget),
                  constraints=LinearConstraint([[1]*len(order), *matrix],
                                               [budget, *([-np.inf]*len(cases))],
                                               [budget, *(budget-r for r in cases.values())]),
                  options={"time_limit": seconds})
    print(constraint, f"forced={sum(lower.values())}", f"cases={len(cases)}",
          f"status={result.status}", flush=True)
    if result.x is not None:
        multiplicities = dict(zip(order, (int(round(x)) for x in result.x)))
        if (sum(multiplicities.values()) != budget or
                any(multiplicities[x] < lower[x] for x in order) or
                any(sum(multiplicities[x] for x in space) > budget-r
                    for space, r in cases.items())):
            raise RuntimeError("invalid support witness")
        print("forms", *(x for x in order for _ in range(multiplicities[x])), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate")
    parser.add_argument("budget", type=int)
    parser.add_argument("--constraint", type=int)
    parser.add_argument("--seconds", type=float, default=10)
    args = parser.parse_args()
    table, _ = bounds(args.certificate, 6, False)
    if args.constraint:
        candidates = [args.constraint]
    else:
        candidates = [u for u in range(1, 64)
                      if (u,) == min(orbit((u,), 6))]
    for u in candidates:
        fit(table, u, args.budget, args.seconds)


if __name__ == "__main__":
    main()

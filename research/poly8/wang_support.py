"""Test the one-sided multiplicity conditions from Wang's published orbit table."""

import argparse
import ast
from hashlib import sha256
from pathlib import Path
import re

from extensions2 import direction_basis
from symmetries import reverse, shift_form

P6_SHA256 = "a236920704096b0a6b1fc511efabfe3972236d9b22311a2b32340b360f1a454a"


def span(vectors):
    values = {0}
    for v in vectors:
        values |= {x ^ v for x in values}
    return frozenset(values)


def orbit(vectors, n):
    start = direction_basis(vectors)
    known, ready = {start}, [start]
    while ready:
        basis = ready.pop()
        for transform in (reverse, shift_form):
            image = direction_basis(transform(v, n) for v in basis)
            if image not in known:
                known.add(image)
                ready.append(image)
    return known


def bounds(path, width, anchored):
    raw = Path(path).read_bytes()
    if width == 6 and sha256(raw).hexdigest() != P6_SHA256:
        raise ValueError("unexpected hash for the pinned full product P6 certificate")
    source = raw.decode()
    if f'problem_name: "full_q02_n0{width}"' not in source:
        raise ValueError("certificate family or dimension mismatch")
    rows = {}
    for block in source.split("constrained_tensors {")[1:]:
        literal = re.search(r'(?m)^  constraints: (".*")$', block)
        bound = int(re.search(r'(?m)^  rank_lower_bound: (\d+)$', block)[1])
        vectors = ast.literal_eval("b" + literal[1]) if literal else bytes()
        for image in orbit(vectors, width):
            key = span(image) - {0}
            rows[key] = max(rows.get(key, 0), bound)
    expected = {3: 16, 4: 67, 5: 374, 6: 2825}
    if len(rows) != expected[width]:
        raise ValueError(f"wrong expanded orbit count {len(rows)}")
    # For anchored rank-one products, each of these three first forms occurs.
    minimum = {1, 1 << (width-1), (1 << width)-1} if anchored else set()
    return rows, minimum


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate")
    parser.add_argument("size", type=int, choices=(3, 4, 5, 6))
    parser.add_argument("budget", type=int)
    parser.add_argument("--anchored", action="store_true")
    parser.add_argument("--seconds", type=float, default=30)
    args = parser.parse_args()
    import numpy as np
    from scipy.optimize import Bounds, LinearConstraint, milp

    rows, minimum = bounds(args.certificate, args.size, args.anchored)
    order = list(range(1, 1 << args.size))
    matrix = [[v in key for v in order] for key in rows]
    cap = [args.budget-b for b in rows.values()]
    result = milp(np.zeros(len(order)), integrality=1,
                  bounds=Bounds([int(i in minimum) for i in order], args.budget),
                  constraints=LinearConstraint([[1]*len(order), *matrix],
                                               [args.budget, *([-np.inf]*len(rows))],
                                               [args.budget, *cap]),
                  options={"time_limit": args.seconds})
    print(f"n={args.size} rank={args.budget} subspaces={len(rows)} "
          f"anchored={args.anchored} status={result.status} {result.message}", flush=True)
    if result.x is not None:
        multiplicity = dict(zip(order, map(lambda x: int(round(x)), result.x)))
        if (sum(multiplicity.values()) != args.budget
                or any(multiplicity[v] < int(v in minimum) for v in order)
                or any(sum(multiplicity[v] for v in key) > args.budget-bound
                       for key, bound in rows.items())):
            raise RuntimeError("invalid multiplicity witness")
        print("forms:", *(v for v, count in multiplicity.items() for _ in range(count)))


if __name__ == "__main__":
    main()

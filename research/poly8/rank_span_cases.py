"""Generate finite span-search cases for rank_span.cpp."""

import argparse
from itertools import combinations

from crt_sat import build_pool, project_fixed
from crt_seed import certificate, hankel_rows
from verify_extensions import rank_one


def line_project(matrix, fixed):
    return matrix ^ fixed if matrix & (1 << (fixed.bit_length() - 1)) else matrix


def rows(n, symmetric):
    return [(a, b) for a in range(1, 1 << n)
            for b in ((a,) if symmetric else range(1, 1 << n))]


def wedge_cases(n, budget):
    hankel = hankel_rows(n)
    squares = [rank_one(a, a, n) for a in range(1, 1 << n)]
    for a, b in combinations(range(1, 1 << n), 2):
        if a ^ b <= b:
            continue
        wedge = rank_one(a, b, n) ^ rank_one(b, a, n)
        matrices = sorted({line_project(p, wedge) for p in squares} - {0})
        targets = [line_project(h, wedge) for h in hankel]
        yield f"wedge-{a}-{b}", targets, matrices, budget - 2


def crt_cases(n, budget):
    last_places = (3, 4) if n == 6 else (3, 4, 5)
    places = range(5 if n == 6 else 6)
    for a, b in combinations(last_places, 2):
        fixed = [k for k in places if k not in (a, b)]
        factors, required = build_pool(n, [(a, b)], fixed, False)
        _, matrices, targets = project_fixed(n, factors, required)
        yield f"crt-{a}-{b}", targets, matrices, budget - len(required)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("family", choices=("symmetric", "general", "wedge", "crt"))
    parser.add_argument("size", type=int)
    parser.add_argument("budget", type=int)
    parser.add_argument("--limit", type=int, default=0)
    parser.add_argument("--witness", help="convert one FOUND line from a symmetric/general run")
    args = parser.parse_args()
    n, budget = args.size, args.budget
    if not 2 <= n <= 8 or not 2 <= budget <= 25 or args.limit < 0:
        parser.error("invalid size, budget, or limit")
    if args.family == "wedge":
        cases = wedge_cases(n, budget)
    elif args.family == "crt":
        if n not in (6, 7, 8):
            parser.error("CRT cases are provided for sizes 6 through 8")
        cases = crt_cases(n, budget)
    else:
        factors = rows(n, args.family == "symmetric")
        if args.witness:
            line = args.witness.split()
            if len(line) < 3 or line[1] != "FOUND" or "indices" not in line:
                parser.error("expected one FOUND line")
            found = [factors[int(i)] for i in line[line.index("indices") + 1:]]
            print(*certificate(n, found), sep="\n")
            return
        cases = [(f"p{n}-{args.family}", hankel_rows(n),
                  [rank_one(a, b, n) for a, b in factors], budget)]
    for key, targets, candidates, remaining in cases:
        print(key, len(targets), len(candidates), remaining, args.limit, *targets, *candidates)


if __name__ == "__main__":
    main()

"""Reduce low-dimensional asymmetric decompositions to finite symmetric span tests."""

from collections import Counter
from itertools import combinations, product

from crt_seed import hankel_rows
from extensions2 import direction_basis
from verify_extensions import rank_one


def transpose(value, n):
    return sum(((value >> (n*i+j)) & 1) << (n*j+i) for i in range(n) for j in range(n))


def generated(vectors):
    result = {0}
    for vector in vectors:
        result |= {value ^ vector for value in result}
    return result


def wedge_vectors(n):
    return sorted({rank_one(a, b, n) ^ rank_one(b, a, n)
                   for a, b in combinations(range(1, 1 << n), 2)})


def project(values, vectors):
    basis = [(1 << (row.bit_length()-1), row) for row in reversed(direction_basis(vectors))]
    result = []
    for value in values:
        for bit, row in basis:
            if value & bit:
                value ^= row
        result.append(value)
    return result


def pencil_exceptions():
    # All pencils with three nonzero wedges are isomorphic to these three.
    planes = [(1, b, 1 ^ b) for b in (2, 4, 6)]
    groups = [tuple(rank_one(a, b, 3) for a, b in product(plane, repeat=2) if a != b)
              for plane in planes]
    squares = [rank_one(a, a, 3) for a in range(1, 8)]
    exceptions = set()
    for size in (3, 4, 5):
        symmetric_spans = [generated(items) for items in combinations(squares, size)]
        counts = Counter()
        for selected in combinations(sum(groups, ()), size):
            if not all(any(x in group for x in selected) for group in groups):
                continue
            intersection = {x for x in generated(selected) if x == transpose(x, 3)}
            if not any(intersection <= candidate for candidate in symmetric_spans):
                exceptions.add((size, direction_basis(sorted(intersection))))
                counts["exception"] += 1
            counts["all"] += 1
        yield size, counts, frozenset(exceptions)


def check_pair_replacement():
    squares = [rank_one(a, a, 2) for a in range(1, 4)]
    terms = [rank_one(a, b, 2) for a, b in product(range(1, 4), repeat=2) if a != b]
    two_squares = set().union(*(generated(pair) for pair in combinations(squares, 2)))
    assert all(((a ^ b) in two_squares) == (a != transpose(b, 2))
               for a, b in combinations(terms, 2))


def pair_cases(n, budget):
    h = hankel_rows(n)
    squares = [rank_one(a, a, n) for a in range(1, 1 << n)]
    for index, fixed in enumerate(combinations(wedge_vectors(n), 2)):
        h_projection = project(h, fixed)
        if len(direction_basis(h_projection)) > budget - 4:
            continue
        pool = sorted(set(project(squares, fixed)) - {0})
        yield f"pair-{index}", h_projection, pool, budget - 4


def embed(matrix, vectors, n):
    answer = 0
    for i, a in enumerate(vectors):
        for j, b in enumerate(vectors):
            if (matrix >> (3*i+j)) & 1:
                answer ^= rank_one(a, b, n)
    return answer


def pencil_cases(n, budget):
    h = hankel_rows(n)
    squares = [rank_one(a, a, n) for a in range(1, 1 << n)]
    exceptions = list(pencil_exceptions())[-1][2]
    spaces = {direction_basis(items) for items in combinations(range(1, 1 << n), 3)
              if items[0] ^ items[1] != items[2]}
    for index, space in enumerate(sorted(spaces)):
        for anchor in sorted(generated(space) - {0}):
            other = next(a for a in space if a != anchor)
            third = next(b for b in space if b not in (anchor, other, anchor ^ other))
            for pattern, (size, kernel) in enumerate(sorted(exceptions)):
                fixed = tuple(embed(matrix, (anchor, other, third), n) for matrix in kernel)
                h_projection = project(h, fixed)
                if len(direction_basis(h_projection)) > budget - size:
                    continue
                pool = sorted(set(project(squares, fixed)) - {0})
                yield f"pencil-{index}-{anchor}-{pattern}", h_projection, pool, budget - size


def main():
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("catalogue", "pair", "pencil"))
    parser.add_argument("n", type=int, nargs="?", default=6)
    parser.add_argument("budget", type=int, nargs="?", default=16)
    args = parser.parse_args()
    if args.mode == "catalogue":
        check_pair_replacement()
        print("2D pairs checked")
        for size, counts, exceptions in pencil_exceptions():
            print(size, dict(counts), len(exceptions))
        return
    cases = (pair_cases if args.mode == "pair" else pencil_cases)(args.n, args.budget)
    for name, h, pool, budget in cases:
        print(name, len(h), len(pool), budget, 0, *h, *pool)


if __name__ == "__main__":
    main()

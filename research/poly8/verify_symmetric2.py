"""Cross-check rank-two symmetric neighborhoods by direct subset enumeration."""

import argparse
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, product

from verify import coefficient_errors, read_terms


def read_mask(bits):
    return int(bits[::-1], 2)


def outer(vector, n):
    return sum(vector << (n*i) for i in range(n) if (vector >> i) & 1)


def all_subsets(group):
    return [subset for k in range(len(group) + 1) for subset in combinations(group, k)]


def quotient_groups(n, seed):
    pivots = {}

    def project(matrix, coordinates=0):
        for i in sorted(pivots, reverse=True):
            if (matrix >> i) & 1:
                vector, mask = pivots[i]
                matrix ^= vector
                coordinates ^= mask
        return matrix, coordinates

    for i, (left, right, _) in enumerate(seed):
        if left != right:
            raise ValueError("expected a symmetric seed")
        matrix, coordinates = project(outer(read_mask(left), n), 1 << i)
        if not matrix:
            raise ValueError("dependent seed")
        pivots[matrix.bit_length()-1] = (matrix, coordinates)

    groups = defaultdict(list)
    for vector in range(1, 1 << n):
        residue, coordinates = project(outer(vector, n))
        groups[residue].append(coordinates)
    return groups


def kernel(rows, width):
    """Eliminate the quotient coordinates and return the surviving vectors in W."""
    quotient_pivots = {}
    intersection = []
    for row in rows:
        while row >> width:
            i = row.bit_length()-1
            if i in quotient_pivots:
                row ^= quotient_pivots[i]
            else:
                quotient_pivots[i] = row
                break
        else:
            if row:
                intersection.append(row)
    return tuple(sorted(intersection))


def can_remove(generators, labels, budget):
    width = len(generators)
    equations = []
    for i, label in enumerate(labels):
        direction = sum(((row >> i) & 1) << j for j, row in enumerate(generators))
        if direction:
            equations.append((direction, label))
        else:
            budget -= label == 0

    def visit(index, needed, pivots):
        if needed <= 0:
            return True
        if needed > len(equations)-index:
            return False
        direction, label = equations[index]
        while direction:
            i = direction.bit_length()-1
            if i not in pivots:
                pivots[i] = direction, label
                keep = visit(index+1, needed-1, pivots)
                del pivots[i]
                if keep:
                    return True
                break
            row, rhs = pivots[i]
            direction ^= row
            label ^= rhs
        else:
            # A compatible dependent equation can always be counted.
            return visit(index+1, needed-int(label == 0), pivots)
        return visit(index+1, needed, pivots)

    return visit(0, budget, {})


def verify(n, terms):
    if coefficient_errors(n, terms):
        raise ValueError("invalid seed")
    width = len(terms)
    groups = quotient_groups(n, terms)
    labels = [read_mask(output) for _, _, output in terms]
    additional_inside = all_subsets([value for value in groups.pop(0) if value.bit_count() != 1])
    outside = {
        key: all_subsets([value | (key << width) for value in values])
        for key, values in groups.items()
    }
    planes = {tuple(sorted((a, b, a ^ b))) for a, b in combinations(groups, 2)}

    @lru_cache(maxsize=100_000)
    def fit(generators, budget):
        return can_remove(generators, labels, budget)

    tested = 0
    for plane in sorted(planes):
        for selected in product(*(outside.get(key, [()]) for key in plane)):
            if sum(bool(group) for group in selected) < 2:
                continue
            points = tuple(value for group in selected for value in group)
            difference = kernel(points, width)
            for inside in additional_inside:
                tested += 1
                goal = len(points) + len(inside) + 1
                if fit(tuple(sorted((*inside, *difference))), goal):
                    raise RuntimeError(f"improving span in plane {plane}, extra products {goal-1}")
    print(f"n={n} symmetric rank=2 EXCLUDED planes={len(planes)} "
          f"selected_subsets={tested} distinct_checks={fit.cache_info().misses}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("seeds", nargs="+")
    args = parser.parse_args()
    for path in args.seeds:
        verify(*read_terms(path))


if __name__ == "__main__":
    main()

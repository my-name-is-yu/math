"""Independently check the one-dimensional extension exclusion for a verified seed."""

import argparse
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from math import comb

from verify import coefficient_errors, read_terms


def bit_vector(bits):
    return sum((bit == "1") << i for i, bit in enumerate(bits))


def rank_one(left, right, n):
    return sum(right << (n * i) for i in range(n) if left & (1 << i))


def reduce_by_seed(matrix, pivots):
    coordinates = 0
    for position, vector, combination in pivots:
        if matrix & (1 << position):
            matrix ^= vector
            coordinates ^= combination
    return matrix, coordinates


def seed_pivots(n, seed):
    # Least pivots and tracked masks, independently of search.cpp.
    pivots = []
    for index, (left, right, _) in enumerate(seed):
        matrix, coordinates = reduce_by_seed(
            rank_one(bit_vector(left), bit_vector(right), n), pivots
        )
        if not matrix:
            raise ValueError("dependent seed products")
        low_bit = (matrix & -matrix).bit_length() - 1
        pivots.append((low_bit, matrix, coordinates ^ (1 << index)))
        pivots.sort()
    return pivots


def rank_one_cosets(n, seed, symmetric):
    pivots = seed_pivots(n, seed)
    cosets = defaultdict(list)
    vectors = range(1, 1 << n)
    for left in vectors:
        for right in ((left,) if symmetric else vectors):
            residue, coordinates = reduce_by_seed(rank_one(left, right, n), pivots)
            cosets[residue].append(coordinates)
    return cosets


def compatible_constraints(rows, goal):
    """Can a linear map satisfy at least goal weighted constraints d -> h?"""
    if goal <= 0:
        return True
    # Rows with d=0 are either free deletions or forced keeps.
    counts = defaultdict(Counter)
    for direction, label in rows:
        if direction:
            counts[direction][label] += 1
        elif label == 0:
            goal -= 1
    groups = sorted(counts.items(), key=lambda item: -max(item[1].values()))
    upper = [0] * (len(groups) + 1)
    for i in range(len(groups) - 1, -1, -1):
        upper[i] = upper[i+1] + max(groups[i][1].values())

    def solve(i, missing, assigned):
        if missing <= 0:
            return True
        if upper[i] < missing:
            return False
        direction, labels = groups[i]
        label = 0
        while direction:
            pivot = direction.bit_length() - 1
            if pivot not in assigned:
                # A map satisfying any of these labels extends the current assignment.
                for value, weight in labels.most_common():
                    assigned[pivot] = (direction, label ^ value)
                    if solve(i+1, missing-weight, assigned):
                        return True
                    del assigned[pivot]
                return solve(i+1, missing, assigned)
            vector, value = assigned[pivot]
            direction ^= vector
            label ^= value
        return solve(i+1, missing-labels[label], assigned)

    return solve(0, goal, {})


def verify(n, seed, symmetric):
    if coefficient_errors(n, seed):
        raise ValueError("invalid coefficients in seed")
    cosets = rank_one_cosets(n, seed, symmetric)
    extra_inside = sorted(
        coordinates for coordinates in cosets.pop(0) if coordinates.bit_count() != 1
    )
    inside_subsets = [
        subset for k in range(len(extra_inside)+1) for subset in combinations(extra_inside, k)
    ]
    labels = [bit_vector(output) for _, _, output in seed]
    compulsory = sum((label != 0) << i for i, label in enumerate(labels))

    @cache
    def possible(differences, goal):
        rows = [
            (sum(bool(vector & (1 << i)) << j for j, vector in enumerate(differences)), label)
            for i, label in enumerate(labels)
        ]
        return compatible_constraints(rows, goal)

    def check(inside, outside):
        goal = len(inside) + len(outside) + 1
        differences = inside + tuple(point ^ outside[0] for point in outside[1:])
        support = 0
        for vector in differences:
            support |= vector
        if len(seed) - (compulsory & ~support).bit_count() < goal:
            return
        if possible(tuple(sorted(differences)), goal):
            raise RuntimeError(f"exclusion falsified by inside={inside}, outside={outside}")

    for inside in inside_subsets:
        check(inside, ())
    pairs_or_more = 0
    for group in cosets.values():
        for k in range(2, len(group)+1):
            pairs_or_more += comb(len(group), k)
            for outside in combinations(group, k):
                for inside in inside_subsets:
                    check(inside, outside)
    print(f"n={n} mode={'symmetric' if symmetric else 'independent'} EXCLUDED "
          f"extra_inside={len(extra_inside)} outside_subsets={pairs_or_more} "
          f"joint_subsets={len(inside_subsets)*(1+pairs_or_more)} "
          f"compatibility_instances={possible.cache_info().misses}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("seeds", nargs="+")
    parser.add_argument("--symmetric", action="store_true")
    args = parser.parse_args()
    for path in args.seeds:
        n, seed = read_terms(path)
        if args.symmetric and any(left != right for left, right, _ in seed):
            raise ValueError("symmetric mode needs a symmetric seed")
        verify(n, seed, args.symmetric)


if __name__ == "__main__":
    main()

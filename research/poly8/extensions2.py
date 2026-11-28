"""Survey two-dimensional extensions in the quotient by a seed span."""

import argparse
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from math import comb
from pathlib import Path

from verify import coefficient_errors, read_terms
from crt_seed import certificate
from verify_extensions import (
    bit_vector, compatible_constraints, rank_one, rank_one_cosets, reduce_by_seed, seed_pivots,
)


def direction_basis(vectors):
    """Return a canonical basis of binary vectors."""
    basis = {}
    for vector in vectors:
        while vector:
            pivot = vector.bit_length() - 1
            if pivot in basis:
                vector ^= basis[pivot]
            else:
                basis[pivot] = vector
                break
    result = []
    for pivot, vector in sorted(basis.items()):
        for lower in result:
            if (vector >> (lower.bit_length() - 1)) & 1:
                vector ^= lower
        result.append(vector)
    return tuple(result)


def differences(group):
    return tuple(value ^ group[0] for value in group[1:])


def subsets(group, minimum):
    for size in range(minimum, len(group) + 1):
        yield from combinations(group, size)


def direction_rows(generators, labels):
    rows = [0] * len(labels)
    for j, vector in enumerate(generators):
        while vector:
            bit = vector & -vector
            rows[bit.bit_length()-1] |= 1 << j
            vector ^= bit
    return list(zip(rows, labels))


def antisymmetric(matrix, n):
    result = 0
    for i in range(n):
        for j in range(i):
            if ((matrix >> (i*n+j)) ^ (matrix >> (j*n+i))) & 1:
                result |= (1 << (i*n+j)) | (1 << (j*n+i))
    return result


def triangles(groups, n):
    """Yield each complete plane once for a symmetric seed."""
    by_wedge = defaultdict(list)
    for key in groups:
        by_wedge[antisymmetric(key, n)].append(key)

    for a, b in combinations(sorted(by_wedge.pop(0, [])), 2):
        c = a ^ b
        if c > b and c in groups:
            yield a, b, c

    by_line = defaultdict(list)
    for wedge, keys in by_wedge.items():
        # Two equal nonzero wedges have a zero-wedge sum.
        for a, b in combinations(keys, 2):
            if (c := a ^ b) in groups:
                yield a, b, c

        row_vectors = {(wedge >> (i*n)) & ((1 << n)-1) for i in range(n)} - {0}
        x, y, *_ = row_vectors
        for line in (x, y, x ^ y):
            by_line[line].append(wedge)

    # Nonzero, distinct rank-two alternating matrices can sum to another
    # rank-two matrix only if their row planes intersect in a line.
    for wedges in by_line.values():
        for x, y in combinations(sorted(wedges), 2):
            z = x ^ y
            if z <= y or z not in by_wedge:
                continue
            for a in by_wedge[x]:
                for b in by_wedge[y]:
                    if (c := a ^ b) in groups:
                        yield a, b, c


def normalized_group(group):
    return min((tuple(sorted(point ^ anchor for point in group)), anchor) for anchor in group)


class Improvement(Exception):
    def __init__(self, factors):
        super().__init__("improving span")
        self.factors = factors


class Survey:
    def __init__(self, n, seed, symmetric, catalog=None):
        if coefficient_errors(n, seed):
            raise ValueError("invalid coefficients in seed")
        if symmetric and any(left != right for left, right, _ in seed):
            raise ValueError("symmetric mode needs a symmetric seed")
        self.n = n
        self.terms = seed
        self.symmetric = symmetric
        self.symmetric_seed = all(left == right for left, right, _ in seed)
        if catalog is None:
            self.groups = rank_one_cosets(n, seed, symmetric)
        else:
            pivots = seed_pivots(n, seed)
            self.groups = defaultdict(list)
            factors = {tuple(map(bit_vector, row[:2])) for row in (*seed, *catalog)}
            for left, right in sorted(factors):
                if symmetric and left != right:
                    continue
                key, point = reduce_by_seed(rank_one(left, right, n), pivots)
                if left and right:
                    self.groups[key].append(point)
        extra = [p for p in self.groups.pop(0) if p.bit_count() != 1]
        self.inside = tuple(subsets(extra, 0))
        self.labels = tuple(bit_vector(output) for _, _, output in seed)
        self.kernel = {
            key: direction_basis(differences(group)) for key, group in self.groups.items()
        }
        self.counts = Counter()
        self.profiles = {key: normalized_group(group) for key, group in self.groups.items()}
        self.possible = lru_cache(maxsize=200_000)(self.possible)

    def possible(self, generators, goal):
        return compatible_constraints(direction_rows(generators, self.labels), goal)

    def candidate(self, generators, minimum, multiplicity=1):
        self.counts[f"active{minimum}"] += multiplicity
        canonical = direction_basis(generators)
        for inside in self.inside:
            full = direction_basis((*canonical, *inside)) if inside else canonical
            if self.possible(full, minimum + len(inside) + 1):
                self.counts[f"pass{minimum}"] += multiplicity
                return True
        return False

    def witness(self, keys, selected, inside, generators, goal):
        rows = direction_rows(generators, self.labels)
        removed = list(range(len(rows)))
        # Keep dropping coordinate constraints while a subset of size goal still exists.
        for i in range(len(rows)):
            if len(removed) == goal:
                break
            rest = [j for j in removed if j != i]
            if compatible_constraints([rows[j] for j in rest], goal):
                removed = rest
        if len(removed) != goal:
            raise RuntimeError("could not recover a compatible deletion set")
        kept = [(bit_vector(left), bit_vector(right)) for i, (left, right, _) in
                enumerate(self.terms) if i not in removed]
        added = {(0, point) for point in inside}
        added.update((key, point) for key, group in zip(keys, selected) for point in group)
        pivots = seed_pivots(self.n, self.terms)
        vectors = range(1, 1 << self.n)
        for left in vectors:
            for right in ((left,) if self.symmetric else vectors):
                entry = reduce_by_seed(rank_one(left, right, self.n), pivots)
                if entry in added:
                    added.remove(entry)
                    kept.append((left, right))
        if added:
            raise RuntimeError("could not recover selected rank-one matrices")
        raise Improvement(kept)

    def exact(self, keys, triple, limit):
        groups = tuple(self.groups[key] for key in keys)
        minimum = 1 if triple else 2
        initial = tuple(subsets(group, minimum) for group in groups)
        for selected in product(*initial):
            if limit and self.counts["exact_subsets"] >= limit:
                self.counts["exact_prefix"] = 1
                return
            self.counts["exact_subsets"] += 1
            generators = tuple(value for group in selected for value in differences(group))
            if triple:
                generators += (selected[0][0] ^ selected[1][0] ^ selected[2][0],)
            canonical = direction_basis(generators)
            cost = sum(map(len, selected))
            for inside in self.inside:
                full = direction_basis((*canonical, *inside)) if inside else canonical
                goal = cost + len(inside) + 1
                if self.possible(full, goal):
                    self.witness(keys, selected, inside, full, goal)

    def take_two(self, multi, pair_limit, verify, exact_limit):
        if pair_limit:
            for i, (a, b) in enumerate(combinations(multi, 2)):
                if i >= pair_limit:
                    self.counts["two_class_prefix"] = 1
                    break
                self.counts["two_class_pairs_visited"] += 1
                if self.candidate((*self.kernel[a], *self.kernel[b]), 4) and verify:
                    self.exact((a, b), False, exact_limit)
            return
        profiles = defaultdict(list)
        for key in multi:
            profiles[self.profiles[key][0]].append(key)
        self.counts["multi_profiles"] = len(profiles)
        profile_items = list(profiles.values())
        for i, left in enumerate(profile_items):
            for right in profile_items[i:]:
                if left is right and len(right) < 2:
                    continue
                a = left[0]
                if left is right:
                    b, count = right[1], comb(len(left), 2)
                else:
                    b, count = right[0], len(left)*len(right)
                if self.candidate((*self.kernel[a], *self.kernel[b]), 4, count) and verify:
                    self.exact((a, b), False, exact_limit)
        self.counts["two_class_pairs_visited"] = comb(len(multi), 2)

    def brute_triangles(self, keys, pair_limit):
        for i, (a, b) in enumerate(combinations(keys, 2)):
            if pair_limit and i >= pair_limit:
                self.counts["three_class_prefix"] = 1
                break
            self.counts["triangle_pairs_visited"] += 1
            c = a ^ b
            if c > b and c in self.groups:
                yield a, b, c

    def run(self, pair_limit, verify, exact_limit, brute):
        if len(self.terms) - 1 < 2*self.n - 1 + 2:
            self.counts["dimension_reject"] = 1
            return
        keys = sorted(self.groups)
        multi = [key for key in keys if self.kernel[key]]
        self.take_two(multi, pair_limit, verify, exact_limit)
        self.counts["triangle_pair_space"] = comb(len(keys), 2)
        self.counts["classes"] = len(keys)
        self.counts["multis"] = len(multi)

        @lru_cache(maxsize=100_000)
        def test_three(a, b, c, offset):
            return direction_basis((*a, *b, *c, offset))

        use_brute = pair_limit or brute or not self.symmetric_seed
        triples = (self.brute_triangles(keys, pair_limit) if use_brute
                   else triangles(self.groups, self.n))
        done = set()
        for a, b, c in triples:
            shapes = tuple(sorted(self.profiles[key][0] for key in (a, b, c)))
            anchor = self.profiles[a][1] ^ self.profiles[b][1] ^ self.profiles[c][1]
            canonical = test_three(*shapes, anchor)
            if self.candidate(canonical, 3) and verify:
                profile = shapes, anchor
                if profile not in done:
                    self.exact((a, b, c), True, exact_limit)
                    if not self.counts["exact_prefix"]:
                        done.add(profile)
        if not self.counts["three_class_prefix"]:
            self.counts["spanned_planes"] = comb(len(keys), 2) - 2*self.counts["active3"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("seeds", nargs="+")
    parser.add_argument("--independent", action="store_true")
    parser.add_argument("--pair-limit", type=int, default=0,
                        help="cap pairs visited in each pass, in quotient coordinate order")
    parser.add_argument("--brute", action="store_true", help="cross-check triangle enumeration by all class pairs")
    parser.add_argument("--exact", action="store_true",
                        help="test subsets in scenarios that pass the necessary condition")
    parser.add_argument("--exact-limit", type=int, default=0, help="cap exact subsets per seed")
    parser.add_argument("--catalog", type=Path, help="restrict product candidates to seed and this certificate")
    parser.add_argument("--output", type=Path, help="write an improving certificate for a single seed")
    args = parser.parse_args()
    if args.pair_limit < 0 or args.exact_limit < 0:
        parser.error("limits must be nonnegative")
    if args.output and (len(args.seeds) != 1 or not args.exact):
        parser.error("--output needs one seed and --exact")
    for path in args.seeds:
        n, terms = read_terms(path)
        catalog = None
        if args.catalog:
            catalog_n, catalog = read_terms(args.catalog)
            if catalog_n != n or coefficient_errors(n, catalog):
                parser.error("catalog must be a verified scheme of the same input size")
        survey = Survey(n, terms, not args.independent, catalog)
        if catalog is not None:
            survey.counts["restricted_catalog"] = 1
        try:
            survey.run(args.pair_limit, args.exact, args.exact_limit, args.brute)
        except Improvement as found:
            rows = list(certificate(n, found.factors))
            if len(rows)-1 >= len(terms):
                raise RuntimeError("improving certificate exceeds the budget")
            if args.output:
                args.output.write_text("\n".join(rows) + "\n")
                print(f"{path}: FOUND {len(rows)-1} products in {args.output}")
            else:
                print(*rows, sep="\n")
            return
        print(path, "independent" if args.independent else "symmetric",
              " ".join(f"{key}={value}" for key, value in sorted(survey.counts.items())), flush=True)


if __name__ == "__main__":
    main()

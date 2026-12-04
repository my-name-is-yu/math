"""Check signed exact cover, XSAT, and efficient domination via chooser tables."""

from fractions import Fraction
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, product
from math import prod
from pathlib import Path
from random import Random

spec = spec_from_file_location("scope", Path(__file__).with_name("explore3-scope.py"))
scope = module_from_spec(spec)
spec.loader.exec_module(scope)


def choose_weighted(tables, weights):
    """Charge each Boolean variable to its first table, including free variables."""
    unseen = set(range(len(weights)))
    weighted = []
    for variables, entries in tables:
        charged = [index for index, var in enumerate(variables) if var in unseen]
        unseen.difference_update(variables)
        weighted.append((
            variables,
            [(entry, prod(weights[variables[i]][entry[i]] for i in charged))
             for entry in entries],
        ))
    return weighted, prod(sum(weights[var]) for var in unseen)


def solve_tables(tables, weights, plans):
    tables, free = choose_weighted(tables, weights)
    if not free or any(not options for _, options in tables):
        return 0
    groups = []
    for variables, options in tables:
        options = list(options)
        if len(options) % 2 and len(options) >= 3:
            groups.append([(variables, options[:3])] + [
                (variables, options[start:start + 2]) for start in range(3, len(options), 2)
            ])
        else:
            groups.append([
                (variables, options[start:start + 2]) for start in range(0, len(options), 2)
            ])
    total = 0
    for selection in product(*groups):
        ternary = sum(len(options) == 3 for _, options in selection)
        for coefficient, vectors in scope.codes.restrictions(ternary, plans):
            vectors = iter(vectors)
            pairs = []
            for variables, options in selection:
                if len(options) == 3:
                    options = [
                        (word, weight * local) for (word, weight), local
                        in zip(options, next(vectors)) if local
                    ]
                elif len(options) == 1:
                    options = options + [(options[0][0], 0)]
                pairs.append((variables, options))
            total += coefficient * scope.binary(pairs)
    return free * total


def unit_table(variables):
    return variables, [
        tuple(int(i == chosen) for i in range(len(variables)))
        for chosen in range(len(variables))
    ]


def disjoint_stars(stars):
    used_sets = set()
    anchors = []
    for index, star in sorted(enumerate(stars), key=lambda entry: (len(entry[1]), entry[0])):
        if not used_sets.intersection(star):
            anchors.append(index)
            used_sets.update(star)
    return anchors


def independent_equations(stars, n, priority):
    """Retain a rational basis of augmented [incidence | 1] equations."""
    pivots = {}
    keep = []
    for index in priority:
        row = [Fraction(0)] * n + [Fraction(1)]
        for var in stars[index]:
            row[var] = Fraction(1)
        for pivot, basis in sorted(pivots.items()):
            factor = row[pivot]
            if factor:
                row = [value - factor * base for value, base in zip(row, basis)]
        pivot = next((j for j, value in enumerate(row) if value), None)
        if pivot is not None:
            pivots[pivot] = [value / row[pivot] for value in row]
            keep.append(index)
    return keep


def cover_tables(ground_size, sets, anchored, reduce):
    stars = [
        tuple(index for index, members in enumerate(sets) if element in members)
        for element in range(ground_size)
    ]
    anchors = disjoint_stars(stars) if anchored else []
    remainder = sorted(set(range(ground_size)) - set(anchors), key=lambda i: len(stars[i]))
    order = anchors + remainder
    if reduce:
        order = independent_equations(stars, len(sets), order)
    return [unit_table(stars[i]) for i in order]


def xsat_table(clause):
    """A literal is (variable, desired value); exactly one occurrence is true."""
    variables = tuple(dict.fromkeys(var for var, _ in clause))
    entries = []
    for chosen in range(len(clause)):
        assignment = {}
        for index, (var, desired) in enumerate(clause):
            value = desired ^ (index != chosen)
            if assignment.setdefault(var, value) != value:
                break
        else:
            entries.append(tuple(assignment[var] for var in variables))
    return variables, entries


def domination_tables(n, edges):
    neighbors = [{i} for i in range(n)]
    for u, v in edges:
        neighbors[u].add(v)
        neighbors[v].add(u)
    return [unit_table(tuple(sorted(neighborhood))) for neighborhood in neighbors]


def binary_brute(weights, valid):
    return sum(
        prod(weights[i][bit] for i, bit in enumerate(bits))
        for bits in product((0, 1), repeat=len(weights)) if valid(bits)
    )


def cover_brute(ground_size, sets, weights):
    return binary_brute(weights, lambda bits: all(
        sum(bits[i] for i, members in enumerate(sets) if e in members) == 1
        for e in range(ground_size)
    ))


def xsat_brute(clauses, weights):
    return binary_brute(weights, lambda bits: all(
        sum(bits[var] == desired for var, desired in clause) == 1 for clause in clauses
    ))


def domination_brute(n, edges, weights):
    def valid(bits):
        counts = list(bits)
        for u, v in edges:
            counts[u] += bits[v]
            counts[v] += bits[u]
        return all(count == 1 for count in counts)
    return binary_brute(weights, valid)


def signed_weights(n):
    return [(Fraction(2 - i, i + 1), Fraction(i - 3, 2)) for i in range(n)]


def main():
    _, plans = scope.codes.plans(6)
    weights = [(1, 1)] * 3
    sets = [{0, 1}, {0}, {1}]
    assert disjoint_stars([(0, 1), (0, 2)]) == [0]
    assert solve_tables([unit_table((0, 1))], weights, plans) == 4
    assert solve_tables(cover_tables(2, sets, True, True), weights, plans) == 2
    # The third coefficient row is a sum of the first two. Its RHS is not.
    assert independent_equations([(0,), (1,), (0, 1)], 2, range(3)) == [0, 1, 2]
    assert solve_tables(cover_tables(3, [{0, 2}, {1, 2}], True, True), weights[:2], plans) == 0

    covers = clauses_count = graphs = 0
    for m, n in product(range(4), repeat=2):
        weights = signed_weights(n)
        choices = [frozenset(i for i in range(m) if mask >> i & 1) for mask in range(1 << m)]
        for sets in product(choices, repeat=n):
            expected = cover_brute(m, sets, weights)
            for anchored, reduce in product((False, True), repeat=2):
                assert solve_tables(cover_tables(m, sets, anchored, reduce), weights, plans) == expected
            covers += 1

    weights = signed_weights(2)
    literals = list(product(range(2), (0, 1)))
    clause_choices = [()] + [c for width in range(1, 4) for c in product(literals, repeat=width)]
    for clauses in product(clause_choices, repeat=2):
        expected = xsat_brute(clauses, weights)
        assert solve_tables([xsat_table(c) for c in clauses], weights, plans) == expected
        clauses_count += 1

    for n in range(6):
        weights = signed_weights(n)
        possible = list(combinations(range(n), 2))
        for mask in range(1 << len(possible)):
            edges = [edge for i, edge in enumerate(possible) if mask >> i & 1]
            assert solve_tables(domination_tables(n, edges), weights, plans) == (
                domination_brute(n, edges, weights)
            )
            graphs += 1

    rng = Random(412)
    for _ in range(60):
        m, n = rng.randrange(1, 7), rng.randrange(1, 8)
        sets = [frozenset(i for i in range(m) if rng.random() < 0.4) for _ in range(n)]
        weights = signed_weights(n)
        assert solve_tables(cover_tables(m, sets, True, True), weights, plans) == (
            cover_brute(m, sets, weights)
        )
    print(f"Verified {covers} exhaustive cover instances (four reductions each),")
    print(f"{clauses_count} exhaustive XSAT instances, {graphs} exhaustive graphs,")
    print("and 60 larger random signed weighted covers.")


if __name__ == "__main__":
    main()

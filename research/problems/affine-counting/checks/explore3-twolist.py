"""Verify weighted two-list matching counts and a signed ternary expansion."""

from collections import deque
from fractions import Fraction
from itertools import product
from math import prod
from random import Random


def orientation_constraints(rows, dimension):
    """Yield (row, other, parity) with other=None for a pinned row."""
    edges = [tuple(choice[0][dimension] for choice in row) for row in rows]
    incident = [[] for _ in rows]
    for edge, (first, second) in enumerate(edges):
        incident[first].append(edge)
        incident[second].append(edge)

    degrees = [len(row) for row in incident]
    queue = deque(vertex for vertex, degree in enumerate(degrees) if degree == 1)
    active = [True] * len(edges)
    filled = [False] * len(rows)
    while queue:
        vertex = queue.popleft()
        if degrees[vertex] != 1:
            continue
        edge = next(edge for edge in incident[vertex] if active[edge])
        first, second = edges[edge]
        choice = int(vertex == second)
        yield edge, None, choice
        filled[vertex] = True
        active[edge] = False
        for endpoint in (first, second):
            degrees[endpoint] -= 1
            if degrees[endpoint] == 1:
                queue.append(endpoint)

    for vertex, degree in enumerate(degrees):
        if degree == 0:
            if not filled[vertex]:
                raise ValueError("tree component")
        elif degree != 2:
            raise ValueError("component with excess edges")
        else:
            edge, other = [edge for edge in incident[vertex] if active[edge]]
            if edge != other:
                select = int(vertex == edges[edge][1])
                other_select = int(vertex == edges[other][1])
                # Exactly one row selects this vertex.
                yield edge, other, 1 ^ select ^ other_select


def two_list_count(rows):
    """Count choice vectors times their product weights."""
    if not rows:
        return 1
    n = len(rows)
    # Use an extra variable pinned to 0 to express unary equations.
    adjacency = [[] for _ in range(n + 1)]
    try:
        for dimension in range(len(rows[0][0][0])):
            for row, other, parity in orientation_constraints(rows, dimension):
                other = n if other is None else other
                adjacency[row].append((other, parity))
                adjacency[other].append((row, parity))
    except ValueError:
        return 0

    relative = [None] * (n + 1)
    total = 1
    for root in [n, *range(n)]:
        if relative[root] is not None:
            continue
        relative[root] = 0
        stack = [root]
        weight = [1, 1]
        while stack:
            row = stack.pop()
            if row != n:
                for bit in (0, 1):
                    weight[bit] *= rows[row][relative[row] ^ bit][1]
            for other, parity in adjacency[row]:
                expected = relative[row] ^ parity
                if relative[other] is None:
                    relative[other] = expected
                    stack.append(other)
                elif relative[other] != expected:
                    return 0
        total *= weight[0] if root == n else sum(weight)
    return total


def brute_count(rows):
    total = 0
    for selected in product(*rows):
        if all(len(set(column)) == len(rows) for column in zip(*(point for point, _ in selected))):
            total += prod(weight for _, weight in selected)
    return total


EVEN_WORDS = [(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)]
VECTORS = ((2, 0, 1), (0, 2, 1))
DIFFERENCE = (1, -1, 0)
BLOCK_TERMS = [
    (tuple(VECTORS[bit] for bit in word), Fraction(1, 4)) for word in EVEN_WORDS
] + [((DIFFERENCE,) * 3, -1)]


def expanded_ternary_count(rows):
    assert len(rows) % 3 == 0 and all(len(row) == 3 for row in rows)
    total = 0
    for terms in product(BLOCK_TERMS, repeat=len(rows) // 3):
        vectors = [vector for block, _ in terms for vector in block]
        restricted = [
            [(point, weight * coefficient) for (point, weight), coefficient in zip(row, vector)
             if coefficient]
            for row, vector in zip(rows, vectors)
        ]
        total += prod(scalar for _, scalar in terms) * two_list_count(restricted)
    return total


def random_rows(n, dimensions, choices, rng, planted):
    def weight():
        return Fraction(rng.randrange(-2, 4), rng.randrange(1, 4))

    permutations = [rng.sample(range(n), n) for _ in range(dimensions)]
    rows = [
        [(tuple(rng.randrange(n) for _ in range(dimensions)), weight()) for _ in range(choices)]
        for _ in range(n)
    ]
    if planted:
        for row, point in zip(rows, zip(*permutations)):
            row[rng.randrange(choices)] = (point, weight() or 1)
    return rows


def main():
    for positions in product(range(3), repeat=3):
        value = sum(
            scalar * prod(vector[position] for vector, position in zip(block, positions))
            for block, scalar in BLOCK_TERMS
        )
        assert value == 1

    explicit = [
        ([(((0,), 2), ((0,), -3))], -1),
        ([(((0,), 2), ((1,), 3)), (((0,), 5), ((1,), 7))], 29),
        ([(((0,), 2), ((0,), 3)), (((0,), 5), ((1,), 7))], 35),
        ([(((0,), 2), ((0,), 3)), (((0,), 5), ((0,), 7))], 0),
        ([(((0, 0), 2), ((1, 0), 3)), (((0, 0), 5), ((1, 1), 7))], 14),
        ([(((0, 0), 2), ((1, 0), 3)), (((0, 1), 5), ((1, 1), 7))], 29),
        ([(((0, 0), 2), ((1, 1), 3)), (((0, 1), 5), ((1, 0), 7))], 0),
    ]
    for rows, expected in explicit:
        assert two_list_count(rows) == brute_count(rows) == expected

    rng = Random(304)
    oracle_cases = 0
    for n, dimensions, planted in product(range(1, 10), range(1, 5), (False, True)):
        for _ in range(12):
            rows = random_rows(n, dimensions, 2, rng, planted)
            assert two_list_count(rows) == brute_count(rows), rows
            oracle_cases += 1

    ternary_cases = 0
    for n, dimensions, planted in product((3, 6, 9), range(1, 5), (False, True)):
        for _ in range(8):
            rows = random_rows(n, dimensions, 3, rng, planted)
            assert expanded_ternary_count(rows) == brute_count(rows), rows
            ternary_cases += 1
    print(f"Verified 7 explicit cases, {oracle_cases} two-list cases,")
    print(f"all 27 ternary tensor entries, and {ternary_cases} signed weighted expansions.")


if __name__ == "__main__":
    main()

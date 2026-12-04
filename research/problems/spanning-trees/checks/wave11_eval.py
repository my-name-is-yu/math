"""Exact GF(256) weighted undirected Hamiltonian-cycle evaluation."""

from functools import lru_cache
from itertools import combinations, permutations
from random import Random


@lru_cache(maxsize=None)
def mul(a, b):
    result = 0
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
        if a & 256:
            a ^= 0x11B
    return result


@lru_cache(maxsize=None)
def inv(a):
    result = 1
    for _ in range(7):
        a = mul(a, a)
        result = mul(result, a)
    return result


def trim(p):
    while p and p[-1] == 0:
        p.pop()
    return p


def product(p, q):
    if not p or not q:
        return []
    result = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            result[i + j] ^= mul(a, b)
    return trim(result)


def add(p, q):
    result = p[:] + [0] * max(0, len(q) - len(p))
    for i, b in enumerate(q):
        result[i] ^= b
    return trim(result)


def exact_quotient(p, q):
    remainder = p[:]
    quotient = [0] * max(0, len(p) - len(q) + 1)
    leading_inverse = inv(q[-1])
    while remainder and len(remainder) >= len(q):
        shift = len(remainder) - len(q)
        coefficient = mul(remainder[-1], leading_inverse)
        quotient[shift] = coefficient
        for i, b in enumerate(q):
            remainder[shift + i] ^= mul(coefficient, b)
        trim(remainder)
    assert not remainder
    return trim(quotient)


def determinant(matrix):
    """Bareiss elimination over GF(256)[t]."""
    size = len(matrix)
    previous = [1]
    for k in range(size - 1):
        pivot_row = next((row for row in range(k, size) if matrix[row][k]), None)
        if pivot_row is None:
            return []
        matrix[k], matrix[pivot_row] = matrix[pivot_row], matrix[k]
        pivot = matrix[k][k]
        for i in range(k + 1, size):
            for j in range(k + 1, size):
                numerator = add(product(pivot, matrix[i][j]),
                                product(matrix[i][k], matrix[k][j]))
                matrix[i][j] = exact_quotient(numerator, previous)
            matrix[i][k] = []
        previous = pivot
    return matrix[-1][-1]


def held_karp(weights, root):
    vertices = [i for i in range(len(weights)) if i != root]
    full = (1 << len(vertices)) - 1
    total = 0
    for first, vertex in enumerate(vertices):
        paths = [[0] * len(vertices) for _ in range(full + 1)]
        paths[1 << first][first] = weights[root][vertex]
        for mask in range(1 << first, full + 1):
            if not mask & (1 << first):
                continue
            for i, a in enumerate(vertices):
                value = paths[mask][i]
                if value:
                    for j, b in enumerate(vertices):
                        if not mask & (1 << j):
                            paths[mask | (1 << j)][j] ^= mul(value, weights[a][b])
        for last in range(first + 1, len(vertices)):
            total ^= mul(paths[full][last], weights[vertices[last]][root])
    return total


def walk_entries(weights, cover, outside, first, last, degree):
    """An entry's t^d coefficient sums walks with d internal cover vertices."""
    size = len(outside)
    matrix = [[[0] * (degree + 1) for _ in outside] for _ in outside]
    for i, source in enumerate(outside):
        state = [weights[source][a] if i or a == first else 0 for a in cover]
        for length in range(1, degree + 1):
            for j, target in enumerate(outside):
                if i == j:
                    continue
                coefficient = 0
                for a, value in zip(cover, state):
                    if j or a == last:
                        coefficient ^= mul(value, weights[a][target])
                matrix[i][j][length] = coefficient
            if length < degree:
                following = [0] * len(cover)
                for a, value in zip(cover, state):
                    if value:
                        for k, b in enumerate(cover):
                            following[k] ^= mul(value, weights[a][b])
                state = following
    return [[trim(entry) for entry in row] for row in matrix]


def evaluate(weights, cover_size):
    """Sum each undirected Hamiltonian cycle's weight once.

    The cover occupies the first cover_size indices. The input is a symmetric
    zero-diagonal GF(256) matrix, with a zero outside-by-outside block.
    """
    n = len(weights)
    outside = tuple(range(cover_size, n))
    if n < 3 or len(outside) > cover_size:
        return 0
    if len(outside) <= 1:
        return held_karp(weights, outside[0] if outside else 0)
    total = 0
    neighbors = [a for a in range(cover_size) if weights[outside[0]][a]]
    for first, last in combinations(neighbors, 2):
        fixed = (1 << first) | (1 << last)
        for mask in range(1 << cover_size):
            if mask & fixed != fixed:
                continue
            cover = tuple(a for a in range(cover_size) if mask & (1 << a))
            matrix = walk_entries(weights, cover, outside, first, last, cover_size)
            polynomial = determinant(matrix)
            if len(polynomial) > cover_size:
                total ^= polynomial[cover_size]
    return total


def brute(weights):
    total = 0
    for path in permutations(range(1, len(weights))):
        if len(path) < 2 or path[0] >= path[-1]:
            continue
        cycle = (0,) + path + (0,)
        value = 1
        for a, b in zip(cycle, cycle[1:]):
            value = mul(value, weights[a][b])
        total ^= value
    return total


def low_rank_instance(rng, cover_size, outside_size, rank):
    """Unplanted random symmetric input with crossing-block rank at most rank."""
    n = cover_size + outside_size
    weights = [[0] * n for _ in range(n)]
    left = [[rng.randrange(256) for _ in range(rank)] for _ in range(cover_size)]
    right = [[rng.randrange(256) for _ in range(rank)] for _ in range(outside_size)]
    for a, b in combinations(range(n), 2):
        if b < cover_size:
            weight = rng.randrange(256) if rng.random() < 0.65 else 0
        elif a < cover_size:
            weight = 0
            for x, y in zip(left[a], right[b - cover_size]):
                weight ^= mul(x, y)
        else:
            weight = 0
        weights[a][b] = weights[b][a] = weight
    return weights


def main():
    rng = Random(11042)
    checked = nonzero = 0
    for cover_size in range(2, 7):
        for outside_size in range(min(cover_size + 1, 9 - cover_size)):
            for rank in (1, 2, 3):
                for _ in range(2):
                    weights = low_rank_instance(rng, cover_size, outside_size, rank)
                    expected = brute(weights)
                    actual = evaluate(weights, cover_size)
                    assert actual == expected, (cover_size, outside_size, rank, actual, expected)
                    checked += 1
                    nonzero += expected != 0
    print(f"{checked} unplanted cases matched brute force, {nonzero} nonzero evaluations")


if __name__ == "__main__":
    main()

"""Exact finite-field checks for Hamiltonian sums under principal pivots."""

from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from random import Random


def multiply(x, y, q):
    result = 0
    while y:
        if y & 1:
            result ^= x
        y >>= 1
        x <<= 1
        if x & q:
            x ^= q | 3  # x^4 + x + 1 in GF(16); x + 1 in GF(2).
    return result


@lru_cache(None)
def arithmetic(q):
    table = tuple(tuple(multiply(x, y, q) for y in range(q)) for x in range(q))
    inverses = (0,) + tuple(row.index(1) for row in table[1:])
    return table, inverses


def pivot(matrix, selection, q):
    """Apply Gauss–Jordan to the selected rows of [W | I]."""
    n = len(matrix)
    rows = [list(row) + [int(i == j) for j in range(n)] for i, row in enumerate(matrix)]
    times, inverse = arithmetic(q)
    determinant = 1
    for offset, i in enumerate(selection):
        source = next((j for j in selection[offset:] if rows[j][i]), None)
        if source is None:
            return 0, None
        rows[i], rows[source] = rows[source], rows[i]
        scale = rows[i][i]
        determinant = times[determinant][scale]
        rows[i] = [times[inverse[scale]][x] for x in rows[i]]
        for j in range(n):
            if j != i and rows[j][i]:
                factor = rows[j][i]
                rows[j] = [x ^ times[factor][y] for x, y in zip(rows[j], rows[i])]
    selected = set(selection)
    transformed = [
        tuple(row[j + n] if j in selected else row[j] for j in range(n))
        for row in rows
    ]
    assert all(transformed[i][j] == transformed[j][i] for i in range(n) for j in range(n))
    return determinant, transformed


@lru_cache(None)
def cycle_edges(n):
    cycles = []
    for walk in permutations(range(1, n)):
        if walk[0] < walk[-1]:
            route = (0,) + walk + (0,)
            cycles.append(tuple(zip(route, route[1:])))
    return cycles


def hamiltonian(matrix, q):
    times, _ = arithmetic(q)
    value = 0
    for cycle in cycle_edges(len(matrix)):
        weight = 1
        for i, j in cycle:
            weight = times[weight][matrix[i][j]]
        value ^= weight
    return value


def matrices(n, q, rng, count, alternating):
    entries = [(i, j) for i in range(n) for j in range(i + alternating, n)]
    if q == 2 and n <= 4:
        samples = product(range(q), repeat=len(entries))
    else:
        samples = (tuple(rng.randrange(q) for _ in entries) for _ in range(count))
    for sample in samples:
        matrix = [[0] * n for _ in range(n)]
        for (i, j), value in zip(entries, sample):
            matrix[i][j] = matrix[j][i] = value
        yield matrix


def run(q, n, alternating, rng):
    times, inverses = arithmetic(q)
    supports = [indices for k in range(1, n + 1) for indices in combinations(range(n), k)]
    stats = Counter(attempted=0, invertible=0, nonzero_before=0, mismatches=0)
    exponents = set(range(q - 1))
    witness = None
    for matrix in matrices(n, q, rng, 30, alternating):
        before = hamiltonian(matrix, q)
        for selection in supports:
            determinant, transformed = pivot(matrix, selection, q)
            stats["attempted"] += 1
            if not determinant:
                continue
            stats["invertible"] += 1
            after = hamiltonian(transformed, q)
            stats["nonzero_before"] += bool(before)
            scaled = times[times[before][inverses[determinant]]][inverses[determinant]]
            if scaled != after:
                stats["mismatches"] += 1
                if witness is None:
                    witness = (matrix, selection, determinant, before, after)
            if len(selection) == 1 and n in (3, 4):
                correction = 1
                center = selection[0]
                for j in range(n):
                    if j != center:
                        weight = matrix[center][j]
                        correction = times[times[correction][weight]][weight]
                for _ in range(n):
                    correction = times[correction][inverses[determinant]]
                assert after == scaled ^ correction
            power = 1
            for exponent in range(q - 1):
                if times[before][power] != after:
                    exponents.discard(exponent)
                power = times[power][determinant]
    assert n < 5 or stats["mismatches"] == 0
    print(q, n, alternating, dict(stats), "exponents", sorted(exponents))
    if witness:
        print("  counterexample (matrix, support, determinant, H, H_after):", witness)


if __name__ == "__main__":
    random = Random(1101)
    for order in (2, 16):
        for size in range(3, 8):
            for alternating_input in (False, True):
                run(order, size, alternating_input, random)

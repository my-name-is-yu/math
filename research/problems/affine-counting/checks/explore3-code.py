"""Exact ternary-to-binary restrictions by averages over binary linear codes.

A signed average cancels characters outside the dual code. Each surviving
nonempty character forces its support to a binary list and recurses only on
the other rows. R[j] counts the resulting oracle calls, including repeats.
"""
from fractions import Fraction
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from math import comb, prod
from pathlib import Path
from random import Random

spec = spec_from_file_location("two", Path(__file__).with_name("explore3-twolist.py"))
two = module_from_spec(spec)
spec.loader.exec_module(two)
V = ((2, 0, 1), (0, 2, 1))
D = (1, -1, 0)


def choose_columns(n, k, costs):
    # layers[s][y] counts s-subsets of the columns already chosen with XOR y.
    width = 1 << k
    layers = [[1] + [0] * (width - 1)]
    cols = []
    for _ in range(n):
        penalty = [sum(row[y] * costs[n - s - 1] for s, row in enumerate(layers))
                   for y in range(width)]
        col = min(range(width), key=penalty.__getitem__)
        cols.append(col)
        layers.append([0] * width)
        for s in reversed(range(1, len(layers))):
            for y, ways in enumerate(layers[s - 1]):
                layers[s][y ^ col] += ways
    cost = width + sum(layers[s][0] * costs[n - s] for s in range(1, n + 1))
    return cols, cost


def dual_words(cols):
    pivots = {}
    kernel = []
    for i, col in enumerate(cols):
        relation = 1 << i
        while col and col.bit_length() in pivots:
            mask, other = pivots[col.bit_length()]
            col ^= mask
            relation ^= other
        if col:
            pivots[col.bit_length()] = col, relation
        else:
            kernel.append(relation)
    for a in range(1, 1 << len(kernel)):
        s = 0
        for i, row in enumerate(kernel):
            if a >> i & 1:
                s ^= row
        yield s


def plans(maxn):
    costs = [1]
    dictionary = {}
    for n in range(1, maxn + 1):
        residual = sum(comb(n, s) * costs[n - s] for s in range(1, n + 1))
        # Try both sides of the optimum in the average bound and two neighbors.
        center = min(range(n + 1), key=lambda k: Fraction(1 << k) + Fraction(residual, 1 << k))
        candidates = []
        for k in range(max(0, center - 2), min(n, center + 2) + 1):
            cols, cost = choose_columns(n, k, costs)
            candidates.append((cost, k, cols))
        cost, k, cols = min(candidates)
        assert cost == (1 << k) + sum(costs[n - s.bit_count()] for s in dual_words(cols))
        costs.append(cost)
        dictionary[n] = k, cols
    return costs, dictionary


def restrictions(n, dictionary):
    if not n:
        yield 1, []
        return
    k, cols = dictionary[n]
    for a in range(1 << k):
        yield Fraction(1, 1 << k), [V[(a & c).bit_count() % 2] for c in cols]
    for word in dual_words(cols):
        active = n - word.bit_count()
        for weight, tail in restrictions(active, dictionary):
            tail = iter(tail)
            yield -weight, [D if word >> i & 1 else next(tail) for i in range(n)]


def main():
    costs, dictionary = plans(14)
    print("terms n=0..14", costs)
    checks = 0
    for n in range(1, 7):
        terms = list(restrictions(n, dictionary))
        for x in product(range(3), repeat=n):
            assert sum(w * prod(row[v] for row, v in zip(vec, x)) for w, vec in terms) == 1
            checks += 1
    rng = Random(31374)
    cases = positive = 0
    for n in range(1, 9):
        for layers in (2, 3, 5):
            for plant in (False, True):
                for _ in range(2):
                    rows = [[(tuple(i if plant and j == 0 else rng.randrange(n)
                                   for _ in range(layers)), rng.choice((-3, -2, 1, 2)))
                             for j in range(3)] for i in range(n)]
                    value = 0
                    for w, vectors in restrictions(n, dictionary):
                        restricted = [[(pt, a * h) for (pt, a), h in zip(row, v) if h]
                                      for row, v in zip(rows, vectors)]
                        value += w * two.two_list_count(restricted)
                    assert value == two.brute_count(rows)
                    cases += 1
                    positive += bool(value)
    print('word coefficients', checks, 'signed matching sums', cases, 'nonzero', positive)


if __name__ == "__main__":
    main()

"""Enumerate compatible core charts using squarefree ANF coefficients."""
from collections import Counter
from itertools import product


# Each integer is the variable mask of one quadratic monomial.
TARGETS = {
    "F": [[5, 10, 12], [3, 12], [3, 9, 10, 12, 24, 33], [5, 6, 9, 12, 20, 34]],
    "G": [[3], [12], [3, 5, 10, 12], [3, 5, 9, 12, 24, 33], [3, 6, 10, 12, 20, 34]],
}


def terms(value):
    while value:
        bit = value & -value
        yield bit.bit_length() - 1
        value ^= bit


def cubic(linear, quadratic):
    result = 0
    for i in terms(linear):
        for monomial in terms(quadratic):
            variable = 1 << i
            if not variable & monomial:
                result ^= 1 << (variable | monomial)
    return result


def classify(name, outputs):
    combinations = [0]
    for row in outputs:
        form = sum(1 << m for m in row)
        combinations += [value ^ form for value in combinations]
    shadows = [[cubic(linear, q) for linear in range(64)] for q in combinations]
    histogram = Counter()
    for h, k in product(range(len(combinations)), repeat=2):
        if (h, k) == (0, 0):
            continue
        pairs = [(d, a) for d, a in product(range(1, 64), repeat=2)
                 if d != a and shadows[h][d] == shadows[k][a]]
        total = 0
        for d, a in pairs:
            plane = {d, a, d ^ a}
            for c, b in pairs:
                if plane.isdisjoint((b, c, b ^ c)):
                    total += 1
        if total:
            rank = 2 if h and k and h != k else 1
            assert max(h, k) < 1 << (len(outputs) - 2)
            histogram[rank, total] += 1
    print(name, sorted(histogram.items()))


if __name__ == "__main__":
    for name, outputs in TARGETS.items():
        classify(name, outputs)

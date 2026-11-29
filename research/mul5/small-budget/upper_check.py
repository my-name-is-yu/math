"""Finite checks for the bias and Walsh-expansion steps in UPPER.md."""
from collections import Counter
from itertools import combinations, product


def span(vectors):
    values = [0]
    for vector in vectors:
        values += [previous ^ vector for previous in values]
    return values


def coordinates(n):
    return [
        sum(((point >> bit) & 1) << point for point in range(1 << n))
        for bit in range(n)
    ]


def walsh(values):
    values = list(values)
    half = 1
    while half < len(values):
        for start in range(0, len(values), 2 * half):
            for i in range(start, start + half):
                a, b = values[i], values[i + half]
                values[i], values[i + half] = a + b, a - b
        half *= 2
    return values


def check_slices():
    n = 5
    linear = coordinates(n)
    one = (1 << (1 << n)) - 1
    quadratics = span([one, *linear, *(a & b for a, b in combinations(linear, 2))])
    checked = 0
    for truth in quadratics:
        # The low three coordinates are fixed, and the other two vary.
        sums = [4 - 2 * sum((truth >> (8*y + w)) & 1 for y in range(4))
                for w in range(8)]
        if all(sums):
            # The parity of the eight sign bits is their cubic ANF coefficient.
            assert sum(s < 0 for s in sums) % 2 == 0
            checked += 1
    print(f'conditional bias: {checked} nowhere-zero cases in {len(quadratics)} quadratics')

    # All low operands in the listed ten-dimensional span, and either high
    # label. Check each recoverable product against an independent flat bank.
    a, b, c, y, t = linear
    high = a & b & c
    low_forms = span([*linear, a & y, b & t, c & y, c & t, y & t])
    operands = [(p ^ h, p) for p in low_forms for h in (0, high)]
    low_set = set(quadratics)
    core = [a & b, a & c, b & c]
    free = span([one, *linear, *core])
    blades = {p & q for p in span(linear) for q in span(linear)}
    affordable = {addition ^ blade for addition in free for blade in blades}
    counts = Counter()
    for i, (first, p) in enumerate(operands):
        for j in range(i + 1):
            second, q = operands[j]
            value = first & second
            for h in (0, high):
                z = value ^ h
                if z in low_set:
                    assert any((z ^ delta) in affordable for delta in (0, p, q, p ^ q))
                    counts[int(h != 0)] += 1
    print(f'one-product local simulation: {counts[0]} low and {counts[1]} high products')


def check_three_gate_expansion():
    linear = coordinates(6)
    first = linear[0] & linear[1]
    histogram = Counter()
    for a, b in product(range(2), repeat=2):
        second = (linear[2] ^ (a * first)) & (linear[3] ^ (b * first))
        labels = [0, first, second, first ^ second]
        for left, right, correction in product(range(4), repeat=3):
            value = ((linear[4] ^ labels[left]) &
                     (linear[5] ^ labels[right])) ^ labels[correction]
            fourier = walsh(1 - 2*((value >> i) & 1) for i in range(64))
            scaled_norm = sum(map(abs, fourier))
            assert scaled_norm <= 8*64
            assert (scaled_norm == 8*64) == (a == b == left == right == 0 and correction == 3)
            histogram[scaled_norm] += 1
    print(f'Walsh norms: {sum(histogram.values())} formal histories; '
          f'{histogram[8*64]} at full norm 8')


if __name__ == '__main__':
    check_slices()
    check_three_gate_expansion()

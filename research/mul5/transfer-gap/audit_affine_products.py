#!/usr/bin/env python3
"""Verify a six-input rank-one circuit and a lower bound of seven affine products.

The coefficient lists below specify the circuit. The independent checker
exhausts input assignments and every one-dimensional extension of its
five-dimensional quadratic output space that could be spanned by six
decomposable forms. It does not search unrestricted circuits.
"""

from collections import Counter
from itertools import combinations
from time import perf_counter


GATES = [
    (1, 2),
    (4, 8),
    (1 ^ 8, 2 ^ 4),
    ((1 << 6) ^ (1 << 7) ^ 16, (1 << 7) ^ (1 << 8) ^ 32),
    ((1 << 6) ^ (1 << 7) ^ 16 ^ 1, (1 << 7) ^ (1 << 8) ^ 32 ^ 8),
    ((1 << 6) ^ (1 << 7) ^ 16 ^ 2, (1 << 7) ^ (1 << 8) ^ 32 ^ 4),
]
OUTPUTS = [1 << 6, 1 << 7, 1 << 8, (1 << 9) ^ (1 << 10), (1 << 9) ^ (1 << 11)]
TARGET_TERMS = [
    [(0, 1)],
    [(2, 3)],
    [(0, 1), (0, 2), (1, 3), (2, 3)],
    [(0, 1), (0, 2), (0, 3), (0, 5), (2, 3), (3, 4)],
    [(0, 1), (1, 2), (1, 3), (1, 5), (2, 3), (2, 4)],
]
PAIRS = list(combinations(range(6), 2))


def xor_mask(mask, indices):
    return (mask & indices).bit_count() % 2


def eval_gates(x):
    live = x
    for gate, (left, right) in enumerate(GATES, start=6):
        assert 0 <= left < 1 << gate and 0 <= right < 1 << gate
        live |= (xor_mask(live, left) & xor_mask(live, right)) << gate
    return live


def anf(truth):
    # Explicit Möbius inversion: coefficient on support S = XOR over T⊆S.
    coeffs = 0
    for support in range(64):
        bit = (truth >> support) & 1
        subset = support
        while subset:
            subset = (subset - 1) & support
            bit ^= (truth >> subset) & 1
        coeffs |= bit << support
    return coeffs


def all_sums(rows):
    result = {0}
    for row in rows:
        result |= {word ^ row for word in result}
    return result


def form(terms):
    return sum(1 << PAIRS.index(term) for term in terms)


def alternating_rank(q):
    # Compute rank from the cardinality of the 64-point linear image.
    columns = [0] * 6
    for position, (i, j) in enumerate(PAIRS):
        if q >> position & 1:
            columns[i] ^= 1 << j
            columns[j] ^= 1 << i
    return len(all_sums(columns)).bit_length() - 1


def check():
    start = perf_counter()
    gate_truth = [0] * len(GATES)
    output_truth = [0] * len(OUTPUTS)
    for x in range(64):
        live = eval_gates(x)
        for i in range(len(GATES)):
            gate_truth[i] |= (live >> (6+i) & 1) << x
        for i, terms in enumerate(TARGET_TERMS):
            actual = xor_mask(OUTPUTS[i], live)
            expected = sum((x >> l & x >> r) & 1 for l, r in terms) % 2
            assert actual == expected, (x, i, actual, expected)
            output_truth[i] |= actual << x
    mask = sum(1 << subset for subset in range(64) if subset.bit_count() >= 3)
    high = [anf(truth) & mask for truth in gate_truth]
    assert high[:3] == [0, 0, 0] and high[3] and high[3:] == [high[3]] * 3
    assert len(all_sums(output_truth)) == 32
    print("All 64 inputs match five independent quadratic outputs; high rank 1.")
    print("Circuit gates:", GATES)
    print("Output masks:", OUTPUTS)
    print("Target quadratic masks:", [form(terms) for terms in TARGET_TERMS])
    print("High ANF monomial supports:", [subset for subset in range(64) if high[3] >> subset & 1])

    target = all_sums(form(terms) for terms in TARGET_TERMS)
    assert len(target) == 32
    # Enumerate all alternating matrices on six bits. Rank two is
    # equivalent to a decomposable quadratic part.
    decomposable = {q for q in range(1 << 15) if alternating_rank(q) == 2}
    assert len(decomposable) == 651
    internal = target & decomposable
    assert len(all_sums(internal)) == 8
    visited = set()
    ranks = Counter()
    for extra in sorted(decomposable - target):
        if extra in visited:
            continue
        outside = {extra ^ row for row in target}
        visited.update(outside)
        assert len(outside) == 32 and not outside & target
        generators = internal | (outside & decomposable)
        rank = len(all_sums(generators)).bit_length() - 1
        ranks[rank] += 1
        assert rank < 6
    assert decomposable <= target | visited
    print("Decomposable rank within target: 3.")
    print("Decomposable span ranks of one-direction extensions:", dict(sorted(ranks.items())))
    print("No realization using six affine products.")
    print(f"Elapsed {perf_counter()-start:.3f}s")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run this verifier without Python optimization")
    check()

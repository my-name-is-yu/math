#!/usr/bin/env python3
"""Exhaust the quadratic output subspaces on at most four input bits."""

from collections import Counter
from itertools import combinations

from check_mul_circuit import anf_word
from verify_morse import matrix_rank
from verify_pstar_histories import variable_tables
from verify_restrictions import span


def subspaces(dimension):
    """Reduced row-echelon bases with pivots at increasing bit indices."""
    for size in range(dimension + 1):
        for leading in combinations(range(dimension), size):
            free_entries = [(i, j) for i, pivot in enumerate(leading)
                            for j in range(pivot + 1, dimension) if j not in leading]
            for choices in range(1 << len(free_entries)):
                rows = [1 << i for i in leading]
                for k, (i, j) in enumerate(free_entries):
                    if choices >> k & 1:
                        rows[i] ^= 1 << j
                yield rows


def verify_quadratic_product_alternative():
    n = 4
    variables = variable_tables(n)
    pairs = list(combinations(range(n), 2))
    quad_monomials = [variables[i] & variables[j] for i, j in pairs]
    high_mask = sum(1 << i for i in range(1 << n) if i.bit_count() >= 3)
    quad_words = span(quad_monomials)
    linear_words = span(variables)
    # Drop constants. Their sole effect on a product is a sum of the two
    # factors and an affine adjustment.
    polys = [(q ^ a, i) for i, q in enumerate(quad_words) for a in linear_words]
    high_and_quad = []
    rank_two = {0}
    for a, b in combinations(linear_words[1:], 2):
        form = anf_word((a & b) >> i & 1 for i in range(16))
        word = sum((form >> ((1 << i) | (1 << j)) & 1) << k
                   for k, (i, j) in enumerate(pairs))
        rank_two.add(word)
    for function in range(1 << 16):
        form = anf_word(function >> i & 1 for i in range(16))
        if form & high_mask:
            high_and_quad.append(None)
        else:
            high_and_quad.append(sum((form >> ((1 << i) | (1 << j)) & 1) << k
                                     for k, (i, j) in enumerate(pairs)))
    tested = 0
    for (p, pq), (q, qq) in combinations(polys, 2):
        result = high_and_quad[p & q]
        if result is not None:
            tested += 1
            assert result in rank_two or result in (pq, qq, pq ^ qq)
    print(f"n=4: quadratic-product alternative verified for {tested:,} nontrivial pairs")


def verify(n):
    pairs = list(combinations(range(n), 2))
    rank_two = set()
    for left, right in combinations(range(1, 1 << n), 2):
        form = sum((((left >> i & right >> j) ^ (left >> j & right >> i)) & 1) << k
                   for k, (i, j) in enumerate(pairs))
        rank_two.add(form)
    assert len(rank_two) == ((1 << n) - 1) * ((1 << n) - 2) // 6
    total, no_spanning = Counter(), Counter()
    for basis in subspaces(len(pairs)):
        target = set(span(basis))
        m = len(basis)
        total[m] += 1
        if matrix_rank(rank_two & target) == m:
            continue
        no_spanning[m] += 1
        # If dim=m is impossible in level one, check a dimension m+1
        # extension by choosing a possible extra rank-two form.
        assert any(matrix_rank(rank_two & (target | {row ^ extra for row in target})) == m + 1
                   for extra in rank_two - target), (n, basis)
    print(f"n={n}: {sum(total.values()):,} subspaces by dimension {dict(total)}")
    print(f"n={n}: needs m+1 rank-two products by dimension {dict(no_spanning)}")


if __name__ == "__main__":
    verify_quadratic_product_alternative()
    for n in range(1, 5):
        verify(n)

"""Directly check the common-support obstruction on every candidate space."""
from collections import Counter
from itertools import combinations, product
from audit_affine_prefix import OUTPUTS, PAIRS, basis, reduce_mod
from planes_for_four import rank_eight_spaces


def support(form):
    rows = [0] * 10
    for k, (i, j) in enumerate(PAIRS):
        if form >> k & 1:
            rows[i] ^= 1 << j
            rows[j] ^= 1 << i
    return basis(rows)


def span(rows):
    values = [0]
    for r in rows:
        values += [v ^ r for v in values]
    return values


def main():
    histogram = Counter()
    for affine_space in rank_eight_spaces():
        possible = {}
        for word in span(basis(affine_space + OUTPUTS)):
            label = reduce_mod(word, affine_space)
            if not label:
                continue
            supp = support(word)
            if len(supp) <= 4:
                assert len(supp) == 4
                possible.setdefault(label, set()).add(tuple(supp))
        quotient_rank = len(basis(possible))
        histogram[quotient_rank] += 1
        for u, v, w in combinations(possible, 3):
            if u ^ v == w:
                continue
            for s1, s2, s3 in product(possible[u], possible[v], possible[w]):
                assert len(basis(s1 + s2 + s3)) >= 8
    assert histogram == {2: 90, 3: 240}
    print("rank-eight affine spaces by rank of accessible quotient:", dict(sorted(histogram.items())))
    print("three independent returns with joint support of dimension <=7: zero")


if __name__ == "__main__":
    main()

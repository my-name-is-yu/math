"""Independently check the finite local catalogues feeding the rank-span cases.

Checks evaluation anchors, their nine restrictions, and the rank-two wedge
and three-dimensional pencil templates. The span search is a separate check.
"""

from itertools import combinations, product

from asymmetric_cases import pencil_exceptions, transpose
from minimum_word_cases import multiply
from symmetries import reverse, shift_polynomial


def require(condition, message):
    if not condition:
        raise ValueError(message)


def outer(a, b, n):
    return sum(((a >> i) & (b >> j) & 1) << (n*i+j) for i in range(n) for j in range(n))


def span(items):
    result = {0}
    for i in items:
        result.update(x ^ i for x in tuple(result))
    return frozenset(result)


def diag_classes(n):
    return [{n*i+j for i in range(n) for j in range(n) if i+j == degree}
            for degree in range(2*n-1)]


def check_anchors(n):
    antidiagonals = diag_classes(n)
    known = set()
    for left, right in product(range(1, 1 << n), repeat=2):
        if all(len({((left >> (i//n)) & (right >> (i % n)) & 1) for i in indices}) == 1
               for indices in antidiagonals):
            known.add((left, right))
    anchor = (1, 1 << (n-1), (1 << n)-1)
    require(known == {(a, a) for a in anchor}, "incorrect evaluation anchors")
    for a, factor in zip(anchor, (2, 1, 3)):
        ideal = {multiply(factor, bits) for bits in range(1 << (n-1))}
        require(ideal == {v for v in range(1 << n) if (a & v).bit_count() % 2 == 0},
                "invalid factor representation of a restriction")
    for left, right in product((2, 1, 3), repeat=2):
        for i, j in product(range(n-1), repeat=2):
            require(multiply(left << i, right << j) == multiply(left, right) << (i+j),
                    "restricted tensor does not equal a smaller convolution")


def one_plane():
    matrices = {outer(a, b, 2) for a, b in product(range(1, 4), repeat=2) if a != b}
    squares = [outer(a, a, 2) for a in range(1, 4)]
    cover = set().union(*(span(pair) for pair in combinations(squares, 2)))
    exceptions = [(a, b) for a, b in combinations(sorted(matrices), 2) if a ^ b not in cover]
    require(len(exceptions) == 3 and all(a == transpose(b, 2) for a, b in exceptions),
            "incorrect two-product replacements")
    all_symmetric = {x for x in range(16) if x == transpose(x, 2)}
    require(span(squares) == all_symmetric, "three-square span is incomplete")


def pencil():
    planes = ({1, 2, 3}, {1, 4, 5}, {1, 6, 7})
    squares = {outer(a, a, 3) for a in range(1, 8)}
    require(len(span(squares)) == 64, "squares do not span the symmetric three-space")
    choices = [{outer(a, b, 3) for a, b in product(plane, repeat=2) if a != b}
               for plane in planes]
    all_choices = sorted(set.union(*choices))
    require(len(all_choices) == 18, "wrong number of asymmetric terms")
    found = set()
    for count in range(3, 6):
        possible = [span(subset) for subset in combinations(squares, count)]
        for take in combinations(all_choices, count):
            if all(set(take).intersection(group) for group in choices):
                kernel = frozenset(x for x in span(take) if x == transpose(x, 3))
                if not any(kernel <= candidate for candidate in possible):
                    found.add((count, kernel))
    recorded = {(size, span(kernel)) for size, kernel in list(pencil_exceptions())[-1][2]}
    require(found == recorded and len(found) == 20, "finite pencil catalogue mismatch")


def wedge_pairs(n):
    planes = {tuple(sorted({a, b, a ^ b})) for a, b in combinations(range(1, 1 << n), 2)}
    wedges = {outer(a, b, n) ^ outer(b, a, n): frozenset((a, b, c)) for a, b, c in planes}
    require(len(wedges) == len(planes) == 651, "wedge image does not determine its plane")
    for (a, x), (b, y) in combinations(wedges.items(), 2):
        require(((a ^ b) in wedges) == bool(x.intersection(y)),
                "wrong criterion for the third wedge to be decomposable")
    three_spaces = {span((a, b, c)) for a, b, c in combinations(range(1, 1 << n), 3)
                    if a ^ b != c}
    require(len(three_spaces) == 1395, "wrong number of three-spaces")


def main():
    for n in range(2, 7):
        check_anchors(n)
        for transform in (reverse, shift_polynomial):
            anchors = {1, 1 << (n-1), (1 << n)-1}
            permutation = {a: sum(((a & transform(1 << i, n)).bit_count() & 1) << i
                                  for i in range(n)) for a in anchors}
            require(set(permutation.values()) == anchors, "symmetry fails to preserve anchor set")
    one_plane()
    pencil()
    wedge_pairs(6)
    print("anchors 2–6 and nine restrictions per size; 211575 wedge pairs; 20 local templates checked")


if __name__ == "__main__":
    main()

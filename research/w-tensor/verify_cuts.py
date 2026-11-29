"""Check the coordinates of both cuts in LOWER_BOUND.md for small k.

The check covers coordinate identities at the listed sizes. Rank inequalities are proved in the accompanying note.
"""

from itertools import product


def w(*bits):
    return int(sum(bits) == 1)


def multiply(a, b):
    return [[sum(x * y for x, y in zip(row, column))
             for column in zip(*b)] for row in a]


def check_pencil(first, second, normal):
    assert multiply(first, first) == [
        [int(i == j) for j in range(len(first))] for i in range(len(first))
    ]
    assert multiply(first, second) == normal
    assert all(not any(row) for row in multiply(normal, normal))
    # Each nonzero row has one 1, in a distinct column.
    assert all(sum(row) <= 1 for row in normal)
    assert all(sum(col) <= 1 for col in zip(*normal))
    return sum(map(sum, normal))


def verify(k):
    # Contract C by (1,0), leaving M_DE with entries δ(d+e,1).
    big = list(product(range(k), range(2), range(2)))  # ADF or BEG
    first, second = (
        [
            [int(a == b and d != e) * w(f, g, h) for b, e, g in big]
            for a, d, f in big
        ]
        for h in range(2)
    )
    normal = [
        [int(a == b and d == e and f == 1 and g == 0) for b, e, g in big]
        for a, d, f in big
    ]
    assert check_pencil(first, second, normal) == 2 * k

    # Contract F by (1,0), flatten E and GH with B.
    columns = list(product(range(k), range(2), range(2)))  # ACD
    rows = {
        tuple(int(a == b and g != h) * w(c, d, e) for a, c, d in columns)
        for b, e, g, h in product(range(k), range(2), range(2), range(2))
    }
    rows.discard((0,) * len(columns))
    expected_basis = {
        tuple(int(a == b and c + d == degree) for a, c, d in columns)
        for b, degree in product(range(k), range(2))
    }
    assert rows == expected_basis
    # The nonzero rows form a basis by their pairwise disjoint supports.
    assert len(rows) == 2 * k
    assert all(sum(col) <= 1 for col in zip(*rows))

    # The same row space arises from grouping BE against AC and keeping D.
    small = list(product(range(k), range(2)))  # BE or AC
    first, second = (
        [[int(a == b) * w(c, d, e) for a, c in small] for b, e in small]
        for d in range(2)
    )
    normal = [
        [int(a == b and e == 1 and c == 0) for a, c in small]
        for b, e in small
    ]
    assert check_pencil(first, second, normal) == k
    print(f"k={k}: exact cut coordinates, row rank {2*k}, pencil J₂ counts {2*k} and {k}")


if __name__ == "__main__":
    for k in (1, 2, 3):
        verify(k)

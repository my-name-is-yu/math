"""Exact checks of grouped W squares. This imports no PR verification code.

The checks cover the recorded six-slot cases and exact Gram controls. The general grouping theorem is written in GROUPED.md.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod


def w_square_sum(modes, terms):
    """All local vectors, one per list of grouped binary slot indices."""
    for bits in product((0, 1), repeat=6):
        want = int(sum(bits[:3]) == 1 and sum(bits[3:]) == 1)
        actual = sum(
            w * prod(v[sum(bits[j] << (len(group) - i - 1) for i, j in enumerate(group))]
                     for v, group in zip(vs, modes))
            for w, vs in terms
        )
        assert actual == want, (bits, actual, want)
    print(f"{[len(m) for m in modes]} grouping: {len(terms)} terms, all 64 entries passed")


def w_cube_rank7():
    form_weights = (
        (F(1, 2), (1, 0, 0, 1)),
        (-F(1, 2), (1, 0, 0, -1)),
        (-F(1), (0, 0, 0, 1)),
        (F(1, 4), (1, 1, 1, 0)),
        (-F(1, 4), (-1, 1, 1, 0)),
        (-F(1, 4), (1, -1, 1, 0)),
        (-F(1, 4), (1, 1, -1, 0)),
    )
    return tuple((w, (v, v, v)) for w, v in form_weights)


def pair_rank8_four_modes():
    def secant(a):
        return ((F(1, 2) / a, ((1, a),) * 3), (-F(1, 2) / a, ((1, -a),) * 3))

    def outer(left, right, scale=1):
        return tuple((scale * w * u, (x, y, z, a, b, c))
                     for (w, (x, y, z)), (u, (a, b, c)) in product(left, right))

    def grouped(v, u):
        return tuple(a * b for a, b in product(v, u))

    e111 = ((F(1), ((0, 1),) * 3),)
    terms = (outer(secant(F(1)), secant(F(1)))
             + outer(e111, secant(F(3, 5)), -1)
             + outer(secant(F(4, 5)), e111, -1))
    return tuple((w, (grouped(x, a), grouped(y, b), z, c))
                 for (w, (x, y, z, a, b, c)) in terms)


def normalized_pair(v, a, b):
    p, q, r, s = map(F, v)
    normalizer = p + b*q + a*r + a*b*s
    assert normalizer != 0
    return normalizer, (F(1), (r+b*s)/normalizer, (q+a*s)/normalizer, s/normalizer)


def normalized_bit(v, gamma):
    p, q = map(F, v)
    normalizer = p + gamma*q
    assert normalizer != 0
    return normalizer, q/normalizer


def rank(matrix):
    m = [list(row) for row in matrix]
    n_rows = len(m)
    r = 0
    for j in range(len(m[0])):
        i = next((i for i in range(r, n_rows) if m[i][j]), None)
        if i is None:
            continue
        m[r], m[i] = m[i], m[r]
        for k in range(r + 1, n_rows):
            if m[k][j]:
                a = m[k][j]/m[r][j]
                m[k] = [u-a*v for u, v in zip(m[k], m[r])]
        r += 1
        if r == n_rows:
            break
    return r


def build_matrix(nodes, t1, t2):
    def tests(v, q, r):
        unit, first, second, both = v
        return (unit, first, second, both,
                first - q * unit, both - q * second,
                second - r * unit, both - r * first)

    result = [[F(0)] * 8 for _ in range(8)]
    for w, x, y, z1, z2 in nodes:
        h1, h2 = 1+t1*z1, 1+t2*z2
        left = tests(x, z1/h1, z2/h2)
        right = tests(y, z1/h1, z2/h2)
        for i, j in product(range(8), repeat=2):
            result[i][j] += w*h1*h2*left[i]*right[j]
    return result


def group_index(j):
    return 0 if j < 4 else (1 if j < 6 else 2)


def group_symmetry(terms):
    # I + λXY on the first group and I − λXY on the second
    # is in the stabilizer of every square slice.
    def transform(vector, sign):
        a, b, c, d = vector
        return (a + sign * 3 * d, b, c, d)

    image = tuple((w, (transform(left, 1), transform(right, -1), z0, z1))
                  for w, (left, right, z0, z1) in terms)
    entangled = sum(a*d != b*c for _, (left, right, _, _) in image
                    for a,b,c,d in (left, right))
    assert entangled > 0
    print(f"Y: {entangled} out of 16 grouped factors are internally entangled")
    return image


def verify_y(terms):
    nodes = []
    for w, (x0, y0, z0, z1) in terms:
        x = tuple(map(F, (x0[0], x0[2], x0[1], x0[3])))
        y = tuple(map(F, (y0[0], y0[2], y0[1], y0[3])))
        c, z = normalized_bit(z0, 11)
        d, zz = normalized_bit(z1, 13)
        nodes.append((w*c*d, x, y, z, zz))
    for t, s in ((17, 19), (20, 29)):
        g = build_matrix(nodes, t, s)
        assert all(g[i][j] == 0 for i, j in product(range(8), repeat=2)
                   if group_index(i) != group_index(j))
        assert rank(g) == 8
        print(f"Y with t=({t},{s}): block-diagonal (4,2,2), exact rank 8")


def verify_grouped_failure(terms):
    nodes = []
    known, naive = F(0), F(0)
    for w, (x0, y0, z0) in terms:
        a, x = normalized_pair(x0, 2, 5)
        b, y = normalized_pair(y0, 2, 5)
        c, (one, z1, z2, z12) = normalized_pair(z0, 2, 5)
        w *= a*b*c
        known += w*x[1]*y[1]*z12
        naive += w*x[1]*y[1]*z1*z2
        nodes.append((w, x, y, z1, z2))
    print(f"Kronecker square L(x1*y1*z12)={known}; L(x1*y1*z1*z2)={naive}")
    assert known == 0 and naive == F(569,3168)
    for t, s in ((17, 19), (20, 29)):
        g = build_matrix(nodes, t, s)
        nonzero = [(i, j) for i, j in product(range(8), repeat=2)
                   if group_index(i) != group_index(j) and g[i][j]]
        assert nonzero and rank(g) <= 7
        i, j = nonzero[0]
        print(f"Kronecker square naive G with t=({t},{s}): exact rank {rank(g)};"
              f" off-diagonal G[{i},{j}]={g[i][j]}")


def verify_one_grouped_hinge(terms):
    # Use the 00 and 10 entries of the grouped hinge. The second copy's
    # two remaining coordinates pair by the invertible W_2 matrix.
    tau = F(2)
    g = [[F(0) for _ in range(6)] for _ in range(6)]
    for scale, (x, y, z) in terms:
        z0, z1 = z[0], z[2]
        if not z0 and not z1:
            continue
        h = z0 + tau * z1
        assert h
        rho = z1 / h
        left = x + tuple(x[2+b] - rho*x[b] for b in range(2))
        right = y + tuple(y[2+b] - rho*y[b] for b in range(2))
        for i, j in product(range(6), repeat=2):
            g[i][j] += scale*h*left[i]*right[j]
    assert all(not g[i][j] for i, j in product(range(6), repeat=2) if (i < 4) != (j < 4))
    assert rank([row[:4] for row in g[:4]]) == 4
    assert rank([row[4:] for row in g[4:]]) == 2
    print("Kronecker square with a single projected hinge: exact Gram block ranks (4,2)")


def partitions(items):
    if not items:
        yield ()
        return
    first, *rest = items
    for partition in partitions(rest):
        yield ((first,),) + partition
        for j, group in enumerate(partition):
            yield partition[:j] + ((first,) + group,) + partition[j+1:]


def classification():
    def key(part):
        a = sum(all(j < 3 for j in group) for group in part)
        b = sum(all(j >= 3 for j in group) for group in part)
        c = len(part) - a - b
        return min(a, b) + c, max(a, b) + c, c

    def prediction(k):
        da, db, mix = k
        if da == 1:
            return db
        return (4 if db == 2 else 6) if da == 2 else (7 if mix == 3 else 8)

    distribution = Counter(key(p) for p in partitions(range(6)))
    assert sum(distribution.values()) == 203
    for k, count in sorted(distribution.items()):
        print(f"{k}: {count} partitions, rank {prediction(k)}")


if __name__ == "__main__":
    y = group_symmetry(pair_rank8_four_modes())
    tri = w_cube_rank7()
    w_square_sum(((0, 3), (1, 4), (2,), (5,)), y)
    w_square_sum(((0, 3), (1, 4), (2, 5)), tri)
    verify_y(y)
    verify_grouped_failure(tri)
    verify_one_grouped_hinge(tri)
    classification()

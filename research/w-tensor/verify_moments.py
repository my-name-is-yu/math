"""Check the separate-mode moment matrices and character coefficients exactly.

It checks the specified constructions and sampled Gram data. The universal lower bound uses the Lean proof.
"""

from fractions import Fraction as Q
from itertools import product
from math import prod

from verify_decompositions import (
    B_PRIME, E0, E1, expected, f_prime, scale, tensor_product, verify, w_triple,
)


def w_basis(d):
    return [(Q(1), (E0,) * i + (E1,) + (E0,) * (d - i - 1)) for i in range(d)]


def identity_basis(k):
    standard = [tuple(Q(i == j) for j in range(k)) for i in range(k)]
    if k == 1:
        return [(Q(1), (standard[0], standard[0]))]
    # A non-diagonal basis on one leg and its dual on the other.
    u = [(Q(1), Q(0)), (Q(1), Q(1))]
    v = [(Q(1), Q(-1)), (Q(0), Q(1))]
    skew_terms = [(Q(1), (a + (Q(0),) * (k - 2), b + (Q(0),) * (k - 2)))
                  for a, b in zip(u, v)]
    return skew_terms + [(Q(1), (e, e)) for e in standard[2:]]


def nonsymmetric_w_pair():
    return (
        tensor_product(f_prime(1), f_prime(1))
        + scale(-1, tensor_product(B_PRIME, f_prime(Q(1, 2))))
        + scale(-1, tensor_product(f_prime(Q(1, 2)), B_PRIME))
    )


def affine_terms(decomposition, degrees):
    mode_count = sum(degrees)
    assert all(len(modes) == 2 + mode_count for _, modes in decomposition)
    shears = []
    for j in range(mode_count):
        forbidden = {-modes[j + 2][0] / modes[j + 2][1] for _, modes in decomposition
                     if modes[j + 2][1]}
        shear = Q(j + 2)
        while shear in forbidden:
            shear += 1
        shears.append(shear)
    offsets = [sum(degrees[:i]) for i in range(len(degrees) + 1)]
    blocks = [slice(a, b) for a, b in zip(offsets, offsets[1:])]
    nodes = []
    for weight, modes in decomposition:
        denominators = [a + b * gamma for (a, b), gamma in zip(modes[2:], shears)]
        point = [b / d for (_, b), d in zip(modes[2:], denominators)]
        nodes.append((weight * prod(denominators), *modes[:2],
                      tuple(tuple(point[block]) for block in blocks)))
    return nodes, tuple(sum(shears[block]) for block in blocks)


def families(degrees):
    m = len(degrees)
    groups = [(None, tuple(product(range(2), repeat=m)))]
    for block, degree in enumerate(degrees):
        for hinge in range(degree - 2):
            basic = tuple(bits[:block] + (0,) + bits[block:]
                          for bits in product(range(2), repeat=m - 1))
            groups.append(((block, hinge), basic))
    return groups


def test(point, h_values, family, exponents, side):
    value = Q(1)
    for i, (block, h, power) in enumerate(zip(point, h_values, exponents)):
        if family is not None and family[0] == i:
            a = family[1]
            value *= block[side] - block[2 + a] / h[a]
        else:
            value *= block[side] ** power
    return value


def weighted_outer(k, nr, nc, terms):
    matrix = [[Q(0) for _ in range(k * nc)] for _ in range(k * nr)]
    for weight, u, v, left, right in terms:
        for i, x in enumerate(left):
            for j, y in enumerate(right):
                for a, ua in enumerate(u):
                    for b, vb in enumerate(v):
                        matrix[k * i + a][k * j + b] += weight * x * y * ua * vb
    return matrix


def rank(matrix):
    matrix = [row[:] for row in matrix]
    row = 0
    for col in range(len(matrix[0])):
        pivot = next((i for i in range(row, len(matrix)) if matrix[i][col]), None)
        if pivot is None:
            continue
        matrix[row], matrix[pivot] = matrix[pivot], matrix[row]
        for i in range(row + 1, len(matrix)):
            factor = matrix[i][col] / matrix[row][col]
            matrix[i][col:] = [x - factor * y for x, y in zip(matrix[i][col:], matrix[row][col:])]
        row += 1
        if row == len(matrix):
            break
    return row


def expected_basic(k, exponents, constants, parameters, excluded=None):
    local = [((g + sum(ts), 1), (1, 0)) for g, ts in zip(constants, parameters)]
    return [[Q(a == b) * prod(B[x][y] for i, (B, x, y) in enumerate(zip(local, row, col))
                               if i != excluded)
             for col in exponents for b in range(k)]
            for row in exponents for a in range(k)]


def evaluate(k, nodes, groups, parameters):
    tests = [(family, bits) for family, exponents in groups for bits in exponents]
    terms = []
    for w, u, v, point in nodes:
        h = tuple(tuple(1 + t * z for t, z in zip(ts, xs[2:]))
                  for ts, xs in zip(parameters, point))
        if any(not value for values in h for value in values):
            return None
        left = tuple(test(point, h, family, bits, 0) for family, bits in tests)
        right = tuple(test(point, h, family, bits, 1) for family, bits in tests)
        terms.append((w * prod(value for values in h for value in values), u, v, left, right))
    return weighted_outer(k, len(tests), len(tests), terms)


def extra_block(k, nodes, family, exponents, parameters, leading=False):
    block, hinge = family
    terms = []
    for w, u, v, point in nodes:
        z = point[block][hinge + 2]
        factor = z if leading else z * z / (1 + parameters[block][hinge] * z)
        other_weights = prod(
            1 + t * coord
            for i, (ts, xs) in enumerate(zip(parameters, point))
            for a, (t, coord) in enumerate(zip(ts, xs[2:]))
            if (i, a) != family
        )
        left = tuple(prod(xs[0] ** x for i, (xs, x) in enumerate(zip(point, bits))
                          if i != block) for bits in exponents)
        right = tuple(prod(xs[1] ** y for i, (xs, y) in enumerate(zip(point, bits))
                           if i != block) for bits in exponents)
        terms.append((w * factor * other_weights, u, v, left, right))
    return weighted_outer(k, len(exponents), len(exponents), terms)


def verify_gram(k, degrees, tail):
    nodes, constants = affine_terms(tensor_product(identity_basis(k), tail), degrees)
    groups = families(degrees)
    count = sum(len(bits) for _, bits in groups)
    expected_rank = k * (2 + sum(d - 2 for d in degrees)) * 2 ** (len(degrees) - 1)
    assert k * count == expected_rank

    # At the reciprocal parameter zero, the scaled diagonal-block factor
    # z²/(1/t+z) is z at every affine node, including z=0.
    zeros = tuple((0,) * (d - 2) for d in degrees)
    for family, exponents in groups[1:]:
        leading = extra_block(k, nodes, family, exponents, zeros, leading=True)
        assert leading == expected_basic(k, exponents, constants, zeros, excluded=family[0])
        assert rank(leading) == k * len(exponents)

    for parameter in range(1, 30):
        parameters = tuple((parameter,) * (d - 2) for d in degrees)
        matrix = evaluate(k, nodes, groups, parameters)
        if matrix is None or rank(matrix) != expected_rank:
            continue
        n_basic = k * len(groups[0][1])
        assert [row[:n_basic] for row in matrix[:n_basic]] == (
            expected_basic(k, groups[0][1], constants, parameters)
        )
        group_ids = [family for family, exponents in groups for _ in range(k * len(exponents))]
        assert all(matrix[i][j] == 0 for i, first in enumerate(group_ids)
                   for j, second in enumerate(group_ids) if first != second)
        offset = n_basic
        for family, exponents in groups[1:]:
            end = offset + k * len(exponents)
            assert [row[offset:end] for row in matrix[offset:end]] == (
                extra_block(k, nodes, family, exponents, parameters)
            )
            offset = end
        print(f"k={k}, d={degrees}: exact Gram rank {expected_rank}")
        return
    raise AssertionError((k, degrees, "no nonsingular tested parameter"))


def verify_characters(degrees):
    delta = tuple(d - 2 for d in degrees)
    period = 2 + sum(delta)
    order = 2 * period
    phases = []
    for signs in product(range(2), repeat=len(degrees) - 1):
        signs = (0,) + signs  # Sign i is (-1)^signs[i].
        parity = sum(a * b for a, b in zip(signs, delta)) % 2
        for j in range(period):
            phases.append(tuple((parity + 2 * j + s * period) % order for s in signs))
    assert len(set(phases)) == len(phases) == period * 2 ** (len(degrees) - 1)
    for zero_counts in product(*(range(d + 1) for d in degrees)):
        powers = [c - d + 1 for c, d in zip(zero_counts, degrees)]
        residues = [sum(p * a for p, a in zip(powers, node)) % order for node in phases]
        # The residues form an additive subgroup, counted with equal
        # multiplicity. A nontrivial subgroup sums to zero at ζ_(2D).
        image = set(residues)
        assert 0 in image and all((a + b) % order in image for a in image for b in image)
        assert all(residues.count(a) * len(image) == len(phases) for a in image)
        assert (image == {0}) == (not any(powers)), (degrees, zero_counts)
    print(f"d={degrees}: {len(phases)} terms, all character coefficients checked")


def verify_prime(prime, decomposition, copies, has_identity):
    def reduce(value):
        return value.numerator * pow(value.denominator, -1, prime) % prime

    terms = [
        (reduce(weight), tuple(tuple(map(reduce, v)) for v in modes))
        for weight, modes in decomposition
    ]
    assert all(weight and all(any(v) for v in modes) for weight, modes in terms)
    count = 3 * copies + 2 * has_identity
    for bits in product(range(2), repeat=count):
        coefficient = sum(weight * prod(v[bit] for v, bit in zip(modes, bits))
                          for weight, modes in terms)
        assert coefficient % prime == expected(bits, copies, has_identity)
    print(f"F_{prime}: {len(terms)} terms, all {2**count} components checked")


if __name__ == "__main__":
    for k in (1, 2, 4):
        verify_gram(k, (3,), w_basis(3))
    pair = nonsymmetric_w_pair()
    verify("Nonsymmetric W^⊗2", pair, 8, 2)
    for k in (1, 2, 3):
        verify_gram(k, (3, 3), pair)
    verify_gram(1, (3, 3, 3), w_triple())
    verify_gram(2, (2, 4), tensor_product(w_basis(2), w_basis(4)))
    verify_gram(1, (4, 5), tensor_product(w_basis(4), w_basis(5)))
    for degrees in ((2,), (3,), (3, 3), (3, 3, 3), (2, 4), (4, 5), (2, 3, 5)):
        verify_characters(degrees)

    pair_with_identity = tensor_product(identity_basis(2), pair)
    for prime in (3, 5):
        verify_prime(prime, pair_with_identity, 2, True)
    verify_prime(5, w_triple(), 3, False)

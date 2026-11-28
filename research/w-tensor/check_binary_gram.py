"""Check one three-form Gram matrix over Q for a nonsymmetric CP decomposition.

Reconstructs all 8192 tensor entries, factors the Gram matrix through the
84 given atoms, and checks its four diagonal blocks and every mixed entry.
It tests the specified decomposition and common parameter only.
"""

from itertools import product
from math import prod

from flint import fmpq, fmpq_mat


def tangent_plus_power(d, a, b):
    # The first d terms differentiate (1,a)^d by changing one slot at a time.
    atoms = [tuple((0, 1) if j == s else (1, a) for j in range(d)) for s in range(d)]
    atoms.append(((1, b),) * d)
    moment = [b**j + (j * a**(j-1) if j else 0) for j in range(d+1)]
    return atoms, moment


def side_value(slots, polynomial):
    # Each exponent tests just one bit pattern. Permuting slots in an atom can
    # change this value, even though the target form is symmetric.
    return sum(c * prod(v[int(k < j)] for k, v in enumerate(slots))
               for j, c in enumerate(polynomial))


def power(j):
    return [0] * j + [1]


def check():
    degrees = (6, 5, 2)
    first, m0 = tangent_plus_power(6, 0, 1)
    second, m1 = tangent_plus_power(5, 2, -1)
    third = [((1, a),) * 2 for a in (1, 3)]
    m2 = [1 + 3**j for j in range(3)]
    local_atoms = (first, second, third)
    moments = (m0, m1, m2)
    # Exact contraction for every original binary index, with the same 84
    # atom labels as the Gram matrix below.
    local_values = []
    for d, block, target in zip(degrees, local_atoms, moments):
        table = {}
        for bits in product((0, 1), repeat=d):
            values = [prod(v[x] for v, x in zip(atom, bits)) for atom in block]
            assert sum(values) == target[sum(bits)]
            table[bits] = values
        local_values.append(table)
    entries = 0
    for (p, x), (q, y), (r, z) in product(*(t.items() for t in local_values)):
        assert sum(a*b*c for a, b, c in product(x, y, z)) == m0[sum(p)]*m1[sum(q)]*m2[sum(r)]
        entries += 1
    assert entries == 8192

    side = (2, 2, 1)
    hinges = ((0, 4), (0, 5), (1, 4))
    roots = (0, 2)
    tails = ((-1, 1), (1, 1))
    shifted = ((0, -1, 1), (-2, -1, 1))
    parameters = (2, 4, 5)
    labels = []
    for h in (None, 0, 1, 2):
        active = None if h is None else hinges[h][0]
        grids = [range(n+1) if i != active else (0,) for i, n in enumerate(side)]
        labels.extend((h, q) for q in product(*grids))
    width = prod(map(len, local_atoms))
    left, right = fmpq_mat(len(labels), width), fmpq_mat(width, len(labels))
    for s, atom in enumerate(product(*local_atoms)):
        a = [atom[i][j][0] for i, j in hinges]
        b = [atom[i][j][1] - roots[i]*a[k] for k, (i, j) in enumerate(hinges)]
        weights = [(1-t)*x+t*y for t, x, y in zip(parameters, a, b)]
        assert all(weights[k] or not b[k] for k in range(3))
        for label, (h, q) in enumerate(labels):
            active = None if h is None else hinges[h][0]
            def evaluate(start, active_test):
                return prod(side_value(atom[i][start[i]:start[i]+n],
                                       active_test if i == active else power(q[i]))
                            for i, n in enumerate(side))
            if h is None:
                left[label, s] = evaluate((0, 0, 0), None)
                right[s, label] = evaluate(side, None)*prod(weights)
            else:
                ratio = fmpq(b[h], weights[h]) if b[h] else 0
                left[label, s] = ((1-parameters[h])*ratio*evaluate((0, 0, 0), tails[active])
                                  - evaluate((0, 0, 0), shifted[active]))
                right[s, label] = (evaluate(side, [1])*b[h]
                                   * prod(w for k, w in enumerate(weights) if k != h))
    raw = left * right
    sizes = [18, 6, 6, 6]
    basic_size = sizes[0]
    basic = fmpq_mat([[raw[i, j] for j in range(basic_size)] for i in range(basic_size)])
    mixed = fmpq_mat([[raw[i, j] for j in range(basic_size, len(labels))]
                      for i in range(basic_size)])
    correction = -(basic.inv()*mixed)
    shear = fmpq_mat([[int(i == j) for j in range(len(labels))] for i in range(len(labels))])
    for i, j in product(range(basic_size), range(len(labels)-basic_size)):
        shear[i, basic_size+j] = correction[i, j]
    gram = left * (right * shear)
    for i, (h, _) in enumerate(labels):
        for j, (k, _) in enumerate(labels):
            if h != k:
                assert gram[i, j] == 0
    start = 0
    for size in sizes:
        ix = range(start, start+size)
        assert fmpq_mat([[gram[i, j] for j in ix] for i in ix]).det() != 0
        start += size
    assert start == len(labels) and width == 84
    print("8192 entries, 84 CP atoms including nonsymmetric terms, one specialization, Gram ranks (18,6,6,6).")


if __name__ == "__main__":
    check()

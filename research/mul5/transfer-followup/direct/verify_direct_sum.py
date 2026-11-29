"""Verify the small finite geometry for both block-restriction arguments."""
from collections import Counter
from itertools import combinations


def four_outputs(word):
    a, b, c, d, e, f = (word >> j & 1 for j in range(6))
    u = a & (b ^ d)
    v = (a ^ c) & d
    w = ((a ^ b ^ c) & (a ^ d)) ^ a
    P, Q = u ^ w, u ^ v
    p, q = P ^ e, Q ^ f
    h = p & q
    R, T = h ^ ((p ^ a) & (q ^ d)), h ^ ((p ^ b) & (q ^ c))
    return P | (Q << 1) | (R << 2) | ((T ^ u) << 3)


def five_outputs(word):
    # Explicit general circuit of transfer-gap (not imported from a search).
    a, b, c, d, e, f = (word >> j & 1 for j in range(6))
    x, y, z = a & b, c & d, (a ^ d) & (b ^ c)
    p, q = x ^ y ^ e, y ^ z ^ f
    h = p & q
    R = h ^ ((p ^ a) & (q ^ d))
    T = h ^ ((p ^ b) & (q ^ c))
    return x | y << 1 | z << 2 | R << 3 | T << 4


def parity(word):
    return word.bit_count() % 2


def binary_rank(rows):
    pivots = {}
    for row in rows:
        while row and row.bit_length() in pivots:
            row ^= pivots[row.bit_length()]
        if row:
            pivots[row.bit_length()] = row
    return len(pivots)


def planes():
    # x,y are the two smallest members of each nonzero vector triple.
    return [(x, y, x ^ y) for x, y in combinations(range(1, 64), 2) if y < (x ^ y)]


def wedge(s, t, pairs):
    return sum(((((s >> i) & (t >> j)) ^ ((s >> j) & (t >> i))) & 1) << jx
               for jx, (i, j) in enumerate(pairs))


def perfect_pairing(dual, primal):
    l, m = dual[:2]
    x, y = primal[:2]
    return (parity(l & x) & parity(m & y)) ^ (parity(l & y) & parity(m & x))


def check_map(fn, dim, expected_iso, expected_bad, expected_outside, expected_labels):
    def polar(x, y):
        return fn(0) ^ fn(x) ^ fn(y) ^ fn(x ^ y)

    all_planes = planes()
    assert len(all_planes) == 63 * 62 // 6 == 651
    pairs = list(combinations(range(6), 2))
    polar_forms = [sum((polar(1 << i, 1 << j) >> t & 1) << jx
                       for jx, (i, j) in enumerate(pairs)) for t in range(dim)]
    # Confirm that polar coefficients plus the values on the affine basis
    # determine the actual functions at every input.
    for word in range(64):
        actual = fn(0)
        for i in range(6):
            if word >> i & 1:
                actual ^= fn(0) ^ fn(1 << i)
        for i, j in pairs:
            if (word >> i) & (word >> j) & 1:
                actual ^= polar(1 << i, 1 << j)
        assert actual == fn(word)
    space = {0}
    for form in polar_forms:
        space |= {p ^ form for p in space}
    assert len(space) == 2 ** dim

    isotropic = [k for k in all_planes if polar(*k[:2]) == 0]
    assert len(isotropic) == expected_iso
    bad = [p for p in all_planes if not any(perfect_pairing(p, k) for k in isotropic)]
    assert bad == expected_bad
    bad_sets = {frozenset(p) for p in bad}
    atoms = [(p, min(wedge(*p[:2], pairs) ^ v for v in space)) for p in all_planes]
    outside = [(p, label) for p, label in atoms if label]
    assert len(outside) == expected_outside
    assert len({label for p, label in outside}) == expected_labels
    tested = 0
    for (p, label), (q, other_label) in combinations(outside, 2):
        if label != other_label:
            assert any(frozenset((s, t, s ^ t)) not in bad_sets
                       for s in p for t in q if s != t)
            tested += 1

    ranks = [binary_rank(sum(parity(mask & polar(1 << i, 1 << j)) << j
                             for j in range(6)) for i in range(6))
             for mask in range(1, 2 ** dim)]
    isotropic3 = {frozenset((*k, c, *(c ^ x for x in k)))
                  for k in isotropic for c in range(1, 64) if c not in k
                  and all(polar(c, x) == 0 for x in k)}
    print(f"{dim} outputs: {dict(Counter(ranks))} polar ranks,"
          f" {len(isotropic)} isotropic planes, {len(isotropic3)} isotropic 3-spaces,"
          f" {len(bad)} exceptional dual planes {bad}, {len(outside)} external blades,"
          f" {expected_labels} distinct nonzero labels, {tested} eligible pairs all covered")
    if dim == 4:
        assert Counter(ranks) == {4: 7, 6: 8} and not isotropic3


if __name__ == "__main__":
    check_map(four_outputs, 4, 35, [(1, 10, 11), (5, 8, 13), (7, 9, 14)], 651, 591)
    check_map(five_outputs, 5, 43, [(1, 2, 3), (4, 8, 12), (6, 9, 15)], 648, 383)

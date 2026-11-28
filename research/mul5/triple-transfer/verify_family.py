#!/usr/bin/env python3
"""Check the coupled two-direction circuit family and a seven-input specialization.

The uniform statement bounds the cost of rewriting the specified circuit. For
the 15 triples of the named seven-input specialization we check exact optima,
using a six-variable restriction from the independently certified cover.
"""
from itertools import product

from verify_cover import Cover, basis_shadows, records, select, sums


def variables(n):
    return [sum(((x >> i) & 1) << x for x in range(1 << n)) for i in range(n)]


def coupled(values, coefficients):
    a, b, c, d, e, f, g, z = values
    alpha, beta, gamma, delta, eta, theta = coefficients
    u, v = a & b, c & d
    p, q, other = u ^ e, v ^ f, v ^ g
    s, t, t2 = alpha*c ^ beta*d, gamma*a ^ delta*b, eta*a ^ theta*b
    h, j = p & q, p & other
    k, last = (p ^ s) & (q ^ t), (p ^ z) & (q ^ other ^ t2)
    r = (alpha ^ beta)*v ^ (gamma ^ delta)*u ^ (s & (f ^ t)) ^ (e & t)
    w = (eta ^ theta)*u ^ (z & (f ^ g ^ t2)) ^ (e & t2)
    assert (h ^ k, h ^ j ^ last) == (r, w)
    return [u, v, r, w], [h, j, k, last]


def high(table, n):
    anf = [(table >> i) & 1 for i in range(1 << n)]
    for bit in range(n):
        for i in range(1 << n):
            if i >> bit & 1:
                anf[i] ^= anf[i ^ (1 << bit)]
    return sum(v << i for i, v in enumerate(anf) if i.bit_count() > 2)


def check_family(cover):
    for coeff in product(range(2), repeat=6):
        coupled(variables(8), coeff)
    x = variables(7)
    rows, gates = coupled([*x, x[3]], (1, 0, 1, 0, 0, 1))
    h, j, k, last = [high(g, 7) for g in gates]
    assert len(set(sums([h, j]))) == 4 and k == h and last == h ^ j
    assert len(set(sums(rows))) == 16 and not any(high(r, 7) for r in rows)

    counts = {4: 0, 5: 0}
    unseen = set(range(1, 16))
    for entry in records("seven-input.jsonl"):
        n = entry["normal"]
        unseen.remove(n)
        assert set(sums(entry["basis"])) == {i for i in range(16) if (n & i).bit_count() % 2 == 0}
        target = [select(i, rows) for i in entry["basis"]]
        wires = list(x)
        for a, b in entry["gates"]:
            wires.append(select(a, x) & select(b, x))
        assert [select(o, wires) for o in entry["outputs"]] == target
        # The six-dimensional slice identifies two input coordinates.
        normal = 5 if n in (4, 12) else 6
        pivot = (normal & -normal).bit_length() - 1
        columns = [(1 << i) | (((normal >> i) & 1) << pivot) for i in range(7) if i != pivot]
        points = sums(columns)
        assert len(set(points)) == 64 and all((p & normal).bit_count() % 2 == 0 for p in points)
        shadows = [basis_shadows(sum(((t >> p) & 1) << i for i, p in enumerate(points))) for t in target]
        cost = cover.lookup(shadows)
        assert cost == len(entry["gates"])
        counts[cost] += 1
        if n == 3:
            # A nonzero common polar radical would allow an affine correction
            # that removes an input direction. Test every translation.
            for direction in range(1, 128):
                assert any(any(((t >> (p ^ direction)) ^ (t >> p) ^ (t >> direction) ^ t) & 1
                               for p in range(128)) for t in target)
    assert not unseen and counts == {4: 2, 5: 13}
    print("Two high directions; 64 parameter choices; seven-input triples: 4 (2), 5 (13).")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    check_family(Cover())

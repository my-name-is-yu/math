#!/usr/bin/env python3
"""Check one five-AND prefix, its defect, and all allowable next products.
The closure test fixes the final high line and the one quadratic defect.
It makes no enumeration of other prefixes or of high-rank-two circuits.
"""

from itertools import combinations, product

N = 1024
ONE = (1 << N) - 1
X = [sum(((p >> i) & 1) << p for p in range(N)) for i in range(10)]


def xor(values):
    result = 0
    for value in values:
        result ^= value
    return result


def reduce_by(value, basis):
    for row in basis:
        if value & (1 << (row.bit_length() - 1)):
            value ^= row
    return value


def basis(rows):
    pivots = {}
    for value in rows:
        while value:
            key = value.bit_length()
            if key not in pivots:
                pivots[key] = value
                break
            value ^= pivots[key]
    return [pivots[key] for key in sorted(pivots, reverse=True)]


def span(rows):
    result = [0]
    for row in rows:
        result.extend([v ^ row for v in result])
    return result


def degree(table):
    for i in range(10):
        table ^= (table << (1 << i)) & X[i]
    return max((p.bit_count() for p in range(N) if table >> p & 1), default=0)


def polar(table):
    return [sum((((table ^ (table >> (1 << i)) ^ (table >> (1 << j)) ^
                   (table >> ((1 << i) ^ (1 << j)))) & 1) << j)
                for j in range(10)) for i in range(10)]


def attainable_products(wires, ambient):
    """For every left factor modulo constants, intersect the right image with ambient/wires."""
    old = basis(wires)
    capacity = basis(ambient)
    columns = [[reduce_by(p & q, old) for q in wires] for p in wires[1:]]
    active = [0] * len(wires)
    gains = []
    for step in range(1, 1 << (len(wires) - 1)):
        toggled = (step & -step).bit_length() - 1
        active = [a ^ v for a, v in zip(active, columns[toggled])]
        image = basis(active)
        pivots = {}
        for value in image:
            residue = reduce_by(value, capacity)
            while residue:
                key = residue.bit_length()
                if key not in pivots:
                    pivots[key] = (residue, value)
                    break
                r, v = pivots[key]
                residue ^= r
                value ^= v
            if not residue:
                gains.append(value)
                gains = basis(gains)
    return gains


def main():
    affine = [ONE, *X]
    targets = [xor(X[i] & X[j+5] for i in range(5) for j in range(5) if i+j == k)
               for k in range(9)]
    a, b, c = X[0], xor(X[:5]), X[4]
    x, y, z = a ^ b, a ^ c, a
    d = x & y
    h = z & d
    gates = [d, h, z & (d ^ X[5]), (z ^ x) & (d ^ xor(X[5:])),
             (z ^ y) & (d ^ X[9])]
    assert [degree(v) for v in gates] == [2, 3, 3, 3, 3]
    assert [(v ^ h) for v in gates[2:]] == [targets[0], d ^ xor(targets), d ^ targets[8]]
    assert [len(basis(affine + gates[:j])) - 11 for j in range(6)] == list(range(6))
    assert [len(basis(polar(d ^ t))) for t in span(targets)].count(2) == 1
    assert {t for t in span(targets) if len(basis(polar(t))) == 2} == {
        targets[0], xor(targets), targets[8]}
    # Check which target blades lose their quadratic part on a common affine hyperplane.
    rational_factors = [{u, v, u ^ v} for u, v in [(1, 32), (31, 992), (16, 512)]]
    assert all(left.isdisjoint(right) for left, right in combinations(rational_factors, 2))
    rank_four = {word for word, t in enumerate(span(targets)) if len(basis(polar(t))) == 4}
    planes = {tuple(sorted((u, v, u ^ v))) for u, v in combinations(rank_four, 2)
              if u ^ v in rank_four}
    assert rank_four == {2, 3, 128, 170, 219, 255, 257, 341, 365, 384, 438, 510}
    assert planes == {(219, 365, 438), (255, 257, 510)}
    # For every possible nonzero target direction t, certify at most one
    # unordered pair of rank-four words separated by t.
    differences = [u ^ v for u, v in combinations(rank_four, 2)]
    assert len(set(differences)) == len(differences) == 66
    # Translate the first of four same-color vertices to zero.
    tetrahedra = [triple for triple in combinations(rank_four, 3)
                  if len(basis(triple)) == 3 and
                  all(u ^ v in rank_four for u, v in combinations(triple, 2))]
    assert not tetrahedra
    assert [(row & col).bit_count() for row, col in product([z, ONE ^ z], [d, ONE ^ d])] == [
        128, 384, 128, 384]
    wires = affine + gates
    ambient = affine + targets + [d, h]
    assert len(basis(ambient)) == 22 and len(basis(wires)) == 16
    gains = attainable_products(wires, ambient)
    print("Five-gate prefix: four births, target rank 3, one singleton defect.")
    print(f"All 32768 left factors modulo constants: {len(gains)} independent next directions.")
    assert not gains
    print("Rank-four target words: 12; distinct nonzero pair sums: 66; planes: 2; tetrahedra: 0.")


if __name__ == "__main__":
    main()

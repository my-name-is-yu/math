#!/usr/bin/env python3
"""Check all quadratic prefix capacities R+<d> for a decomposable d.
This checks the exterior-square and slice implication. The circuit-to-capacity
reduction, transfer for dependent factor parts, and effective defects are separate.
"""

from itertools import combinations


def span(rows):
    result = [0]
    for row in rows:
        result.extend([v ^ row for v in result])
    return result


def main():
    pairs = [sum(1 << i for i in p) for p in combinations(range(10), 2)]
    quads = [sum(1 << i for i in p) for p in combinations(range(10), 4)]
    index = {v: i for i, v in enumerate(pairs)}
    sites = [3, 12, 48]
    rational = [1 << index[v] for v in sites]
    R = span(rational)
    # Removing a site sets both its covectors to zero. A restricted d lies
    # in the restricted R iff every off-site-diagonal coefficient vanishes.
    off_site = [sum(1 << j for j, v in enumerate(pairs) if v not in sites and not (v & u))
                for u in sites]
    exterior = [[0 if u & v else 1 << quads.index(u | v) for v in pairs] for u in sites]
    tables = [[span(row[i:i+8]) for i in range(0, len(pairs), 8)] for row in exterior]

    def products(d):
        out = []
        for table in tables:
            value = 0
            for k, group in enumerate(table):
                value ^= group[(d >> (8*k)) & 255]
            out.append(value)
        return span(out)

    forbidden = [set() for _ in R]
    for r in R:
        for j, w in enumerate(products(r)):
            if j and r not in (0, R[j]):
                assert w  # two independent members of R have nonzero exterior product
            forbidden[j].add(w)
    columns = [[0 if u == v else 1 << index[(1 << u) | (1 << v)] for v in range(10)]
               for u in range(10)]
    right_images = [span(row) for row in columns]
    count = survivors = 0
    for i, j in combinations(range(10), 2):
        # Unique reduced row echelon basis with lowest pivots i and j.
        left = [(1 << i) ^ v for v in span([1 << k for k in range(i+1,10) if k != j])]
        right = [(1 << j) ^ v for v in span([1 << k for k in range(j+1,10)])]
        for b in right:
            multiples = [right_images[k][b] for k in range(10)]
            for a in left:
                count += 1
                d = 0
                while a:
                    bit = a & -a
                    d ^= multiples[bit.bit_length()-1]
                    a ^= bit
                if any(not d & mask for mask in off_site):
                    continue
                survivors += 1
                wd = products(d)
                assert all(wd[k] not in forbidden[k] for k in range(1,8))
    assert (count, survivors) == (174251, 169667)
    print(f"All {count} decomposable forms; {survivors} survive three rational slices modulo R.")
    print("Independent quadratic factor parts in every surviving capacity have nonzero quartic product.")


if __name__ == '__main__':
    main()

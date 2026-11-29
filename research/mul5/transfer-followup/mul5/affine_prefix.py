"""Capacity of affine-product spans near the nine-dimensional Mul5 target.

Only Python's standard library is required. Work in the 45 squarefree
quadratic coefficients of ten Boolean variables, modulo affine functions.
"""
from collections import Counter, defaultdict
from itertools import combinations


N = 10
PAIRS = list(combinations(range(N), 2))
TARGET = sorted(
    (sum(1 << k for k, (i, j) in enumerate(PAIRS) if i < 5 <= j and i + j - 5 == s)
     for s in range(9)),
    reverse=True,
)


def reduce_rows(value, rows):
    for row in rows:
        value = min(value, value ^ row)
    return value


def rank(vectors):
    rows = []
    for vector in vectors:
        value = reduce_rows(vector, rows)
        if value:
            rows.append(value)
            rows.sort(reverse=True)
    return len(rows)


def affine_product_buckets():
    buckets = defaultdict(list)
    for a in range(1, 1 << N):
        for b in range(a + 1, 1 << N):
            # Exactly one basis for every plane of covectors: a < b < a+b.
            if b >= (a ^ b):
                continue
            form = sum(
                1 << k for k, (i, j) in enumerate(PAIRS)
                if ((a >> i & b >> j) ^ (a >> j & b >> i)) & 1
            )
            buckets[reduce_rows(form, TARGET)].append(form)
    return buckets


def large_planes(buckets):
    # At least nine blades, of which exactly three are in the zero bucket.
    # Thus the three nonzero buckets must together contain at least six.
    multiple = [c for c, forms in buckets.items() if c and len(forms) >= 2]
    # Every plane with two or more multiple buckets. With three multiple
    # buckets omit its two repeated representations.
    for a, b in combinations(multiple, 2):
        c = a ^ b
        if len(buckets.get(c, ())) >= 2 and max(a, b, c) != c:
            continue
        yield a, b, c
    # With at most one multiple bucket the only possible sizes are (4,1,1).
    for a in multiple:
        if len(buckets[a]) != 4:
            continue
        for b, forms in buckets.items():
            c = a ^ b
            if len(forms) == 1 and b < c and len(buckets.get(c, ())) == 1:
                yield a, b, c


def main():
    assert rank(TARGET) == 9
    buckets = affine_product_buckets()
    total = sum(map(len, buckets.values()))
    assert total == ((1 << N) - 1) * ((1 << N) - 2) // 6
    assert all(len(set(forms)) == len(forms) for forms in buckets.values())
    zero = buckets[0]
    assert len(zero) == rank(zero) == 3
    sizes = Counter(len(forms) for c, forms in buckets.items() if c)
    assert sizes == {1: 169607, 2: 2247, 3: 37, 4: 9}
    line_ranks = Counter(rank(zero + forms) for c, forms in buckets.items() if c)
    assert line_ranks == {4: 171857, 5: 33, 6: 10}
    plane_ranks = Counter()
    for a, b, c in large_planes(buckets):
        forms = zero + buckets[a] + buckets[b] + buckets.get(c, [])
        if len(forms) >= 9:
            plane_ranks[rank(forms)] += 1
    assert plane_ranks == {5: 96264, 6: 36516, 7: 1420, 8: 90}
    print(f"{total} affine-product quadratics; zero bucket rank {rank(zero)}")
    print("nonzero bucket sizes:", dict(sorted(sizes.items())))
    print("line ranks (occupied nonzero bucket):", dict(sorted(line_ranks.items())))
    print("plane ranks (at least nine blades):", dict(sorted(plane_ranks.items())))
    # A plane with fewer than nine blades has rank at most eight as well.
    print("maximum target intersection by projected dimension 0,1,2: 3,5,6")


if __name__ == "__main__":
    main()

"""Cover every coset of RM(2,5) by a truth table of weight at most six."""

from itertools import combinations


POINTS = range(32)
HIGH = tuple(i for i in POINTS if i.bit_count() > 2)


def syndrome(table):
    # Evaluate the coefficient of monomial S by its defining cube sum.
    return sum((sum((table >> x) & 1 for x in POINTS if x & s == x) % 2) << k
               for k, s in enumerate(HIGH))


def main():
    units = tuple(syndrome(1 << x) for x in POINTS)
    seen = {0}
    counts = [1]
    for size in range(1, 7):
        old_size = len(seen)
        for support in combinations(units, size):
            code = 0
            for column in support:
                code ^= column
            seen.add(code)
        counts.append(len(seen) - old_size)
    if len(seen) != 1 << len(HIGH):
        raise ValueError('a high-part coset lacks a weight-six representative')
    # Independently obtain unit columns by expanding the point indicator as
    # a product of x_i or 1+x_i, then propagate exact coset distances by BFS.
    columns = []
    for point in POINTS:
        monomials = {0}
        for i in range(5):
            multiples = {m | (1 << i) for m in monomials}
            monomials = multiples if point >> i & 1 else monomials | multiples
        columns.append(sum(1 << k for k, high in enumerate(HIGH) if high in monomials))
    reached, frontier = {0}, {0}
    sizes = [1]
    while len(reached) != 1 << len(HIGH):
        frontier = {word ^ column for word in frontier for column in columns} - reached
        if not frontier:
            raise ValueError('unit syndromes fail to span their quotient')
        sizes.append(len(frontier))
        reached.update(frontier)
    if sizes != counts:
        raise ValueError('independent coset-distance distributions disagree')
    print(f'{len(seen)} cosets; counts by least weight 0 through 6: {counts}')


if __name__ == '__main__':
    main()

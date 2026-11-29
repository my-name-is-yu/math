"""Audit the rank-one seven-gate birth graphs with truth vectors and pair lookups."""

from collections import defaultdict
from functools import lru_cache
from itertools import combinations

N = 7
SIZE = 1 << N
ONES = (1 << SIZE) - 1
PAIRS = tuple(combinations(range(N), 2))


def combinations_of(rows):
    out = [0]
    for r in rows:
        out.extend([q ^ r for q in out])
    return out


def parity_table(a):
    return sum(((a & x).bit_count() % 2) << x for x in range(SIZE))


LINEAR = tuple(parity_table(a) for a in range(SIZE))
COORD = tuple(LINEAR[1 << i] for i in range(N))
BASIS = tuple(COORD[i] & COORD[j] for i, j in PAIRS)
CHUNKS = tuple(combinations_of(BASIS[i:i+7]) for i in range(0, len(BASIS), 7))


def quadratic_table(word):
    return CHUNKS[0][word & 127] ^ CHUNKS[1][(word >> 7) & 127] ^ CHUNKS[2][word >> 14]


def low(table):
    # Remove the affine interpolation on the origin and unit vectors. Values
    # at pair sums in the residue are now its quadratic coefficients.
    centered = table ^ (ONES if table & 1 else 0)
    lin = sum(((centered >> (1 << i)) & 1) << i for i in range(N))
    residual = centered ^ LINEAR[lin]
    word = sum(((residual >> ((1 << i) | (1 << j))) & 1) << k
               for k, (i, j) in enumerate(PAIRS))
    return residual ^ quadratic_table(word), word


def reduce_coset(x, space):
    return min(x ^ b for b in space)


def may_be_hard(a, b):
    # Allow independent affine corrections to each symbol. Their union of
    # supports is below half iff a joint fiber has size above half.
    for l in LINEAR:
        u = a ^ l
        for m in LINEAR:
            v = b ^ m
            if any(t.bit_count() > 64 for t in
                   (u & v, u & ~v, ~u & v, ONES ^ (u | v))):
                return False
    return True


@lru_cache(maxsize=None)
def blade_or_zero(word):
    # Decompose an alternating form at any nonzero entry (i,j).
    # It is a blade exactly when the two corresponding rows give its wedge.
    if not word:
        return True
    pivot = (word & -word).bit_length() - 1
    i, j = PAIRS[pivot]
    rows = [0] * N
    for k, (a, b) in enumerate(PAIRS):
        if (word >> k) & 1:
            rows[a] |= 1 << b
            rows[b] |= 1 << a
    p, q = rows[i], rows[j]
    return all(((word >> k) & 1) == (((p >> a) & (q >> b)) ^ ((p >> b) & (q >> a))) % 2
               for k, (a, b) in enumerate(PAIRS))


def birth_graph(core):
    groups = defaultdict(set)
    symbols = [low(t)[1] for t in core]
    for i, j in combinations(range(1, 8), 2):
        if (i ^ j) < j or not may_be_hard(core[i], core[j]):
            continue
        for l in LINEAR:
            u = core[i] ^ l
            if u.bit_count() != 64:
                continue
            for m in LINEAR:
                v = core[j] ^ m
                if v.bit_count() != 64 or (u ^ v).bit_count() != 64:
                    continue
                g = u & v
                tails = (l & m, l & ~m, ~l & m, ONES ^ (l | m))
                if any(not 32 <= (g ^ c ^ t).bit_count() <= 96 for c in core for t in tails):
                    continue
                high, vertex = low(g)
                if high:
                    groups[high].add(reduce_coset(vertex, symbols))

    edges = defaultdict(set)
    triangles = 0
    for high, vertices in groups.items():
        neighbors = defaultdict(set)
        for a, b in combinations(sorted(vertices), 2):
            if any(blade_or_zero(a ^ b ^ s) for s in symbols):
                continue
            edges[reduce_coset(a ^ b, symbols)].add((high, a))
            neighbors[a].add(b)
        for a, ends in neighbors.items():
            triangles += sum(len(ends & neighbors.get(b, set())) for b in ends)
    return len(groups), sum(map(len, groups.values())), edges, triangles


def check_feedback(core, edges):
    symbols = [low(t)[1] for t in core]
    count = 0
    for r, states in edges.items():
        for d in core:
            first = quadratic_table(r) ^ d
            right_labels = combinations_of([low(first & x)[0] for x in COORD])
            by_label = defaultdict(list)
            for right_mask, label in enumerate(right_labels):
                by_label[label].append(right_mask)
            for second in core:
                left_labels = combinations_of([low(second & x)[0] for x in COORD])
                constant = low(first & second)[0]
                for high, vertex in states:
                    hit = False
                    for left_mask, left_label in enumerate(left_labels):
                        # L*M is quadratic. The two cubic contributions are
                        # compared as exact truth tables modulo quadratics.
                        want = high ^ constant ^ left_label
                        for right_mask in by_label.get(want, ()):
                            hit = True
                            t = (first ^ LINEAR[left_mask]) & (second ^ LINEAR[right_mask])
                            actual_high, q = low(t)
                            if actual_high != high:
                                raise ValueError('bad match in cubic lookup')
                            if not any(blade_or_zero(q ^ vertex ^ s ^ k)
                                       for s in symbols for k in (0, r)):
                                raise ValueError('a feedback return needs a second product')
                    count += hit
    return count


def main():
    charts = (
        ('disjoint', (16, 32)),
        ('shared', (1, 16)),
        ('diagonal', (5, 16)),
    )
    for name, (a, b) in charts:
        core = combinations_of([LINEAR[1] & LINEAR[2], LINEAR[4] & LINEAR[8],
                                LINEAR[a] & LINEAR[b]])
        n_high, n_vertex, edges, triangles = birth_graph(core)
        count = sum(map(len, edges.values()))
        if name == 'diagonal':
            if (n_high, n_vertex, count, len(edges), triangles) != (11880, 33840, 5112, 170, 0):
                raise ValueError('unexpected diagonal graph')
            feedback = check_feedback(core, edges)
            if feedback != 48:
                raise ValueError(f'unexpected feedback count {feedback}')
        elif count or triangles:
            raise ValueError(f'unexpected edges in {name} graph')
        print(f'{name}: {n_high} high classes, {n_vertex} vertices, {count} edges, '
              f'{triangles} triangles')
    print('48 soluble feedback configurations; each solved product has a one-product return')


if __name__ == '__main__':
    main()

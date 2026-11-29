"""Enumerate the eight-coordinate residual schedules for the five-AND bound."""

import argparse
import gzip
import json
from pathlib import Path
from collections import Counter
from functools import lru_cache
from itertools import combinations

N = 8
POINTS = 1 << N
INDICES = tuple(combinations(range(N), 2))
PAIR = tuple((1 << i) | (1 << j) for i, j in INDICES)
QUADRATIC = sum(1 << mask for mask in PAIR)
AFFINE = 1 | sum(1 << (1 << i) for i in range(N))
X = tuple(sum(1 << v for v in range(POINTS) if v & (1 << i)) for i in range(N))
FIRST = 1 << 3


def span(rows):
    values = [0]
    for row in rows:
        values += [row ^ value for value in values]
    return values


def mobius(value):
    for i, mask in enumerate(X):
        value ^= (value << (1 << i)) & mask
    return value


def normalize(value, space):
    return min(value ^ w for w in space)


def births(used, low, high):
    """Both affine parts are fresh coordinates; keep all nonlinear supplements."""
    old = span((*low, *high))
    available = list(map(mobius, old))
    seen = set()
    old_classes = {g & ~QUADRATIC for g in old}
    for p in available:
        for q in available:
            value = mobius((X[used] ^ p) & (X[used+1] ^ q)) & ~AFFINE
            if value & ~QUADRATIC not in old_classes:
                seen.add(normalize(value, old))
    return sorted(seen)


def returns(used, low, high):
    """One fresh coordinate forces the old factor of a return to be affine."""
    old_low = span(low)
    corrections = {g & ~QUADRATIC: g for g in span(high)}
    found = set()
    for p in span((*low, *high)):
        table = mobius(p) ^ X[used]
        # Multiplication by this fixed table is linear in the old affine factor.
        values = span([mobius(table & x) & ~AFFINE for x in X[:used]])
        for value in values[1:]:
            correction = corrections.get(value & ~QUADRATIC)
            if correction is not None:
                target = normalize(value ^ correction, old_low)
                if target:
                    found.add(target)
    return sorted(found)


def quadratic_word(anf):
    return sum(((anf >> pair) & 1) << k for k, pair in enumerate(PAIR))


def rows(word):
    matrix = [0] * N
    for k, (i, j) in enumerate(INDICES):
        if (word >> k) & 1:
            matrix[i] ^= 1 << j
            matrix[j] ^= 1 << i
    return matrix


def rank(matrix):
    basis = {}
    for v in matrix:
        while v and v.bit_length() in basis:
            v ^= basis[v.bit_length()]
        if v:
            basis[v.bit_length()] = v
    return len(basis)


@lru_cache(maxsize=None)
def polar_rank(word):
    return rank(rows(word))


def record(t, q, targets):
    # Quotient by the first blade, then sort the three nonzero cosets.
    a = quadratic_word(t) & ~1
    b = quadratic_word(q) & ~1
    targets.add(tuple(sorted((a, b, a ^ b)))[:2])


def enumerate_targets():
    by_schedule = {'HHQQ': set(), 'HQHQ': set()}
    first_highs = births(2, [FIRST], [])
    for h in first_highs:
        for j in births(4, [FIRST], [h]):
            for t in returns(6, [FIRST], [h, j]):
                for q in returns(7, [FIRST, t], [h, j]):
                    record(t, q, by_schedule['HHQQ'])
        for t in returns(4, [FIRST], [h]):
            for j in births(5, [FIRST, t], [h]):
                for q in returns(7, [FIRST, t], [h, j]):
                    record(t, q, by_schedule['HQHQ'])
    return by_schedule


def blade(a, b):
    return sum(((((a >> i) & (b >> j)) ^ ((a >> j) & (b >> i))) & 1) << k
               for k, (i, j) in enumerate(INDICES))


def factors(word):
    """Split an alternating form into symplectic blocks using a nonzero entry."""
    result = []
    while word:
        matrix = rows(word)
        i, j = INDICES[(word & -word).bit_length() - 1]
        p, q = matrix[i], matrix[j]
        result.append((p, q))
        word ^= blade(p, q)
    return result


@lru_cache(maxsize=None)
def rank_four_splits(word):
    # A rank-four form may have several decompositions into two blades.
    # Trying its own four-dimensional support suffices to find the witnesses.
    support_basis = []
    for row in rows(word):
        if rank(support_basis + [row]) > len(support_basis):
            support_basis.append(row)
    nonzero = sorted(span(support_basis))[1:]
    decompositions = []
    for a, b in combinations(nonzero, 2):
        if b > (a ^ b):
            continue
        remainder = word ^ blade(a, b)
        if polar_rank(remainder) == 2:
            decompositions.append([(a, b)] + factors(remainder))
    return decompositions


def make_record(a, b):
    cosets = (a, b, a ^ b)
    cheapest = sorted((min((v, v ^ 1), key=polar_rank) for v in cosets),
                      key=polar_rank)
    gates = [(1, 2)] + factors(cheapest[0]) + factors(cheapest[1])
    if len(gates) > 5:
        for v in cosets:
            other = next(w for w in cosets if w != v)
            for representative in (v, v ^ 1):
                if polar_rank(representative) != 4:
                    continue
                for first_pair in rank_four_splits(representative):
                    partial = [(1, 2), *first_pair]
                    for correction in span([blade(p, q) for p, q in partial]):
                        if polar_rank(other ^ correction) <= 4:
                            return record_for(a, b, partial + factors(other ^ correction))
        raise ValueError(f'five-product synthesis failed at {a}, {b}')
    return record_for(a, b, gates)


def record_for(a, b, gates):
    # The square terms of each product give the mask p & q of linear inputs.
    shadows = span([blade(p, q) for p, q in gates])
    linear = span([p & q for p, q in gates])
    outputs = []
    for desired in (1, a, b):
        selection = shadows.index(desired)
        outputs.append((selection << N) | linear[selection])
    return dict(target=[1, a, b], gates=gates, outputs=outputs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', type=Path, help='regenerate the gzip JSON-lines coefficient table')
    args = parser.parse_args()
    by_schedule = enumerate_targets()
    for schedule, targets in by_schedule.items():
        print(schedule, len(targets))
    targets = set.union(*by_schedule.values())
    costs = Counter()
    records = []
    for a, b in sorted(targets):
        r = sorted(min(polar_rank(q), polar_rank(q ^ 1)) for q in (a, b, a ^ b))
        cost = 1 + (r[0] + r[1]) // 2
        arity = rank(rows(1) + rows(a) + rows(b))
        costs[arity, cost] += 1
        records.append(make_record(a, b))
    print('arity, separate-product upper bound:', sorted(costs.items()))
    print('total', len(records), 'flat gate counts:',
          sorted(Counter(len(rec['gates']) for rec in records).items()))
    if args.write is not None:
        with args.write.open('wb') as raw:
            with gzip.GzipFile(filename='', fileobj=raw, mode='wb', mtime=0) as stream:
                for rec in records:
                    stream.write((json.dumps(rec, separators=(',', ':')) + '\n').encode('ascii'))


if __name__ == '__main__':
    main()

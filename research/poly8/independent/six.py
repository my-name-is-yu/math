"""Check the six-term profile proof. Run wang.py first to certify the input TSV."""

import argparse
import itertools
import subprocess
from collections import Counter
from functools import lru_cache
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ANCHORS = (1, 32, 63)
ANCHOR_BITS = sum(1 << f for f in ANCHORS)
ALL_OUTPUTS = (1 << 2048) - 1  # A bit per 11-bit polynomial.


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def multiply(a, b):
    value = 0
    for i in bits(a):
        value ^= b << i
    return value


def reverse(a, width):
    return sum(1 << (width - 1 - i) for i in bits(a))


def translate(a, width):
    # Horner substitution for x -> x+1 over F_2.
    value = 0
    for i in reversed(range(width)):
        value ^= (value << 1) ^ ((a >> i) & 1)
    return value


def dual_action(action):
    # Both primal generators are involutions, so the inverse transpose
    # on covectors is obtained by evaluation on the transformed basis.
    return tuple(sum(((f & action(1 << j, 6)).bit_count() % 2) << j
                     for j in range(6)) for f in range(64))


def geometry(bounds):
    dual = []
    for action in [reverse, translate]:
        perm = dual_action(action)
        for a in range(64):
            assert action(action(a, 6), 6) == a
            for b in range(64):
                assert multiply(action(a, 6), action(b, 6)) == action(multiply(a, b), 11)
                assert multiply(a, b) == multiply(b, a)
                assert (perm[a] & action(b, 6)).bit_count() % 2 == (a & b).bit_count() % 2
        assert {perm[f] for f in ANCHORS} == set(ANCHORS)
        dual.append(perm)

    group = {tuple(range(64))}
    pending = list(group)
    while pending:
        perm = pending.pop()
        for generator in dual:
            new = tuple(generator[v] for v in perm)
            if new not in group:
                group.add(new)
                pending.append(new)
    assert len(group) == 6
    assert len({tuple(p[a] for a in ANCHORS) for p in group}) == 6

    dims = Counter()
    for mask, bound in bounds.items():
        members = tuple(bits(mask))
        assert 0 in members and all(0 <= f < 64 for f in members)
        assert all(mask & (1 << (a ^ b)) for a in members for b in members)
        # Check exactly which ambient forms vanish on the restricted input.
        basis = generators(mask)
        orthogonal = [x for x in range(64) if all((x & f).bit_count() % 2 == 0 for f in basis)]
        assert all((f in members) == all((f & x).bit_count() % 2 == 0 for x in orthogonal)
                   for f in range(64))
        dims[len(members)] += 1
        for perm in dual:
            assert bounds[sum(1 << perm[f] for f in members)] == bound
    assert dims == {1: 1, 2: 63, 4: 651, 8: 1395, 16: 651, 32: 63, 64: 1}
    for f in range(1, 64):
        assert 16 - bounds[1 | (1 << f)] == (2 if f in ANCHORS else 1)

    def outer(a, b):
        return sum(b << (6 * i) for i in bits(a))

    slices = [sum(1 << (6*i+j) for i in range(6) for j in range(6) if i+j == k)
              for k in range(11)]
    hankel = {0}
    for h in slices:
        hankel |= {x ^ h for x in hankel}
    assert len(hankel) == 2048
    eval_products = {outer(f, f) for f in ANCHORS}
    assert {outer(a, b) for a in range(1, 64) for b in range(1, 64)} & hankel == eval_products
    span = {0}
    for matrix in eval_products:
        span |= {v ^ matrix for v in span}
    assert len(span) == 8
    # The three embeddings multiply by x, 1 and x+1, respectively.
    places = {1: 2, 32: 1, 63: 3}
    for f, factor in places.items():
        image = {multiply(factor, p) for p in range(32)}
        assert image == {a for a in range(64) if (a & f).bit_count() % 2 == 0}
    for p, q in itertools.product(places.values(), repeat=2):
        for a, b in itertools.product(range(32), repeat=2):
            assert multiply(multiply(p, a), multiply(q, b)) == multiply(multiply(p, q), multiply(a, b))
    return group


def read_profiles(executable, table, bounds):
    profiles = set()
    counts = Counter()
    with table.open() as certificates:
        run = subprocess.run([executable], stdin=certificates, capture_output=True,
                             check=True, text=True)
    for line in run.stdout.splitlines():
        duplicates, selected = map(int, line.split())
        assert duplicates & ~ANCHOR_BITS == 0 and selected & (1 | ANCHOR_BITS) == 0
        assert all((selected & e).bit_count() + (duplicates & e).bit_count()
                   + (ANCHOR_BITS & e).bit_count() <= 16 - bound for e, bound in bounds.items())
        profile = tuple(sorted((*ANCHORS, *bits(duplicates), *bits(selected))))
        assert len(profile) == 16 and profile not in profiles
        profiles.add(profile)
        counts[duplicates] += 1
    for n, expected in enumerate([3042, 102, 5, 0]):
        for subset in itertools.combinations(ANCHORS, n):
            assert counts[sum(1 << f for f in subset)] == expected
    return profiles


PRODUCT_SPACES = {a: sum(1 << multiply(a, b) for b in range(64)) for a in range(1, 64)}


def insert(basis, v):
    while v:
        i = v.bit_length() - 1
        if basis[i] == 0:
            basis[i] = v
            return
        v ^= basis[i]


@lru_cache(maxsize=None)
def generators(mask):
    basis = [0] * 11
    for x in bits(mask):
        insert(basis, x)
    return tuple(x for x in basis if x)


def present(basis, v):
    while v:
        p = basis[v.bit_length()-1]
        if p == 0:
            return False
        v ^= p
    return True


def output_filter(profile):
    sets = [ALL_OUTPUTS] * 16
    activity = {}
    for a, target in PRODUCT_SPACES.items():
        slots = [i for i, f in enumerate(profile) if (a & f).bit_count() % 2]
        activity[a] = slots
        assert len(slots) >= 6
        if len(slots) == 6:
            for i in slots:
                sets[i] &= target
    if min(sets) == 1:  # {0}
        return 'zero', sets
    for a, slots in activity.items():
        if any(sets[i] == ALL_OUTPUTS for i in slots):
            continue
        basis = [0] * 11
        for i in slots:
            for v in generators(sets[i]):
                insert(basis, v)
        if any(not present(basis, a << j) for j in range(6)):
            return 'span', sets
    return 'possible', sets


def final_coefficient(survivors):
    left = min(survivors)
    present_x = sum(1 << c for c in range(2048) if c & 2)
    # Test all pairs of active slots even without imposing a bijection.
    for right in sorted(survivors):
        left_sets, right_sets = survivors[left], survivors[right]
        active_pairs = [(i, j) for i, f in enumerate(left) for j, g in enumerate(right)
                        if f & 2 and g & 1]
        assert all(not (present_x & left_sets[i] & right_sets[j]) for i, j in active_pairs)
        print(f"  {len(active_pairs)} possible active pairs, all zero at coefficient x")
    assert multiply(2, 1) == 2


def upper():
    with (ROOT / 'nist6.txt').open() as witness:
        assert list(map(int, next(witness).split())) == [6, 17]
        rows = [line.split() for line in witness]
    assert len(rows) == 17
    for row in rows:
        assert list(map(len, row)) == [6, 6, 11] and all(set(col) <= {'0', '1'} for col in row)
    for i, j, k in itertools.product(range(6), range(6), range(11)):
        assert sum(a[i] == b[j] == c[k] == '1' for a, b, c in rows) % 2 == (i+j == k)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('bounds', type=Path)
    parser.add_argument('enumerator', type=Path)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    rows = [tuple(map(int, r.split())) for r in args.bounds.read_text().splitlines()]
    bounds = dict(rows)
    assert len(bounds) == len(rows) == 2825 and bounds[1] == 16
    group = geometry(bounds)
    profiles = read_profiles(args.enumerator.resolve(), args.bounds, bounds)
    unvisited = profiles.copy()
    results = Counter()
    survivors = {}
    while unvisited:
        seed = next(iter(unvisited))
        orbit = {tuple(sorted(perm[f] for f in seed)) for perm in group}
        assert orbit <= unvisited
        unvisited -= orbit
        status, _ = output_filter(seed)
        results[status] += 1
        for p in orbit:
            result, sets = output_filter(p)
            assert result == status
            if result == 'possible':
                survivors[p] = sets
    assert results == {'zero': 548, 'span': 29, 'possible': 1}
    assert len(profiles) == 3363 and len(survivors) == 2
    print("All eight duplicate-anchor choices: 3042, 3 x 102, 3 x 5, 0.")
    print("3363 oriented profiles; 578 orbits: 548 zero, 29 deficient, 1 remaining.")
    for profile in sorted(survivors):
        print(" ", *profile)
    final_coefficient(survivors)
    upper()
    print("Six terms: rank 16 excluded; 396 identities certify rank at most 17.")


if __name__ == '__main__':
    main()

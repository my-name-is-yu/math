#!/usr/bin/env python3
"""Check a cover of six-input restrictions and affine-product lifts of seven more bases.

This uses upper circuits only. It does not assume optimality of the six-input
tables or enumerate equivalence classes of seven-input maps.
"""
from collections import Counter
from functools import cache
import gzip
from itertools import combinations, product
import json

from verify_lifts import BASE, HERE, X, check_circuit, select, sums

PAIRS = tuple(combinations(range(6), 2))


def wedge(a, b):
    return sum(((((a >> i) & (b >> j)) ^ ((b >> i) & (a >> j))) & 1) << k
               for k, (i, j) in enumerate(PAIRS))


@cache
def action(columns):
    assert len(columns) == 6 and set(sums(columns)) == set(range(64))
    # Pull back the polar matrix by congruence, working on coefficient rows.
    transposed = [sum(((columns[j] >> i) & 1) << j for j in range(6)) for i in range(6)]
    images = [wedge(transposed[i], transposed[j]) for i, j in PAIRS]
    low, high = sums(images[:8]), sums(images[8:])
    return lambda q: low[q & 255] ^ high[q >> 8]


def check_cover():
    data = json.loads(gzip.decompress((HERE/'six-input-cover.json.gz').read_bytes()))
    cost = {}
    for row in data['circuits']:
        base = tuple(row['forms'])
        assert len(base) == 3 and len(set(sums(base))) == 8 and base not in cost
        wires = list(X[:6])
        for a, b in row['gates']:
            wires.append(select(a, X[:6]) & select(b, X[:6]))
        monomials = [X[i] & X[j] for i, j in PAIRS]
        assert [select(m, wires) for m in row['outputs']] == [select(q, monomials) for q in base]
        cost[base] = len(row['gates'])
    assert len(cost) == 144 and max(cost.values()) == 6
    flags = {tuple(r['prefix']): r for r in data['flags']}
    assert len(flags) == len(data['flags']) == 28
    current = {(): 1}
    for _ in range(3):
        next_level = {}
        for prefix in current:
            row = flags.pop(prefix)
            space = set(sums(prefix))
            labels = [min(q ^ t for t in space) for q in range(1 << 15)]
            maps = [action(tuple(m)) for m in row['maps']]
            assert all({g(t) for t in space} == space for g in maps)
            visited = {0}
            for rep in row['representatives']:
                assert rep == labels[rep] and rep not in visited
                orbit = {rep}
                todo = [rep]
                while todo:
                    x = todo.pop()
                    for g in maps:
                        y = labels[g(x)]
                        if y not in orbit:
                            orbit.add(y)
                            todo.append(y)
                assert orbit.isdisjoint(visited)
                visited |= orbit
                next_level[(*prefix, rep)] = current[prefix] * len(orbit)
            assert visited == set(labels)
        current = next_level
    assert not flags and len(current) == 1328
    pair_prefixes = {f[:2] for f in current}
    cheap_extensions = set()
    targets = Counter()
    for row in data['changes']:
        terminal, target = tuple(row['flag']), tuple(row['target'])
        flags_at_target = current.pop(terminal)
        g = action(tuple(row['inputs']))
        assert {g(t) for t in sums(terminal)} == set(sums(target))
        targets[target] += flags_at_target
        if cost[target] <= 5:
            cheap_extensions.add(terminal[:2])
    assert not current and set(targets) == set(cost)
    assert cheap_extensions == pair_prefixes
    assert sum(targets.values()) == 21 * 209386049731
    return {t for t in targets if cost[t] == 6}, targets


def check_lifts():
    # (a+u*z)(b+v*z) differs from ab by z*(u*b+v*a), up to a free affine bit.
    for a, b, u, v, z in product(range(2), repeat=5):
        assert ((a^(u&z)) & (b^(v&z))) == ((a&b) ^ (z & ((u&b) ^ (v&a) ^ (u&v))))
    factors = {wedge(a,b): (a,b) for a,b in combinations(range(1,64), 2) if b < (a^b)}
    assert len(factors) == 651
    bases_checked = set()
    for line in (HERE/'other-bases.jsonl').read_text().splitlines():
        row = json.loads(line)
        target = tuple(row['base'])
        assert target not in bases_checked and len(target) == 3
        bases_checked.add(target)
        seen = bytearray(1 << 18)
        for basis in row['bases']:
            words = sums(basis)
            assert len(words) == len(set(words)) == 64
            outputs = [words.index(t) for t in target]
            # Independently evaluate this base member on all assignments, then
            # enumerate every simultaneous choice of the twelve z coefficients.
            gates = [factors[d] for d in basis]
            table_masks = []
            for out in outputs:
                linear = select(out, [a&b for a,b in gates])
                table_masks.append((out << 7) ^ linear)
            check_circuit({'slope': 0, 'gates': gates, 'outputs': table_masks}, True, 6, target)
            columns = []
            for j, (a,b) in enumerate(gates):
                for v in (a,b):
                    columns.append(sum((v if o >> j & 1 else 0) << (6*i) for i,o in enumerate(outputs)))
            for slope in sums(columns):
                seen[slope] = 1
        assert all(seen)
    return bases_checked


def main():
    hard, _ = check_cover()
    additional = check_lifts()
    assert len(hard) == 8 and hard == additional | {BASE} and len(additional) == 7
    print('1328 covered flags, 144 terminal targets; seven more bases each lift all 262144 slopes with six products.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable Python assertions')
    main()

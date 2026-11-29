#!/usr/bin/env python3
"""Check the slope cover, all literal upper circuits and the exceptional flat lower bounds.

The lower check works directly on seven inputs, without selecting a circuit on a
slice. The unrestricted-to-flat reduction has its own finite checks and proof.
"""
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE = (16897, 692, 1356)
PAIRS = tuple(combinations(range(7), 2))
X = [sum(((x >> i) & 1) << x for x in range(128)) for i in range(7)]
MONOMIALS = [X[i] & X[j] for i, j in PAIRS]


def select(mask, rows):
    assert 0 <= mask < 1 << len(rows)
    result = 0
    while mask:
        one = mask & -mask
        result ^= rows[one.bit_length() - 1]
        mask ^= one
    return result


def sums(rows):
    values = [0]
    for x in rows:
        values += [v ^ x for v in values]
    return values


def parity(x):
    return x.bit_count() % 2


def seven_forms(slope, base=BASE):
    forms = []
    for i, q in enumerate(base):
        words = dict(zip(combinations(range(6), 2), ((q >> j) & 1 for j in range(15))))
        for a in range(6):
            words[a, 6] = (slope >> (6*i + a)) & 1
        forms.append(sum(words[p] << j for j, p in enumerate(PAIRS)))
    return forms


def polar(q, direction):
    image = 0
    for k, (i, j) in enumerate(PAIRS):
        if q >> k & 1:
            image ^= ((direction >> i & 1) << j) ^ ((direction >> j & 1) << i)
    return image


def check_circuit(record, flat, length, base=BASE):
    gates, outputs = record['gates'], record['outputs']
    assert len(gates) == length and len(outputs) == 3
    wires = list(X)
    for a, b in gates:
        source = X if flat else wires
        wires.append(select(a, source) & select(b, source))
    target = [select(q, MONOMIALS) for q in seven_forms(record['slope'], base)]
    assert [select(m, wires) for m in outputs] == target
    if not flat:
        def high(truth):
            for i, x in enumerate(X):
                truth ^= (truth & ~x) << (1 << i)
            return truth & sum(1 << m for m in range(128) if m.bit_count() > 2)
        parts = [high(w) for w in wires[7:]]
        assert parts[:-2] == [0]*(length-2) and parts[-2] == parts[-1] != 0


def blade(a, b):
    return sum(((((a >> i) & (b >> j)) ^ ((a >> j) & (b >> i))) & 1) << k
               for k, (i, j) in enumerate(PAIRS))


PLANES = {blade(a, b): (a, b) for a, b in combinations(range(1, 128), 2) if b < (a ^ b)}


@cache
def decompositions(q):
    # Equality in rank(q) <= 2+2+2 forces all six linear factors to lie
    # in the polar image of q, the annihilator of its unique radical.
    rad = [v for v in range(1, 128) if not polar(q, v)]
    assert len(rad) == 1
    r = rad[0]
    eligible = [d for d, (a, b) in PLANES.items() if not (parity(a & r) or parity(b & r))]
    assert len(eligible) == 651
    eligible_set = set(eligible)
    triples = []
    for a, b in combinations(sorted(eligible), 2):
        c = q ^ a ^ b
        if b < c and c in eligible_set:
            triples.append((a, b, c))
    assert len(triples) == 1120
    return triples


def profiles():
    valid = [c for c in combinations_with_replacement(range(8), 6)
             if all(sum(parity(x & v) for x in c) >= 3 for v in range(1, 8))]
    assert len(valid) == 7 and all(len(set(c)) == 6 and 0 not in c for c in valid)
    return valid


def exclude_six(forms, codes):
    words = sums(forms)
    for c in codes:
        support = {v: [i for i, col in enumerate(c) if parity(v & col)] for v in range(1, 8)}
        u, v = [v for v, supp in support.items() if len(supp) == 3][:2]
        common, = set(support[u]) & set(support[v])
        missing, = set(range(6)) - set(support[u]) - set(support[v])
        w = next(x for x in support if x not in (u, v, u ^ v) and missing in support[x])
        left = [common] + [i for i in support[u] if i != common]
        right = [common] + [i for i in support[v] if i != common]
        indexed = {}
        for triple in decompositions(words[v]):
            for a, b, d in permutations(triple):
                indexed.setdefault(a, []).append((b, d))
        assigned = [0]*6
        for triple in decompositions(words[u]):
            for order in permutations(triple):
                for i, value in zip(left, order):
                    assigned[i] = value
                for b, d in indexed.get(order[0], ()):
                    assigned[right[1]], assigned[right[2]] = b, d
                    required = words[w]
                    for i in support[w]:
                        if i != missing:
                            required ^= assigned[i]
                    assert required not in PLANES, "six-product solution"


def radical_obstruction(forms):
    words = sums(forms)
    radicals = [0]
    for q in words[1:]:
        r, = [x for x in range(1,128) if polar(q,x) == 0]
        radicals.append(r)
    # In a hypothetical six-product representation, the four weight-three
    # rows through a missing coefficient column have zero polar restriction
    # to the span of their four radicals whenever the four radicals sum to zero.
    for missing in range(1,8):
        a,b,c,d = [v for v in range(1,8) if parity(v & missing)]
        assert radicals[a] ^ radicals[b] ^ radicals[c] ^ radicals[d] == 0
        assert parity(polar(words[a], radicals[b]) & radicals[c])


def rows(name):
    return [json.loads(s) for s in (HERE / name).read_text().splitlines()]


def main():
    assert len(PLANES) == 2667
    base = seven_forms(0)
    assert all([v for v in range(1, 128) if not polar(q, v)] == [64] for q in sums(base)[1:])
    # x -> x + z*b changes the slope by this polar triple and a free multiple of z.
    shears = [sum(polar(q, b) << (6*i) for i, q in enumerate(base)) for b in range(64)]
    seen = bytearray(1 << 18)
    upper, exceptions = rows('upper.jsonl'), rows('exceptions.jsonl')
    codes = profiles()
    for record in upper + exceptions:
        r = record['slope']
        orbit = [r ^ h for h in shears]
        assert len(set(orbit)) == 64 and min(orbit) == r and not any(seen[s] for s in orbit)
        for s in orbit:
            seen[s] = 1
        if 'quadratic' not in record:
            check_circuit(record, True, 6)
        else:
            check_circuit(record, False, 7)
            assert record['quadratic']['slope'] == r
            check_circuit(record['quadratic'], True, 7)
            exclude_six(seven_forms(r), codes)
            radical_obstruction(seven_forms(r))
    assert all(seen) and (len(upper), len(exceptions)) == (4088, 8)
    print('262144 slopes; 261632 flat six-product circuits; 512 require seven flat products.')
    print('Eight nonlinear seven-gate witnesses: equal nonzero high parts; all outputs checked on 128 inputs.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable Python assertions')
    main()

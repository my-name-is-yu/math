#!/usr/bin/env python3
"""Check the four-output separation and all four corrections of its returns.

The verifier evaluates literal circuits on 64 assignments and examines every
quadratic ambient space allowed by the gate budget. It permits reuse by
semantic quadratic circuits. It does not classify arbitrary four-output maps.
"""
import json
from collections import Counter, defaultdict
from itertools import combinations, product
from pathlib import Path
from time import perf_counter


PAIR = tuple(combinations(range(6), 2))
ALL = (1 << 64) - 1
X = tuple(sum(((x >> i) & 1) << x for x in range(64)) for i in range(6))
MONOMIALS = [X[i] & X[j] for i, j in PAIR]


def sums(rows):
    words = [0]
    for row in rows:
        words += [v ^ row for v in words]
    return words


def select(mask, wires):
    assert 0 <= mask < 1 << len(wires)
    result = 0
    for i, w in enumerate(wires):
        if mask >> i & 1:
            result ^= w
    return result


def circuit(gates, outputs, flat=False):
    wires = list(X)
    for a, b in gates:
        available = X if flat else wires
        wires.append(select(a, available) & select(b, available))
    return wires[6:], [select(mask, wires) for mask in outputs]


def mobius(table):
    for i, variable in enumerate(X):
        table ^= (table & (ALL ^ variable)) << (1 << i)
    return table


def rank(columns):
    image = {0}
    for column in columns:
        image |= {x ^ column for x in image}
    return len(image).bit_length() - 1


def alternating_rank(form):
    columns = [0] * 6
    for bit, (i, j) in enumerate(PAIR):
        if form >> bit & 1:
            columns[i] |= 1 << j
            columns[j] |= 1 << i
    return rank(columns)


def check_flattening(truths):
    # At a gate with quadratic factors and quadratic product, four quadratic
    # fiber indicators partition the cube. A fiber of weight <=16 equals an
    # affine product. Its XOR with the gate value is a previous wire.
    affine = sums([*X, ALL])
    actual = {u & v for u in affine for v in affine}
    light = {f for t in truths for a in affine if (f := t ^ a).bit_count() <= 16}
    assert len(light) == 2605 and light <= actual
    for p, q in product((0, 1), repeat=2):
        v = p & q
        assert sum((v, v ^ p, v ^ q, 1 ^ v ^ p ^ q)) == 1
    return {mobius(f) & QUAD for f in actual}


QUAD = sum(1 << ((1 << i) | (1 << j)) for i, j in PAIR)
HIGH = sum(1 << m for m in range(64) if m.bit_count() > 2)


def labels_for(target):
    # Assign each coset its minimum 15-bit representative. The quotient
    # labels form a linear complement (the non-pivot positions of T).
    labels = [-1] * (1 << 15)
    quotient = []
    for value in range(1 << 15):
        if labels[value] != -1:
            continue
        quotient.append(value)
        for t in target:
            labels[value ^ t] = value
    assert len(quotient) == 2048
    # Validate linearity of the chosen representatives on a vector-space basis.
    assert all(labels[x ^ (1 << j)] == labels[x] ^ labels[1 << j]
               for x in range(1 << 15) for j in range(15))
    return labels, quotient


def check_lower(forms, decomposable, six):
    target = set(sums(forms))
    assert len(target) == 16 and target.isdisjoint(decomposable)
    label, quotient = labels_for(target)
    buckets = defaultdict(list)
    for d in decomposable:
        buckets[label[d]].append(d)
    assert not buckets[0]
    # At most five affine products permit at most one quotient direction.
    assert all(not target <= set(sums(group)) for group in buckets.values())
    if not six:
        return
    assert Counter(len(group) for key, group in buckets.items() if key) == {1: 541, 2: 40, 3: 10}
    # With six products the quotient may have dimension two. Visit each plane
    # {0,a,b,a+b} exactly once in increasing order of its nonzero labels.
    checked = 0
    heavy = Counter()
    for a, b in combinations(quotient[1:], 2):
        c = a ^ b
        if b >= c:
            continue
        checked += 1
        rows = buckets[a] + buckets[b] + buckets[c]
        if len(rows) < 6:
            # If the image of these generators has dimension <2, the
            # one-direction check above applies. Otherwise 4+2 are needed.
            continue
        generated = set(sums(rows))
        assert not target <= generated
        heavy[len(rows), len(generated).bit_length() - 1] += 1
    assert checked == 698027
    assert heavy == {(7, 5): 72, (7, 4): 15, (9, 4): 10}
    print(f"All {checked:,} quotient planes checked; {sum(heavy.values())} carry six or more products.")
    print("Product count and span rank in those planes:", dict(sorted(heavy.items())))


def main():
    start = perf_counter()
    cert = json.loads(Path(__file__).with_name("certificates.json").read_text())
    truths = sums(MONOMIALS)
    flatten = check_flattening(truths)
    ranks = [alternating_rank(q) for q in range(1 << 15)]
    decomposable = {q for q, r in enumerate(ranks) if r == 2}
    assert len(decomposable) == 651
    assert {mobius(truths[q]) for q in decomposable | {0}} == flatten
    assert len(cert["unrestricted_gates"]) == 6
    twists = set(product(range(2), repeat=2))
    for variant in cert["variants"]:
        s, t = variant["twist"]
        twists.remove((s, t))
        gap = (s, t) == (0, 1)
        forms = [578, 513, 4693 ^ (s * 5), 1827 ^ (t * 5)]
        assert variant["quadratic_words"] == forms
        intermediate, actual = circuit(cert["unrestricted_gates"], variant["unrestricted_outputs"])
        u, v, raw_w, h, h_r, h_t = intermediate
        w = raw_w ^ X[0]
        core = set(sums([u, v, w]))
        plane = set(sums([u ^ w, u ^ v]))
        assert len(core) == 8 and len(plane) == 4 and core == plane | {z ^ u for z in plane}
        assert actual == [u ^ w, u ^ v, h ^ h_r ^ (u if s else 0), h ^ h_t ^ (u if t else 0)]
        high = [mobius(g) & HIGH for g in intermediate]
        assert high[:3] == [0, 0, 0] and high[3] != 0 and high[3:] == [high[3]] * 3
        flat = variant["affine_products"]
        assert len(flat["gates"]) == 6 + gap
        _, upper = circuit(flat["gates"], flat["outputs"], flat=True)
        assert upper == actual == [truths[q] for q in forms]
        check_lower(forms, decomposable, gap)
        old = set(sums([1, 512, 579, 4631, 1889]))
        assert len(old & set(sums(forms))) == (16 if (s, t) == (0, 0) else 8)
        if gap:
            assert set(forms[:3]) <= old and forms[3] not in old
            assert Counter(ranks[q] for q in sums(forms)) == {0: 1, 4: 7, 6: 8}
        print(f"({s},{t}): unrestricted 6, quadratic {len(flat['gates'])}; 64 inputs agree.")
    assert not twists
    print(f"Elapsed {perf_counter() - start:.2f} s")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run the checker without Python optimization")
    main()

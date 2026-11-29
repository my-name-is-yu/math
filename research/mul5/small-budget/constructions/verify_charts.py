"""Replay literal circuits on the cube and count full quadratic readout spaces."""
import json
from collections import Counter
from itertools import combinations, product
from pathlib import Path


def xor_mask(mask, wires):
    assert 0 <= mask < 1 << len(wires)
    value = 0
    while mask:
        bit = mask & -mask
        value ^= wires[bit.bit_length() - 1]
        mask ^= bit
    return value


def mobius_masks(n):
    return [sum(1 << x for x in range(1 << n) if x >> i & 1) for i in range(n)]


def anf(truth, masks):
    for i, mask in enumerate(masks):
        truth ^= (truth << (1 << i)) & mask
    return truth


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            p = row.bit_length()
            if p not in pivots:
                pivots[p] = row
                break
            row ^= pivots[p]
    return len(pivots)


def canonical(rows):
    pivots = {}
    for row in rows:
        for bit in sorted(pivots, reverse=True):
            if row >> bit & 1:
                row ^= pivots[bit]
        if row:
            bit = row.bit_length() - 1
            for i in pivots:
                if pivots[i] >> bit & 1:
                    pivots[i] ^= row
            pivots[bit] = row
    return tuple(sorted(pivots.values()))


def check_chart(chart, prefix_pairs, edge_pairs):
    n = chart["inputs"]
    variables = mobius_masks(n)
    linear = [xor_mask(i, variables) for i in range(1 << n)]
    prefix = [linear[a] & linear[b] for a, b in prefix_pairs]
    edges = [linear[a] & linear[b] for a, b in edge_pairs]
    assert [xor_mask(mask, edges) for mask in (1, 8, 15)] == prefix
    assert rank(prefix) == 3

    high_mask = sum(1 << x for x in range(1 << n) if x.bit_count() >= 3)
    quadratic_mask = sum(1 << x for x in range(1 << n) if x.bit_count() == 2)
    anchors = [(3, 5, 16, 32), (3, 4, 16 if n == 7 else 128, 64)]
    if n == 7:
        anchors.append((3, 1, 16, 96))
    assert len(chart["classes"]) == len(anchors)
    shadow_truths, low_parts = [], []
    for (p, q, e, f), table in zip(anchors, chart["classes"]):
        base_l, base_r = xor_mask(p, prefix) ^ linear[e], xor_mask(q, prefix) ^ linear[f]
        # Take the actual higher-degree ANF and invert it to a truth table.
        high = anf(base_l & base_r, variables) & high_mask
        shadow = anf(high, variables)
        assert high != 0
        expected = {(e ^ l, f ^ m) for l in range(1 << n) for m in range(1 << n)
                    if (anf((base_l ^ linear[l]) & (base_r ^ linear[m]), variables)
                        & high_mask) == high}
        assert len(table) == len(expected) == 16
        assert {(l, r) for _, _, l, r, _ in table} == expected
        lows = []
        for left, right, l, r, correction in table:
            assert (left, right) == (l | p << n, r | q << n)
            actual = xor_mask(left, variables + prefix) & xor_mask(right, variables + prefix)
            flat = (linear[l] & linear[r]) ^ xor_mask(correction, edges)
            assert (actual ^ flat) == shadow
            lows.append(anf(flat, variables) & quadratic_mask)
        shadow_truths.append(shadow)
        low_parts.append(lows)
    assert rank(shadow_truths) == 2
    if n == 7:
        assert shadow_truths[0] ^ shadow_truths[1] == shadow_truths[2]
    sizes = (2, 2, 1) if n == 7 else (3, 2)
    histogram = Counter()
    distinct = set()
    core = [anf(g, variables) & quadratic_mask for g in prefix]
    for selection in product(*(combinations(lows, size) for lows, size in zip(low_parts, sizes))):
        # Even parity within each class, plus the unique three-class relation.
        returns = [group[0] ^ v for group in selection for v in group[1:]]
        if n == 7:
            returns.append(selection[0][0] ^ selection[1][0] ^ selection[2][0])
        space = canonical(core + returns)
        histogram[len(space)] += 1
        distinct.add(space)
    return dict(sorted(histogram.items())), dict(sorted(Counter(map(len, distinct)).items()))


if __name__ == "__main__":
    data = json.loads(Path(__file__).with_name("charts.json").read_text())
    assert data["prefix"] == [[1, 2], [4, 8], [5, 10]]
    assert data["edges"] == [[1, 2], [1, 8], [2, 4], [4, 8]]
    assert [chart["inputs"] for chart in data["charts"]] == [7, 8]
    for chart in data["charts"]:
        counts, distinct = check_chart(chart, data["prefix"], data["edges"])
        print(chart["inputs"], "inputs;", sum(counts.values()), "selections;", counts,
              "distinct spaces by dimension", distinct)

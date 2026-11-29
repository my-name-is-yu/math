"""Independently check upper circuits, lower quotient planes and shift transports."""
import json
from collections import Counter
from itertools import combinations
from pathlib import Path

from verify_charts import anf, mobius_masks, rank, xor_mask
from verify_eight import PAIRS

HERE = Path(__file__).resolve().parent


def symbol(truth, variables):
    value = anf(truth, variables)
    return sum(((value >> ((1 << i) | (1 << j))) & 1) << k for k, (i, j) in enumerate(PAIRS))


def sum_spaces(a, b):
    return sum(1 << x for x in {i ^ j for i in range(8) if (a >> i) & 1
                                for j in range(8) if (b >> j) & 1})


def exclude_eight(target, blades):
    # Each blade bucket gives a space of differences in the three-dimensional
    # quotient of the target by the known internal blades.
    coordinate = {xor_mask(i, target): i >> 3 for i in range(64)}
    assert len(coordinate) == 64
    pivots = []
    for v in target:
        for bit, row in pivots:
            if (v >> bit) & 1:
                v ^= row
        pivots.append((v.bit_length() - 1, v))
        pivots.sort(reverse=True)
    first = {}
    difference = {}
    for blade in blades:
        key = blade
        for bit, row in pivots:
            if (key >> bit) & 1:
                key ^= row
        if key not in first:
            first[key] = blade
            difference[key] = 1  # only the zero return direction
        else:
            d = coordinate[first[key] ^ blade]
            difference[key] = ADD[difference[key], d]
    assert coordinate[first[0]] == 0 and difference.pop(0) == 1
    del first[0]
    assert 255 not in difference.values()  # all lines fail
    nontrivial = [key for key, space in difference.items() if space != 1]
    for a in nontrivial:
        for b in (first if difference[a].bit_count() >= 4 else nontrivial):
            if a == b:
                continue
            c = a ^ b
            available = MERGE[difference[a], difference[b]]
            if c in first:
                available = MERGE[available, difference[c]]
                relation = coordinate[first[a] ^ first[b] ^ first[c]]
                available = ADD[available, relation]
            assert available != 255


# A space is an eight-bit membership mask for a subspace of F_2^3.
SPACES = [s for s in range(1, 256, 2) if sum_spaces(s, s) == s]
MERGE = {(a, b): sum_spaces(a, b) for a in SPACES for b in SPACES}
ADD = {(a, v): MERGE[a, 1 | (1 << v)] for a in SPACES for v in range(8)}


def main():
    data = json.loads((HERE / "charts.json").read_text())
    chart = data["charts"][1]
    variables = mobius_masks(8)
    linear = [xor_mask(i, variables) for i in range(256)]
    prefix = [linear[a] & linear[b] for a, b in data["prefix"]]
    rows = chart["classes"]
    original = []
    offsets = []
    for group in rows:
        original.append([xor_mask(a, variables+prefix) & xor_mask(b, variables+prefix)
                         for a, b, _, _, _ in group])
        offsets.append([(l ^ group[0][2], r ^ group[0][3]) for _, _, l, r, _ in group])
    # Shifting e,f by a class-A pair, or h,g by a class-B pair,
    # fixes the core and the other class. Check the row permutations.
    assert [(g[0][2], g[0][3]) for g in rows] == [(16, 32), (128, 64)]
    for group, diffs in zip(rows, offsets):
        for k, (left, right) in enumerate(diffs):
            assert max(left, right) < 16
            for i, (a, b, _, _, _) in enumerate(group):
                assert group[i ^ k][:2] == [a ^ left, b ^ right]
    triple_orbits = Counter()
    pair_orbits = Counter()
    for indices in combinations(range(16), 3):
        a, b = sorted(i ^ j for i, j in combinations(indices, 2))[:2]
        assert any({v ^ t for v in indices} == {0, a, b} for t in indices)
        triple_orbits[a, b] += 1
    for i, j in combinations(range(16), 2):
        pair_orbits[i ^ j] += 1
    assert set(triple_orbits.values()) == {16} and set(pair_orbits.values()) == {8}
    remaining = {(a, b, c) for a, b in triple_orbits for c in pair_orbits}
    assert len(remaining) == 525

    blades = {symbol(linear[a] & linear[b], variables) for a, b in combinations(range(1, 256), 2)
              if (a ^ b) > b}
    assert len(blades) == 10795
    counts = Counter()
    for line in (HERE / "eight-covers.jsonl").read_text().splitlines():
        (a, b, c), certificate = json.loads(line)
        remaining.remove((a, b, c))
        f, g = original
        output = prefix + [f[0] ^ f[a], f[0] ^ f[b], g[0] ^ g[c]]
        target = [symbol(t, variables) for t in output]
        assert rank(target) == 6
        rows_polar = []
        for word in target:
            polar = [0] * 8
            for k, (i, j) in enumerate(PAIRS):
                if word >> k & 1:
                    polar[i] ^= 1 << j
                    polar[j] ^= 1 << i
            rows_polar.extend(polar)
        ess = rank(rows_polar)
        if certificate is None:
            exclude_eight(target, blades)
            bound = 9
        else:
            gates, masks = certificate
            assert len(gates) <= 8
            flat = [linear[i] & linear[j] for i, j in gates]
            assert [xor_mask(m, variables + flat) for m in masks] == output
            bound = 8
        counts[bound, ess] += 1
    assert not remaining
    assert counts == {(8, 7): 105, (8, 8): 324, (9, 8): 96}
    print("525 representatives, 128 selections each;", sorted(counts.items()))


if __name__ == "__main__":
    main()

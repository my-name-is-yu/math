"""Check the common-tail translations and the polar-rank profiles of 14,400 charts."""
from collections import Counter
from functools import cache
from itertools import combinations
import json
from pathlib import Path

from verify_charts import anf, mobius_masks, rank, xor_mask

PAIRS = list(combinations(range(7), 2))


def symbol(t, variables):
    coefficients = anf(t, variables)
    return sum(((coefficients >> ((1 << i) | (1 << j))) & 1) << k
               for k, (i, j) in enumerate(PAIRS))


@cache
def polar_rank(word):
    polar = [0] * 7
    for k, (i, j) in enumerate(PAIRS):
        if word >> k & 1:
            polar[i] ^= 1 << j
            polar[j] ^= 1 << i
    return rank(polar)


def main():
    data = json.loads(Path(__file__).with_name("charts.json").read_text())
    groups = data["charts"][0]["classes"]
    # Class A uses e,f, class B uses e,g, class C uses e,f+g.
    assert [(g[0][2], g[0][3]) for g in groups] == [(16, 32), (16, 64), (16, 96)]
    # In each class each possible shift of e specifies exactly one shift
    # of its other tail. Check the induced permutation on literal operands.
    suffixes = []
    for group in groups:
        by_left = {row[2] ^ group[0][2]: row[3] ^ group[0][3] for row in group}
        assert set(by_left) == set(range(16)) and max(by_left.values()) < 16
        suffixes.append(by_left)
    for t in range(16):
        m, n, s = [values[t] for values in suffixes]
        assert m ^ n == s
        for group, right in zip(groups, (m, n, s)):
            transformed = {(l ^ t, r ^ right) for l, r, _, _, _ in group}
            assert transformed == {(l, r) for l, r, _, _, _ in group}
        matching = [row for row in groups[2] if row[2] == groups[2][0][2] ^ t]
        assert len(matching) == 1
        assert [matching[0][0] ^ t, matching[0][1] ^ s] == groups[2][0][:2]

    variables = mobius_masks(7)
    linear = [xor_mask(i, variables) for i in range(128)]
    prefix = [linear[a] & linear[b] for a, b in data["prefix"]]
    actual = [[xor_mask(l, variables+prefix) & xor_mask(r, variables+prefix)
               for l, r, _, _, _ in group] for group in groups]
    A, B, C = actual
    core = [symbol(t, variables) for t in prefix]
    assert rank(core) == 3
    assert all(polar_rank(t) == 2 for t in core)
    assert all(not (word >> k & 1) or max(i, j) < 4
               for word in core for k, (i, j) in enumerate(PAIRS))
    # The pure quadratic part is linear on all functions, including the
    # individual high products. Their selected parity returns are quadratic.
    a_words, b_words, c_words = [[symbol(t, variables) for t in g] for g in (A, B, C)]
    pairs = list(combinations(range(16), 2))
    counts = Counter()
    for i, j in pairs:
        prefix_return = core + [a_words[i] ^ a_words[j]]
        for k, l in pairs:
            target = prefix_return + [b_words[k] ^ b_words[l], a_words[i] ^ b_words[k] ^ c_words[0]]
            elements = [0]
            for t in target:
                elements += [w ^ t for w in elements]
            blades = [w for w in elements if polar_rank(w) <= 2]
            small = [w for w in elements if polar_rank(w) <= 4]
            counts[rank(target), rank(blades), rank(small)] += 1
    assert counts == {(5, 3, 5): 174, (5, 4, 5): 51, (6, 3, 5): 2334,
                      (6, 3, 6): 7086, (6, 4, 5): 915, (6, 4, 6): 3462,
                      (6, 5, 6): 375, (6, 6, 6): 3}
    print("14,400 representatives, 16 selections each;", sorted(counts.items()))


if __name__ == "__main__":
    main()

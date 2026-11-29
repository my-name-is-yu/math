"""Independently check all coefficients and the finite cover of private-pair lifts.

Pass the earlier six-input circuits.jsonl and the generated eight-input JSONL.
The earlier global lower bound is separately certified by triple-transfer's
own flag/closure checkers. The unrestricted gate removal is PrivatePair.lean.
"""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import json


@lru_cache(None)
def quadratic(word, n):
    pairs = tuple(combinations(range(n), 2))
    assert 0 <= word < 1 << len(pairs)
    monomials = [(1 << a) | (1 << b) for k, (a, b) in enumerate(pairs) if word >> k & 1]
    return tuple(sum((x & m) == m for m in monomials) % 2 for x in range(1 << n))


def main():
    if not __debug__:
        raise SystemExit('Run with Python assertions enabled')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('base', type=Path)
    parser.add_argument('certificate', type=Path)
    args = parser.parse_args()
    budgets = {}
    for line in args.base.read_text().splitlines():
        entry = json.loads(line)
        forms = tuple(entry['forms'])
        assert forms not in budgets and len(forms) == 3
        budgets[forms] = len(entry['gates'])
    assert len(budgets) == 144
    missing = {(f, c) for f in budgets for c in range(1, 8)}
    hist = Counter()
    essential = Counter()
    for line in args.certificate.read_text().splitlines():
        entry = json.loads(line)
        base, col = tuple(entry['base']), entry['column']
        missing.remove((base, col))
        forms, gates, outputs = entry['forms'], entry['gates'], entry['outputs']
        assert len(forms) == len(outputs) == 3 and len(gates) == budgets[base] + 1
        assert all(len(gate) == 2 and all(0 <= mask < 256 for mask in gate) for gate in gates)
        assert all(0 <= mask < 1 << (8 + len(gates)) for mask in outputs)
        table = [0] * 256
        for x in range(256):
            wires = x
            for j, (left, right) in enumerate(gates):
                bit = (left & x).bit_count() & (right & x).bit_count() & 1
                wires |= bit << (8 + j)
            table[x] = sum(((wires & m).bit_count() % 2) << i for i, m in enumerate(outputs))
            for i in range(3):
                assert table[x] >> i & 1 == quadratic(forms[i], 8)[x]
                assert quadratic(forms[i], 8)[x] == (quadratic(base[i], 6)[x & 63] ^
                                                       ((col >> i & 1) * ((x >> 6 & 3) == 3)))
        hist[len(gates)] += 1
        radical = [s for s in range(256) if all((v ^ table[x ^ s]) == table[s] for x, v in enumerate(table))]
        essential[8 - (len(radical).bit_length() - 1)] += 1
    assert not missing
    print('1,008 distinct representative / column pairs, all 258,048 truth-table rows verified.')
    print('Representative table counts by budget:', dict(sorted(hist.items())))
    print('Representative table counts by essential input dimension:', dict(sorted(essential.items())))


if __name__ == '__main__':
    main()

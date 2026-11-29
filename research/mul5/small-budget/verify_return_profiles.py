"""Filter the existing six-coordinate cover by the six rank-four return condition."""

import json
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path

POINTS = range(64)
PAIRS = tuple(combinations(range(6), 2))
TABLES = Path(__file__).resolve().parents[1] / 'triple-transfer' / 'circuits.jsonl'


def quadratic(q, x):
    return sum((q >> k & 1) & (x >> i) & (x >> j) for k, (i, j) in enumerate(PAIRS)) % 2


@lru_cache(maxsize=None)
def polar_rank(q):
    # The radical consists of translations with constant first derivative.
    values = [quadratic(q, x) for x in POINTS]
    size = sum(all(values[x ^ t] ^ values[x] == values[t] for x in POINTS)
               for t in POINTS)
    return 6 - (size.bit_length() - 1)


def xor_sums(forms):
    sums = [0]
    for q in forms:
        sums.extend([r ^ q for r in sums])
    return sums


def verify():
    selected = Counter()
    charts = TABLES.read_text().splitlines()
    for line in charts:
        data = json.loads(line)
        forms, gates, masks = data['forms'], data['gates'], data['outputs']
        if sum(polar_rank(q) == 4 for q in xor_sums(forms)) < 6:
            continue
        if len(gates) > 5 or len(forms) != 3 or len(masks) != 3:
            raise ValueError('selected chart exceeds the return budget')
        for x in POINTS:
            wires = x
            for i, (a, b) in enumerate(gates):
                if not (0 <= a < 64 and 0 <= b < 64):
                    raise ValueError('chart uses a nonflat operand')
                wires |= (((x & a).bit_count() & (x & b).bit_count()) % 2) << (6 + i)
            for f, m in zip(forms, masks):
                if quadratic(f, x) != (wires & m).bit_count() % 2:
                    raise ValueError('wrong six-coordinate return circuit')
        selected[len(gates)] += 1
    if len(charts) != 144 or selected != {4: 18, 5: 18}:
        raise ValueError('unexpected coverage manifest')
    print(f'{len(charts)} charts; {dict(selected)} selected circuits checked at all 64 points')


if __name__ == '__main__':
    verify()

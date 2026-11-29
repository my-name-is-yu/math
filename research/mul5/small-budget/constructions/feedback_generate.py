"""Construct one flat cover for every return of a seventh low-by-low AND."""

import json
from collections import defaultdict
from itertools import combinations
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PAIRS = tuple(combinations(range(6), 2))
INPUTS = [sum(1 << x for x in range(64) if x & (1 << i)) for i in range(6)]
HIGH = sum(1 << x for x in range(64) if x.bit_count() > 2)


def span(rows):
    out = [0]
    for r in rows:
        out += [v ^ r for v in out]
    return out


def anf(t):
    for i, inp in enumerate(INPUTS):
        t ^= (t << (1 << i)) & inp
    return t


def symbol(t):
    v = anf(t)
    return sum(((v >> ((1 << i) | (1 << j))) & 1) << k for k, (i, j) in enumerate(PAIRS))


def value(mask, rows):
    result = 0
    for j, row in enumerate(rows):
        if (mask >> j) & 1:
            result ^= row
    return result


def reduce_word(w, basis):
    for r in basis:
        w = min(w, w ^ r)
    return w


def basis_from(rows):
    basis = []
    for r in rows:
        v = reduce_word(r, basis)
        if v:
            basis.append(v)
            basis.sort(reverse=True)
    return basis


LIN = span(INPUTS)
BLADES = {symbol(LIN[a] & LIN[b]): [a, b] for a, b in combinations(range(1, 64), 2)
          if b < (a ^ b)}


def cover(target):
    basis = basis_from(target)
    buckets = defaultdict(list)
    for d in BLADES:
        buckets[reduce_word(d, basis)].append(d)

    def try_classes(labels):
        selected = []
        independent = []
        for label in labels:
            for d in buckets.get(label, ()):
                if reduce_word(d, independent):
                    selected.append(d)
                    independent = basis_from(selected)
        if all(reduce_word(t, independent) == 0 for t in target):
            return [BLADES[d] for d in selected]
        return None

    labels = sorted(set(buckets) - {0})
    for a in labels:
        gates = try_classes((0, a))
        if gates is not None:
            return gates
    for a, b in combinations(labels, 2):
        gates = try_classes((0, a, b, a ^ b))
        if gates is not None:
            return gates
    raise ValueError('no cover in quotient dimension at most two')


def chart(gates):
    wires = INPUTS.copy()
    for a, b in gates:
        wires.append(value(a, wires) & value(b, wires))
    u = [*wires[6:9], wires[9] ^ wires[10], wires[9] ^ wires[11]]
    low = span(INPUTS + u)
    h = anf(wires[9]) & HIGH
    records = []
    for a, b in combinations(range(1, len(low)), 2):
        if b >= (a ^ b):
            continue
        product = low[a] & low[b]
        if anf(product) & HIGH != h:
            continue
        targets = u + [wires[9] ^ product]
        gates_flat = cover(list(map(symbol, targets)))
        flat_tables = [LIN[p] & LIN[q] for p, q in gates_flat]
        flat_span = {t: m for m, t in enumerate(span(INPUTS + flat_tables))}
        records.append(dict(operands=[a, b], gates=gates_flat,
                            outputs=[flat_span[t] for t in targets]))
    return records


def main():
    f = json.loads((ROOT / 'transfer-followup/circuits.json').read_text())['6']['general']
    g = json.loads((ROOT / 'rank-one-budget/transfer-gap/certificate.json').read_text())['unrestricted']
    tables = {name: chart(circuit['gates']) for name, circuit in [('F', f), ('G', g)]}
    print(json.dumps(tables, indent=1))


if __name__ == '__main__':
    main()

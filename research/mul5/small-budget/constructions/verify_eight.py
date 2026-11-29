"""Check the selected eight-input circuits and exclude eight flat products."""
import json
from collections import defaultdict
from itertools import combinations
from pathlib import Path

N = 8
TARGET = (1, 8192, 8325, 828809, 280478, 196679)
PAIRS = list(combinations(range(N), 2))


def parity(value):
    return value.bit_count() & 1


def evaluate(circuit, x):
    wires = x
    gates = []
    for i, (left, right) in enumerate(circuit["gates"]):
        assert max(left, right) < 1 << (N + i)
        bit = parity(left & wires) & parity(right & wires)
        gates.append(bit)
        wires |= bit << (N + i)
    assert all(0 <= mask < 1 << (N + len(gates)) for mask in circuit["outputs"])
    return gates, [parity(mask & wires) for mask in circuit["outputs"]]


def anf(truth):
    values = list(truth)
    for i in range(N):
        for x in range(1 << N):
            if x >> i & 1:
                values[x] ^= values[x ^ (1 << i)]
    return values


def reduce(row, basis):
    for pivot in sorted(basis, reverse=True):
        if row >> pivot & 1:
            row ^= basis[pivot]
    return row


def basis(rows):
    result = {}
    for row in rows:
        row = reduce(row, result)
        if row:
            result[row.bit_length() - 1] = row
    return result


def check_circuits(data):
    general, flat = data["general"], data["flat"]
    assert data["inputs"] == N and len(general["gates"]) == 8 and len(flat["gates"]) == 9
    assert all(max(pair) < 1 << N for pair in flat["gates"])
    gates, outputs = [], []
    for x in range(1 << N):
        g, y = evaluate(general, x)
        assert y == evaluate(flat, x)[1]
        gates.append(g)
        outputs.append(y)
    symbols = []
    for truth in zip(*outputs):
        values = anf(truth)
        assert all(v == 0 or i.bit_count() <= 2 for i, v in enumerate(values))
        symbols.append(sum(values[(1 << a) | (1 << b)] << i for i, (a, b) in enumerate(PAIRS)))
    assert tuple(symbols) == TARGET
    highs = [sum(v << i for i, v in enumerate(anf(t)) if i.bit_count() > 2) for t in zip(*gates)]
    assert len(basis(highs)) == 2


def check_quotient():
    target = basis(TARGET)
    assert len(target) == 6
    classes = defaultdict(list)
    blades = {
        sum(((((a >> i) & (b >> j)) ^ ((a >> j) & (b >> i))) & 1) << k
            for k, (i, j) in enumerate(PAIRS))
        for a in range(1, 1 << N) for b in range(1, a) if (a ^ b) > a
    }
    assert len(blades) == 10795
    for blade in blades:
        classes[reduce(blade, target)].append(blade)
    internal = classes.pop(0)
    assert len(basis(internal)) == 3
    assert all(reduce(w, basis(TARGET[:3])) == 0 for w in internal)

    # A covering plane needs five external blades beyond the rank-three
    # internal span, hence at least one multiply occupied nonzero coset.
    for a, group in classes.items():
        if len(group) == 1:
            continue
        line = basis(internal + group)
        assert len(line) < 7
        for b, second in classes.items():
            if a == b:
                continue
            third = classes.get(a ^ b, [])
            if third and a ^ b < b:
                continue
            if len(line) + len(second) + len(third) >= 8:
                assert len(basis(list(line.values()) + second + third)) < 8
    print("256 inputs, polar dimension 6, internal blade span 3, Q=9")


if __name__ == "__main__":
    check_circuits(json.loads(Path(__file__).with_name("eight-six-outputs.json").read_text()))
    check_quotient()

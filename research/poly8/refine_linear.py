"""Search for smaller XOR schedules by replacing intermediate linear forms.

Every returned circuit is checked against the selected full matrix. A finite
search in these helper sets does not establish a minimum XOR count or depth.
"""

import argparse
from itertools import combinations
from random import Random

from linear_circuit import Circuit, matrix_for, transpose_rows


def close(inputs, signals):
    reached = dict(inputs)
    gates = []
    needed = signals - reached.keys()
    while needed:
        layer = {}
        for goal in sorted(needed):
            for value, a in reached.items():
                b = reached.get(goal ^ value)
                if b is not None:
                    layer[goal] = a, b
                    break
        if not layer:
            break
        for value, pair in layer.items():
            reached[value] = len(reached)
            gates.append(pair)
        needed -= layer.keys()
    return reached, gates


def trim(circuit):
    inputs = circuit.inputs
    live = set(circuit.outputs)
    for i in reversed(range(len(circuit.gates))):
        if inputs + i in live:
            live.update(circuit.gates[i])
    index = {i: i for i in range(inputs)}
    gates = []
    for i, (a, b) in enumerate(circuit.gates, inputs):
        if i in live:
            index[i] = inputs + len(gates)
            gates.append((index[a], index[b]))
    return Circuit(inputs, gates, [index[o] for o in circuit.outputs])


def replacements(inputs, targets, helpers, remove, rng):
    choices = list(combinations(sorted(helpers), remove))
    rng.shuffle(choices)
    for old in choices:
        keep = helpers.difference(old)
        goals = targets | keep
        reached, _ = close(inputs, goals)
        if targets <= reached.keys():
            yield frozenset(keep)
            continue
        # The first new XOR must be constructible. To help it must also
        # unlock a currently unavailable signal with one available operand.
        known = reached.keys()
        make = {a ^ b for a, b in combinations(known, 2)}
        unlock = {a ^ g for g in goals-known for a in known}
        candidates = sorted((make & unlock) - known - set(old))
        rng.shuffle(candidates)
        for h in candidates:
            available = dict(reached)
            available[h] = len(available)
            after, _ = close(available, goals)
            if targets <= after.keys():
                yield frozenset(keep | {h})


def search(inputs, targets, helpers, states, rng):
    frontier = [helpers]
    seen = {helpers}
    for _ in range(states):
        if not frontier:
            break
        i = rng.randrange(len(frontier))
        current = frontier.pop(i)
        if len(current) >= 2:
            better = next(replacements(inputs, targets, current, 2, rng), None)
            if better is not None:
                return better
        for other in replacements(inputs, targets, current, 1, rng):
            if len(other) < len(current):
                return other
            if other not in seen:
                seen.add(other)
                frontier.append(other)
    return helpers


def refine(circuit, width, targets, transpose, states, seed):
    circuit.verify(width, targets)
    original = circuit
    if transpose:
        circuit = circuit.transpose()
        width, targets = len(targets), transpose_rows(width, targets)
    values = [1 << i for i in range(width)]
    inputs = {v: i for i, v in enumerate(values)}
    for a, b in circuit.gates:
        values.append(values[a] ^ values[b])
    desired = set(targets)
    best = frozenset(set(values) - desired - inputs.keys())
    rng = Random(seed)
    while True:
        result = search(inputs, desired, best, states, rng)
        if result == best:
            break
        best = result
    reached, gates = close(inputs, desired | best)
    out = trim(Circuit(width, gates, [reached[t] for t in targets]))
    if transpose:
        out = out.transpose()
    out = trim(out.reschedule())
    return min((original, out), key=lambda c: len(c.gates))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("scheme")
    p.add_argument("matrix", choices=("left", "right", "R", "E"))
    p.add_argument("circuit")
    p.add_argument("--transpose", action="store_true")
    p.add_argument("--states", type=int, default=1, help="helper sets visited per improvement")
    p.add_argument("--seed", type=int, default=42)
    args = p.parse_args()
    if args.states < 1:
        p.error("states must be positive")
    w, rows = matrix_for(args.scheme, args.matrix)
    result = refine(Circuit.read(args.circuit), w, rows, args.transpose, args.states, args.seed)
    result.verify(w, rows)
    print(*result.write(), sep="\n")

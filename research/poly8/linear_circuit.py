"""Build the recursion's binary matrices and check XOR straight-line programs."""

import argparse
from dataclasses import dataclass
from pathlib import Path

from verify import coefficient_errors, read_terms
from verify_extensions import bit_vector


def transpose_rows(width, rows):
    return [sum(((row >> i) & 1) << j for j, row in enumerate(rows)) for i in range(width)]


def matrix_for(path, kind):
    n, terms = read_terms(path)
    if coefficient_errors(n, terms):
        raise ValueError("invalid decomposition")
    if kind in ("left", "right"):
        column = 0 if kind == "left" else 1
        return n, [bit_vector(term[column]) for term in terms]
    r = len(terms)
    rows = transpose_rows(2*n-1, [bit_vector(out) for _, _, out in terms])
    if kind == "R":
        return r, rows
    return 2*r, [low | (high << r) for low, high in zip([*rows, 0], [0, *rows])]


@dataclass
class Circuit:
    inputs: int
    gates: list[tuple[int, int]]
    outputs: list[int]

    @classmethod
    def read(cls, path):
        header, *rest = Path(path).read_text().splitlines()
        inputs, gates, outputs = map(int, header.split())
        if min(inputs, gates, outputs) < 0 or len(rest) != gates+outputs:
            raise ValueError("invalid circuit size")
        return cls(inputs, [tuple(map(int, line.split())) for line in rest[:gates]],
                   [int(line) for line in rest[gates:]])

    def write(self):
        yield f"{self.inputs} {len(self.gates)} {len(self.outputs)}"
        yield from (f"{a} {b}" for a, b in self.gates)
        yield from map(str, self.outputs)

    def verify(self, width, targets):
        if width != self.inputs:
            raise ValueError("incorrect input count")
        nodes = [1 << i for i in range(self.inputs)]
        depths = [0] * self.inputs
        for a, b in self.gates:
            if not (0 <= a < len(nodes) and 0 <= b < len(nodes)):
                raise ValueError("gate references an unavailable operand")
            nodes.append(nodes[a] ^ nodes[b])
            depths.append(1 + max(depths[a], depths[b]))
        if any(not 0 <= output < len(nodes) for output in self.outputs):
            raise ValueError("unavailable output")
        if [nodes[i] for i in self.outputs] != list(targets):
            raise ValueError("incorrect output coefficients")
        return max((depths[i] for i in self.outputs), default=0)

    def reschedule(self):
        """Choose earliest gate layers using the same set of linear signals."""
        from itertools import combinations

        values = [1 << i for i in range(self.inputs)]
        for a, b in self.gates:
            values.append(values[a] ^ values[b])
        index = {1 << i: i for i in range(self.inputs)}
        missing = set(values) - index.keys()
        result = Circuit(self.inputs, [], [])
        while missing:
            available = list(index.items())
            new = {}
            for (a, i), (b, j) in combinations(available, 2):
                if (a ^ b) in missing:
                    new.setdefault(a ^ b, (i, j))
            if not new:
                raise ValueError("the set of linear signals cannot be scheduled")
            for value, pair in new.items():
                index[value] = self.inputs + len(result.gates)
                result.gates.append(pair)
            missing.difference_update(new)
        result.outputs = [index[values[i]] for i in self.outputs]
        return result

    def transpose(self):
        contributions = [set() for _ in range(self.inputs + len(self.gates))]
        result = Circuit(len(self.outputs), [], [])

        def sum_node(predecessors):
            nodes = sorted(predecessors)
            if not nodes:
                raise ValueError("transposition requires a live circuit using every input")
            node, *rest = nodes
            for other in rest:
                result.gates.append((node, other))
                node = result.inputs + len(result.gates) - 1
            return node

        for i, output in enumerate(self.outputs):
            contributions[output].add(i)
        for offset in reversed(range(len(self.gates))):
            parents = self.gates[offset]
            values = contributions[self.inputs + offset]
            if not values:
                continue
            node = sum_node(values)
            for parent in parents:
                contributions[parent].symmetric_difference_update((node,))
        result.outputs = [sum_node(contributions[i]) for i in range(self.inputs)]
        return result


def exact_inputs(n, targets, ceiling):
    """Exhaust the choices of non-target XOR gates, closing under target gates."""
    from functools import cache
    from itertools import combinations

    goals = set(targets)

    @cache
    def visit(initial, allowance):
        known = set(initial)
        gates = []
        while True:
            new = {}
            for a, b in combinations(sorted(known), 2):
                value = a ^ b
                if value in goals and value not in known:
                    new.setdefault(value, (a, b))
            if not new:
                break
            known.update(new)
            gates.extend((value, *pair) for value, pair in new.items())
        if goals <= known:
            return tuple(gates)
        if not allowance:
            return None
        attempted = set()
        for a, b in combinations(sorted(known), 2):
            value = a ^ b
            if value in known or value in attempted:
                continue
            attempted.add(value)
            tail = visit(frozenset(known | {value}), allowance-1)
            if tail is not None:
                return (*gates, (value, a, b), *tail)
        return None

    start = frozenset(1 << i for i in range(n))
    baseline = len(goals - start)
    for budget in range(baseline, ceiling+1):
        found = visit(start, budget-baseline)
        if found is not None:
            circuit = Circuit(n, [], [])
            index = {1 << i: i for i in range(n)}
            for value, a, b in found:
                index[value] = n + len(circuit.gates)
                circuit.gates.append((index[a], index[b]))
            circuit.outputs = [index[target] for target in targets]
            return circuit
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("seed")
    parser.add_argument("matrix", choices=("left", "right", "R", "E"))
    parser.add_argument("--transpose", action="store_true")
    parser.add_argument("--check")
    parser.add_argument("--transpose-circuit")
    parser.add_argument("--reschedule")
    parser.add_argument("--exact-inputs", type=int, metavar="MAX_GATES")
    args = parser.parse_args()
    width, rows = matrix_for(args.seed, args.matrix)
    if args.transpose:
        width, rows = len(rows), transpose_rows(width, rows)
    if args.check:
        circuit = Circuit.read(args.check)
        print(f"PASS inputs={width} outputs={len(rows)} gates={len(circuit.gates)} "
              f"depth={circuit.verify(width, rows)}")
    elif args.reschedule:
        circuit = Circuit.read(args.reschedule).reschedule()
        circuit.verify(width, rows)
        print(*circuit.write(), sep="\n")
    elif args.transpose_circuit:
        circuit = Circuit.read(args.transpose_circuit).transpose()
        circuit.verify(width, rows)
        print(*circuit.write(), sep="\n")
    elif args.exact_inputs is not None:
        circuit = exact_inputs(width, rows, args.exact_inputs)
        if circuit is None:
            print(f"no circuit with at most {args.exact_inputs} gates")
            return 1
        circuit.verify(width, rows)
        print(*circuit.write(), sep="\n")
    else:
        print(width, len(rows), *rows)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

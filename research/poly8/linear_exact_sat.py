"""Exact XOR synthesis with named target forms, hidden gates and a total order."""

import argparse
from itertools import combinations
from pathlib import Path

from linear_circuit import Circuit, matrix_for


def synthesis(width, targets, limit):
    from pysat.formula import CNF, IDPool

    inputs = [1 << i for i in range(width)]
    goals = sorted(set(targets) - set(inputs))
    if not all(targets) or limit < len(goals):
        return CNF(from_clauses=[[]]), None
    known = inputs + goals
    hidden = [("hidden", i) for i in range(limit - len(goals))]
    gates = goals + hidden
    formula, variables = CNF(), IDPool()
    positions = {node: i for i, node in enumerate(gates)}
    alive = {node: variables.id(("active", node)) for node in hidden}
    bits = {node: [variables.id(("bit", node, i)) for i in range(width)] for node in hidden}
    options = {node: [] for node in gates}

    def before(a, b):
        i, j = positions[a], positions[b]
        return variables.id(("before", min(i, j), max(i, j))) * (1 if i < j else -1)

    for a, b, c in combinations(gates, 3):
        ab, bc, ac = before(a, b), before(b, c), before(a, c)
        formula.extend([[-ab, -bc, ac], [ab, bc, -ac]])
    for a, b in combinations(hidden, 2):
        formula.append([before(a, b)])

    def signal(node, i):
        return bool(node & (1 << i)) if isinstance(node, int) else bits[node][i]

    def xor_zero(choice, signals):
        parity = sum(value for value in signals if isinstance(value, bool)) % 2
        unknown = [value for value in signals if not isinstance(value, bool)]
        for mask in range(1 << len(unknown)):
            if (mask.bit_count() + parity) & 1:
                formula.append([-choice] + [
                    -value if (mask >> i) & 1 else value for i, value in enumerate(unknown)
                ])

    def add(node, a, b):
        choice = variables.id()
        options[node].append((choice, a, b))
        for gate in (node, a, b):
            if gate in alive:
                formula.append([-choice, alive[gate]])
        for parent in (a, b):
            if parent in positions:
                formula.append([-choice, before(parent, node)])
        for i in range(width):
            xor_zero(choice, [signal(node, i), signal(a, i), signal(b, i)])

    for node in goals:
        known_set = set(known)
        for a in known:
            b = node ^ a
            if a < b and b in known_set:
                add(node, a, b)
        for a in hidden:
            for b in known:
                if (node ^ b) not in known_set and node != b:
                    add(node, a, b)
        for a, b in combinations(hidden, 2):
            add(node, a, b)
        formula.append([lit for lit, _, _ in options[node]])

    forbidden = set(known) | {0}
    for idx, node in enumerate(hidden):
        for value in sorted(forbidden):
            formula.append([-alive[node]] + [
                -lit if (value >> i) & 1 else lit for i, lit in enumerate(bits[node])
            ])
        for a, b in combinations(known, 2):
            if (a ^ b) not in forbidden:
                add(node, a, b)
        for a in hidden[:idx]:
            for b in known:
                add(node, a, b)
        for a, b in combinations(hidden[:idx], 2):
            add(node, a, b)
        formula.append([-alive[node]] + [lit for lit, _, _ in options[node]])

    return formula, (inputs, gates, alive, options)


def circuit_from_model(targets, specification, model):
    inputs, gates, alive, options = specification
    model = set(model)
    unmet = {
        node: next((a, b) for lit, a, b in options[node] if lit in model)
        for node in gates if node not in alive or alive[node] in model
    }
    result = Circuit(len(inputs), [], [])
    indices = {value: i for i, value in enumerate(inputs)}
    while unmet:
        ready = [node for node, (a, b) in unmet.items() if a in indices and b in indices]
        if not ready:
            raise ValueError("cycle in SAT witness")
        for node in ready:
            a, b = unmet.pop(node)
            indices[node] = len(inputs) + len(result.gates)
            result.gates.append((indices[a], indices[b]))
    result.outputs = [indices[value] for value in targets]
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("seed")
    parser.add_argument("budget", type=int)
    parser.add_argument("--matrix", choices=("left", "right", "R", "E"), default="left")
    parser.add_argument("--transpose", action="store_true")
    parser.add_argument("--conflicts", type=int, default=500000)
    parser.add_argument("--dimacs", type=Path)
    parser.add_argument("--proof", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    from pysat.solvers import Solver
    from linear_circuit import transpose_rows

    width, targets = matrix_for(args.seed, args.matrix)
    if args.transpose:
        width, targets = len(targets), transpose_rows(width, targets)
    if args.budget < 0 or args.conflicts < 0 or args.budget > 150:
        parser.error("invalid budget or conflict limit")
    formula, spec = synthesis(width, targets, args.budget)
    if args.dimacs:
        formula.to_file(str(args.dimacs))
    with Solver(name="glucose4" if args.proof else "cadical195",
                bootstrap_with=formula, with_proof=bool(args.proof)) as solver:
        if args.conflicts:
            solver.conf_budget(args.conflicts)
            status = solver.solve_limited()
        else:
            status = solver.solve()
        state = {True: "SAT", False: "UNSAT", None: "LIMIT"}[status]
        print(f"{state} width={width} gates={args.budget} vars={formula.nv} "
              f"clauses={len(formula.clauses)} conflicts={solver.accum_stats()['conflicts']}", flush=True)
        if status is True:
            circuit = circuit_from_model(targets, spec, solver.get_model())
            circuit.verify(width, targets)
            if args.output:
                args.output.write_text("\n".join(circuit.write()) + "\n")
        if status is False and args.proof:
            args.proof.write_text("\n".join(solver.get_proof() or ["0"])+"\n")


if __name__ == "__main__":
    main()

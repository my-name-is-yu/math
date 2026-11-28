"""Search fixed CRT-derived pools for a rank-one span using SAT."""

import argparse
from itertools import product
from pathlib import Path

from crt_seed import certificate, crt_images, crt_masks, hankel_rows, span_coefficients
from verify import coefficient_errors
from verify_extensions import rank_one


def local_spaces(n):
    return [
        {sum((((choice & value).bit_count() & 1) << i) for i, value in enumerate(row))
         for choice in range(1, 1 << max(row).bit_length())}
        for row in crt_images(n)
    ]


def build_pool(n, mixes, fixed, independent):
    spaces = local_spaces(n)
    pool = set()

    def add_space(space):
        pool.update(product(space, space) if independent else ((p, p) for p in space))

    for space in spaces:
        add_space(space)
    for a, b in mixes:
        add_space(({u ^ v for u in spaces[a] for v in spaces[b]} | spaces[a] | spaces[b]) - {0})
    seed_forms = set(crt_masks(n))
    required = {(p, p) for i in fixed for p in spaces[i] & seed_forms}
    return sorted(pool), required




def project_fixed(n, factors, required):
    pivots = {}

    def project(matrix):
        for i in sorted(pivots, reverse=True):
            if (matrix >> i) & 1:
                matrix ^= pivots[i]
        return matrix

    for a, b in sorted(required):
        residue = project(rank_one(a, b, n))
        if residue:
            pivots[residue.bit_length()-1] = residue
    residual_pool = {}
    for a, b in factors:
        residue = project(rank_one(a, b, n))
        if residue:
            residual_pool.setdefault(residue, (a, b))
    targets = [project(row) for row in hankel_rows(n)]
    _, _, keep = span_coefficients(targets, [])
    return list(residual_pool.values()), list(residual_pool), [targets[i] for i in keep]


def encoding(matrices, targets, mandated, budget):
    from pysat.card import CardEnc, EncType
    from pysat.formula import CNF, IDPool

    cnf = CNF()
    variables = IDPool()
    used = [variables.id(("select", i)) for i in range(len(matrices))]
    for i in mandated:
        cnf.append([used[i]])
    particular, kernel, _ = span_coefficients(matrices, targets)
    at_index = [[j for j, vector in enumerate(kernel) if (vector >> i) & 1]
                for i in range(len(matrices))]

    def xor_nodes(nodes):
        accum, *remaining = nodes
        for other in remaining:
            out = variables.id()
            cnf.extend([[-accum, -other, -out], [accum, other, -out],
                        [accum, -other, out], [-accum, other, out]])
            accum = out
        return accum

    for d, base in enumerate(particular):
        free = [variables.id(("kernel", d, j)) for j in range(len(kernel))]
        for i, indices in enumerate(at_index):
            bit = (base >> i) & 1
            if indices:
                node = xor_nodes([free[j] for j in indices])
                cnf.append([used[i], node if bit else -node])
            elif bit:
                cnf.append([used[i]])
    if budget < 0:
        cnf.append([])
    else:
        cnf.extend(CardEnc.atmost(lits=used, bound=budget, vpool=variables,
                                 encoding=EncType.seqcounter).clauses)
    return cnf, used


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, choices=(6, 7, 8))
    parser.add_argument("budget", type=int)
    parser.add_argument("--mix", nargs=2, type=int, action="append", default=[])
    parser.add_argument("--fixed", type=int, action="append", default=[])
    parser.add_argument("--independent", action="store_true")
    parser.add_argument("--project-fixed", action="store_true",
                        help="solve the exact quotient by the span of fixed terms")
    parser.add_argument("--conflicts", type=int, default=100_000)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--dimacs", type=Path)
    parser.add_argument("--encode-only", action="store_true")
    parser.add_argument("--proof", type=Path)
    args = parser.parse_args()
    from pysat.solvers import Solver

    size = len(local_spaces(args.n))
    if not 0 <= args.budget or args.conflicts < 0 or any(
        not 0 <= i < size for i in (*args.fixed, *(j for pair in args.mix for j in pair))
    ):
        parser.error("invalid budget, conflict limit or local space index")
    factors, required = build_pool(args.n, args.mix, args.fixed, args.independent)
    pool_size = len(factors)
    if args.project_fixed:
        factors, matrices, targets = project_fixed(args.n, factors, required)
        cnf, used = encoding(matrices, targets, (), args.budget-len(required))
    else:
        matrices = [rank_one(a, b, args.n) for a, b in factors]
        cnf, used = encoding(matrices, hankel_rows(args.n),
                             [i for i, f in enumerate(factors) if f in required], args.budget)
    if args.dimacs:
        cnf.to_file(str(args.dimacs))
    if args.encode_only:
        if not args.dimacs:
            parser.error("--encode-only needs --dimacs")
        return
    solver_name = "glucose4" if args.proof else "cadical195"
    with Solver(name=solver_name, bootstrap_with=cnf, with_proof=bool(args.proof)) as solver:
        if args.conflicts:
            solver.conf_budget(args.conflicts)
            result = solver.solve_limited()
        else:
            result = solver.solve()
        label = {True: "SAT", False: "UNSAT", None: "LIMIT"}[result]
        print(f"n={args.n} budget={args.budget} mode={label} pool={pool_size} "
              f"variables_for_products={len(factors)} fixed={len(required)} "
              f"vars={cnf.nv} clauses={len(cnf.clauses)} conflicts={solver.accum_stats()['conflicts']}")
        if result is False and args.proof:
            args.proof.write_text("\n".join(solver.get_proof()) + "\n")
        if result is True:
            model = set(solver.get_model())
            selected = sorted(required | {p for i, p in zip(used, factors) if i in model})
            rows = list(certificate(args.n, selected))
            if len(rows)-1 > args.budget or coefficient_errors(
                args.n, [tuple(row.split()) for row in rows[1:]]
            ):
                raise RuntimeError("invalid SAT construction")
            if args.output:
                args.output.write_text("\n".join(rows) + "\n")


if __name__ == "__main__":
    main()

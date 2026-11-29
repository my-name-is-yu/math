"""Encode the full convolution span problem using row reduction modulo H.

Every model yields a coefficient witness checked by verify.py. The CNF rank
condition and greedy quotient basis normalization are described in RANK.md.
"""

import argparse
from itertools import product
from pathlib import Path

from bilinear_sat import Encoding
from crt_seed import certificate
from restriction_bounds import LOWER


def variable_bits(enc, n):
    return [enc.var() for _ in range(n)]


def word(enc, vector, a):
    return enc.xor([x for i, x in enumerate(vector) if (a >> i) & 1])


def linear_combinations(enc, vectors):
    """Compute every subset XOR with one additional XOR per subset."""
    values = [False]
    for v in vectors:
        values += [enc.xor([old, v]) for old in values]
    return values


def quotient_problem(n, budget, left_min_word=None):
    enc = Encoding()
    extra = budget - (2*n - 1)
    anchors = (1, 1 << (n-1), (1 << n)-1)
    u = [[bool(a & (1 << i)) for i in range(n)] for a in anchors]
    v = u.copy()
    for _ in range(budget - len(anchors)):
        u.append(variable_bits(enc, n))
        v.append(variable_bits(enc, n))
        enc.clause(u[-1])
        enc.clause(v[-1])
        for a in anchors:
            enc.clause([enc.neg(enc.equal_bits(u[-1], a)), enc.neg(enc.equal_bits(v[-1], a))])
    keys = [l[::-1] + r[::-1] for l, r in zip(u, v)]
    pivots = range(3, 3+extra)
    others = range(3+extra, budget)
    for group in (pivots, others):
        for s in range(group.start+1, group.stop):
            enc.strict_order(keys[s-1], keys[s])
    for h in others:
        for j in pivots:
            enc.clause([enc.neg(enc.both([enc.neg(enc.xor([x, y])) for x,y in zip(keys[h], keys[j])]))])

    anchor_pairs = [(max(0, d-(n-1)), min(d, n-1)) for d in range(2*n-1)]
    free_pairs = sorted(set(product(range(n), repeat=2)) - set(anchor_pairs))
    other_goals = []
    matrices = [{(i,j): enc.both([a, b]) for i, a in enumerate(l) for j, b in enumerate(r)}
                for l, r in zip(u, v)]
    outside = [[enc.xor([mat[i, j], mat[anchor_pairs[i+j]]]) for i, j in free_pairs]
               for mat in matrices]
    for h in others:
        combination = variable_bits(enc, extra)
        for choice, pivot in zip(combination, pivots):
            enc.clause([-choice, enc.less(keys[pivot], keys[h])])
        for k, value in enumerate(outside[h]):
            eliminated = enc.xor([value, *(enc.both([c, outside[p][k]])
                                           for c, p in zip(combination, pivots))])
            enc.clause([enc.neg(eliminated)])

        mat = matrices[h]
        target = []
        for d in range(1, 2*n-3):
            left, right = anchor_pairs[d], anchor_pairs[-2]
            # Quotient H by the two corners and the all-ones evaluation.
            local = enc.xor([mat[left], mat[right]])
            value = enc.xor([local, *(enc.both([c, enc.xor([matrices[p][left], matrices[p][right]])])
                                      for c, p in zip(combination, pivots))])
            target.append(value)
        other_goals.append(target)
    row_words = [linear_combinations(enc, row) for row in other_goals]
    for mask in range(1, 1 << (2*n-4)):
        enc.clause([row[mask] for row in row_words])

    for side in (u, v):
        for a in range(1, 1 << n):
            active = [word(enc, row, a) for row in side]
            enc.atleast(active, n)
            if side is u and a == left_min_word:
                enc.atleast([enc.neg(x) for x in active], budget-n)
    for a, b in product(anchors, repeat=2):
        kept = [enc.both([enc.neg(enc.equal_bits(l, a)), enc.neg(enc.equal_bits(r, b))])
                for l, r in zip(u, v)]
        enc.atleast(kept, LOWER[n-1])
    return enc.cnf, u, v


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("budget", type=int)
    parser.add_argument("--left-min-word", type=int)
    parser.add_argument("--conflicts", type=int, default=300000)
    parser.add_argument("--dimacs", type=Path)
    parser.add_argument("--proof", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    from pysat.solvers import Solver

    if not 3 <= args.n <= 6 or not 2*args.n-1 <= args.budget <= args.n**2 or args.conflicts < 0:
        parser.error("unsupported size, budget or limit")
    if args.left_min_word is not None and not 0 < args.left_min_word < (1 << args.n):
        parser.error("left minimum word must be nonzero and fit the input width")
    cnf, u, v = quotient_problem(args.n, args.budget, args.left_min_word)
    print(f"n={args.n} budget={args.budget} left_min_word={args.left_min_word} "
          f"vars={cnf.nv} clauses={len(cnf.clauses)}", flush=True)
    if args.dimacs:
        cnf.to_file(str(args.dimacs))
    with Solver(name="glucose4" if args.proof else "cadical195",
                bootstrap_with=cnf, with_proof=bool(args.proof)) as solver:
        if args.conflicts:
            solver.conf_budget(args.conflicts)
            outcome = solver.solve_limited()
        else:
            outcome = solver.solve()
        print(f"{ {None:'LIMIT', False:'UNSAT', True:'SAT'}[outcome] } "
              f"conflicts={solver.accum_stats()['conflicts']}", flush=True)
        if outcome is True:
            from verify import coefficient_errors

            model = set(solver.get_model())
            def value(row):
                return sum((x if isinstance(x, bool) else x in model) << i for i, x in enumerate(row))
            witness = "\n".join(certificate(args.n, [(value(a), value(b)) for a, b in zip(u, v)])) + "\n"
            terms = [tuple(line.split()) for line in witness.splitlines()[1:]]
            if coefficient_errors(args.n, terms):
                raise ValueError("candidate failed coefficient verification")
            if args.output:
                args.output.write_text(witness)
        if outcome is False and args.proof:
            args.proof.write_text("\n".join(solver.get_proof() or ["0"])+"\n")


if __name__ == "__main__":
    main()

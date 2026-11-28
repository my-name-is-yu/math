"""Search P6 by eliminating right forms and learning dual separation cuts.

A SAT witness is checked against all convolution coefficients. For UNSAT the
final CNF includes all learned cuts, each indexed by an explicit dual matrix.
The mathematical validity of those cuts is described in RANK.md.
"""

import argparse
from pathlib import Path

from bilinear_sat import Encoding, quotient_bound
from crt_seed import bits, polynomial_remainder
from restriction_bounds import LOWER
from verify import coefficient_errors
from verify_extensions import rank_one, reduce_by_seed


def gated_atleast(enc, values, bound, when):
    start = len(enc.cnf.clauses)
    enc.atleast(values, bound)
    for clause in enc.cnf.clauses[start:]:
        clause.append(enc.neg(when))


def mask_xor(enc, row, mask):
    return enc.xor([x for i, x in enumerate(row) if (mask >> i) & 1])


def output_constraints(enc, outputs, n):
    width = 2*n-1
    for degree in range(1, n+1):
        for modulus in range(1 << degree, 1 << (degree+1)):
            residues = [polynomial_remainder(1 << k, modulus) for k in range(width)]
            tests = [sum(((residue >> j) & 1) << k for k, residue in enumerate(residues))
                     for j in range(degree)]
            enc.atleast([enc.either([mask_xor(enc, row, test) for test in tests]) for row in outputs],
                        quotient_bound(modulus))


def minimum_word_constraints(enc, outputs, active, word, n, force):
    minimum = True if force else enc.var()
    if force:
        enc.atleast([enc.neg(x) for x in active], len(active)-n)
    else:
        gated_atleast(enc, active, n+1, enc.neg(minimum))
        # The forward implication above suffices. This one fixes the flag
        # to false at higher weights, avoiding redundant model extensions.
        gated_atleast(enc, [enc.neg(x) for x in active], len(active)-n, minimum)
    degree = word.bit_length()-1
    tests = [sum(((polynomial_remainder(1 << k, word) >> j) & 1) << k
                 for k in range(2*n-1)) for j in range(degree)]
    tests.extend(1 << k for k in range(n+degree, 2*n-1))
    for u, w in zip(active, outputs):
        for test in tests:
            enc.clause([enc.neg(minimum), enc.neg(u), enc.neg(mask_xor(enc, w, test))])


def problem(n, budget, forced):
    enc = Encoding()
    anchors = (1, 1 << (n-1), (1 << n)-1)
    left = [[bool((a >> i) & 1) for i in range(n)] for a in anchors]
    left.extend([enc.var() for _ in range(n)] for _ in range(budget-3))
    outputs = [[enc.var() for _ in range(2*n-1)] for _ in left]
    for row in left + outputs:
        enc.clause(row)
    for s in range(4, budget):
        enc.clause([enc.neg(enc.less(left[s][::-1], left[s-1][::-1]))])
    for a in anchors:
        enc.atleast([enc.neg(enc.equal_bits(row, a)) for row in left], LOWER[n-1])
    for a in range(1, 1 << n):
        active = [mask_xor(enc, row, a) for row in left]
        enc.atleast(active, n)
        minimum_word_constraints(enc, outputs, active, a, n, a == forced)
    output_constraints(enc, outputs, n)
    return enc, left, outputs


def desired(n):
    width = 2*n-1
    return [sum(1 << (width*i+i+j) for i in range(n)) for j in range(n)]


def polarize(n, left, output):
    width = 2*n-1
    return sum(output << (width*i) for i in range(n) if (left >> i) & 1)


def solve_right(n, left, outputs):
    # Keep elimination rows with their original product coordinates. In parallel
    # track each ambient linear quotient functional acting on the residual.
    width = n*(2*n-1)
    rows = []
    for index, (u, w) in enumerate(zip(left, outputs)):
        residue, support = reduce_by_seed(polarize(n, u, w), rows)
        if residue:
            at = (residue & -residue).bit_length()-1
            rows.append((at, residue, support ^ (1 << index)))
            rows.sort()
    factors, missed = [], set()
    for target in desired(n):
        residue, support = reduce_by_seed(target, rows)
        factors.append(support)
        while residue:
            i = (residue & -residue).bit_length()-1
            residue ^= 1 << i
            witness = 1 << i
            for at, row, _ in reversed(rows):
                if (row & witness).bit_count() & 1:
                    witness ^= 1 << at
            if not (target & witness).bit_count() & 1 or any(
                (polarize(n, u, w) & witness).bit_count() & 1 for u, w in zip(left, outputs)
            ):
                raise ValueError("incorrect dual witness")
            missed.add(witness)
    if missed:
        return None, sorted(missed)
    right = [sum(((v >> i) & 1) << j for j, v in enumerate(factors)) for i in range(len(left))]
    terms = [(bits(u, n), bits(v, n), bits(w, 2*n-1)) for u, v, w in zip(left, right, outputs) if v]
    if coefficient_errors(n, terms) or width != n*len(terms[0][2]):
        raise ValueError("invalid convolution witness")
    return terms, []


def append_cut(enc, n, left, outputs, dual):
    width = 2*n-1
    parts = [(dual >> (width*i)) & ((1 << width)-1) for i in range(n)]
    if not any((t & dual).bit_count() & 1 for t in desired(n)):
        raise ValueError("cut does not separate a target")
    enc.clause([enc.xor([enc.both([x, mask_xor(enc, row, mask)]) for x, mask in zip(u, parts)])
                for u, row in zip(left, outputs)])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("budget", type=int)
    parser.add_argument("--left-min-word", type=int)
    parser.add_argument("--rounds", type=int, default=500)
    parser.add_argument("--conflicts", type=int, default=10000, help="cap per round")
    parser.add_argument("--checkpoint", type=Path)
    args = parser.parse_args()
    from pysat.solvers import Solver

    if not 2 <= args.n <= 6 or args.budget < args.n or args.rounds < 1 or args.conflicts < 1:
        parser.error("unsupported size or limit")
    if args.left_min_word is not None and not 0 < args.left_min_word < (1 << args.n):
        parser.error("invalid minimum word")

    n, budget = args.n, args.budget
    enc, left, outputs = problem(n, budget, args.left_min_word)
    cuts = set()
    if args.checkpoint:
        args.checkpoint.mkdir(exist_ok=True, parents=True)
        cut_file = args.checkpoint / "cuts.txt"
        if cut_file.exists():
            for line in cut_file.read_text().splitlines():
                dual = int(line)
                cuts.add(dual)
                append_cut(enc, n, left, outputs, dual)
    print(f"n={n} budget={budget} min_word={args.left_min_word} vars={enc.cnf.nv} "
          f"clauses={len(enc.cnf.clauses)} prior_cuts={len(cuts)}", flush=True)
    with Solver(name="glucose4", bootstrap_with=enc.cnf, with_proof=True) as solver:
        for attempt in range(1, args.rounds+1):
            solver.conf_budget(args.conflicts)
            status = solver.solve_limited()
            if status is not True:
                print(f"{'UNSAT' if status is False else 'LIMIT'} attempt={attempt} cuts={len(cuts)} "
                      f"conflicts={solver.accum_stats()['conflicts']}", flush=True)
                if status is False and args.checkpoint:
                    enc.cnf.to_file(str(args.checkpoint / "problem.cnf"))
                    (args.checkpoint / "proof.drat").write_text("\n".join(solver.get_proof() or ["0"]) + "\n")
                return
            model = set(solver.get_model())
            def value(row):
                return sum((x if isinstance(x, bool) else x in model) << i for i, x in enumerate(row))
            terms, missed = solve_right(n, list(map(value, left)), list(map(value, outputs)))
            if terms is not None:
                print(f"SAT attempt={attempt} cuts={len(cuts)} terms={len(terms)}", flush=True)
                if args.checkpoint:
                    (args.checkpoint / "witness.txt").write_text(f"{n} {len(terms)}\n" +
                        "".join(" ".join(row)+"\n" for row in terms))
                return
            if cuts.intersection(missed):
                raise ValueError("solver did not respect a previous cut")
            start = len(enc.cnf.clauses)
            for dual in missed:
                append_cut(enc, n, left, outputs, dual)
            cuts.update(missed)
            solver.append_formula(enc.cnf.clauses[start:])
            if args.checkpoint:
                with cut_file.open("a") as stream:
                    stream.writelines(f"{dual}\n" for dual in missed)
            if attempt % 25 == 0:
                print(f"open after {attempt} rounds, cuts={len(cuts)} "
                      f"conflicts={solver.accum_stats()['conflicts']}", flush=True)
        print(f"ROUND_LIMIT cuts={len(cuts)}", flush=True)


if __name__ == "__main__":
    main()

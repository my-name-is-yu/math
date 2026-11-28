"""Decide a pair of fixed left/right profiles using exact coefficient equations.

Choices enumerate every permitted right form and nonzero output. SAT witnesses
are checked directly. UNSAT requires a separately checked proof and coverage
of the input profiles to give a full rank exclusion.
"""

import argparse
from itertools import product
from pathlib import Path

from bilinear_sat import Encoding
from crt_seed import bits
from profile_support import ANCHORS, N, WIDTH, allowance, elements, profile_orbit
from verify import coefficient_errors


def problem(left, right):
    from pysat.card import CardEnc, EncType

    enc = Encoding()
    left_space, right_space = allowance(left)[1], allowance(right)[1]
    if left_space is None or right_space is None:
        raise ValueError("this profile was already refuted")
    choices = []
    for i, j in product(range(len(left)), range(len(right))):
        u, v = left[i], right[j]
        if ((u in ANCHORS or v in ANCHORS) and u != v
                and left.count(u) == right.count(v) == 1):
            continue
        choices.extend((i, j, w, enc.var()) for w in elements(left_space[i] & right_space[j]))
    for coordinate in (0, 1):
        for index in range(len(left)):
            variables = [item[-1] for item in choices if item[coordinate] == index]
            enc.clause(variables)
            if len(variables) >= 2:
                enc.cnf.extend(CardEnc.atmost(lits=variables, bound=1, vpool=enc.vars,
                                             encoding=EncType.seqcounter).clauses)
    for i, j, k in product(range(N), range(N), range(WIDTH)):
        active = [z for a, b, w, z in choices if
                  ((left[a] >> i) & (right[b] >> j) & (w >> k) & 1)]
        x = enc.xor(active)
        enc.clause([x if k == i+j else enc.neg(x)])
    return enc.cnf, choices


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("profiles", type=Path)
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    from pysat.solvers import Solver

    profiles = [tuple(map(int, line.split())) for line in args.profiles.read_text().splitlines()]
    if not profiles or any(tuple(sorted(p)) != p or len(p) != 16 for p in profiles):
        parser.error("expected sorted 16-element profile rows")
    oriented = sorted(set().union(*(profile_orbit(p) for p in profiles)))
    args.directory.mkdir(parents=True, exist_ok=True)
    for l, left in enumerate(profiles):
        for r, right in enumerate(oriented):
            name = args.directory / f"pair-{l}-{r}"
            cnf, choices = problem(left, right)
            cnf.to_file(str(name.with_suffix(".cnf")))
            with Solver(name="glucose4", bootstrap_with=cnf, with_proof=True) as solver:
                status = solver.solve()
                print(f"{name.name} {'SAT' if status else 'UNSAT'} choices={len(choices)} "
                      f"clauses={len(cnf.clauses)} conflicts={solver.accum_stats()['conflicts']}", flush=True)
                if not status:
                    name.with_suffix(".drat").write_text("\n".join(solver.get_proof() or ["0"]) + "\n")
                    continue
                model = set(solver.get_model())
                rows = [(bits(left[i], N), bits(right[j], N), bits(w, WIDTH))
                        for i, j, w, z in choices if z in model]
                if len(rows) != 16 or coefficient_errors(N, rows):
                    raise ValueError("invalid rank-16 construction")
                name.with_suffix(".txt").write_text("6 16\n" + "".join(" ".join(row)+"\n" for row in rows))


if __name__ == "__main__":
    main()

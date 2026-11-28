"""Generate the right-choice CNF for a left profile and certified local cuts.

Every selected separator must hit a convolution slice and thus a chosen
product. UNSAT excludes the whole profile. A satisfying assignment covers
the saved separators and may still fail other coefficient equations.
"""

import argparse
from itertools import combinations
from pathlib import Path

from verify import read_terms
from verify_extensions import bit_vector
from verify_local_escapes import outer, profiles
from verify_profile_cuts import read_cuts, remaining
from verify_rank7 import members, multiply, require
from verify_rank7_flats import echelon, slices


def odd(a,b):
    return (a & b).bit_count() % 2


def separators():
    rows = []
    left, right = [], []
    single = 0
    for line in Path("proofs/rank7-repeat-separators.txt").read_text().splitlines():
        a,b,c,d = map(int,line.split())
        require(0<a<128 and 0<b<128 and 0<=c<128 and 0<=d<128 and
                ((c==d==0) or (c and d and c!=a and d!=b)), "invalid comparison")
        require(multiply(a,b) != multiply(c,d), "true products agree")
        rows.append(outer(a,b) ^ outer(c,d))
        single += c == 0
        left.extend((a,c))
        right.extend((b,d))
    require(len(echelon(left)) == len(echelon([*left,6,10,32])) == 3 and
            len(echelon(right)) == len(echelon([*right,3,5,9,16,32])) == 5, "wrong comparison domains")
    require(len(set(rows)) == len(rows) == 20 and single == 12, "incomplete comparison list")
    goals = slices(tuple(1 << i for i in range(7)))
    require(all(any(odd(h,z) for h in goals) for z in rows), "trivial separator")
    return rows


def choice_cnf(left, options, checks):
    from pysat.formula import CNF

    cnf = CNF()
    points = []
    for u in left:
        choices = [outer(u,v) for v in members(options[u])]
        ids = range(len(points)+1,len(points)+len(choices)+1)
        cnf.append(list(ids))
        cnf.extend([[-a,-b] for a,b in combinations(ids,2)])
        points.extend(choices)
    for z in checks:
        cnf.append([i for i,p in enumerate(points,1) if odd(z,p)])
    return cnf


def main():
    from pysat.solvers import Solver

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--forms",nargs="+",type=int)
    parser.add_argument("--cnf",type=Path)
    parser.add_argument("--proof",type=Path)
    args = parser.parse_args()
    checks = separators()
    _,terms = read_terms("nist7.txt")
    control = [outer(bit_vector(u),bit_vector(v)) for u,v,_ in terms]
    require(all(any(odd(z,p) for p in control) for z in checks), "22-term calibration failed")
    left = profiles()[1][0] if args.forms is None else tuple(args.forms)
    require(all(0<u<128 for u in left), "invalid left form")
    options = remaining(left,read_cuts("rank7-joint-cuts.txt"))
    cnf = choice_cnf(left,options,checks)
    if args.cnf:
        cnf.to_file(str(args.cnf))
    if args.proof:
        args.proof.unlink(missing_ok=True)
    with Solver(name="glucose4",bootstrap_with=cnf,with_proof=bool(args.proof)) as solver:
        sat = solver.solve()
        if not sat and args.proof:
            args.proof.write_text("\n".join(solver.get_proof() or ["0"])+"\n")
    print(f"{cnf.nv} right choices, {len(cnf.clauses)} clauses, {len(checks)} input comparisons: "
          f"{'SAT' if sat else 'UNSAT'}")
    if args.forms is None:
        require(not sat, "repeated profile passed the saved separations")


if __name__=="__main__":
    main()

"""Check the complete candidate profile list for rank-16 binary P6.

The pinned Wang bounds are premises. Their proof is checked separately by
Wang's verifier. This script uses an independent cardinality CNF and DRAT to
check that any admissible profile is in the saved list (up to anchor symmetry).
It also checks each saved line satisfies every capacity.
"""

import argparse
from collections import defaultdict
from itertools import combinations
from pathlib import Path
import subprocess

from profile_support import ANCHORS, allowance, elements, profile_orbit
from wang_support import bounds


FREE = tuple(a for a in range(1, 64) if a not in ANCHORS)


def read_candidates(source, table):
    groups = defaultdict(set)
    for line in Path(source).read_text().splitlines():
        duplicates, minimum, raw = (int(x) for x in line.split())
        forms = tuple(elements(raw))
        if duplicates not in range(3) or len(forms) != 13-duplicates or forms[0] != minimum:
            raise ValueError(f"incorrect candidate cardinality or prefix: {line}")
        if set(forms) - set(FREE) or raw in groups[duplicates, minimum]:
            raise ValueError(f"invalid or duplicate candidate: {line}")
        profile = (*forms, *ANCHORS, *ANCHORS[:duplicates])
        if any(sum(a in subset for a in profile) > 16-lower for subset, lower in table.items()):
            raise ValueError(f"violated capacity: {line}")
        groups[duplicates, minimum].add(raw)
    if len(groups) == 0:
        raise ValueError("empty candidate file")
    return groups


def constraints(table, duplicates):
    from pysat.card import CardEnc, EncType
    from pysat.formula import CNF, IDPool

    pool = IDPool(start_from=64)
    chosen = (*ANCHORS, *ANCHORS[:duplicates])
    caps = CNF()
    for subset, lower in sorted(table.items(), key=lambda x: sorted(x[0])):
        residual = 16-lower-sum(x in subset for x in chosen)
        forms = sorted(subset.intersection(FREE))
        if residual < 0:
            caps.append([])
        elif residual < len(forms):
            caps.extend(CardEnc.atmost(lits=forms, bound=residual, vpool=pool,
                                      encoding=EncType.seqcounter).clauses)
    caps.extend(CardEnc.equals(lits=list(FREE), bound=13-duplicates, vpool=pool,
                              encoding=EncType.seqcounter).clauses)
    return caps


def check_coverage(table, groups, directory, checker, limit, only):
    from pysat.solvers import Solver

    directory.mkdir(parents=True, exist_ok=True)
    total = 0
    for duplicates in range(4):
        names = FREE[:len(FREE)-(13-duplicates)+1] if duplicates < 3 else (0,)
        if not any(only is None or (duplicates, first) == tuple(only) for first in names):
            continue
        base = constraints(table, duplicates)
        for first in names:
            if only is not None and (duplicates, first) != tuple(only):
                continue
            fixed = [[-u] for u in FREE if u < first]
            if first:
                fixed.append([first])
            excluded = [[-z for z in elements(solution)] for solution in sorted(groups[duplicates, first])]
            proof = directory / f"d{duplicates}-first{first}.drat"
            cnf = proof.with_suffix(".cnf")
            from pysat.formula import CNF
            case = CNF(from_clauses=base.clauses + fixed + excluded)
            case.to_file(str(cnf))
            with Solver(name="glucose4", bootstrap_with=case, with_proof=True) as sat:
                sat.conf_budget(limit)
                status = sat.solve_limited()
                if status is not False:
                    cause = "LIMIT" if status is None else "a missing profile"
                    raise ValueError(f"{proof.stem}: {cause}, {sat.accum_stats()}")
                proof.write_text("\n".join(sat.get_proof() or ["0"]) + "\n")
                checked = subprocess.run([checker, str(cnf), str(proof), "-w"],
                                         capture_output=True, text=True)
                if checked.returncode not in (0, 1) or "s VERIFIED" not in checked.stdout.splitlines():
                    raise ValueError(f"unverified DRAT for {cnf}")
                total += 1
                print(f"{proof.stem} VERIFIED, conflicts={sat.accum_stats()['conflicts']}", flush=True)
    print(f"coverage certificates checked={total}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("wang_certificate", type=Path)
    parser.add_argument("profiles", type=Path)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--drat-trim", default="drat-trim")
    parser.add_argument("--conflicts", type=int, default=500000)
    parser.add_argument("--only", nargs=2, type=int)
    args = parser.parse_args()
    table, _ = bounds(args.wang_certificate, 6, True)
    groups = read_candidates(args.profiles, table)
    check_coverage(table, groups, args.directory, args.drat_trim, args.conflicts, args.only)


if __name__ == "__main__":
    main()

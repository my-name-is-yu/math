"""Exclude explicit left profiles against every right form on one required slot.

The domain witnesses cover the 127 possible right forms, and each restricted
instance allows all 889 nonzero rank-one matrices of size 3 by 7. This test
establishes a finite exclusion for the listed profiles at 21 products.
"""

import argparse
from itertools import combinations
from pathlib import Path
import subprocess

from verify import read_terms
from verify_extensions import bit_vector
from verify_rank7 import linear_span, members, require
from verify_rank7_pairs import restricted_problem


def two_term_controls():
    # Check the marked-product rule and the quotient search against every
    # small candidate generator and every subset of the nine products.
    pool = [sum(v << (2*i) for i in range(2) if u >> i & 1)
            for u in range(1,4) for v in range(1,4)]
    target = {1, 6, 8}  # coefficient slices of (a0 + a1*x)(b0 + b1*x)
    for budget in (2,3,4):
        spans = [set(linear_span(products)) for products in combinations(pool, budget)]
        for marked in pool:
            goals = sorted(target | {marked})
            accepted = any(set(goals) <= space for space in spans)
            yield (len(goals), len(pool), budget, 0, *goals, *pool), accepted


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("span_checker")
    args = parser.parse_args()
    profiles = [tuple(map(int, row.split())) for row in
                Path("proofs/rank7-21-profiles.txt").read_text().splitlines()]
    cover = {}
    instances = []
    for line in Path("proofs/rank7-21-right-forms.txt").read_text().splitlines():
        idx, u, *data = line.split()
        idx, u = int(idx), int(u)
        require(0 <= idx < len(profiles), "unknown profile")
        p = profiles[idx]
        require(len(p) == 21 and all(0 < a < 128 for a in p), "invalid left profile")
        domain = tuple(map(int, data[:-1]))
        mask = int(data[-1], 16)
        old_u, old_mask = cover.get(idx, (u, 0))
        require(old_u == u and 0 < mask < 1 << 128 and not (mask & (old_mask | 1)),
                "inconsistent or overlapping marked-slot witnesses")
        cover[idx] = (u, old_mask | mask)
        for v in members(mask):
            fields = restricted_problem(p, range(1,128), domain, (u,v))
            instances.append(" ".join(map(str, (len(instances), *fields))))
    require(set(cover) == set(range(len(profiles))) and len(profiles) == 16 and
            all(mask == (1 << 128)-2 for _, mask in cover.values()),
            "missing profile or right form")
    negative = len(instances)
    _, terms = read_terms("nist7.txt")
    left = [bit_vector(u) for u,_,_ in terms]
    for row in (0, 2, 5):
        u, v, _ = map(bit_vector, terms[row])
        domain = (1, 16, 64)
        fields = restricted_problem(left, range(1,128), domain, (u,v))
        instances.append(" ".join(map(str, (len(instances), *fields))))
    expected = ["EXCLUDED"] * negative + ["FOUND"] * (len(instances)-negative)
    for fields, accepted in two_term_controls():
        instances.append(" ".join(map(str, (len(instances), *fields))))
        expected.append("FOUND" if accepted else "EXCLUDED")
    proc = subprocess.run([args.span_checker], input="\n".join(instances)+"\n",
                          text=True, check=True, capture_output=True)
    results = proc.stdout.splitlines()
    require(len(results) == len(instances), "incomplete span checks")
    for i, line in enumerate(results):
        require(line.split()[:2] == [str(i), expected[i]],
                "marked rank-one span decision failed: " + line)
    print(f"{len(profiles)} profiles excluded for arbitrary right factors, "
          f"{negative} slot tests, three 22-term controls and 27 brute-force controls")


if __name__ == "__main__":
    main()

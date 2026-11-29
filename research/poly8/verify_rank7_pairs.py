"""Exclude the listed 21-slot profile pairs by exhaustive restricted matrix spans.

The 16 profiles are a sample. The checker covers every pairing and every
output on the listed domains, with six right orientations per ordered pair.
It does not enumerate the other profiles of seven-term multiplication.
"""

import argparse
from itertools import product
from pathlib import Path
import subprocess

from symmetries import reverse, shift_form
from verify_rank7 import check_actions, extend, require


def orientations(profile):
    pending = [profile]
    seen = {profile}
    while pending:
        current = pending.pop()
        for action in (reverse, shift_form):
            image = tuple(sorted(action(form, 7) for form in current))
            if image not in seen:
                seen.add(image)
                pending.append(image)
    return sorted(seen)


def restricted_problem(left, right, domain, marked=None):
    pivots = {}
    require(len(domain) == 3 and all(0 < x < 128 and extend(pivots, x) for x in domain),
            "invalid three-dimensional input basis")
    def project(u):
        return sum(((u & a).bit_count() % 2) << i for i, a in enumerate(domain))

    def outer(u, v):
        return sum(v << (7*i) for i in range(3) if u >> i & 1)

    projections = [project(u) for u in left]
    budget = sum(u != 0 for u in projections)
    left_pool = range(1, 8) if marked is not None else sorted(set(projections) - {0})
    matrices = [outer(u, v) for u in left_pool for v in sorted(set(right))]
    targets = [sum(((a << j >> t) & 1) << (7*i+j)
                   for i, a in enumerate(domain) for j in range(7)) for t in range(13)]
    if marked is not None:
        u, v = marked
        require(u in left and 0 < v < 128 and project(u), "invalid marked product")
        targets.append(outer(project(u), v))
    return (len(targets), len(matrices), budget, 0, *targets, *matrices)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("span_checker")
    args = parser.parse_args()
    check_actions()
    profiles = [tuple(map(int, row.split())) for row in
                Path("proofs/rank7-21-profiles.txt").read_text().splitlines()]
    require(len(profiles) == len(set(profiles)) == 16, "incomplete profile list")
    for f in profiles:
        require(len(f) == 21 and f == tuple(sorted(f)) and all(0 < u < 128 for u in f)
                and {1, 64, 127} <= set(f), "invalid profile")
    orbits = [orientations(f) for f in profiles]
    require(len(set.union(*(set(o) for o in orbits))) == 6*len(profiles),
            "the sixteen profile orbits must be disjoint and have size six")
    witnesses = {}
    for row in Path("proofs/rank7-21-pair-domains.txt").read_text().splitlines():
        i, j, k, *domain = map(int, row.split())
        require((i,j,k) not in witnesses, "duplicate domain record")
        witnesses[i,j,k] = domain
    keys = list(product(range(len(profiles)), range(len(profiles)), range(6)))
    require(set(keys) == set(witnesses), "missing or extra profile pairs")
    instances = []
    for label, (i,j,k) in enumerate(keys):
        fields = restricted_problem(profiles[i], orbits[j][k], witnesses[i,j,k])
        instances.append(" ".join(map(str, (label, *fields))))
    # Positive control: the same relaxation must accept a known 22-term circuit.
    from verify import read_terms
    from verify_extensions import bit_vector
    _, terms = read_terms("nist7.txt")
    for d in ((1,2,4), (1,8,102)):
        fields = restricted_problem([bit_vector(u) for u,_,_ in terms],
                                    [bit_vector(v) for _,v,_ in terms], d)
        instances.append(" ".join(map(str, (len(instances), *fields))))
    proc = subprocess.run([args.span_checker], input="\n".join(instances)+"\n",
                          text=True, check=True, capture_output=True)
    results = proc.stdout.splitlines()
    require(len(results) == len(instances), "incomplete span enumeration")
    for label, row in enumerate(results):
        decision = "EXCLUDED" if label < len(keys) else "FOUND"
        require(row.split()[:2] == [str(label), decision], "invalid span decision: " + row)
    print(f"{len(keys)} oriented 21-slot pairs excluded, two 22-term controls accepted")


if __name__ == "__main__":
    main()

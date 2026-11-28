"""Check the repeated seven-term profile with eleven local cuts and twenty input comparisons.

Enumerates every undominated per-slot pattern of comparisons. The local
cut masks are certified independently by verify_profile_cuts.py. This
checker addresses the named profile and makes no claim on other profiles.
"""

from collections import Counter
from itertools import product
from math import prod
from pathlib import Path

from verify_local_escapes import profiles, project
from verify_profile_cuts import read_cuts
from verify_rank7 import multiply, require


def term_at(u, v, a, b):
    return ((u & a).bit_count() % 2) * ((v & b).bit_count() % 2)


def main():
    left, _ = profiles()[1]
    rows = read_cuts("rank7-joint-cuts.txt")
    chosen = [rows[i-1] for i in (1,6,10,31,32,36,40,49,50,62,68)]
    tests = [tuple(map(int,line.split())) for line in
             Path("proofs/rank7-repeat-separators.txt").read_text().splitlines()]
    require(len(tests) == 20 and all(multiply(a,b) != multiply(c,d) for a,b,c,d in tests),
            "expected twenty comparisons of distinct true products")
    pools = []
    total = 0
    for u in left:
        veto = 0
        for domain, label, limit, mask in chosen:
            if project(domain,u) == label and sum(bool(project(domain,t)) for t in left) <= limit:
                veto |= mask
        rights = [v for v in range(1,128) if not (veto >> v & 1)]
        total += len(rights)
        patterns = {sum((term_at(u,v,a,b) ^ term_at(u,v,c,d)) << t
                        for t,(a,b,c,d) in enumerate(tests)) for v in rights}
        maximal = [p for p in patterns if not any(p != q and p & q == p for q in patterns)]
        require(all(any(p & q == p for q in maximal) for p in patterns), "uncovered choice")
        pools.append(maximal)

    goal = (1 << len(tests)) - 1
    best = 0
    misses = set()
    for joint in product(*pools):
        hit = 0
        for pattern in joint:
            hit |= pattern
        best = max(best,hit.bit_count())
        if hit.bit_count() == len(tests)-1:
            misses.add(goal ^ hit)
    require(total == 738 and prod(map(len,pools)) == 11319 and best == 19,
            "unexpected comparison bound")
    require(len(misses) == 20, "a comparison could be omitted under these eleven cuts")
    print(f"11 local rows, {total} right choices; maximal pattern counts {dict(Counter(map(len,pools)))}")
    print("11,319 pattern combinations; at most 19 of 20 comparisons simultaneously; each single omission attained")


if __name__ == "__main__":
    main()

"""Replay the rank-19 lower bound for six-by-seven binary multiplication.

The input certificates list quotient exclusions and all admissible left
profiles. Separate executables decide the quotient bounds and cover the
profile list. Here each tight output or right-form obstruction is rebuilt
directly from the coefficient matrices. No 19-product upper bound is assumed.
"""

import argparse
from collections import Counter
from functools import cache
from itertools import combinations
from pathlib import Path
import subprocess
from time import monotonic

from verify_rank7 import (extend, flip, linear_span, mask_of, members, multiply,
                          replay, require, restrictions, translate)

ANCHORS = (1, 32, 63)
FREE = sum(1 << u for u in range(1, 64) if u not in ANCHORS)


def polynomial_orbit(mask):
    seen, ready = {mask}, [mask]
    while ready:
        current = ready.pop()
        for action in (flip, translate):
            nxt = mask_of(action(x, 5) for x in members(current))
            if nxt not in seen:
                seen.add(nxt)
                ready.append(nxt)
    return seen


def check_symmetry():
    point_sets = {}
    for act in (flip, translate):
        for i in range(6):
            for j in range(7):
                require(multiply(act(1 << i, 5), act(1 << j, 6))
                        == act(1 << (i+j), 11), "rectangular symmetry fails")
        require(all(act(act(x, 5), 5)==x for x in range(64)), "non-invertible action")
        point_sets[act] = {
            u: sum((((act(1 << i, 5) & u).bit_count() % 2) << i) for i in range(6))
            for u in ANCHORS}
    for d in range(4):
        seen, ready = {tuple(sorted(ANCHORS[:d]))}, [tuple(sorted(ANCHORS[:d]))]
        while ready:
            current = ready.pop()
            for perm in point_sets.values():
                nxt = tuple(sorted(perm[u] for u in current))
                if nxt not in seen:
                    seen.add(nxt)
                    ready.append(nxt)
        require(seen == set(combinations(ANCHORS, d)), "incomplete duplicate-anchor orbit")


def slices(basis):
    return [sum(1 << (7*i+j) for i,a in enumerate(basis) for j in range(7)
                if (a << j) & (1 << t)) for t in range(12)]


def capacities(binary, base):
    levels = {}
    for points, _ in restrictions(6):
        # Embed a six-term input as x*a in P7. The output shift is injective.
        key = mask_of(a << 1 for a in points)
        if key in base:
            levels[mask_of(points)] = base[key]
        else:
            from verify_rank7 import basic_bound
            levels[mask_of(points)] = basic_bound(key)
    problems = []
    records = []
    for line in Path("proofs/rect67-quotients.txt").read_text().splitlines():
        if line.startswith("#"):
            continue
        value, rows = line.split("|")
        bound = int(value)
        basis = [int(item,16) for item in rows.split()]
        require(all(0<a<64 for a in basis) and len(set(linear_span(basis)))==1<<len(basis),
                "invalid rectangular domain")
        target = slices(basis)
        records.append((mask_of(linear_span(basis)), bound))
        problems.append(" ".join(map(str,(len(records),len(basis),len(target),bound-1,*target))))
    run = subprocess.run([binary, "0"], input="\n".join(problems)+"\n",
                         text=True, capture_output=True, check=True)
    lines = run.stdout.splitlines()
    require(len(lines)==len(records), "missing quotient decision")
    improved = 0
    for i, ((mask,bound),line) in enumerate(zip(records,lines),1):
        label, r, status, _, _ = line.split()
        require((int(label),int(r),status)==(i,bound-1,"NO"), "quotient exclusion failed")
        for image in polynomial_orbit(mask):
            if bound > levels[image]:
                levels[image] = bound
                improved += 1
    caps = {dual:18-levels[mask_of(pts)] for pts,dual in restrictions(6)}
    require({u:caps[1<<u] for u in range(1,64)} ==
            {u:1+(u in ANCHORS) for u in range(1,64)}, "unexpected singleton capacity")
    print(f"rectangular quotient exclusions: {len(records)} representatives, {improved} strengthened domains",
          flush=True)
    return caps


def check_coverage(binary, caps):
    families = [set() for _ in range(4)]
    for line in Path("proofs/rect67-profiles.txt").read_text().splitlines():
        if line.startswith("#"):
            continue
        d, raw = line.split()
        group, mask = int(d), int(raw,16)
        require(0 <= group < 4 and mask not in families[group], "duplicate profile")
        families[group].add(mask)
    for d, family in enumerate(families):
        fixed = (*ANCHORS,*ANCHORS[:d])
        tests = {}
        for all_forms, limit in caps.items():
            free = all_forms & FREE
            maximum = limit-sum((all_forms>>f)&1 for f in fixed)
            if maximum < free.bit_count():
                tests[free] = min(tests.get(free,maximum),maximum)
        for mask in family:
            require(all((mask&f).bit_count()<=c for f,c in tests.items()), "inadmissible profile")
        stream = [f"{18-len(fixed)} {len(tests)} {len(family)} {FREE}"]
        stream.extend(f"{f} {c}" for f,c in sorted(tests.items()))
        stream.extend(str(mask) for mask in sorted(family))
        run = subprocess.run([binary], input="\n".join(stream)+"\n", text=True,
                             capture_output=True, check=True)
        require(run.stdout.startswith("COMPLETE ") and f"checked_profiles={len(family)}\n" in run.stdout,
                "incomplete descending profile coverage")
        print(f"duplicated anchors={d}: {run.stdout.strip()}",flush=True)
    return families


@cache
def tight_target(points):
    rows = {}
    basis = [x for x in points if extend(rows,x)]
    mats = {}
    for mat in slices(basis):
        extend(mats,mat)
    product_space = {}
    for a in basis:
        for j in range(7):
            extend(product_space, a << j)
    require(len(mats)==len(product_space), "flattening disagreement")
    return tuple(basis), mats, mask_of(linear_span(product_space.values())), len(mats)


@cache
def eligible_right(points, form):
    basis, mats, _, _ = tight_target(points)
    restricted = sum(((a&form).bit_count()%2) << i for i,a in enumerate(basis))
    require(restricted != 0, "inactive form in tight test")
    possible = 0
    for v in range(1, 128):
        matrix = sum(v << (7*i) for i in members(restricted))
        if not extend(mats.copy(), matrix):
            possible |= 1 << v
    return possible


def check_tight(families):
    domains = [(tuple(pts),mask,tight_target(tuple(pts))[3]) for pts,mask in restrictions(6)]
    outcomes = Counter()
    for d, family in enumerate(families):
        fixed = [*ANCHORS,*ANCHORS[:d]]
        for chosen in sorted(family):
            mult = Counter([*fixed,*members(chosen)])
            forms = mask_of(mult)
            tight = []
            for pts,killed,h in domains:
                active = 18-(killed & forms).bit_count()-sum((killed>>u)&1 for u in ANCHORS[:d])
                require(active>=h,"profile violates output dimension")
                if active==h:
                    tight.append((pts,killed))
            for u,n in mult.items():
                right = (1<<128)-2
                out = (1<<4096)-2
                for pts,killed in tight:
                    if (killed>>u)&1:
                        continue
                    right &= eligible_right(pts,u)
                    out &= tight_target(pts)[2]
                    # The terms of a tight slice form a basis in both output
                    # space and matrix space. Equal left forms need n independent
                    # outputs and n independent right forms.
                    if min(right.bit_count(),out.bit_count()) < (1<<n)-1:
                        break
                else:
                    continue
                outcomes["right" if right.bit_count() < (1<<n)-1 else "output"] += 1
                break
            else:
                raise ValueError(f"unexcluded oriented profile {d} {chosen:x}")
    print(f"all {sum(outcomes.values())} rectangular profiles excluded: {dict(outcomes)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("quotient_checker", type=Path)
    parser.add_argument("profile_checker", type=Path)
    args = parser.parse_args()
    start = monotonic()
    check_symmetry()
    base = replay(Path("proofs/rank7-restrictions.txt"))
    caps = capacities(str(args.quotient_checker.resolve()),base)
    check_tight(check_coverage(str(args.profile_checker.resolve()),caps))
    print(f"R(6 x 7) >= 19; elapsed {monotonic()-start:.1f} seconds")

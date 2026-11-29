"""Verify the complete lower and upper rank-6 certificates.

The program reconstructs Wang's restriction table, checks the supplied
profile list by independent enumeration, and directly verifies the missing
coefficient for every remaining relative orientation. No SAT search is needed.
"""

import argparse
from collections import Counter
from pathlib import Path
import subprocess

from minimum_word_cases import check_code, check_symmetries
from symmetries import reverse, shift_form
from verify import coefficient_errors, read_terms
from verify_normalization import check_anchors
from verify_wang_p6 import read_archive, read_table, require, rref, verify


ANCHORS = (1, 32, 63)
NON_ANCHORS = frozenset(range(1, 64)) - set(ANCHORS)


def subspace(generators):
    result = {0}
    for a in generators:
        result |= {a ^ b for b in result}
    return result


def images(profile):
    current = {tuple(sorted(profile))}
    while True:
        next_set = current | {tuple(sorted(f(a, 6) for a in p))
                              for p in current for f in (reverse, shift_form)}
        if current == next_set:
            return current
        current = next_set


def pass_capacity(mask, space, cap):
    return (mask & space).bit_count() <= cap


def verify_coverage(raw_table, candidates, binary):
    # A capacity is imposed on all first factors in the annihilator of a
    # restricted input. Only the three evaluation points may occur twice.
    table = [(subspace(rows) - {0}, bound) for rows, bound in raw_table.items()]
    point_bounds = {next(iter(space)): bound for space, bound in table if len(space) == 1}
    expected_bounds = {a: 14 if a in ANCHORS else 15 for a in range(1, 64)}
    require(point_bounds == expected_bounds, "profile multiplicity bounds do not hold")
    require(images(ANCHORS) == {ANCHORS}, "forced anchors are not invariant")
    for d in range(4):
        expected = {
            tuple(a for i, a in enumerate(ANCHORS) if (m >> i) & 1)
            for m in range(8) if m.bit_count() == d}
        require(images(ANCHORS[:d]) == expected, "uncovered duplicate anchors")

    profiles, by_copies = set(), [set() for _ in range(4)]
    for line in Path(candidates).read_text().splitlines():
        d, first, flags = map(int, line.split())
        require(0 <= d <= 3 and 0 < flags < (1 << 64) and
                flags.bit_count() == 13-d and (flags & -flags).bit_length()-1 == first,
                "incorrect profile size or prefix")
        forms = {u for u in range(64) if (flags >> u) & 1}
        require(forms <= NON_ANCHORS and flags not in by_copies[d], "invalid or repeated form mask")
        by_copies[d].add(flags)
        profiles.add(tuple(sorted((*forms, *ANCHORS, *ANCHORS[:d]))))
    require(len(profiles) == sum(map(len, by_copies)), "duplicate profile")

    all_free = sum(1 << a for a in NON_ANCHORS)
    for d, masks in enumerate(by_copies):
        fixed = (*ANCHORS, *ANCHORS[:d])
        capacities = set()
        for space, bound in table:
            free = sum(1 << a for a in space if a in NON_ANCHORS)
            at_most = 16-bound-sum(a in space for a in fixed)
            if at_most < free.bit_count():
                capacities.add((free, at_most))
        require(all(pass_capacity(c, f, k) for c in masks for f, k in capacities),
                "saved profile violates a certified capacity")
        description = f"{13-d} {len(capacities)} {len(masks)} {all_free}\n"
        description += "".join(f"{f} {k}\n" for f, k in sorted(capacities))
        description += "".join(f"{mask}\n" for mask in sorted(masks))
        result = subprocess.run([str(binary)], input=description, capture_output=True, text=True)
        require(result.returncode == 0, f"duplicate anchors={d}: {result.stderr.strip()}")
        print(f"duplicate anchors={d} {result.stdout.strip()}", flush=True)
    return profiles


def carryless(a, b):
    return sum((sum((a >> i) & (b >> (k-i)) & 1 for i in range(6) if 0 <= k-i < 6) % 2) << k
               for k in range(11))


def candidate_outputs(profile, targets):
    support = [[i for i,u in enumerate(profile) if (u & a).bit_count() % 2]
               for a in range(1, 64)]
    require(all(len(row) >= 6 for row in support), "rank-six multiplication slice found too few forms")
    allowed = [set(range(1, 2048)) for _ in profile]
    for a, active in enumerate(support, 1):
        if len(active) == 6:
            for i in active:
                allowed[i].intersection_update(targets[a])
    if any(not outputs for outputs in allowed):
        return "empty", None
    for a, active in enumerate(support, 1):
        possible = set().union(*(allowed[i] for i in active))
        if len(possible) >= 2047:
            continue
        if rref(possible) != rref(possible | targets[a]):
            return "outside_span", None
    return "kept", dict(zip(profile, allowed))


def verify_pairings(profiles):
    targets = {a: {carryless(a, b) for b in range(1, 64)} for a in range(1, 64)}
    oriented = set().union(*(images(p) for p in profiles))
    reps = {min(images(p)) for p in profiles}
    kept, counts = set(), Counter()
    for rep in reps:
        status, _ = candidate_outputs(rep, targets)
        counts[status] += 1
        if status == "kept":
            kept.add(rep)
    print(f"{len(profiles)} profiles; {len(oriented)} oriented; {len(reps)} orbits: {dict(sorted(counts.items()))}",
          flush=True)
    pairings = 0
    for left in sorted(kept):
        _, lset = candidate_outputs(left, targets)
        for right in sorted(set().union(*(images(p) for p in kept))):
            _, rset = candidate_outputs(right, targets)
            require(lset is not None and rset is not None, "invalid oriented profile")
            # At e_1 × e_0 convolution has coefficient 1 at degree 1.
            # Check all possible pairs, without requiring a perfect matching.
            for u, l in lset.items():
                for v, r in rset.items():
                    if (u & 2) and (v & 1):
                        require(not any(w & 2 for w in l & r), "possible contribution to the missing coefficient")
            pairings += 1
            print(f"relative orientation {pairings}: coefficient (1,0,1) impossible", flush=True)
    require(pairings == 2, "unexpected number of residual orientations")
    return kept


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("profile_checker", type=Path)
    parser.add_argument("--profiles", type=Path, default=Path("proofs/rank6-profiles.txt"))
    parser.add_argument("--wang-dir", type=Path, default=Path("proofs/wang"))
    parser.add_argument("--seed", type=Path, default=Path("nist6.txt"))
    parser.add_argument("--survivors", type=Path, help="write profiles for the separate DRAT check")
    args = parser.parse_args()

    check_symmetries(6)
    check_anchors(6)
    check_code()
    entries = read_table(args.wang_dir / "cert_full_q02_n06.pb.txt")
    archives = read_archive(args.wang_dir / "cert_full_q02_n06.btp", len(entries))
    verified = verify(entries, archives)
    final = verify_pairings(verify_coverage(verified, args.profiles, args.profile_checker.resolve()))
    if args.survivors:
        args.survivors.write_text("".join(" ".join(map(str, p)) + "\n" for p in sorted(final)))
    n, terms = read_terms(args.seed)
    require(n == 6 and len(terms) == 17 and not coefficient_errors(n, terms), "invalid rank-17 upper bound")
    print("rank(P6) = 17: 16 excluded and 396 upper-bound coefficients checked")


if __name__ == "__main__":
    main()

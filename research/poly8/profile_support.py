"""Check output-space compatibility of enumerated rank-16 P6 profiles.

This checks necessary conditions and provides the surviving profiles, not a
complete bilinear decision without the enumeration and remaining pairing tests.
"""

import argparse
from collections import Counter
from functools import cache
from itertools import combinations
from pathlib import Path
import re

from minimum_word_cases import multiply
from symmetries import reverse, shift_form
from wang_support import bounds

N = 6
WIDTH = 2*N-1
ANCHORS = (1, 32, 63)
ALL_NONZERO = (1 << (1 << WIDTH)) - 2


@cache
def space(a):
    return sum(1 << multiply(a, b) for b in range(1, 1 << N))


def elements(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


@cache
def basis(mask):
    rows = {}
    for value in elements(mask):
        while value:
            lead = value.bit_length()-1
            if lead not in rows:
                rows[lead] = value
                break
            value ^= rows[lead]
        if len(rows) == WIDTH:
            break
    return rows


def contains(superset, subset):
    pivots = basis(superset)
    for value in basis(subset).values():
        while value and (row := pivots.get(value.bit_length()-1)):
            value ^= row
        if value:
            return False
    return True


def profile_orbit(profile):
    found, pending = {profile}, [profile]
    while pending:
        src = pending.pop()
        for action in (reverse, shift_form):
            image = tuple(sorted(action(a, N) for a in src))
            if image not in found:
                found.add(image)
                pending.append(image)
    return found


def read_profiles(logs, table):
    all_profiles = set()
    counts = Counter()
    for path in logs:
        match = re.fullmatch(r"d([0-2])-first(\d+)\.(log|full)", path.name)
        if not match:
            raise ValueError(f"invalid profile filename {path}")
        copies, first = map(int, match.groups()[:2])
        lines = path.read_text().splitlines()
        done = re.fullmatch(r"COMPLETE nodes=(\d+) profiles=(\d+)", lines[-1])
        if not done:
            raise ValueError(f"profile enumeration did not complete for {path}")
        if int(done[2]) != len(lines)-1:
            raise ValueError(f"profile count mismatch in {path}")
        counts[copies] += int(done[2])
        for line in lines[:-1]:
            label, raw = line.split()
            forms = list(elements(int(raw)))
            if label != "PROFILE" or not forms or forms[0] != first or 0 in forms or any(
                a in forms for a in ANCHORS
            ):
                raise ValueError(f"invalid profile line in {path}")
            profile = tuple(sorted(forms + list(ANCHORS) + list(ANCHORS[:copies])))
            if len(profile) != 16 or profile in all_profiles or any(
                sum(a in subspace for a in profile) > 16-lower for subspace, lower in table.items()
            ):
                raise ValueError(f"profile violates the capacity table: {profile}")
            all_profiles.add(profile)
    print(f"input profiles={len(all_profiles)} counts={sorted(counts.items())}", flush=True)
    return all_profiles


def allowance(profile):
    possibilities = [ALL_NONZERO for _ in profile]
    activity = {a: tuple(i for i,u in enumerate(profile) if (a & u).bit_count() & 1)
                for a in range(1, 1 << N)}
    tight = []
    for a, indices in activity.items():
        if len(indices) < N:
            return "distance", None
        if len(indices) == N:
            tight.append(indices)
            for i in indices:
                possibilities[i] &= space(a)
    if not all(possibilities):
        return "empty_output", None
    for a, indices in activity.items():
        union = 0
        for i in indices:
            union |= possibilities[i]
        if not contains(union, space(a)):
            return "flattening", None

    # For every subset of a tight activity set, some actually used outputs
    # from the allowed spaces must be linearly independent.
    for indices in tight:
        for count in range(2, N):
            for subset in combinations(indices, count):
                union = 0
                for i in subset:
                    union |= possibilities[i]
                if len(basis(union)) < count:
                    return "independent_outputs", None
    return "kept", tuple(possibilities)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("wang_certificate", type=Path)
    parser.add_argument("profiles", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()

    table, _ = bounds(args.wang_certificate, N, True)
    logs = {path.stem: path for path in args.profiles.glob("d*-first*.log")}
    logs.update({path.stem: path for path in args.profiles.glob("d*-first*.full")})
    available = [a for a in range(1, 1 << N) if a not in ANCHORS]
    expected = {f"d{copies}-first{first}" for copies in range(3)
                for first in available[:len(available)-(13-copies)+1]}
    if set(logs) != expected:
        raise ValueError("incomplete or extra profile prefixes")
    # The all-three-duplicates case is empty by a single published capacity.
    forced = ANCHORS*2
    if not any(sum(a in subspace for a in forced) > 16-lower for subspace, lower in table.items()):
        raise ValueError("all-three-duplicates case requires enumeration")
    source = read_profiles(logs.values(), table)
    orbits, survived, stats = {}, set(), Counter()
    for profile in sorted(source):
        if profile in orbits:
            continue
        orbit = profile_orbit(profile)
        orbits.update(dict.fromkeys(orbit, profile))
        result, _ = allowance(profile)
        stats[result] += 1
        if result == "kept":
            survived.add(profile)
    print(f"orbits={len(set(orbits.values()))} full oriented profiles={len(orbits)} {dict(stats)}", flush=True)
    if args.output:
        args.output.write_text("".join(" ".join(map(str, p))+"\n" for p in sorted(survived)))


if __name__ == "__main__":
    main()

"""Derive repeat-aware seven-term cuts from the old witnesses, or apply saved cuts.

Derivation queries full restricted spans for all 127 right forms. Application
uses only the saved rows and their six coordinate orientations. Surviving
those rows does not certify a multiplication scheme.
"""

import argparse
from collections import defaultdict
from itertools import combinations
from pathlib import Path
import subprocess

from verify_local_escapes import actions, outer, project
from verify_profile_cuts import ALL, covers_all, read_cuts, remaining
from verify_rank7 import members, require
from verify_rank7_flats import echelon, slices


def forbidden(binary, domain, c, budget):
    targets = slices(domain)
    stream = []
    for v in range(1,128):
        stream.append(" ".join(map(str,(v,3,14,budget,*targets,outer(c,v)))))
    run = subprocess.run([binary,"0"], input="\n".join(stream)+"\n", check=True,
                         capture_output=True, text=True)
    lines = run.stdout.splitlines()
    require(len(lines)==127,"missing right-form test")
    result = 0
    for v,line in enumerate(lines,1):
        label,r,decision,_,_ = line.split()
        require((int(label),int(r))==(v,budget) and decision in ("FOUND","NO"),
                "invalid marked-span result")
        if decision=="NO":
            result |= 1 << v
    return result


def derive(binary):
    profiles = [tuple(map(int,l.split())) for l in Path("proofs/rank7-21-profiles.txt").read_text().splitlines()]
    families = defaultdict(list)
    for row in Path("proofs/rank7-21-right-forms.txt").read_text().splitlines():
        i,u,*basis,old = row.split()
        families[int(i)].append((int(u),tuple(map(int,basis)),int(old,16)))
    require(set(families)==set(range(len(profiles))), "incomplete old witnesses")
    accepted = []
    for i,marked in families.items():
        left = profiles[i]
        u = marked[0][0]
        require(all(a==u for a,_,_ in marked) and u in left, "inconsistent marked slot")
        cuts = []
        for _,d,old in marked:
            c = project(d,u)
            budget = sum(project(d,t)!=0 for t in left)
            mask = forbidden(binary,d,c,budget)
            require(not (old & ~mask),"old exclusion could not be regenerated")
            cuts.append((d,c,budget,mask))
        # Search in order of increasing number of domains. The source order
        # makes the choice reproducible when several covers have the same size.
        chosen = next(group for n in range(1,len(cuts)+1) for group in combinations(cuts,n)
                      if covers_all(row[3] for row in group))
        for row in chosen:
            if row not in accepted:
                accepted.append(row)
    for d,c,r,mask in accepted:
        print(*d,c,r,format(mask,"x"))


def apply(left):
    cuts = read_cuts("rank7-profile-cuts.txt") + read_cuts("rank7-joint-cuts.txt")
    allowed = {u:ALL for u in left}
    for _,perm in actions():
        image = tuple(perm[u] for u in left)
        options = remaining(image,cuts)
        for u in allowed:
            allowed[u] &= sum(1<<v for v in range(1,128) if options[perm[u]] >> perm[v] & 1)
    print("right-form counts by left form:",[(u,mask.bit_count()) for u,mask in sorted(allowed.items())])
    if any(not mask for mask in allowed.values()):
        print("EXCLUDED: a required slot has no partner")
        return
    if any(len(echelon(members(allowed[u]))) < left.count(u) for u in allowed):
        print("EXCLUDED for an independent product list: repeated slot exceeds its right span")
        return
    for a in range(1,128):
        possible = 0
        for u,mask in allowed.items():
            if (u&a).bit_count()%2:
                possible |= mask
        if len(echelon(members(possible)))<7:
            b = next(b for b in range(1,128) if all(not ((v&b).bit_count()%2) for v in members(possible)))
            print(f"EXCLUDED: no term can be active at the nonzero inputs {a},{b}")
            return
    print("PASSES the saved single-slot and input-pair cuts")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command",required=True)
    commands.add_parser("derive").add_argument("quotient_checker")
    commands.add_parser("apply").add_argument("forms",nargs="+",type=int)
    args = parser.parse_args()
    if args.command=="derive":
        derive(args.quotient_checker)
    else:
        if not args.forms or any(not 0<x<128 for x in args.forms):
            parser.error("forms must be nonzero seven-bit masks")
        apply(args.forms)

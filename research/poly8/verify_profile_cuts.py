"""Verify reusable active-slot cuts and two joint right-completion obstructions for P7.

The negative oracle exhausts each listed two- or three-by-seven pool. Only the two
saved escaping left profiles undergo joint completion here. Their positive
one-slot coverage is independently checked by verify_local_escapes.py.
"""

import argparse
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product
from math import comb, prod
from pathlib import Path
import subprocess

from verify import read_terms
from verify_extensions import bit_vector
from verify_local_escapes import outer, profiles, project
from verify_rank7 import members, multiply, require
from verify_rank7_flats import echelon, reduce_vector, slices

ALL = (1 << 128)-2


def read_cuts(name):
    cuts = []
    for line in (Path("proofs") / name).read_text().splitlines():
        *basis,u,budget,mask = line.split()
        domain = tuple(map(int, basis))
        u, budget, mask = int(u), int(budget), int(mask,16)
        require(all(0 < x < 128 for x in domain) and len(domain) in (2,3)
                and len(echelon(domain)) == len(domain) and 0 < u < 1 << len(domain)
                and 0 < budget <= 7*len(domain) and mask and not (mask & ~ALL),
                "invalid projected-form certificate")
        cuts.append((domain,u,budget,mask))
    return cuts


def audit(binary, cuts):
    pools = {k: " ".join(str(outer(c,v)) for c in range(1,1 << k) for v in range(1,128))
             for k in (2,3)}
    jobs = list(dict.fromkeys((d,c,r,v) for d,c,r,mask in cuts for v in members(mask)))
    for start in range(0,len(jobs),128):
        instances = []
        batch = jobs[start:start+128]
        for i,(d,c,r,v) in enumerate(batch,start):
            targets = [*slices(d),outer(c,v)]
            head = (i,len(targets),((1 << len(d))-1)*127,r,0,*targets)
            instances.append(" ".join(map(str,head))+" "+pools[len(d)])
        run = subprocess.run([binary], input="\n".join(instances)+"\n", text=True,
                             check=True, capture_output=True)
        verdicts = run.stdout.splitlines()
        require(len(verdicts) == len(batch) and all(row.split()[:2] == [str(i),"EXCLUDED"]
                for i,row in enumerate(verdicts,start)), "unverified local cut")
    print(f"{len(jobs)} projected marked-product exclusions independently replayed",flush=True)


def triggered(left, cuts):
    hits = defaultdict(list)
    for d,c,r,mask in cuts:
        projections = [project(d,u) for u in left]
        if sum(bool(t) for t in projections) <= r:
            for u in set(u for u,t in zip(left,projections) if t == c):
                hits[u].append(mask)
    return hits


def remaining(left, cuts):
    hits = triggered(left,cuts)
    options = {u:ALL for u in left}
    for u,masks in hits.items():
        for m in masks:
            options[u] &= ~m
    return options


def covers_all(masks):
    covered = 0
    for m in masks:
        covered |= m
    return covered == ALL


def count_families(forms, required, total, domains, thresholds):
    # Remove one copy of each mandatory form. The remaining unlabelled slots
    # split into four disjoint categories according to the two annihilators.
    def category(u):
        return sum((not project(d,u)) << i for i,d in enumerate(domains))
    classes = Counter(map(category,forms))
    fixed = Counter(map(category,required))
    free = total-len(required)
    multisets = distinct = 0
    for i,j,k in product(range(free+1),repeat=3):
        n = (i,j,k,free-i-j-k)
        if min(n) < 0 or any(sum(n[c]+fixed[c] for c in range(4) if c >> t & 1) < h
                              for t,h in enumerate(thresholds)):
            continue
        multisets += prod(comb(classes[c]+q-1,q) if classes[c] else int(q==0)
                          for c,q in enumerate(n))
        distinct += prod(comb(classes[c]-fixed[c],q) for c,q in enumerate(n))
    return multisets, distinct


def check_templates(cuts):
    old = [tuple(map(int,l.split())) for l in Path("proofs/rank7-21-profiles.txt").read_text().splitlines()]
    sizes = []
    for left in old:
        hits = triggered(left,cuts)
        size = next((s for s in range(1,5) if any(covers_all(group) for masks in hits.values()
                     for group in combinations(masks,s))),None)
        require(size is not None,"old profile escaped the compressed cuts")
        sizes.append(size)
    require(len(sizes)==16, "missing source profile")
    print(f"16 source profiles covered; sufficient row counts {dict(sorted(Counter(sizes).items()))}")
    test = ((1,),(2,))
    small = [x for x in combinations_with_replacement(range(1,8),4)
             if 1 in x and all(any(not project(d,u) for u in x) for d in test)]
    require(count_families(range(1,8),(1,),4,test,(1,1)) ==
            (len(small),sum(len(set(x))==4 for x in small)), "small multiset control failed")
    domains = ((10,52,86),(24,34,78))
    rows = []
    for d,budget in zip(domains,(15,14)):
        rows.extend(m for D,c,r,m in cuts if D==d and c==project(d,22) and r==budget)
    require(covers_all(rows), "two-domain example does not exclude all partners")
    counts = count_families(range(1,128),(1,64,127,22),21,domains,(6,7))
    require(counts == (20979505520122030063,160750349316057072), "family count changed")
    print(f"two-domain example: {counts[0]} multisets, including {counts[1]} without repeats")


def joint_search(left, options):
    # A slot can supply at most one dimension modulo all the other slots.
    # If exactly one is needed, every admissible choice must have that residue.
    goals = slices(tuple(1 << i for i in range(7)))
    nodes = dead = 0

    def visit(pools):
        nonlocal nodes, dead
        nodes += 1
        if any(not choices for choices in pools):
            dead += 1
            return
        while True:
            changed = False
            for i,choices in enumerate(pools):
                other = echelon(x for j,row in enumerate(pools) if i!=j for x in row)
                need = {reduce_vector(h,other) for h in goals} - {0}
                if len(need) > 1:
                    dead += 1
                    return
                if need:
                    kept = [x for x in choices if reduce_vector(x,other) in need]
                    if not kept:
                        dead += 1
                        return
                    changed |= len(kept) < len(choices)
                    pools[i] = kept
            if not changed:
                break
        pending = [(len(row),i) for i,row in enumerate(pools) if len(row)>1]
        if not pending:
            selected = [row[0] for row in pools]
            span = echelon(selected)
            require(all(not reduce_vector(h,span) for h in goals), "invalid joint witness")
            return selected
        _,i = min(pending)
        for x in pools[i]:
            child = pools.copy()
            child[i] = [x]
            found = visit(child)
            if found is not None:
                return found

    # The two occurrences of the same left form are separate slots. The search
    # even permits the same right partner twice and imposes no evaluation pairing.
    found = visit([[outer(u,v) for v in members(options[u])] for u in left])
    return found, nodes, dead


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("span_checker")
    args = parser.parse_args()
    templates = read_cuts("rank7-profile-cuts.txt")
    joint = read_cuts("rank7-joint-cuts.txt")
    audit(args.span_checker,templates+joint)
    check_templates(templates)
    distinct, repeated = profiles()
    for left,right in (distinct,repeated):
        opts = remaining(left,templates+joint)
        require(all(opts[u] >> v & 1 for u,v in zip(left,right)), "positive partner excluded")
    f,_ = distinct
    options = remaining(f,joint)
    a,b = 108,40
    require(multiply(a,b)!=0 and all(not ((a&u).bit_count()%2) or
            all(not ((v&b).bit_count()%2) for v in members(options[u])) for u in f),
            "the nonzero input product remains reachable")
    print(f"distinct profile: input masks {a},{b} give nonzero product {multiply(a,b)}, all slots vanish")
    f,_ = repeated
    found,nodes,dead = joint_search(f,remaining(f,joint))
    require(found is None, "found a joint completion of the repeated profile")
    print(f"repeated profile: exhaustive right completions, {nodes} nodes, {dead} terminal exclusions")
    _,terms = read_terms("nist7.txt")
    left = [bit_vector(u) for u,_,_ in terms]
    options = remaining(left,templates+joint)
    require(all(options[bit_vector(u)] >> bit_vector(v) & 1 for u,v,_ in terms),
            "a cut rejects the 22-product control")
    fixed = {bit_vector(u):1<<bit_vector(v) for u,v,_ in terms}
    witness,_,_ = joint_search(left,fixed)
    require(witness is not None, "known right factors failed joint completion")


if __name__ == "__main__":
    main()

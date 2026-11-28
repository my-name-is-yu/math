"""Verify positive certificates for all one-slot tests on left domains of dimension ≤3.

Each listed slot has one fixed nonzero right partner for all domains. Each
local matrix span may depend on that slot. This does not construct a global
multiplication scheme. A known 22-product circuit is the joint positive control.
"""

from collections import defaultdict
from functools import cache
from itertools import combinations
from pathlib import Path

from symmetries import reverse, shift_form, shift_polynomial
from verify import read_terms
from verify_extensions import bit_vector
from verify_rank7 import check_actions, linear_span, require
from verify_rank7_flats import echelon, reduce_vector, slices


def project(domain, u):
    return sum(((a & u).bit_count() % 2) << i for i,a in enumerate(domain))


def outer(u, v):
    return sum(v << (7*i) for i in range(u.bit_length()) if u >> i & 1)


@cache
def actions():
    identity = tuple(range(128))
    perms = [(identity, identity)]
    seen = {identity}
    for polys, forms in perms:
        for primal, dual in ((reverse, reverse), (shift_polynomial, shift_form)):
            p = tuple(primal(x, 7) for x in polys)
            f = tuple(dual(x, 7) for x in forms)
            if p not in seen:
                seen.add(p)
                perms.append((p, f))
    require(len(perms) == 6 and all(((p[1 << i] & f[u]).bit_count() % 2) == (u >> i & 1)
            for p,f in perms for i in range(7) for u in range(128)), "invalid dual action")
    return perms


def profiles():
    answer = []
    for row in Path("proofs/rank7-local-escapes.txt").read_text().splitlines():
        left, right = (tuple(map(int, s.split())) for s in row.split("|"))
        require(len(left) == len(right) == 21 and all(0 < x < 128 for x in (*left,*right)),
                "invalid 21-slot witness")
        require(len(echelon(outer(u,v) for u,v in zip(left,right))) == 21
                and max(right.count(v) for v in right) <= 2, "dependent or overused witness")
        require(all((u,u) in zip(left,right) for u in (1,64,127)), "missing anchor")
        answer.append((left,right))
    require([len(set(left)) for left,_ in answer] == [21,20], "missing repeated-form control")
    require(answer[1][0].count(127) == 2, "missing two occurrences of evaluation form 127")
    return answer


def all_domains():
    # Each unordered independent basis contributes its actual subspace once.
    domains = {tuple(sorted((a,b,a^b))) for a,b in combinations(range(1,128),2)}
    for a,b,c in combinations(range(1,128),3):
        if a^b != c:
            domains.add(tuple(sorted((a,b,c,a^b,a^c,b^c,a^b^c))))
    require(len(domains) == 2667+11811, "wrong domain count")
    return domains


def check_singletons(examples):
    for a in range(1,128):
        for left,_ in examples:
            require(sum((u & a).bit_count()%2 for u in left) >= 7, "insufficient line budget")
    # On a line the seven elementary 1×7 matrices already span the whole ambient space.


def check_capacities(levels):
    # These bounds were replayed by verify_rank7_sums before this check.
    from verify_rank7 import basic_bound, mask_of, restrictions
    candidates = [left for left,_ in profiles()]
    for points, annihilator in restrictions(7):
        key = mask_of(points)
        bound = levels[key] if key in levels else basic_bound(key)
        if annihilator in (1 << 1, 1 << 64, 1 << 127):
            bound = max(bound,19)  # separately certified rectangular 6×7
        for left in candidates:
            active = sum(not (annihilator >> u & 1) for u in left)
            require(active >= bound,"candidate violates a prior one-sided capacity")
    print("both left profiles satisfy all certified proper-domain capacities")


def check():
    check_actions()
    examples = profiles()
    check_singletons(examples)
    left, right = examples[1]
    for a in range(1,128):
        active = [v for u,v in zip(left,right) if (a & u).bit_count()%2]
        require(all(any((b & v).bit_count()%2 for v in active) for b in range(1,128)),
                "all products vanish on a nonzero input pair")
    print("one fixed repeated-profile assignment hits all 16,129 nonzero input pairs")
    parts = Path("proofs/rank7-repeat-three-space.txt").read_text().strip().split("|")
    domain, partners = [tuple(map(int,part.split())) for part in parts]
    require(domain == (6,10,32) and len(partners) == len(left) and
            all(0 < v < 128 for v in partners), "invalid common-domain control")
    span = echelon(outer(project(domain,u),v) for u,v in zip(left,partners))
    require(all(not reduce_vector(h,span) for h in slices(domain)), "incomplete common-domain span")
    _, terms = read_terms("nist7.txt")
    nist = [(bit_vector(u), bit_vector(v)) for u,v,_ in terms]
    for a in range(1,128):
        rights = echelon(v for u,v in nist if (a & u).bit_count()%2)
        require(len(rights)==7, "22-slot line control failed")
    groups = defaultdict(list)
    for line in Path("proofs/rank7-local-covers.txt").read_text().splitlines():
        coords, tags = line.split("|")
        basis = tuple(map(int, coords.split()))
        require(len(basis) in (2,3) and len(echelon(basis)) == len(basis)
                and all(0 < x < 128 for x in basis), "invalid left domain")
        pairs = [divmod(int(p,16),128) for p in tags.split()]
        require(all(0 < c < 1 << len(basis) and 0 < v < 128 for c,v in pairs),
                "invalid local rank-one matrix")
        groups[basis].append(pairs)
    todo = all_domains()
    for basis, covers in groups.items():
        for polys, forms in actions():
            d = tuple(polys[x] for x in basis)
            key = tuple(sorted(linear_span(d)[1:]))
            if key not in todo:
                continue
            todo.remove(key)
            targets = slices(d)
            spaces = []
            for pairs in covers:
                span = echelon(outer(c, forms[v]) for c,v in pairs)
                require(all(reduce_vector(h, span) == 0 for h in targets),
                        "local cover misses a convolution slice")
                spaces.append((len(pairs), span))
            for left, right in examples:
                proj = [project(d,u) for u in left]
                active = sum(c != 0 for c in proj)
                # With a spare slot the marked rank-one matrix may be appended.
                if any(size < active for size,_ in spaces):
                    continue
                for c,v in zip(proj,right):
                    require(any(size <= active and not reduce_vector(outer(c,v),span)
                                for size,span in spaces), "unwitnessed marked slot")
            joint = echelon(outer(project(d,u), v) for u,v in nist)
            require(all(not reduce_vector(h,joint) for h in targets), "22-slot control failed")
    require(not todo, "missing domains")
    print(f"{sum(map(len,groups.values()))} local covers on {len(groups)} representatives; "
          "both 21-slot lists pass 127 lines, 2667 planes and 11811 three-spaces")


if __name__ == "__main__":
    check()

#!/usr/bin/env python3
"""Check the Fano-indexed radical signatures possible above an expensive slice.

All five-product exclusions here concern six-input affine products. The general
circuit transfer and the full seven-input classification use separate checks.
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
import json

from verify_cover import ROOT, shifts, tables
from verify_lifts import HERE, PLANES, polar, seven_forms, sums
from verify_slices import wedge

INDICES = tuple(range(1,8))
LINES = sorted({tuple(sorted((a,b,a^b))) for a,b in combinations(INDICES,2)})
GROUP = [m for a in INDICES for b in INDICES for c in INDICES
         if len(set(m := sums([a,b,c]))) == 8]
PERMUTATIONS = [tuple([g[v]-1 for v in INDICES] +
                      [7+LINES.index(tuple(sorted(g[v] for v in line))) for line in LINES])
                for g in GROUP]


@cache
def canonical(dimensions):
    return min(bytes(dimensions[i] for i in perm) for perm in PERMUTATIONS)


def signature(radicals):
    def dim(bits):
        return bits.bit_count().bit_length()-1
    words = tuple(dim(r) for r in radicals[1:])
    lines = tuple(dim(radicals[a] & radicals[b]) for a,b,c in LINES)
    return canonical(words+lines)


@cache
def radical(form):
    values = sums([polar(form, 1<<i) for i in range(7)])
    return sum(1<<i for i,r in enumerate(values) if r == 0)


def signature_of(forms):
    return signature([radical(q) for q in sums(forms)])


def flat_five_on_six(base, blades):
    # Quotient by the three target words. Five independent blades leave room
    # for at most a plane. Test its occupied cosets and all zero/line cases.
    target = set(sums(base))
    buckets = defaultdict(list)
    for d in blades:
        buckets[min(d^t for t in target)].append(d)
    inside = buckets.pop(0, [])
    if target <= set(sums(inside)):
        return True
    for b in buckets.values():
        if len(inside)+len(b) >= 4 and target <= set(sums(inside+b)):
            return True
    for a,b in combinations(buckets,2):
        extra = buckets.get(a^b,[])
        if len(inside)+len(buckets[a])+len(buckets[b])+len(extra) < 5:
            continue
        if target <= set(sums(inside+buckets[a]+buckets[b]+extra)):
            return True
    return False


def hard_types(hard):
    signatures = set()
    for base in hard:
        parts = sums(base)
        # Row v of a lift has the old form v.q and the single slope v.l.
        kernels = [[radical(seven_forms(s,[q,0,0])[0]) for s in range(64)] for q in parts]
        seen = bytearray(1<<18)
        shear = set(shifts(base))
        for s in range(1<<18):
            if seen[s]:
                continue
            for h in shear:
                seen[s^h] = 1
            slopes = sums([s&63,s>>6&63,s>>12])
            signatures.add(signature([row[l] for row,l in zip(kernels, slopes, strict=True)]))
    return signatures


def main():
    cost = tables()
    hard = [t for t,k in cost.items() if k == 6]
    blades = {wedge(a,b) for a,b in combinations(range(1,64),2)}
    assert len(hard) == 8 and len(blades) == 651
    assert all(not flat_five_on_six(t,blades) for t in hard)
    assert flat_five_on_six(next(t for t,k in cost.items() if k == 5),blades)
    signatures = hard_types(hard)
    recorded = set((ROOT/'expensive-signatures.txt').read_text().split())
    assert {s.hex() for s in signatures} == recorded and len(signatures) == 19

    counts = Counter(tuple(sorted(7-d for d in sig[:7])) for sig in signatures)
    assert counts == {(2,6,6,6,6,6,6):6,(4,6,6,6,6,6,6):5,(4,4,6,6,6,6,6):2,
                      (4,4,4,6,6,6,6):3,(6,6,6,6,6,6,6):3}

    boundary = json.loads((HERE/'all-slices-light.json').read_text())['forms']
    r = [radical(q) for q in sums(boundary)]
    assert [7-(v.bit_count().bit_length()-1) for v in r[1:]] == [4,4,6,6,6,6,6]
    assert r[1] & r[2] == 1 | (1<<84) and signature(r) not in signatures
    example = json.loads((ROOT/'radical-pair.json').read_text())
    assert len(example['blades']) == 5 and all(d in PLANES for d in example['blades'])
    assert [sums(example['blades'])[m] for m in example['outputs']] == example['forms']
    a,b,c,s = example['hard']
    assert (a,b,c) in hard
    other = seven_forms(s,[a,b,c])
    assert signature_of(example['forms']) == signature_of(other) in signatures
    # If a six-input hard target contains a blade, all its six other nonzero
    # output combinations must have polar rank six. Used in the five-AND proof.
    rank_profiles = [sorted(7-(radical(q).bit_count().bit_length()-1)
                            for q in sums(seven_forms(0,t))[1:]) for t in hard]
    assert [p for p in rank_profiles if 2 in p] == [[2,6,6,6,6,6,6]]
    # On a rank-six form restriction to ker(n) keeps rank six precisely
    # when n is nonzero on its radical. Compare this with actual flat cost.
    exceptional = seven_forms(283)
    radical_vectors = [radical(q).bit_length()-1 for q in sums(exceptional)[1:]]
    profile = Counter()
    for normal in range(1,128):
        pivot = normal & -normal
        columns = [e | (pivot if normal & e else 0) for i in range(7) if (e := 1<<i) != pivot]
        restricted = tuple(sum(((polar(q,x)&y).bit_count()%2)<<j
                               for j,(x,y) in enumerate(combinations(columns,2))) for q in exceptional)
        full_rank_words = sum((normal&r).bit_count()%2 for r in radical_vectors)
        profile[full_rank_words,flat_five_on_six(restricted,blades)] += 1
    assert profile == {(0,True):7,(3,True):56,(4,True):56,(7,False):8}
    print('Eight expensive six-input representatives, 19 possible seven-input signatures '
          'above them; identical signature with opposite local outcomes.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable Python assertions')
    main()

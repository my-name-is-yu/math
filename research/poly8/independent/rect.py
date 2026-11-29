#!/usr/bin/env python3
"""Independent profile and tight-space replay for the six by seven rectangle."""
import argparse
import itertools
import subprocess
from collections import Counter
from functools import cache
from pathlib import Path

PROOFS = Path(__file__).resolve().parents[1] / "proofs"
ANCHORS = (1, 32, 63)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def reduce_by(x, basis):
    for row in basis:
        x = min(x, x ^ row)
    return x


def basis_of(vectors):
    basis = []
    for x in vectors:
        x = reduce_by(x, basis)
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    return tuple(basis)


def elements(basis):
    result = [0]
    for vector in basis:
        result += [vector ^ y for y in result]
    return result


def bits(items):
    return sum(1 << x for x in items)


def dot(x, y):
    return (x & y).bit_count() % 2


@cache
def symmetries(width):
    # Simultaneous homogeneous coordinate changes of a degree width-1 input.
    shift = [sum(1 << i for i in range(j+1) if i & j == i) for j in range(width)]
    def reverse(x):
        return int(format(x, f"0{width}b")[::-1], 2)
    def translate(x):
        value = 0
        for j in range(width):
            if x >> j & 1:
                value ^= shift[j]
        return value
    identity = tuple(range(1 << width))
    group = [identity]
    for g in group:
        for f in (translate, reverse):
            image = tuple(f(x) for x in g)
            if image not in group:
                group.append(image)
    require(len(group) == 6 and all(len(set(g)) == 1 << width for g in group),
            "unexpected coordinate-change group")
    return group


def check_product_action(left_width, right_width):
    out_width = left_width + right_width - 1
    for left, right, output in zip(symmetries(left_width), symmetries(right_width),
                                   symmetries(out_width), strict=True):
        for i in range(left_width):
            for j in range(right_width):
                product = 0
                for xi in range(left_width):
                    if left[1 << i] >> xi & 1:
                        product ^= right[1 << j] << xi
                require(product == output[1 << (i+j)], "action does not preserve the product")


def input_domains(width):
    domains = {1: ()}
    frontier = [1]
    for key in frontier:
        B = domains[key]
        D = elements(B)
        for extension in range(1, 1 << width):
            # One representative for each nonzero coset modulo D.
            if extension != min(extension ^ x for x in D):
                continue
            extended = key | bits(extension ^ x for x in D)
            if extended not in domains:
                domains[extended] = (*B, extension)
                frontier.append(extended)
    return domains


def records(filename, width):
    table = {}
    group = symmetries(width)
    for line in (PROOFS / filename).read_text().splitlines():
        if not line or line.startswith("#"):
            continue
        lb, elems, *_ = line.split("|")
        basis = [int(x, 16) for x in elems.split()]
        require(all(0 < p < 1 << width for p in basis) and len(basis_of(basis)) == len(basis),
                f"bad domain basis in {filename}")
        domain = elements(basis)
        for action in group:
            key = bits(action[x] for x in domain)
            table[key] = max(table.get(key, 0), int(lb))
    return table


class Domain:
    def __init__(self, B, lower):
        self.basis = B
        self.project = [sum(dot(u, b) << i for i, b in enumerate(B)) for u in range(64)]
        self.ann = bits(u for u in range(1, 64) if self.project[u] == 0)
        self.output = basis_of(b << j for b in B for j in range(7))
        self.h = len(self.output)
        self.lower = max(self.h, lower, 11 if len(B) == 2 else 0)

    @cache
    def tight_spaces(self):
        slices = basis_of(sum(((b << j >> k) & 1) << (7*i+j)
                              for i, b in enumerate(self.basis) for j in range(7))
                          for k in range(12))
        require(len(slices) == self.h, "output and slice dimensions disagree")
        allowed = [None]
        for p in range(1, 1 << len(self.basis)):
            copies = sum(1 << (7*i) for i in range(len(self.basis)) if p >> i & 1)
            # Disjoint seven-bit rows: multiplication replicates the right mask.
            allowed.append(bits(v for v in range(128) if reduce_by(v * copies, slices) == 0))
        return bits(elements(self.output)), allowed


def restrictions():
    check_product_action(6, 7)
    check_product_action(7, 7)
    polynomial = records("rank7-restrictions.txt", 7)
    rectangle = records("rect67-quotients.txt", 6)
    all_spaces = input_domains(6)
    require(len(all_spaces) == 2825, "missing input domains")
    domains = []
    improved = 0
    for key, basis in all_spaces.items():
        shifted = bits(x << 1 for x in elements(basis))
        domain = Domain(basis, polynomial.get(shifted, 0))
        if rectangle.get(key, 0) > domain.lower:
            improved += 1
            domain.lower = rectangle[key]
        domains.append(domain)
    require(improved == 360, f"unexpected number of stronger domains {improved}")
    require(next(d.lower for d in domains if len(d.basis) == 6) == 18,
            "need minimality at the tested budget")
    point_caps = {d.ann.bit_length()-1: 18-d.lower for d in domains if len(d.basis) == 5}
    require(point_caps == {u: 1 + int(u in ANCHORS) for u in range(1, 64)},
            "unexpected point capacities")
    full = Domain(tuple(1 << j for j in range(6)), 0)
    _, right = full.tight_spaces()
    for p, q in zip(ANCHORS, (1, 64, 127), strict=True):
        require(right[p] >> q & 1, "anchor does not occur in the full slice space")
    require(len(basis_of(ANCHORS)) == 3, "evaluation products must be independent")
    # The induced dual action permutes every subset of anchors of a given size.
    perms = set()
    for action in symmetries(6):
        perms.add(tuple(sum(dot(a, action[1 << j]) << j for j in range(6)) for a in ANCHORS))
    require(perms == set(itertools.permutations(ANCHORS)), "incomplete anchor action")
    return domains


def exclude(duplicate_count, chosen, domains):
    repeated = ANCHORS[:duplicate_count]
    require(chosen >= 0 and chosen.bit_length() <= 64
            and chosen & (1 | bits(ANCHORS)) == 0
            and chosen.bit_count() == 15-duplicate_count, "invalid profile encoding")
    profile = chosen | bits(ANCHORS)
    dups = bits(repeated)
    active = [u for u in range(1, 64) if profile >> u & 1]
    rights = [2**128 - 1] * 64
    outputs = [2**4096 - 1] * 64
    for d in domains:
        dead = (d.ann & profile).bit_count() + (d.ann & dups).bit_count()
        require(18-dead >= d.lower, "enumerator emitted an over-capacity profile")
        if 18 - dead != d.h or d.h == 0:
            continue
        image, allowed = d.tight_spaces()
        for u in active:
            p = d.project[u]
            if p:
                rights[u] &= allowed[p]
                outputs[u] &= image
    # Subspace cardinalities include zero. Independent product matrices and
    # minimality after combining a repeated left form force independent right
    # vectors and independent outputs within that repeated group.
    has_right_obstruction = any(rights[u].bit_count() < (4 if u in repeated else 2)
                                for u in active)
    has_output_obstruction = any(outputs[u].bit_count() < (4 if u in repeated else 2)
                                 for u in active)
    return has_right_obstruction, has_output_obstruction


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("enumerator", type=Path, help="compiled independent/six.cpp")
    args = parser.parse_args()
    domains = restrictions()
    bounds = "".join(f"{d.ann | 1} {d.lower}\n" for d in domains)
    result = subprocess.run([args.enumerator.resolve(), "rectangle"], input=bounds, text=True,
                            stdout=subprocess.PIPE, check=True)
    found = set()
    reasons = Counter()
    for row in result.stdout.splitlines():
        duplicate_bits, mask = map(int, row.split())
        profile = duplicate_bits.bit_count(), mask
        require(duplicate_bits == bits(ANCHORS[:profile[0]]), "incorrect duplicate choices")
        require(profile not in found, "repeated enumerated profile")
        found.add(profile)
        reasons[exclude(*profile, domains)] += 1
    published = set()
    for row in (PROOFS / "rect67-profiles.txt").read_text().splitlines():
        if row and not row.startswith("#"):
            duplicate_mask, chosen = row.split()
            d = int(duplicate_mask).bit_count()
            require(int(duplicate_mask) == (1 << d)-1, "unexpected duplicate normalization")
            published.add((d, int(chosen, 16)))
    require(found == published, f"profile difference {len(found ^ published)}")
    require(Counter(d for d, _ in found) == {0: 2108, 1: 265},
            "unexpected counts by duplicated anchor")
    require(reasons == {(True, True): 2278, (True, False): 95},
            f"tight-space counts {reasons}")
    print(f"6 x 7: 2825 domains, 360 strengthened, {len(found)} profiles; "
          f"{reasons[True, True]} fail both tests, {reasons[True, False]} fail only "
          "the right-form test; rank >=19")


if __name__ == "__main__":
    main()

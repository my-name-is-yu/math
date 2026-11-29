"""Search all completions of two active nonlocal products in the two rank-26 CRT frames.

Local products allow independent input factors and arbitrary outputs. This
also tests the masked-slice condition for three outside products. Four or
more outside products are outside this search.
"""

import argparse
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product
from pathlib import Path
import subprocess

from crt_seed import certificate, jet_evaluations, span_coefficients
from residual_search import matrix, pool
from symmetries import shift_form
from verify import coefficient_errors
from verify_rank7 import linear_span, require
from verify_rank7_flats import echelon, reduce_vector
from verify_residuals import local_goals


def frame(orders):
    images, moduli = jet_evaluations(8, orders, True)
    blocks = [
        [
            sum(((v >> j) & 1) << k for k, v in enumerate(row))
            for j in range(m.bit_length() - 1)
        ]
        for row, m in zip(images, moduli)
    ]
    columns = [matrix(a, b, 8) for B in blocks for a, b in product(B, repeat=2)]
    require(len(echelon(columns)) == len(columns), "local coordinates overlap")
    return blocks, moduli, columns


def pair_orbit(pair):
    # x -> x+1 exchanges the two finite rational places. Both have the
    # same order in these frames. Input exchange acts independently.
    translated = tuple((shift_form(a, 8), shift_form(b, 8)) for a, b in pair)
    return {
        tuple(sorted((b, a) if swap else (a, b) for a, b in terms))
        for terms in (pair, translated)
        for swap in (False, True)
    }


def classify(blocks, columns, moduli):
    basis = echelon(columns)
    classes = defaultdict(list)
    for a, b in product(range(1, 256), repeat=2):
        residue = reduce_vector(matrix(a, b, 8), basis)
        if residue:
            classes[residue].append((a, b))
    pairs = {p for group in classes.values() for p in combinations(group, 2)}
    reps = {}
    for p in sorted(pairs):
        O = pair_orbit(p)
        if p != min(O):
            continue
        require(O <= pairs, "invalid symmetry image")
        reps[p] = len(O)
    require(sum(reps.values()) == len(pairs), "orbit coverage failed")
    sizes = [len(B) ** 2 for B in blocks]

    @cache
    def parts(delta):
        (value,), _, _ = span_coefficients(columns, [delta])
        pieces = []
        for size in sizes:
            pieces.append(value % (1 << size))
            value >>= size
        require(not value, "unpacked coordinates overflow")
        return tuple(pieces)

    grouped = defaultdict(list)
    for p, size in reps.items():
        (a, b), (c, d) = p
        grouped[parts(matrix(a, b, 8) ^ matrix(c, d, 8))].append((p, size))
    # Search by affine cosets instead of testing individual triples. In a
    # fixed syndrome class, subtract any one matrix for local coordinates.
    # Three distinct masked offsets in one target-plane coset are necessary.
    jets = [i for i, m in enumerate(moduli) if m in (4, 8)]
    planes = [
        [(i, len(blocks[i]) - 1), (j, len(blocks[j]) - 1)]
        for i, j in combinations(jets, 2)
    ]
    planes += [[(i, 1), (i, 2)] for i in jets if moduli[i] == 8]
    offsets = [sum(sizes[:i]) for i in range(len(sizes))]
    constraints = []
    for axes in planes:
        mask = 0
        for i in {i for i, j in axes}:
            d = len(blocks[i])
            h = sum(block == i for block, j in axes)
            mask |= sum(
                1 << (offsets[i] + a * d + b)
                for a, b in product(range(d), repeat=2)
                if max(a, b) >= d - h
            )
        x, y = [
            mask & (local_goals(len(blocks[i]), moduli[i])[j] << offsets[i])
            for i, j in axes
        ]
        constraints.append((mask, x, y))
    for group in classes.values():
        if len(group) < 3:
            continue
        base = matrix(*group[0], 8)
        values = [
            sum(
                v << offset for v, offset in zip(parts(matrix(a, b, 8) ^ base), offsets)
            )
            for a, b in group
        ]
        for mask, x, y in constraints:
            cosets = defaultdict(set)
            for v in values:
                a = v & mask
                cosets[min(a, a ^ x, a ^ y, a ^ x ^ y)].add(a)
            require(
                all(len(distinct) < 3 for distinct in cosets.values()),
                "three-outside mask survivor",
            )
    return Counter(map(len, classes.values())), Counter(reps.values()), grouped


@cache
def goals(mod, delta, weight):
    d = mod.bit_length() - 1
    local = local_goals(d, mod)
    if weight is None:
        return tuple(local + [delta])
    return tuple(g ^ (delta if weight >> j & 1 else 0) for j, g in enumerate(local))


def span_query(label, d, target, budget):
    points = pool(d, d)
    return " ".join(
        map(str, (label, len(target), len(points), budget, 0, *target, *points))
    )


def ranks(binary, keys):
    # Solve each distinct small matrix span once. At the first feasible
    # budget all smaller budgets have been excluded or fail flattening.
    by_space = {}
    for m, D, w in keys:
        d = m.bit_length() - 1
        B = tuple(v for _, v in echelon(goals(m, D, w)))
        by_space[m, D, w] = d, B
    spaces = set(by_space.values())
    minimum = {s: 0 for s in spaces if not s[1]}
    for budget in range(1, 10):
        batch = sorted(s for s in spaces if s not in minimum and len(s[1]) <= budget)
        if not batch:
            continue
        jobs = [span_query(i, d, B, budget) for i, (d, B) in enumerate(batch)]
        lines = subprocess.check_output(
            [binary], input="\n".join(jobs) + "\n", text=True
        ).splitlines()
        require(len(lines) == len(batch), "missing local result")
        for i, (s, line) in enumerate(zip(batch, lines)):
            label, status, *_ = line.split()
            require(
                int(label) == i and status in ("EXCLUDED", "FOUND"),
                "unresolved local instance",
            )
            if status == "FOUND":
                minimum[s] = budget
    require(len(minimum) == len(spaces), "incomplete local search")
    return {k: minimum[s] for k, s in by_space.items()}


def witness(binary, blocks, mods, pair, D, choice, budget):
    factors = list(pair)
    for i, (E, m, delta) in enumerate(zip(blocks, mods, D)):
        weight = choice[1] if choice[0] == i else None
        d = len(E)
        target = goals(m, delta, weight)
        r = budget[m, delta, weight]
        if not r:
            continue
        out = subprocess.check_output(
            [binary], input=span_query(0, d, target, r) + "\n", text=True
        ).split()
        require(out[:2] == ["0", "FOUND"], "missing local witness")
        coord = linear_span(E)
        for n in map(int, out[out.index("indices") + 1 :]):
            a, b = divmod(n, (1 << d) - 1)
            factors.append((coord[a + 1], coord[b + 1]))
    lines = list(certificate(8, factors))
    terms = [tuple(l.split()) for l in lines[1:]]
    require(not coefficient_errors(8, terms), "failed full coefficient recovery")
    return lines


def search(binary, orders, save):
    blocks, mods, cols = frame(orders)
    classes, orbits, groups = classify(blocks, cols, mods)
    keys = {
        (m, t, w)
        for D in groups
        for m, t in zip(mods, D)
        for w in [None, *range(1, 1 << (m.bit_length() - 1))]
    }
    cost = ranks(binary, keys)
    histogram = Counter()
    best = None
    for D, representatives in groups.items():
        full = [cost[m, delta, None] for m, delta in zip(mods, D)]
        base = sum(full)
        # Every mixed output gives the same local spaces. For a pure
        # weight only its own block changes. The zero output uses no pair.
        options = [(base, (-1, 0))]
        for i, (m, delta) in enumerate(zip(mods, D)):
            for w in range(1, 1 << (m.bit_length() - 1)):
                options.append((base - full[i] + cost[m, delta, w], (i, w)))
        local, choice = min(options)
        histogram[local] += sum(size for _, size in representatives)
        candidate = (local, representatives[0][0], D, choice)
        if best is None or candidate < best:
            best = candidate
    local, pair, D, choice = best
    print(
        f"{orders}: outside points {sum(k*v for k,v in classes.items())}, "
        f"nonzero residues {sum(classes.values())}, pairs {sum(histogram.values())}, "
        f"orbits {sum(orbits.values())}, orbit sizes {dict(sorted(orbits.items()))}"
    )
    print(
        f"minimum additional local products by pair: {dict(sorted(histogram.items()))}"
    )
    print(f"best pair {pair}, local output choice {choice}, total {local+2}")
    if save:
        lines = witness(binary, blocks, mods, pair, D, choice, cost)
        require(len(lines) == local + 3, "recovered a different total")
        file = save / f"p8-two-outside-{''.join(map(str,orders))}.txt"
        file.write_text("\n".join(lines) + "\n")
    return histogram


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("span_binary")
    p.add_argument(
        "--save", type=Path, help="existing directory for best full witnesses"
    )
    args = p.parse_args()
    for layout in ((2, 2, 3), (3, 3, 1)):
        search(args.span_binary, layout, args.save)
